import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import xml.etree.ElementTree
import yaml
import zipfile
import logging
import math
import uuid

from p2d._version import __version__
from p2d import tex_utilities

RESOURCES_PATH = os.path.join(
    os.path.split(os.path.realpath(__file__))[0], 'resources')

CHECKER_POLYGON2DOMJUDGE = {
    'fcmp': 'case_sensitive space_change_sensitive',
    'hcmp': None,
    'lcmp': None,
    'ncmp': None,
    'nyesno': None,
    'rcmp4': 'float_tolerance 1e-4',
    'rcmp6': 'float_tolerance 1e-6',
    'rcmp9': 'float_tolerance 1e-9',
    'wcmp': None,
    'yesno': None
}

RESULT_POLYGON2DOMJUDGE = {
    'main': 'accepted',
    'accepted': 'accepted',
    'wrong-answer': 'wrong_answer',
    'presentation-error': 'wrong_answer',
    'time-limit-exceeded': 'time_limit_exceeded',
    'time-limit-exceeded-or-accepted': None,
    'time-limit-exceeded-or-memory-limit-exceeded': None,
    'memory-limit-exceeded': 'run_time_error',
    'rejected': None,  # = label 'Incorrect' in Polygon.
    'failed': None,
    'do-not-run': None
}

BUILD_SCRIPT = '''#!/bin/sh
# Compile the Polygon (testlib) input validator.
cd "$(dirname "$0")" || exit 1
exec c++ -O2 -std=c++17 -o validator validator.cpp
'''

# testlib exits with 0 when the input is valid; Kattis expects 42.
RUN_SCRIPT = '''#!/bin/sh
# Run the testlib validator on stdin and translate its exit code to the
# Kattis convention (42 = accepted). Testlib reports errors on stderr.
"$(dirname "$0")/validator" "$@" >&2
case $? in
  0) exit 42 ;;
  *) exit 43 ;;
esac
'''


# Writes domjudge/input_validators/validator/ for the testlib validator
# `source`, with the local headers it includes (and testlib.h), and the
# `build` and `run` scripts.
def write_input_validator(source, domjudge):
    directory = pathlib.Path(domjudge, 'input_validators', 'validator')
    directory.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, directory / 'validator.cpp')
    source_dir = pathlib.Path(source).parent
    testlib = source_dir / 'testlib.h'
    shutil.copyfile(testlib if testlib.is_file()
                    else os.path.join(RESOURCES_PATH, 'testlib.h'),
                    directory / 'testlib.h')
    with open(source, encoding='utf-8', errors='replace') as f:
        for header in re.findall(r'^\s*#\s*include\s*"([^"]+)"', f.read(),
                                 re.MULTILINE):
            if header != 'testlib.h' and (source_dir / header).is_file():
                shutil.copyfile(source_dir / header, directory / header)
    for name, content in (('build', BUILD_SCRIPT), ('run', RUN_SCRIPT)):
        script = directory / name
        script.write_text(content, encoding='utf-8')
        script.chmod(0o755)


# problemtools renders problem.en.tex by \input-ing it into its own document,
# so it has to be a fragment, not a standalone document. problemtools lets a
# problemset.cls in the parent directory of the problem replace its own class,
# so we put the standalone statement's preamble there and keep only the body
# (what follows \begin{document}) in problem.en.tex. problemtools then renders
# the same document as the standalone statement.
PROBLEMSET_CLS_HEADER = r'''\NeedsTeXFormat{LaTeX2e}
\ProvidesClass{problemset}[2026/12/18 pol2dom statement class for problemtools]
%% Replaces problemtools' own problemset.cls: problemtools picks up a
%% problemset.cls in the parent directory of the problem. It carries the
%% preamble pol2dom puts in every standalone statement, so that problem.en.tex
%% only holds the body and problemtools renders the same document as pol2dom.
\DeclareOption{plainproblems}{}
\DeclareOption{noautoincludesamples}{}
\ProcessOptions\relax
\LoadClass[%s]{article}
\RequirePackage{import}
\RequirePackage{listings}
\makeatletter
%% --- interface expected by problemtools' template.tex ---
\newcommand*{\problemlanguage}[1]{}
\newcommand*{\statementdirectory}[1]{\def\@statementdirectory{#1}}
\newcommand*{\statementfilename}[1]{\def\@statementfilename{#1}}
\newcommand*{\problemparentpath}[1]{\def\@problempath##1{#1/##1}}
\newcommand{\includeproblem}[1]{\import{\@problempath{#1}/\@statementdirectory/}{\@statementfilename}}
\newcommand{\includesample}[1]{}
\@ifundefined{ifplastex}{\newif\ifplastex}{}
\ifplastex
%% plasTeX (problem2html) cannot process the preamble below (expl3, pdfpages,
%% tikz, ...), so give it just enough for the macros used by the statement body.
\RequirePackage{xcolor}
\RequirePackage{graphicx}
\RequirePackage{amsmath}
\RequirePackage{amssymb}
\newcommand\problemlabel{}
\newcommand\problemcolor{000000}
\newcommand\problemcolorname{}
\newcommand\problemtitle{}
\newcommand\timelimit{}
\newcommand\memorylimit{}
\newcommand\problemauthor{}
\newcommand\problempreparation{}
%% problemtools defines its own \problemheader for plasTeX, which takes
%% arguments, so override it with \def (\renewcommand does not replace it).
\def\problemheader{\section*{\problemlabel: \problemtitle}%%
  \par Time limit: \timelimit{} s. Memory limit: \memorylimit{} MB.\par}
\def\pagestyle#1{}
\newcommand\sample[1]{\sampletable{Sample Input}{#1.in}{Sample Output}{#1.out}}
\else
%% --- pol2dom preamble, unchanged below ---
'''


# Splits a standalone statement into the text of a problemset.cls and the
# body of the statement.
def split_standalone_statement(tex):
    begin, end = '\\begin{document}', '\\end{document}'
    start, stop = tex.index(begin), tex.rindex(end)
    preamble, body = tex[:start], tex[start + len(begin):stop]
    match = re.match(r'\\documentclass\[([^\]]*)\]\{article\}\n', preamble)
    if not match:
        raise ValueError('Statement does not start with \\documentclass[...]{article}')
    cls = (PROBLEMSET_CLS_HEADER % match.group(1)
           + preamble[match.end():].replace('\\usepackage', '\\RequirePackage')
             .replace('\\ifx\\ifplastex\\undefined\\newif\\ifplastex\\fi\n', '')
             # plasTeX counts any \if... macro as a conditional while skipping the
             # branch above, so hide \ifthenelse (a macro) from that scan.
             .replace('\\ifthenelse', '\\csname ifthenelse\\endcsname')
           + '\\fi\n')
    return cls, body.strip('\n') + '\n'


# Writes the statement as problem.en.tex (body only) and, next to the problem,
# the problemset.cls it needs, together with the images and samples it
# references into the problem_statement directory, so that it compiles there.
def copy_statement_source(problem, tex_dir, statement_dir):
    statement = os.path.join(tex_dir, problem['name'] + '-statement.tex')
    with open(statement, encoding='utf-8') as f:
        cls, body = split_standalone_statement(f.read())
    pathlib.Path(statement_dir, 'problem.en.tex').write_text(body, encoding='utf-8')
    problem_dir = os.path.dirname(os.path.abspath(statement_dir))
    pathlib.Path(problem_dir).parent.joinpath('problemset.cls').write_text(cls, encoding='utf-8')
    with open(statement, encoding='utf-8') as f:
        tex = f.read()
    for image in sorted(set(re.findall(r'images/[^}\s]+', tex))):
        if os.path.isfile(os.path.join(tex_dir, image)):
            pathlib.Path(statement_dir, image).parent.mkdir(exist_ok=True)
            shutil.copyfile(os.path.join(tex_dir, image),
                            os.path.join(statement_dir, image))
    for sample in sorted(set(re.findall(r'\\sample\{(samples/[^}]+)\}', tex))):
        for extension in ('.in', '.out'):
            if os.path.isfile(os.path.join(tex_dir, sample + extension)):
                pathlib.Path(statement_dir, 'samples').mkdir(exist_ok=True)
                shutil.copyfile(os.path.join(tex_dir, sample + extension),
                                os.path.join(statement_dir, sample + extension))


# Generate the DOMjudge package directory of problem.
#   problem = dictionary object describing a problem (as generated by
#             parse_problem_from_polygon)
#   domjudge = Root directory of the DOMjudge package (initially it is empty)
#   tex_dir = Directory where pdflatex should be run. It will contain all
#             .tex and .pdf files (and other byproducts of running pdflatex).
#             After the execution, it will contain:
#             - problemname-statement.{tex,pdf}
#             - problemname-solution.{tex,pdf}
#   params is a dictionary with keys contest_name, hide_balloon, 
#   hide_tlml, header_image.
# problem.yaml's uuid must identify a problem for good, so derive it from the
# contest and problem names instead of generating a random one: regenerating
# the package then gives the same uuid. (Fixed namespace, do not change.)
PROBLEM_UUID_NAMESPACE = uuid.UUID('3d8e6dc0-dc12-4ca0-a280-e27a7b83d245')


def problem_uuid(contest_name, problem_name):
    return str(uuid.uuid5(PROBLEM_UUID_NAMESPACE,
                          '%s/%s' % (contest_name, problem_name)))


# The default output limit is 8 MiB. When some answer file is large, raise it
# (in MiB, to a multiple of 8) so that correct solutions are not cut off and
# the answer files stay well below the limit. None means keep the default.
def output_limit_for(tests):
    largest = max((os.path.getsize(test['out']) for test in tests), default=0)
    largest_mib = largest / 2**20
    if largest_mib <= 4:
        return None
    return 8 * math.ceil(2.5 * largest_mib / 8)


def generate_domjudge_package(problem, domjudge, tex_dir, params):
    logging.debug('Creating the DOMjudge package directory \'%s\'.' % domjudge)

    problem_yaml_data = {}

    # Metadata
    logging.debug('Writing \'domjudge-problem.ini\'.')
    ini_file = os.path.join(domjudge, 'domjudge-problem.ini')
    ini_content = [
        'short-name = %s' % problem['name'],
        'name = %s' % problem['title'].replace("'", "`"),
        'timelimit = %s' % problem['timelimit'],
        'color = #%s' % problem['color']
    ]
    with open(ini_file, 'w', encoding='utf-8') as f:
        f.writelines(map(lambda s: s + '\n', ini_content))
    problem_yaml_data['name'] = problem['title']
    problem_yaml_data['uuid'] = problem_uuid(params['contest_name'], problem['name'])
    problem_yaml_data['license'] = 'cc by-sa'  # SWERC statements are CC BY-SA 4.0
    problem_yaml_data['source'] = params['contest_name']  # required with a license
    problem_yaml_data['limits'] = {'memory': problem['memorylimit']}
    output_limit = output_limit_for(problem['tests'])
    if output_limit is not None:
        problem_yaml_data['limits']['output'] = output_limit

    # Statement
    tex_utilities.generate_statement_pdf(problem, tex_dir, params)
    statement_dir = os.path.join(domjudge, 'problem_statement')
    pathlib.Path(statement_dir).mkdir(parents=True, exist_ok=True)
    shutil.copyfile(os.path.join(tex_dir, problem['name'] + '-statement.pdf'),
                    os.path.join(statement_dir, 'problem.en.pdf'))
    copy_statement_source(problem, tex_dir, statement_dir)

    # Solution (pdf only in tex_dir, not in the package)
    tex_utilities.generate_solution_pdf(problem, tex_dir, params)

    # Tests
    logging.debug('Copying the tests in the DOMjudge package.')

    sample_dir = os.path.join(domjudge, 'data', 'sample')
    secret_dir = os.path.join(domjudge, 'data', 'secret')
    pathlib.Path(sample_dir).mkdir(parents=True)
    pathlib.Path(secret_dir).mkdir(parents=True)
    for test in problem['tests']:
        destination = sample_dir if test['is_sample'] else secret_dir
        shutil.copyfile(
            test['in'], os.path.join(destination, '%s.in' % test['num']))
        shutil.copyfile(
            test['out'], os.path.join(destination, '%s.ans' % test['num']))

    # Input validators (Kattis problem package format).
    for validator in problem['validators']:
        write_input_validator(validator['source'], domjudge)

    # Checker or interactor.
    if problem['interactor'] is not None:
        problem_yaml_data['validation'] = 'custom interactive'
        validator_dir = os.path.join(domjudge, 'output_validators', 'interactor')
        pathlib.Path(validator_dir).mkdir(parents=True)
        shutil.copyfile(os.path.join(RESOURCES_PATH, 'testlib.h'),
                        os.path.join(validator_dir, 'testlib.h'))
        shutil.copyfile(
                problem['interactor']['source'],
                os.path.join(validator_dir, 'interactor.cpp'))
    elif problem['checker']['name'] is not None:
        checker_name = problem['checker']['name']
        logging.debug('Standard checker \'%s\'.' % checker_name)

        checker_name_match = re.match(r'std\:\:([a-z0-9]+)\.cpp', checker_name)
        assert(checker_name_match)
        checker_name = checker_name_match.groups()[0]
        assert(checker_name in CHECKER_POLYGON2DOMJUDGE)

        problem_yaml_data['validation'] = 'default'
        if CHECKER_POLYGON2DOMJUDGE[checker_name] is not None:
            problem_yaml_data['validator_flags'] = \
                CHECKER_POLYGON2DOMJUDGE[checker_name]
    else:
        logging.debug('Custom checker.')
        problem_yaml_data['validation'] = 'custom'
        validator_dir = os.path.join(domjudge, 'output_validators', 'checker')
        pathlib.Path(validator_dir).mkdir(parents=True)
        shutil.copyfile(
                os.path.join(RESOURCES_PATH, 'testlib.h'),
                os.path.join(validator_dir, 'testlib.h'))
        shutil.copyfile(
                problem['checker']['source'],
                os.path.join(validator_dir, 'checker.cpp'))

    # Solutions
    for solution in problem['solutions']:
        result = solution['result']
        assert(result in RESULT_POLYGON2DOMJUDGE)
        result = RESULT_POLYGON2DOMJUDGE[result]
        if result is not None:
            result_dir = os.path.join(domjudge, 'submissions', result)
            submission_name = os.path.basename(solution['source'])
            pathlib.Path(result_dir).mkdir(parents=True, exist_ok=True)
            shutil.copyfile(solution['source'],
                            os.path.join(result_dir, submission_name))

    # Write problem.yaml
    yaml_path = os.path.join(domjudge, 'problem.yaml')
    logging.debug(
            'Writing into \'%s\' the dictionary %s'
            % (yaml_path, problem_yaml_data))
    with open(yaml_path, 'w', encoding='utf-8') as f:
        yaml.safe_dump(problem_yaml_data, f, default_flow_style=False)
