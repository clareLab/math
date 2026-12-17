set shell := ["bash", "-euo", "pipefail", "-c"]

default:
    @just --list

build batch:
    cd batches/{{batch}} && lake exe cache get && lake build

axioms batch:
    cd batches/{{batch}} && lake build 2>&1 | grep -E 'depends on axioms|does not depend on any axioms'

all:
    for b in batches/B*; do just build "$(basename "$b")"; done
