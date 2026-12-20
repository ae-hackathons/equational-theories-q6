#!/bin/sh
set -eu
cd "$(dirname "$0")"
t=$(mktemp -d "${TMPDIR:-/tmp}/q6-check.XXXXXXXX")
trap 'rm -rf "$t"' EXIT
cp lean-toolchain Surjunctive.lean Two.lean "$t/"
cd "$t"
export LEAN_PATH=.
lean --version
lean -DwarningAsError=true -o Surjunctive.olean Surjunctive.lean
lean -DwarningAsError=true Two.lean > checks
cat checks
grep -Fqx "'Q6.Pair.answer_two' depends on axioms: [propext, Classical.choice, Quot.sound]" checks
