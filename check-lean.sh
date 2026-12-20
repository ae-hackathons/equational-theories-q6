#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
lean -DwarningAsError=true -o Surjunctive.olean Surjunctive.lean
export LEAN_PATH=.
lean -DwarningAsError=true Two.lean
lean -DwarningAsError=true -o Definability.olean Definability.lean
lean -DwarningAsError=true Three.lean
