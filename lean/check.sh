#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ulimit -c 0
ulimit -v 7168000
export LEAN_NUM_THREADS=1
lean="$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean"
packages=${1:?Pass a directory of already compiled Mathlib packages}
shift
if [ "$#" -eq 0 ]; then
    set -- Endpoint.lean Selection.lean Online.lean Bridge.lean Cuts.lean Trials.lean Theorem.lean Four.lean
fi
mkdir -p scratch
export LEAN_PATH="$PWD/scratch"
for lib in "$packages"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$lib"
done
for file in "$@"; do
    echo "Checking $file"
    nice -n 15 "$lean" -j1 -s32768 -o "scratch/$(basename "${file%.lean}").olean" "$file"
done
