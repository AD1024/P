#!/bin/sh
# usage: wip/epaxos/exec/replay.sh [n f e]      (default: 5 2 1)
# Runs the model: the opaque functions of head.lean.in get bodies (replicas 1..n, f, e, every
# pair of commands conflicts), and the scenarios of exec/t1.lean.in are replayed with `step`
# (the paper's Figure 4, Example 6, a validated recovery, a waiting recovery). Prints each
# replica's record of the commands; nothing is verified here.
set -e
D=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$(cd "$D/../.." && pwd)
n=${1:-5}; f=${2:-2}; e=${3:-1}
reps="PLean.PSet.empty"; i=1
while [ $i -le $n ]; do reps="($reps.add $i)"; i=$((i + 1)); done
mkdir -p "$ROOT/.lake/epaxos-steps"
out="$ROOT/.lake/epaxos-steps/Replay.lean"
{ sed -e "s|function replicas    : set\[PLean.MachineRef\]|function replicas : set[PLean.MachineRef] = $reps|" \
      -e "s|function ballotOwner : Int → PLean.MachineRef|function ballotOwner (b : Int) : PLean.MachineRef = (b % $n).toNat + 1|" \
      -e "s|function maxFail  : Int|function maxFail : Int = $f|" \
      -e "s|function fastFail : Int|function fastFail : Int = $e|" \
      -e "s|function conf : Int → Int → Bool|function conf (a b : Int) : Bool = true|" \
      "$D/head.lean.in"
  printf '\nend EPaxos\n\n#gen_module EPaxos\n\n'
  cat "$D/exec/harness.lean.in" "$D/exec/t1.lean.in"
} > "$out"
cd "$ROOT" && PATH="$ROOT/.lake/build/bin:$PATH" lake env lean -Dexperimental.intrinsic=true -Dpp.unicode.fun=true "$out"
