#!/usr/bin/env bash
# Focused replay. Use the repository checkout for the two Lean projects.
set -euo pipefail
cd "$(dirname "$0")/../../OrdinalBridge"
python3 -B ../paper/61/check.py
lake build Church.HydraFloor Church.HydraIteration Bridge.Hydra61
build=$(mktemp -d)
cp ../paper/61/Review.lean "$build/"
cp lean-toolchain ../nanoda.json "$build/"
export PATH="$(lean --print-prefix)/bin:$PATH"
path=$(lake env printenv LEAN_PATH)
cd "$build"
export LEAN_PATH="$build:$path"
lean -o Review.olean Review.lean
for module in Church.HydraFloor Church.HydraIteration Bridge.Hydra61; do
  leanchecker "$module"
  echo "leanchecker accepted $module"
done
leanexport Review -- \
  Church.HydraFloor.run_bound \
  Church.HydraFloor.strict_all \
  Church.HydraFloor.strict_two \
  Church.HydraIteration.realizes \
  Church.HydraIteration.hydra61 \
  Church.HydraIteration.diagonal \
  Church.HydraIteration.input_two_finite \
  Bridge.Hydra61.index \
  Bridge.Hydra61.calls \
  Bridge.Hydra61.counter \
  Bridge.Hydra61.hydra \
  Church.Two.linear \
  Church.Beta.linear_zero \
  Church.Records.literals \
  Bridge.program61_BH \
  Bridge.Peano.no_selector \
  | nanoda_bin nanoda.json
