#!/usr/bin/env bash
# Replay the public bounds and their dependencies with a second checker.
set -euo pipefail
cd "$(dirname "$0")"
lake build
lake env lean Audit.lean
lake env leanchecker Church
lake env leanexport Church -- \
  Church.Records.bb87 \
  Church.Records.bb94 \
  Church.Records.literals \
  Church.Two.bound61 \
  Church.Two.bound65 \
  Church.Two.strict65 \
  Church.Three.bound68 \
  Church.Two.bound69 \
  Church.Two.strict69 \
  Church.Two.direct \
  Church.Records.index_order \
  Church.Buchholz.step_limit \
  Church.Buchholz.diagonal_cofinal \
  Church.Three.direct \
  Church.Records.review87 \
  Church.Flat.Sources.bb83 \
  Church.Feedback.upper \
  Church.Feedback.feedback \
  Church.Feedback.whole_family \
  Church.Feedback.bound82 \
  Church.Feedback.gap83 \
  Church.Feedback.review83vs82 \
  Church.One.review81 \
  Church.Beta.Sixty.review61 \
  Church.Beta.Sixty.ignore_input \
  Church.Shared.review82 \
  Church.Beta.Brackets.review \
  Church.Beta.Melo.certified \
  Church.Beta.Melo.review \
  Church.Beta.Ascent.cheaper \
  Church.Beta.Ascent.review53 \
  Church.Beta.Ascent.range_win \
  Church.Beta.Shorter.gaps \
  Church.Beta.Shorter.review \
  Church.Beta.Shorter.jump \
  Church.Beta.Shorter.exponential \
  Church.HydraFloor.run_bound \
  Church.HydraFloor.strict_all \
  Church.HydraFloor.strict_two \
  Church.HydraIteration.realizes \
  Church.HydraIteration.hydra61 \
  Church.HydraIteration.diagonal \
  Church.HydraIteration.input_two_finite \
  Church.Dynamic.branch_code \
  Church.Dynamic.launch \
  Church.Dynamic.path \
  Church.Dynamic.call \
  Church.Dynamic.repeat_calls \
  Church.Dynamic.linear \
  Church.Dynamic.restart \
  Church.Dynamic.hydra61 \
  Church.Dynamic.witness87 \
  Church.FieldCost.slope \
  Church.FieldCost.cycle \
  Church.OrderedRepair.repair \
  Church.OrderedRepair.waiting \
  Church.OrderedRepair.rootPaid \
  Church.FiveMoves.witness \
  Church.FiveMoves.four \
  Church.FiveMoves.admissible \
  | lake env nanoda_bin nanoda.json
