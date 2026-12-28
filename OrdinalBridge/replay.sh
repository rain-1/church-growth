#!/usr/bin/env bash
# Run in the subproject so the original std-only library stays independent.
set -euo pipefail
cd "$(dirname "$0")"
lake build
lake env lean Audit.lean
lake env leanchecker Bridge
lake env leanexport Bridge -- \
  Bridge.equation \
  Bridge.miss \
  Bridge.least \
  Bridge.hi \
  Bridge.exposed_iff \
  Bridge.exact_range \
  Bridge.notationIso \
  Bridge.notationIso_value \
  Bridge.E_eq_epsilon \
  Bridge.psi_next \
  Bridge.level \
  Bridge.level_iSup \
  Bridge.psi_address_strict \
  Bridge.comparison \
  Bridge.BH_iSup \
  Bridge.BH_strict \
  Bridge.row_zero \
  Bridge.row_successor \
  Bridge.row_limit \
  Bridge.row_strict \
  Bridge.BH_strict_all \
  Bridge.tower_strict \
  Bridge.at_four \
  Bridge.program61_BH \
  Bridge.envelope61 \
  Bridge.beyond61 \
  Bridge.record_rows \
  Bridge.envelope65 \
  Bridge.envelope68 \
  Bridge.envelope69 \
  Bridge.records_BH \
  Bridge.above61 \
  Bridge.above65 \
  Bridge.above68 \
  Bridge.above69 \
  Bridge.above87 \
  Bridge.above94 \
  Church.Records.literals \
  Church.Buchholz.uniform_step \
  Church.Buchholz.F_strict \
  | nanoda_bin ../nanoda.json
