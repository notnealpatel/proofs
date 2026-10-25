#!/usr/bin/env bash
# Actual canonical Lake module targets, then explicit elaboration and axiom output.
# This script never edits build configuration or accepted sources.
set -euo pipefail
D=Proofs/Sorry/Mining/NumberTheory
modules=(EuclidMullin ChuaSupport GraphClaims GraphSupport MullinSecondClaims SylvesterSupport WooleyClaims)
targets=()
for module in "${modules[@]}"; do
  targets+=("+Sorry.Mining.NumberTheory.$module")
done
lake build "${targets[@]}" > "$D/Round4LakeBuild.log" 2>&1
lake env lean --version > "$D/Round4LeanVersion.log" 2>&1
for module in "${modules[@]}"; do
  lake env lean -DautoImplicit=false "$D/$module.lean" > "$D/Round4${module}Compile.log" 2>&1
done
for probe in Chua GraphSupport MullinSecond SylvesterSupport Wooley; do
  lake env lean -DautoImplicit=false "$D/${probe}Probe.lean" > "$D/Round4${probe}ProbeCompile.log" 2>&1
done
printf '%s\n' 'Round4 canonical Lake targets and explicit autoImplicit=false elaboration completed successfully'
