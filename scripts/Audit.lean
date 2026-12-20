module

import all ConstantWeight.Engine
import all ConstantWeight.Expand
import all ConstantWeight.Partitions1
import all ConstantWeight.Partitions2
import all ConstantWeight.Partitions3
import all ConstantWeight.Partitions4
import all ConstantWeight.Partitions5
import all ConstantWeight.Partitions6
import all ConstantWeight.Partitions7
import all ConstantWeight.Partitions8
import all ConstantWeight.Reduction
import all ConstantWeight.Supports1
import all ConstantWeight.Supports2
import all ConstantWeight.Supports3
import all ConstantWeight
import all Solution
meta import Lean

#print axioms ConstantWeight.sharp_set
#print axioms ConstantWeight.greatest_size
#print axioms ConstantWeight.A_39_12_7
#print axioms PackingBound.Scan.indexed
#print axioms GridProof.noGrid
#print axioms PackingBound.noPrism
#print axioms Prism.Hard.oneOrbit
#print axioms Prism.Hard.proper

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let isProjectModule (m : Name) : Bool := (`ConstantWeight).isPrefixOf m || m == `Solution
  for m in env.header.moduleNames do
    if isProjectModule m && !env.header.imports.any (fun i => i.module == m && i.importAll) then
      throwError "scripts/Audit.lean must `import all {m}`"
  let mut audited : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless isProjectModule m do continue
    for c in data.constNames do
      let used ← collectAxioms c
      let extra := used.filter fun ax => !permitted.contains ax
      unless extra.isEmpty do
        throwError "{c} (module {m}) depends on {extra} outside {permitted}"
      audited := audited + 1
  if audited == 0 then
    throwError "no project declarations were found to audit"
  logInfo m!"Checked {audited} declarations against {permitted}"
