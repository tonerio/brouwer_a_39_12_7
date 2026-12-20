module

public import ConstantWeight.Engine
public meta import ConstantWeight.Engine
public meta import Lean

/-!
# Expansion of terminal witnesses

Only the leaf data are given explicitly. Recompute the pivots, child labels
and lengths at elaboration time. Read terminal tags from the low end of
each numeral. Tags below 24 have width 5. Tag 24 uses 11 bits and tag 25
uses 1523 bits. A single high sentinel bit marks the end of the stream.
The resulting terms are lists of literals.
The kernel checks the entire tree with `batch` and the graph list with `same`.
The choice of pivot here affects cost and the order of the witnesses.
-/

namespace Prism.Expand
open Lean

meta section

private def lowest (m : Nat) := (m ^^^ (m - 1)).log2

private def pop (m : Nat) : Nat :=
  let a := m - ((m >>> 1) &&& 0x5555)
  let b := (a &&& 0x3333) + ((a >>> 2) &&& 0x3333)
  let c := (b + (b >>> 4)) &&& 0x0f0f
  (c + (c >>> 8)) &&& 31

/-- Minimize the number of common neighbours, breaking ties by the
larger endpoint and then the smaller one. -/
private def pivot (a : Nat) : Nat × Nat × Nat := Id.run do
  let mut best := 17
  let mut ans := (0, 0, 0)
  for x in [1:16] do
    let row := graphRow a x
    let mut ys := row &&& ((1 <<< x) - 1)
    while ys != 0 do
      let y := lowest ys
      let m := row &&& (a >>> (16 * y))
      if m == 0 then return (x, y, 0)
      if best > 1 then
        let k := pop m
        if k < best then
          best := k
          ans := (x, y, m)
      ys := ys &&& (ys - 1)
  return ans

/-- The reconstructed stream, its length and the unused terminal data. -/
private def expand : Nat → Nat → Nat → Nat × Nat × Nat
  | 0, _, t =>
    let j := t &&& 31
    let n := if j < 24 then 5 else if j == 24 then 11 else 1523
    (lo t n, n, t >>> n)
  | k+1, a, t => Id.run do
    let (x, y, m) := pivot a
    let mut r := m
    let mut code := x + 16 * y
    let mut len := 8
    let mut rest := t
    while r != 0 do
      let z := lowest r
      r := r &&& (r - 1)
      let (child, width, next) := expand k (a ^^^ sides x y z) rest
      rest := next
      code := code ||| (z <<< len)
      len := len + 4
      if r != 0 then
        code := code ||| (width <<< len)
        len := len + 24
      code := code ||| (child <<< len)
      len := len + width
    return (code, len, rest)

private def slice (row start size : Nat) := ((projection row).drop start).take size

elab "graphSlice " w:num i:num n:num : term => do
  let gs := slice w.getNat i.getNat n.getNat
  Meta.mkListLit (mkConst ``Graph) (gs.map fun g =>
    mkApp2 (mkConst ``Graph.mk) (mkNatLit g.adj) (mkNatLit g.pairs))

elab "treeSlice " w:num i:num n:num tags:num : term => do
  let mut t := tags.getNat
  let mut cs := #[]
  for g in slice w.getNat i.getNat n.getNat do
    let (c, _, next) := expand 24 g.adj t
    cs := cs.push (mkNatLit c)
    t := next
  unless t == 1 do throwError "incorrect terminal witness length"
  Meta.mkListLit (mkConst ``Nat) cs.toList

end
end Prism.Expand
