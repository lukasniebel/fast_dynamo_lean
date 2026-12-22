/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Local.ModifiedBesselWronskian

/-!
# The order-one Bessel product

`ponomarenkoOrderOneProduct z = I₁(z)K₁(z)`.  The sectorial estimate for `z I₁(z)K₁(z)` is
proved in `Local/PonomarenkoSectorOrderOneProduct.lean`; from it
`Local/ModifiedBesselProductExpansion.lean` derives the expansions of `I₀K₀` and `I₂K₂` quoted in
the proof of `lem:jump-horizontal-mode` (`eq:bessel-product-expansion`).
-/

@[expose] public section

noncomputable section

namespace FastDynamo

/-- The central order-one modified-Bessel product. -/
def ponomarenkoOrderOneProduct (z : ℂ) : ℂ :=
  ModifiedBessel.I1 z * ModifiedBessel.K1 z

end FastDynamo
