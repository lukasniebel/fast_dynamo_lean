/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Conventions

/-!
# Extensionality for `R3`

`R3 = EuclideanSpace ℝ (Fin 3)` is a `WithLp` structure rather than a plain pi type, so `funext`
does not apply to it; `r3_ext` proves an equality in `R3` coordinate by coordinate.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

/-- Two points of `R3` with equal coordinates are equal. -/
theorem r3_ext {x y : R3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  refine PiLp.ext fun j ↦ ?_
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

end

end FastDynamo
