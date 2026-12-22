module

public import FastDynamo.Dynamics.Flow.AreaFormula
public import FastDynamo.Analysis.R3BlockComplexify

/-!
# The periodised plane flow, and the torus tower it generates

The paper's particle flow `Φ_t : T³ → T³` (the flow defined at the start of §4, given in closed
form by `eq:explicit-particle-flow`) is assembled from two maps of the plane: a
`ℤ²`-equivariant transverse flow and a `ℤ²`-periodic axial shift.  This module isolates what the
construction of the torus objects from the two plane maps consumes, a `PeriodizedPlaneFlow`, and
develops the torus tower generically over it.  The flow of the paper is the instance `fullFlow`
(`FastDynamo/Dynamics/Flow/TorusFlow.lean`), at `planePeriodizedTransverseFlow` and
`planePeriodizedAxialShift`.

## Contents

* `PeriodizedPlaneFlow` and the plane-level consequences of its fields (the inverse, the
  continuity of both maps, the descent hypothesis `isPeriodic_transverseTorusPoint_flow`).
* `torusFlow`, `torusShift` — the descents along `transverseTorusPoint`, with the descent
  identities, the time origin, the group law, the axial cocycle and continuity.
* `literalFlow`, `literalFlowLift` — the flow of `Torus 3` and its periodic lift, with
  `isLiteralTorusLift_literalFlow` (`IsLiteralTorusLift` of
  `FastDynamo/Dynamics/ParticleFlow.lean`), `literalFlow_zero`, `literalFlow_comp`,
  `literalFlow_neg` (`Φ_t⁻¹ = Φ_{-t}`, proof of `prop:particle-flow`), `literalFlow_iterate`,
  continuity, the group law and the injectivity of the lift, and the two comparison lemmas
  `literalFlow_eq_of`, `literalFlow_eq_self`.
* `flowFDerivPlane`, `flowFDeriv` — the differential `DΦ_t`: the block matrix
  `[[D(flow t)(y), 0], [D(shift t)(y), 1]]` of `FastDynamo/Analysis/R3BlockComplexify.lean`, read
  at the canonical `(0,1]³` representative of the torus point
  (`FastDynamo/Analysis/LiteralTorusRepresentative.lean`), with
  `hasFDerivAt_literalFlowLift`, which makes it the Fréchet derivative of the periodic lift at
  *every* point of `ℝ³`, the chain rule `flowFDeriv_add` (proof of `cor:ideal-growth`) and
  measurability.
* `PeriodizedPlaneFlowData` — a periodised plane flow whose Jacobian determinant is `1`.  For the
  flow of the paper this is Liouville's formula and `div u = 0`
  (`FastDynamo/Dynamics/Flow/Liouville.lean`).
* `det_flowFDeriv` (`det DΦ_t = 1`) and `measurePreserving_literalFlow` (measure preservation, proof
  of `cor:ideal-growth`), by the area formula for the periodic lift
  (`FastDynamo/Dynamics/Flow/AreaFormula.lean`); then `quasiMeasurePreserving_literalFlow`.

The complexification of `DΦ_t` and the Cauchy transport live in
`FastDynamo/Dynamics/Flow/PeriodizedFlowSymbol.lean`.
-/


@[expose] public section

namespace FastDynamo

noncomputable section

open MeasureTheory

/-- The determinant of the block matrix `[[A, 0], [φ, 1]]` is `det A`. -/
theorem det_flowBlockCLM (A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) (phi : (ℝ × ℝ) →L[ℝ] ℝ) :
    (flowBlockCLM A phi).det = LinearMap.det (A : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) := by
  have hblock : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (flowBlockCLM A phi : R3 →ₗ[ℝ] R3) =
      !![(A (1, 0)).1, (A (0, 1)).1, 0; (A (1, 0)).2, (A (0, 1)).2, 0;
        phi (1, 0), phi (0, 1), 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, flowBlockCLM_apply_zero, flowBlockCLM_apply_one,
        flowBlockCLM_apply_two, ← Prod.zero_eq_mk]
  have hplane : LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
      (A : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) =
      !![(A (1, 0)).1, (A (0, 1)).1; (A (1, 0)).2, (A (0, 1)).2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Module.Basis.coe_finTwoProd_repr]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    hblock, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), hplane, Matrix.det_fin_three,
    Matrix.det_fin_two_of]
  simp

/-- Two lifts of the same point of the literal three-torus differ by an integer in every
coordinate. -/
theorem exists_intCast_add_of_literalTorusPoint_eq {a b : R3}
    (hab : literalTorusPoint a = literalTorusPoint b) (j : Fin 3) : ∃ k : ℤ, a j = b j + k := by
  have hj : ((a j : ℝ) : UnitAddCircle) = ((b j : ℝ) : UnitAddCircle) := congrFun hab j
  exact LatticePeriodic.unitAddCircle_coe_eq_iff.1 hj

/-- **A periodised plane flow**: the pair of plane maps the particle flow of the literal three-torus
is assembled from, together with the facts the assembly consumes.

`flow t` is the `ℤ²`-equivariant transverse flow of the plane and `shift t` the `ℤ²`-periodic
axial shift, so that the flow of `Torus 3` is the skew product

```
  Φ_t(y, x₃) = (descent of flow t at y, x₃ + descent of shift t at y).
```

The fields are equivariance and periodicity (for the descent), the group law and the axial cocycle
(for `Φ_s ∘ Φ_t = Φ_{s+t}`), and differentiability of both maps (for `DΦ_t` and, through it, for
continuity).  No bound on the differentials is a field: the bounds hold under hypotheses on the
parameters, so they are generic *lemmas* with the constant as a variable. -/
structure PeriodizedPlaneFlow where
  /-- The `ℤ²`-equivariant transverse flow of the plane. -/
  flow : ℝ → (ℝ × ℝ) → ℝ × ℝ
  /-- The `ℤ²`-periodic axial shift of the plane. -/
  shift : ℝ → (ℝ × ℝ) → ℝ
  /-- **`ℤ²`-equivariance of the flow**: `flow t (x + m) = flow t x + m`. -/
  flow_add_int : ∀ (t : ℝ) (x : ℝ × ℝ) (m n : ℤ),
    flow t (x.1 + m, x.2 + n) = ((flow t x).1 + m, (flow t x).2 + n)
  /-- **`ℤ²`-periodicity of the axial shift.** -/
  isPeriodic_shift : ∀ t : ℝ, LatticePeriodic.IsPeriodic (shift t)
  /-- At time zero the flow is the identity. -/
  flow_zero : ∀ x : ℝ × ℝ, flow 0 x = x
  /-- At time zero the axial shift vanishes. -/
  shift_zero : ∀ x : ℝ × ℝ, shift 0 x = 0
  /-- **The group law of the plane flow.** -/
  flow_comp : ∀ (s t : ℝ) (x : ℝ × ℝ), flow s (flow t x) = flow (s + t) x
  /-- **The axial cocycle**: the shifts compose along the flow. -/
  shift_comp : ∀ (s t : ℝ) (x : ℝ × ℝ), shift s (flow t x) + shift t x = shift (s + t) x
  /-- The flow is differentiable everywhere. -/
  differentiable_flow : ∀ t : ℝ, Differentiable ℝ (flow t)
  /-- The axial shift is differentiable everywhere. -/
  differentiable_shift : ∀ t : ℝ, Differentiable ℝ (shift t)

namespace PeriodizedPlaneFlow

variable (D : PeriodizedPlaneFlow)

/-! ## The plane level -/

/-- The flow at `-t` undoes the flow at `t`. -/
@[simp] theorem flow_neg (t : ℝ) (x : ℝ × ℝ) : D.flow (-t) (D.flow t x) = x := by
  rw [D.flow_comp, neg_add_cancel, D.flow_zero]

/-- The plane flow is continuous at every time. -/
theorem continuous_flow (t : ℝ) : Continuous (D.flow t) :=
  (D.differentiable_flow t).continuous

/-- The axial shift is continuous at every time. -/
theorem continuous_shift (t : ℝ) : Continuous (D.shift t) :=
  (D.differentiable_shift t).continuous

/-- **The flow descends to the transverse two-torus**: the composite with the quotient map is
`ℤ²`-periodic, which is the hypothesis of `transverseDescent`. -/
theorem isPeriodic_transverseTorusPoint_flow (t : ℝ) :
    LatticePeriodic.IsPeriodic fun x : ℝ × ℝ ↦ transverseTorusPoint (D.flow t x) := by
  intro x m n
  show transverseTorusPoint (D.flow t ((x.1 + m, x.2 + n))) = _
  rw [D.flow_add_int]
  exact transverseTorusPoint_add_int _ m n

/-! ## The transverse flow and the axial shift of the two-torus -/

/-- **The transverse flow of the two-torus**: the descent of the `ℤ²`-equivariant plane flow
along `transverseTorusPoint`. -/
def torusFlow (t : ℝ) : TransverseTorus → TransverseTorus :=
  transverseDescent fun x ↦ transverseTorusPoint (D.flow t x)

/-- **The axial shift of the two-torus**: the descent of the `ℤ²`-periodic plane axial shift,
the second component of `eq:explicit-particle-flow`. -/
def torusShift (t : ℝ) : TransverseTorus → ℝ :=
  transverseDescent (D.shift t)

/-- **Descent identity for the transverse flow**: the descent reproduces the plane flow on every
representative. -/
theorem torusFlow_transverseTorusPoint (t : ℝ) (x : ℝ × ℝ) :
    D.torusFlow t (transverseTorusPoint x) = transverseTorusPoint (D.flow t x) :=
  transverseDescent_transverseTorusPoint (D.isPeriodic_transverseTorusPoint_flow t) x

/-- **Descent identity for the axial shift.** -/
theorem torusShift_transverseTorusPoint (t : ℝ) (x : ℝ × ℝ) :
    D.torusShift t (transverseTorusPoint x) = D.shift t x :=
  transverseDescent_transverseTorusPoint (D.isPeriodic_shift t) x

/-- At time zero the transverse flow of the two-torus is the identity. -/
@[simp] theorem torusFlow_zero (y : TransverseTorus) : D.torusFlow 0 y = y := by
  obtain ⟨x, rfl⟩ := transverseTorusPoint_surjective y
  rw [D.torusFlow_transverseTorusPoint, D.flow_zero]

/-- At time zero the axial shift of the two-torus vanishes. -/
@[simp] theorem torusShift_zero (y : TransverseTorus) : D.torusShift 0 y = 0 := by
  obtain ⟨x, rfl⟩ := transverseTorusPoint_surjective y
  rw [D.torusShift_transverseTorusPoint, D.shift_zero]

/-- **The group law of the transverse flow of the two-torus.** -/
theorem torusFlow_comp (s t : ℝ) (y : TransverseTorus) :
    D.torusFlow s (D.torusFlow t y) = D.torusFlow (s + t) y := by
  obtain ⟨x, rfl⟩ := transverseTorusPoint_surjective y
  rw [D.torusFlow_transverseTorusPoint, D.torusFlow_transverseTorusPoint,
    D.torusFlow_transverseTorusPoint, D.flow_comp]

/-- **The axial cocycle on the two-torus**: the axial shifts compose along the transverse flow. -/
theorem torusShift_comp (s t : ℝ) (y : TransverseTorus) :
    D.torusShift s (D.torusFlow t y) + D.torusShift t y = D.torusShift (s + t) y := by
  obtain ⟨x, rfl⟩ := transverseTorusPoint_surjective y
  rw [D.torusFlow_transverseTorusPoint, D.torusShift_transverseTorusPoint,
    D.torusShift_transverseTorusPoint, D.torusShift_transverseTorusPoint, D.shift_comp]

/-- The transverse flow of the two-torus is continuous at every time. -/
theorem continuous_torusFlow (t : ℝ) : Continuous (D.torusFlow t) :=
  continuous_transverseDescent
    (lipschitzWith_transverseTorusPoint.continuous.comp (D.continuous_flow t))
    (D.isPeriodic_transverseTorusPoint_flow t)

/-- The axial shift of the two-torus is continuous at every time. -/
theorem continuous_torusShift (t : ℝ) : Continuous (D.torusShift t) :=
  continuous_transverseDescent (D.continuous_shift t) (D.isPeriodic_shift t)

/-! ## The flow of the literal three-torus and its periodic lift -/

/-- **The particle flow of the literal three-torus** (`eq:explicit-particle-flow`, read as the
flow `Φ_t` defined at the start of §4): the transverse block flows by `torusFlow` and the axial
coordinate is translated by `torusShift`, the translation being taken modulo one. -/
def literalFlow (t : ℝ) (x : Torus 3) : Torus 3 :=
  Fin.snoc (D.torusFlow t fun j : Fin 2 ↦ x j.castSucc)
    (x (Fin.last 2) + ((D.torusShift t (fun j : Fin 2 ↦ x j.castSucc) : ℝ) : UnitAddCircle))

/-- **The periodic lift of the flow** (proof of `cor:ideal-growth`): the plane flow in the first two
coordinates, the plane axial shift added to the third. -/
def literalFlowLift (t : ℝ) (a : R3) : R3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![(D.flow t (a 0, a 1)).1, (D.flow t (a 0, a 1)).2, a 2 + D.shift t (a 0, a 1)]

/-- Transverse coordinates of the flow. -/
@[simp] theorem literalFlow_apply_castSucc (t : ℝ) (x : Torus 3) (j : Fin 2) :
    D.literalFlow t x j.castSucc = D.torusFlow t (fun i : Fin 2 ↦ x i.castSucc) j := by
  simp [literalFlow]

/-- Axial coordinate of the flow. -/
@[simp] theorem literalFlow_apply_last (t : ℝ) (x : Torus 3) :
    D.literalFlow t x (Fin.last 2) =
      x (Fin.last 2) +
        ((D.torusShift t (fun i : Fin 2 ↦ x i.castSucc) : ℝ) : UnitAddCircle) := rfl

/-- The transverse block of the flow is the transverse flow of the transverse block. -/
theorem literalFlow_castSucc_eq (t : ℝ) (x : Torus 3) :
    (fun j : Fin 2 ↦ D.literalFlow t x j.castSucc) =
      D.torusFlow t (fun i : Fin 2 ↦ x i.castSucc) :=
  funext fun j ↦ D.literalFlow_apply_castSucc t x j

/-- First coordinate of the lift. -/
@[simp] theorem literalFlowLift_apply_zero (t : ℝ) (a : R3) :
    D.literalFlowLift t a 0 = (D.flow t (a 0, a 1)).1 := rfl

/-- Second coordinate of the lift. -/
@[simp] theorem literalFlowLift_apply_one (t : ℝ) (a : R3) :
    D.literalFlowLift t a 1 = (D.flow t (a 0, a 1)).2 := rfl

/-- Third coordinate of the lift. -/
@[simp] theorem literalFlowLift_apply_two (t : ℝ) (a : R3) :
    D.literalFlowLift t a 2 = a 2 + D.shift t (a 0, a 1) := rfl

/-- The transverse pair of the lift is the plane flow of the transverse pair. -/
theorem literalFlowLift_pair (t : ℝ) (a : R3) :
    (D.literalFlowLift t a 0, D.literalFlowLift t a 1) = D.flow t (a 0, a 1) := rfl

/-- **The group law of the lift**, the form the chain rule for `DΦ` consumes. -/
theorem literalFlowLift_comp (s t : ℝ) (a : R3) :
    D.literalFlowLift s (D.literalFlowLift t a) = D.literalFlowLift (s + t) a := by
  have hpair := D.literalFlowLift_pair t a
  have hco := D.shift_comp s t (a 0, a 1)
  refine r3_ext ?_ ?_ ?_
  · rw [D.literalFlowLift_apply_zero, hpair, D.flow_comp, D.literalFlowLift_apply_zero]
  · rw [D.literalFlowLift_apply_one, hpair, D.flow_comp, D.literalFlowLift_apply_one]
  · rw [D.literalFlowLift_apply_two, hpair, D.literalFlowLift_apply_two,
      D.literalFlowLift_apply_two, add_assoc, ← hco]
    ring

/-- At time zero the lift is the identity. -/
@[simp] theorem literalFlowLift_zero (a : R3) : D.literalFlowLift 0 a = a := by
  refine r3_ext ?_ ?_ ?_
  · rw [D.literalFlowLift_apply_zero, D.flow_zero]
  · rw [D.literalFlowLift_apply_one, D.flow_zero]
  · rw [D.literalFlowLift_apply_two, D.shift_zero, add_zero]

/-- The lift is injective, its inverse being the lift at `-t`. -/
theorem injective_literalFlowLift (t : ℝ) : Function.Injective (D.literalFlowLift t) := by
  refine Function.LeftInverse.injective (g := D.literalFlowLift (-t)) fun a ↦ ?_
  rw [D.literalFlowLift_comp, neg_add_cancel, D.literalFlowLift_zero]

/-- `literalFlowLift D t` is a periodic lift of `literalFlow D t` (`IsLiteralTorusLift`,
`FastDynamo/Dynamics/ParticleFlow.lean`). -/
theorem isLiteralTorusLift_literalFlow (t : ℝ) :
    IsLiteralTorusLift (D.literalFlow t) (D.literalFlowLift t) := by
  intro a
  have htr : (fun j : Fin 2 ↦ literalTorusPoint a j.castSucc)
      = transverseTorusPoint (a 0, a 1) := literalTorusPoint_castSucc a
  refine funext fun j ↦ ?_
  refine Fin.lastCases ?_ ?_ j
  · rw [D.literalFlow_apply_last, htr, D.torusShift_transverseTorusPoint]
    show ((a 2 : ℝ) : UnitAddCircle) + _ = _
    rw [← AddCircle.coe_add]
    rfl
  · intro i
    rw [D.literalFlow_apply_castSucc, htr, D.torusFlow_transverseTorusPoint]
    fin_cases i <;> rfl

/-- The lift read through the quotient is the flow, in the direction the chain rule uses. -/
theorem literalTorusPoint_literalFlowLift (t : ℝ) (a : R3) :
    literalTorusPoint (D.literalFlowLift t a) = D.literalFlow t (literalTorusPoint a) :=
  (D.isLiteralTorusLift_literalFlow t a).symm

/-! ## The group laws of the flow -/

/-- `Φ_0 = id` (the initial condition of the flow equation at the start of §4). -/
@[simp] theorem literalFlow_zero (x : Torus 3) : D.literalFlow 0 x = x := by
  have h0 : ((0 : ℝ) : UnitAddCircle) = 0 := by simp
  rw [literalFlow, D.torusFlow_zero, D.torusShift_zero, h0, add_zero]
  exact Fin.snoc_init_self x

/-- **Two data with the same transverse action at a point agree there.**  The flow of `Torus 3`
sees the datum only through the two descents at the transverse block of `x`, so this is what a
consumer comparing two towers — the full one and a truncation — needs. -/
theorem literalFlow_eq_of (D' : PeriodizedPlaneFlow) {s t : ℝ} {x : Torus 3}
    (hflow : D.torusFlow t (fun j : Fin 2 ↦ x j.castSucc) =
      D'.torusFlow s (fun j : Fin 2 ↦ x j.castSucc))
    (hshift : D.torusShift t (fun j : Fin 2 ↦ x j.castSucc) =
      D'.torusShift s (fun j : Fin 2 ↦ x j.castSucc)) :
    D.literalFlow t x = D'.literalFlow s x := by
  rw [literalFlow, literalFlow, hflow, hshift]

/-- **The flow fixes a point whose transverse block is fixed and carries no axial shift.** -/
theorem literalFlow_eq_self {t : ℝ} {x : Torus 3}
    (hflow : D.torusFlow t (fun j : Fin 2 ↦ x j.castSucc) = fun j : Fin 2 ↦ x j.castSucc)
    (hshift : D.torusShift t (fun j : Fin 2 ↦ x j.castSucc) = 0) :
    D.literalFlow t x = x := by
  have h0 : ((0 : ℝ) : UnitAddCircle) = 0 := by simp
  rw [literalFlow, hflow, hshift, h0, add_zero]
  exact Fin.snoc_init_self x

/-- The group law `Φ_s ∘ Φ_t = Φ_{s+t}`. -/
theorem literalFlow_comp (s t : ℝ) (x : Torus 3) :
    D.literalFlow s (D.literalFlow t x) = D.literalFlow (s + t) x := by
  have hco := D.torusShift_comp s t (fun i : Fin 2 ↦ x i.castSucc)
  refine funext fun j ↦ ?_
  refine Fin.lastCases ?_ ?_ j
  · rw [D.literalFlow_apply_last, D.literalFlow_apply_last, D.literalFlow_castSucc_eq,
      D.literalFlow_apply_last, add_assoc]
    congr 1
    rw [← AddCircle.coe_add, ← hco, add_comm]
  · intro i
    rw [D.literalFlow_apply_castSucc, D.literalFlow_castSucc_eq, D.literalFlow_apply_castSucc,
      D.torusFlow_comp]

/-- **`Φ_t⁻¹ = Φ_{-t}`** (proof of `prop:particle-flow`), the clause `MainLagrangianClauses` asks
for. -/
@[simp] theorem literalFlow_neg (t : ℝ) (x : Torus 3) :
    D.literalFlow (-t) (D.literalFlow t x) = x := by
  rw [D.literalFlow_comp, neg_add_cancel, D.literalFlow_zero]

/-- The flow at `t` undoes the flow at `-t`. -/
theorem literalFlow_neg' (t : ℝ) (x : Torus 3) :
    D.literalFlow t (D.literalFlow (-t) x) = x := by
  rw [D.literalFlow_comp, add_neg_cancel, D.literalFlow_zero]

/-- The iterate law `(Φ_t)^[m] = Φ_{m t}`, the form the entropy criterion consumes. -/
theorem literalFlow_iterate (t : ℝ) (m : ℕ) :
    (D.literalFlow t)^[m] = D.literalFlow (m * t) := by
  induction m with
  | zero => funext x; simp
  | succ m ih =>
      funext x
      have hcast : t + (m : ℝ) * t = ((m + 1 : ℕ) : ℝ) * t := by push_cast; ring
      rw [Function.iterate_succ_apply', ih, D.literalFlow_comp, hcast]

/-- The flow is continuous at every time. -/
theorem continuous_literalFlow (t : ℝ) : Continuous (D.literalFlow t) := by
  have hdrop : Continuous fun x : Torus 3 ↦ (fun j : Fin 2 ↦ x j.castSucc) :=
    lipschitzWith_dropAxial.continuous
  refine continuous_pi fun j ↦ ?_
  refine Fin.lastCases ?_ ?_ j
  · simp only [literalFlow_apply_last]
    exact (continuous_apply (Fin.last 2)).add
      (lipschitzWith_unitAddCircle_coe.continuous.comp ((D.continuous_torusShift t).comp hdrop))
  · intro i
    simp only [literalFlow_apply_castSucc]
    exact (continuous_apply i).comp ((D.continuous_torusFlow t).comp hdrop)

/-- The particle flow is measurable, being continuous. -/
theorem measurable_literalFlow (t : ℝ) : Measurable (D.literalFlow t) :=
  (D.continuous_literalFlow t).measurable

/-- **The particle flow as a measurable equivalence of `Torus 3`.**  Its inverse is the flow at
`-t` (`Φ_t^{-1} = Φ_{-t}`, proof of `prop:particle-flow`). -/
def literalFlowMeasurableEquiv (t : ℝ) : Torus 3 ≃ᵐ Torus 3 where
  toFun := D.literalFlow t
  invFun := D.literalFlow (-t)
  left_inv := D.literalFlow_neg t
  right_inv := D.literalFlow_neg' t
  measurable_toFun := D.measurable_literalFlow t
  measurable_invFun := D.measurable_literalFlow (-t)

/-- The particle flow is a measurable embedding: it is a measurable bijection with measurable
inverse. -/
theorem measurableEmbedding_literalFlow (t : ℝ) :
    MeasurableEmbedding (D.literalFlow t) :=
  (D.literalFlowMeasurableEquiv t).measurableEmbedding

/-! ## `ℤ²`-invariance of the two differentials -/

/-- The differential of the plane flow is `ℤ²`-periodic. -/
theorem fderiv_flow_add_int (t : ℝ) (x : ℝ × ℝ) (m n : ℤ) :
    fderiv ℝ (D.flow t) (x.1 + m, x.2 + n) = fderiv ℝ (D.flow t) x := by
  have hxv : ((x.1 + (m : ℝ), x.2 + (n : ℝ)) : ℝ × ℝ) = x + ((m : ℝ), (n : ℝ)) := rfl
  have hfun : (fun z : ℝ × ℝ ↦ D.flow t (z + ((m : ℝ), (n : ℝ)))) =
      fun z : ℝ × ℝ ↦ D.flow t z + ((m : ℝ), (n : ℝ)) :=
    funext fun z ↦ D.flow_add_int t z m n
  rw [hxv, ← fderiv_comp_add_right, hfun, fderiv_add_const]

/-- The differential of the axial shift is `ℤ²`-periodic. -/
theorem fderiv_shift_add_int (t : ℝ) (x : ℝ × ℝ) (m n : ℤ) :
    fderiv ℝ (D.shift t) (x.1 + m, x.2 + n) = fderiv ℝ (D.shift t) x := by
  have hxv : ((x.1 + (m : ℝ), x.2 + (n : ℝ)) : ℝ × ℝ) = x + ((m : ℝ), (n : ℝ)) := rfl
  have hfun : (fun z : ℝ × ℝ ↦ D.shift t (z + ((m : ℝ), (n : ℝ)))) = D.shift t :=
    funext fun z ↦ D.isPeriodic_shift t z m n
  rw [hxv, ← fderiv_comp_add_right, hfun]

/-! ## The derivative flow -/

/-- **The derivative flow read at a point of the plane**: the block matrix
`[[D(flow t)(y), 0], [D(shift t)(y), 1]]`: the derivative `DΦ_t` of
`eq:flow-variational-equation`, in closed form. -/
def flowFDerivPlane (t : ℝ) (y : ℝ × ℝ) : R3 →L[ℝ] R3 :=
  flowBlockCLM (fderiv ℝ (D.flow t) y) (fderiv ℝ (D.shift t) y)

/-- **The derivative flow `DΦ_t`** (proof of `cor:ideal-growth`): the block matrix of the plane
differentials, read at the canonical `(0,1]³` representative of the torus point.  By
`flowFDeriv_literalTorusPoint` the representative is immaterial, and by
`hasFDerivAt_literalFlowLift` this is the Fréchet derivative of the periodic lift at every
point. -/
def flowFDeriv (t : ℝ) (x : Torus 3) : R3 →L[ℝ] R3 :=
  D.flowFDerivPlane t (literalIocPair x)

/-- **The derivative flow is `ℤ²`-invariant on the plane**, so it descends to the torus. -/
theorem flowFDerivPlane_add_int (t : ℝ) (x : ℝ × ℝ) (m n : ℤ) :
    D.flowFDerivPlane t (x.1 + m, x.2 + n) = D.flowFDerivPlane t x := by
  rw [flowFDerivPlane, flowFDerivPlane, D.fderiv_flow_add_int t x m n,
    D.fderiv_shift_add_int t x m n]

/-- **The derivative flow at the class of `a` is the block matrix at `a`**: the defining choice of
representative is immaterial.  This is the identity a consumer uses to compute `flowFDeriv` from
an explicit lift. -/
theorem flowFDeriv_literalTorusPoint (t : ℝ) (a : R3) :
    D.flowFDeriv t (literalTorusPoint a) = D.flowFDerivPlane t (a 0, a 1) := by
  obtain ⟨k0, hk0⟩ := exists_intCast_add_of_literalTorusPoint_eq
    (literalTorusPoint_literalIocRepresentative (literalTorusPoint a)) 0
  obtain ⟨k1, hk1⟩ := exists_intCast_add_of_literalTorusPoint_eq
    (literalTorusPoint_literalIocRepresentative (literalTorusPoint a)) 1
  rw [flowFDeriv, literalIocPair, hk0, hk1]
  exact D.flowFDerivPlane_add_int t (a 0, a 1) k0 k1

/-- `flowFDeriv D t (π a)` is the Fréchet derivative at `a` of the periodic lift
`literalFlowLift D t` of `Φ_t`, at *every* point of `ℝ³`, with no appeal to Rademacher's
theorem (which the proof of `cor:ideal-growth` uses to define `DΦ_t` almost everywhere). -/
theorem hasFDerivAt_literalFlowLift (t : ℝ) (a : R3) :
    HasFDerivAt (D.literalFlowLift t) (D.flowFDeriv t (literalTorusPoint a)) a := by
  have hpair : HasFDerivAt (fun x : R3 ↦ ((x 0, x 1) : ℝ × ℝ)) flowPairProjection a :=
    flowPairProjection.hasFDerivAt
  have hF := (D.differentiable_flow t ((a 0, a 1) : ℝ × ℝ)).hasFDerivAt
  have hG := (D.differentiable_shift t ((a 0, a 1) : ℝ × ℝ)).hasFDerivAt
  have hFc := hF.comp a hpair
  have hGc := hG.comp a hpair
  have hthird := ((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt (x := a)).add hGc
  have hg : HasFDerivAt
      (fun x : R3 ↦ (![(D.flow t (x 0, x 1)).1, (D.flow t (x 0, x 1)).2,
        x 2 + D.shift t (x 0, x 1)] : Fin 3 → ℝ))
      (ContinuousLinearMap.pi
        ![(ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            ((fderiv ℝ (D.flow t) ((a 0, a 1) : ℝ × ℝ)).comp flowPairProjection),
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            ((fderiv ℝ (D.flow t) ((a 0, a 1) : ℝ × ℝ)).comp flowPairProjection),
          (EuclideanSpace.proj 2 : R3 →L[ℝ] ℝ) +
            (fderiv ℝ (D.shift t) ((a 0, a 1) : ℝ × ℝ)).comp flowPairProjection]) a := by
    rw [hasFDerivAt_pi']
    intro i
    rw [ContinuousLinearMap.proj_pi]
    fin_cases i
    · exact hFc.fst
    · exact hFc.snd
    · exact hthird
  have hfinal := ((EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt (x := _)).comp a hg
  rw [D.flowFDeriv_literalTorusPoint, flowFDerivPlane, flowBlockCLM]
  exact hfinal

/-! ## The uniform bound -/

/-- **The block bound at every point of the plane.**  The constant is a variable: each instance of
the development supplies its own pointwise bounds on the two blocks, under its own hypotheses. -/
theorem norm_flowFDerivPlane_le {C t : ℝ}
    (hA : ∀ y : ℝ × ℝ, ‖fderiv ℝ (D.flow t) y‖ ≤ C)
    (hphi : ∀ y : ℝ × ℝ, ‖fderiv ℝ (D.shift t) y‖ + 1 ≤ C) (y : ℝ × ℝ) :
    ‖D.flowFDerivPlane t y‖ ≤ 2 * C :=
  norm_flowBlockCLM_le (hA y) (hphi y)

/-- **The uniform bound on the derivative flow** at every point of the torus. -/
theorem norm_flowFDeriv_le {C t : ℝ}
    (hA : ∀ y : ℝ × ℝ, ‖fderiv ℝ (D.flow t) y‖ ≤ C)
    (hphi : ∀ y : ℝ × ℝ, ‖fderiv ℝ (D.shift t) y‖ + 1 ≤ C) (x : Torus 3) :
    ‖D.flowFDeriv t x‖ ≤ 2 * C :=
  D.norm_flowFDerivPlane_le hA hphi _

/-! ## The group law -/

/-- `DΦ_0 = id`. -/
theorem flowFDeriv_zero : D.flowFDeriv 0 = fun _ ↦ ContinuousLinearMap.id ℝ R3 := by
  funext x
  have hF : D.flow 0 = fun z : ℝ × ℝ ↦ z := funext D.flow_zero
  have hG : D.shift 0 = fun _ : ℝ × ℝ ↦ (0 : ℝ) := funext D.shift_zero
  rw [flowFDeriv, flowFDerivPlane, hF, hG, fderiv_fun_id, fderiv_fun_const]
  exact flowBlockCLM_id

/-- **The chain rule** `DΦ_{s+t}(a) = DΦ_s(Φ_t a) DΦ_t(a)` (proof of `cor:ideal-growth`, where it
holds almost everywhere; here everywhere): both sides are the
derivative at a lift of the composite lift, and the derivative is unique. -/
theorem flowFDeriv_add (s t : ℝ) (x : Torus 3) :
    D.flowFDeriv (s + t) x = (D.flowFDeriv s (D.literalFlow t x)).comp (D.flowFDeriv t x) := by
  obtain ⟨a, rfl⟩ := literalTorusPoint_surjective x
  have hinner := D.hasFDerivAt_literalFlowLift t a
  have houter := D.hasFDerivAt_literalFlowLift s (D.literalFlowLift t a)
  rw [D.literalTorusPoint_literalFlowLift t a] at houter
  have hcomp := houter.comp a hinner
  have hsum : HasFDerivAt (D.literalFlowLift (s + t))
      (D.flowFDeriv (s + t) (literalTorusPoint a)) a :=
    D.hasFDerivAt_literalFlowLift (s + t) a
  have hfun : (D.literalFlowLift s ∘ D.literalFlowLift t) = D.literalFlowLift (s + t) :=
    funext fun b ↦ D.literalFlowLift_comp s t b
  rw [hfun] at hcomp
  exact hsum.unique hcomp

/-! ## Measurability in the space variable -/

/-- The derivative flow is a measurable function of the plane point: both blocks are measurable
differentials of everywhere-differentiable maps, and the block matrix is continuous in them. -/
theorem measurable_flowFDerivPlane (t : ℝ) : Measurable (D.flowFDerivPlane t) := by
  have hfun : D.flowFDerivPlane t = fun y : ℝ × ℝ ↦
      flowBlockCLM (fderiv ℝ (D.flow t) y) (fderiv ℝ (D.shift t) y) := rfl
  rw [hfun]
  exact measurable_flowBlockCLM_comp (measurable_fderiv ℝ (D.flow t))
    (measurable_fderiv ℝ (D.shift t))

/-- **The derivative flow is measurable on the torus.**  It is the measurable block matrix read at
the measurable canonical section of the quotient. -/
theorem measurable_flowFDeriv (t : ℝ) : Measurable (D.flowFDeriv t) :=
  (D.measurable_flowFDerivPlane t).comp measurable_literalIocPair

end PeriodizedPlaneFlow

/-! ## Measure preservation -/

/-- **A periodised plane flow with unit Jacobian**: the datum over which the particle flow preserves
the volume and the Cauchy transport is defined. -/
structure PeriodizedPlaneFlowData extends PeriodizedPlaneFlow where
  /-- **`det Dflow_t = 1`.**  For the flow of the paper this is Liouville's formula
  (`FastDynamo/Dynamics/Flow/Liouville.lean`). -/
  det_fderiv_flow : ∀ (t : ℝ) (x : ℝ × ℝ),
    LinearMap.det ((fderiv ℝ (flow t) x : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ)) = 1
  /-- The fundamental box `(0,1]²` is invariant. -/
  flow_mem_pairUnitIocBox : ∀ (t : ℝ) {x : ℝ × ℝ},
    x ∈ pairUnitIocBox → flow t x ∈ pairUnitIocBox

/-- The underlying periodised plane flow of a datum. -/
instance : Coe PeriodizedPlaneFlowData PeriodizedPlaneFlow :=
  ⟨PeriodizedPlaneFlowData.toPeriodizedPlaneFlow⟩

namespace PeriodizedPlaneFlowData

variable (D : PeriodizedPlaneFlowData)

/-- **`det DΦ_t = 1`** at every point of the torus: the determinant of the block matrix `DΦ_t` is
that of its transverse block. -/
theorem det_flowFDeriv (t : ℝ) (x : Torus 3) : (D.flowFDeriv t x).det = 1 := by
  rw [PeriodizedPlaneFlow.flowFDeriv, PeriodizedPlaneFlow.flowFDerivPlane, det_flowBlockCLM]
  exact D.det_fderiv_flow t _

/-- **The particle flow preserves the volume of the three-torus** (proof of `cor:ideal-growth`):
its periodic lift is a differentiable bijection of `ℝ³` with `det DΦ_t = 1`, and the area formula
applies (`measurePreserving_of_isLiteralTorusLift`). -/
theorem measurePreserving_literalFlow (t : ℝ) :
    MeasurePreserving (D.literalFlow t) (volume : Measure (Torus 3)) volume :=
  measurePreserving_of_isLiteralTorusLift (D.measurable_literalFlow t)
    (D.literalFlowMeasurableEquiv t).bijective (D.isLiteralTorusLift_literalFlow t)
    (D.injective_literalFlowLift t) (D.hasFDerivAt_literalFlowLift t)
    fun a ↦ by rw [D.det_flowFDeriv, abs_one]

/-- The particle flow is quasi measure preserving.  This is the form in which almost-everywhere
statements are pulled back along `Φ_t` in the Cauchy formula `eq:ideal-cauchy-formula`. -/
theorem quasiMeasurePreserving_literalFlow (t : ℝ) :
    QuasiMeasurePreserving (D.literalFlow t) (volume : Measure (Torus 3)) volume :=
  (D.measurePreserving_literalFlow t).quasiMeasurePreserving

end PeriodizedPlaneFlowData

end

end FastDynamo
