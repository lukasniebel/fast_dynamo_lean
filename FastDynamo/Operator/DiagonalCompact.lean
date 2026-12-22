/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Operator.CompactOperatorSum
public import Mathlib.Analysis.Normed.Lp.lpHolder
public import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Compact diagonal operators on `ℓ²`

A diagonal operator on `ℓ²(J; ℂ)` whose multiplier tends to zero off finite sets is the norm limit
of its finite-rank truncations, hence compact.  This is the Fourier side of the Rellich theorem
for the periodic Sobolev spaces of the formalisation: the transverse torus
(`FastDynamo/Operator/FixedSectorBasic.lean`) and the product torus
(`FastDynamo/Operator/ProductH2Compact.lean`).
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open scoped ENNReal

variable {J : Type*}

/-- The diagonal operator on `ℓ²(J; ℂ)` with a bounded multiplier. -/
def lpDiagonal (c : J → ℂ) (C : ℝ) (hC : 0 ≤ C) (hc : ∀ j, ‖c j‖ ≤ C) :
    lp (fun _ : J ↦ ℂ) 2 →L[ℂ] lp (fun _ : J ↦ ℂ) 2 :=
  lp.mapCLM 2 (fun j ↦ (ContinuousLinearMap.lsmul ℂ ℂ) (c j)) hC
    (fun j ↦ (ContinuousLinearMap.opNorm_lsmul_apply_le (E := ℂ) (c j)).trans (hc j))

/-- The diagonal operator multiplies the `j`-th entry by `c j`. -/
@[simp] theorem lpDiagonal_apply (c : J → ℂ) (C : ℝ) (hC : 0 ≤ C) (hc : ∀ j, ‖c j‖ ≤ C)
    (a : lp (fun _ : J ↦ ℂ) 2) (j : J) : lpDiagonal c C hC hc a j = c j * a j :=
  rfl

/-- The operator norm of a diagonal operator is at most the bound of its multiplier. -/
theorem norm_lpDiagonal_le (c : J → ℂ) (C : ℝ) (hC : 0 ≤ C) (hc : ∀ j, ‖c j‖ ≤ C) :
    ‖lpDiagonal c C hC hc‖ ≤ C :=
  lp.norm_mapCLM_le 2 _ hC
    (fun j ↦ (ContinuousLinearMap.opNorm_lsmul_apply_le (E := ℂ) (c j)).trans (hc j))

/-- The restriction of a diagonal operator to a finite set of coordinates. -/
def lpDiagonalFinite [DecidableEq J] (c : J → ℂ) (s : Finset J) :
    lp (fun _ : J ↦ ℂ) 2 →L[ℂ] lp (fun _ : J ↦ ℂ) 2 :=
  ∑ j ∈ s, (lp.singleContinuousLinearMap ℂ (fun _ : J ↦ ℂ) 2 j).comp
    (((ContinuousLinearMap.lsmul ℂ ℂ) (c j)).comp
      (lp.evalCLM ℂ (fun _ : J ↦ ℂ) 2 j))

/-- The finite restriction of a diagonal operator keeps the entries in `s`, multiplied by `c`,
and is zero elsewhere. -/
theorem lpDiagonalFinite_apply [DecidableEq J] (c : J → ℂ) (s : Finset J)
    (a : lp (fun _ : J ↦ ℂ) 2) (j : J) :
    lpDiagonalFinite c s a j = if j ∈ s then c j * a j else 0 := by
  have h : lpDiagonalFinite c s a = ∑ i ∈ s, lp.single 2 i (c i * a i) := by
    simp [lpDiagonalFinite]
    rfl
  rw [h, show ((∑ i ∈ s, lp.single 2 i (c i * a i) : lp (fun _ : J ↦ ℂ) 2) j) =
      ∑ i ∈ s, (lp.single 2 i (c i * a i) : lp (fun _ : J ↦ ℂ) 2) j by
    simpa only [Finset.sum_apply] using congrFun
      (lp.coeFn_sum (fun i ↦ lp.single 2 i (c i * a i)) s) j]
  by_cases hj : j ∈ s
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · exact lp.single_apply_self 2 j _
    · intro i _ hij
      exact lp.single_apply_ne 2 i _ (Ne.symm hij)
    · exact fun h ↦ (h hj).elim
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun i hi ↦ lp.single_apply_ne 2 i _ ?_
    rintro rfl
    exact hj hi

/-- A truncated diagonal operator has finite rank, hence is compact. -/
theorem isCompactOperator_lpDiagonalFinite [DecidableEq J] (c : J → ℂ) (s : Finset J) :
    IsCompactOperator (lpDiagonalFinite c s) :=
  isCompactOperator_finsetSum s _ fun j ↦
    ((isCompactOperator_of_locallyCompactSpace_dom
      (((ContinuousLinearMap.lsmul ℂ ℂ) (c j)).comp (lp.evalCLM ℂ (fun _ : J ↦ ℂ) 2 j))).clm_comp
        (lp.singleContinuousLinearMap ℂ (fun _ : J ↦ ℂ) 2 j))

/-- A diagonal operator whose multiplier tends to zero off finite sets is compact on `ℓ²`. -/
theorem isCompactOperator_lpDiagonal (c : J → ℂ) (C : ℝ) (hC : 0 ≤ C) (hc : ∀ j, ‖c j‖ ≤ C)
    (hz : ∀ δ : ℝ, 0 < δ → ∃ s : Finset J, ∀ j ∉ s, ‖c j‖ < δ) :
    IsCompactOperator (lpDiagonal c C hC hc) := by
  classical
  apply (isClosed_setOfPred_isCompactOperator :
    IsClosed {T : lp (fun _ : J ↦ ℂ) 2 →L[ℂ] lp (fun _ : J ↦ ℂ) 2 |
      IsCompactOperator T}).closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨s, hs⟩ := hz (ε / 2) (by linarith)
  let c' : J → ℂ := fun j ↦ if j ∈ s then 0 else c j
  have hc' : ∀ j, ‖c' j‖ ≤ ε / 2 := by
    intro j
    by_cases hj : j ∈ s
    · simpa [c', hj] using (by linarith : 0 ≤ ε / 2)
    · simpa only [c', ite_eq_right hj] using (hs j hj).le
  have htail : ‖lpDiagonal c' (ε / 2) (by linarith) hc'‖ ≤ ε / 2 :=
    norm_lpDiagonal_le _ _ _ _
  have heq : lpDiagonal c C hC hc - lpDiagonalFinite c s =
      lpDiagonal c' (ε / 2) (by linarith) hc' := by
    ext a j
    by_cases hj : j ∈ s <;> simp [lpDiagonalFinite_apply, c', hj]
  refine ⟨lpDiagonalFinite c s, isCompactOperator_lpDiagonalFinite c s, ?_⟩
  rw [dist_eq_norm, heq]
  exact htail.trans_lt (by linarith)

end

end FastDynamo
