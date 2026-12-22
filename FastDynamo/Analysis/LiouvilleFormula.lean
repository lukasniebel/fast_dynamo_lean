/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Determinant

/-!
# Liouville's formula

If `D` is a differentiable curve of endomorphisms of a finite-dimensional real normed space and
`D' = A D` at a time `t`, then

```
  d/dt det D = tr(A) det D .
```

The proof is the classical one: the determinant is differentiated row by row, and in the determinant
with the `i`-th row of `M` replaced by the `i`-th row of `A M` only the multiple `A i i` of the
original row survives.

* `hasDerivAt_matrix_det` — the derivative of the determinant of a curve of matrices;
* `sum_det_updateRow_mul` — `∑ᵢ det (M with row i replaced by row i of A M) = tr(A) det M`;
* `hasDerivAt_det_of_hasDerivAt_comp` — Liouville's formula for endomorphisms;
* `det_eq_one_of_hasDerivAt_comp` — the determinant of the solution of `D' = A D`, `D 0 = id`, is
  `1` at every time if `tr A = 0` at every time.

The last statement is the first step of the proof of `cor:ideal-growth`, where `D = DΦ_t(x)`,
`A = ∇u(Φ_t x)` and `tr A = div u = 0`.
-/

@[expose] public section

namespace FastDynamo

open Matrix

section Matrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The derivative of a determinant, row by row.** -/
theorem hasDerivAt_matrix_det {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {t : ℝ}
    (hM : ∀ i j : ι, HasDerivAt (fun s : ℝ ↦ M s i j) (M' i j) t) :
    HasDerivAt (fun s : ℝ ↦ (M s).det) (∑ i : ι, ((M t).updateRow i (M' i)).det) t := by
  have hterm : ∀ σ : Equiv.Perm ι, HasDerivAt
      (fun s : ℝ ↦ (Equiv.Perm.sign σ : ℝ) * ∏ i, M s i (σ i))
      ((Equiv.Perm.sign σ : ℝ) *
        ∑ i, (∏ j ∈ Finset.univ.erase i, M t j (σ j)) * M' i (σ i)) t := by
    intro σ
    have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun i s ↦ M s i (σ i))
      (f' := fun i ↦ M' i (σ i)) (x := t) fun i _ ↦ hM i (σ i)
    simp only [smul_eq_mul] at hprod
    exact hprod.const_mul _
  have hdet : ∀ N : Matrix ι ι ℝ,
      N.det = ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i, N i (σ i) := by
    intro N
    rw [← det_transpose, det_apply']
    rfl
  simp only [hdet]
  refine (HasDerivAt.fun_sum fun σ _ ↦ hterm σ).congr_deriv ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), updateRow_self]
  congr 1
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [updateRow_ne (Finset.ne_of_mem_erase hj)]

/-- Replacing the `i`-th row of `M` by the `i`-th row of `A M` multiplies the determinant by
`A i i`, so the sum over the rows is `tr(A) det M`. -/
theorem sum_det_updateRow_mul (A M : Matrix ι ι ℝ) :
    ∑ i : ι, (M.updateRow i ((A * M) i)).det = A.trace * M.det := by
  rw [Matrix.trace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : (A * M) i = ∑ j : ι, A i j • M j := by
    funext k
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [hrow, det_updateRow_sum, diag_apply, smul_eq_mul]

end Matrices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Liouville's formula**: if `D' = A D` at the time `t`, then `(det D)' = tr(A) det D` there. -/
theorem hasDerivAt_det_of_hasDerivAt_comp {D : ℝ → E →L[ℝ] E} {A : E →L[ℝ] E} {t : ℝ}
    (hD : HasDerivAt D (A.comp (D t)) t) :
    HasDerivAt (fun s : ℝ ↦ (D s).det) (LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) * (D t).det) t := by
  classical
  let b := Module.finBasis ℝ E
  have hdet : ∀ T : E →L[ℝ] E, T.det = (LinearMap.toMatrix b b (T : E →ₗ[ℝ] E)).det := fun T ↦
    (LinearMap.det_toMatrix b _).symm
  have hentry : ∀ i j, HasDerivAt
      (fun s : ℝ ↦ LinearMap.toMatrix b b (D s : E →ₗ[ℝ] E) i j)
      ((LinearMap.toMatrix b b (A : E →ₗ[ℝ] E) *
        LinearMap.toMatrix b b (D t : E →ₗ[ℝ] E)) i j) t := by
    intro i j
    have h1 : HasDerivAt (fun s : ℝ ↦ D s (b j)) (A (D t (b j))) t :=
      (ContinuousLinearMap.apply ℝ E (b j)).hasFDerivAt.comp_hasDerivAt t hD
    have h2 := (LinearMap.toContinuousLinearMap (b.coord i)).hasFDerivAt.comp_hasDerivAt t h1
    rw [← LinearMap.toMatrix_comp b b b]
    simpa [LinearMap.toMatrix_apply, Function.comp_def] using h2
  simp only [hdet]
  rw [LinearMap.trace_eq_matrix_trace ℝ b, ← sum_det_updateRow_mul]
  exact hasDerivAt_matrix_det hentry

/-- **`det D = 1` for a trace-free linear equation**: if `D 0 = id`, `D' = A D` and `tr A = 0` at
every time, then `det D = 1` at every time. -/
theorem det_eq_one_of_hasDerivAt_comp {D A : ℝ → E →L[ℝ] E}
    (hD : ∀ t : ℝ, HasDerivAt D ((A t).comp (D t)) t) (hD0 : D 0 = ContinuousLinearMap.id ℝ E)
    (hA : ∀ t : ℝ, LinearMap.trace ℝ E (A t : E →ₗ[ℝ] E) = 0) (t : ℝ) : (D t).det = 1 := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ (D u).det) 0 s := fun s ↦ by
    simpa [hA s] using hasDerivAt_det_of_hasDerivAt_comp (hD s)
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0
  rw [hconst, hD0]
  exact LinearMap.det_id

end FastDynamo
