/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Dynamics.SemigroupSpectralMapping
public import Mathlib.Analysis.Normed.Module.RieszLemma

/-!
# Spectral points of a semigroup generator in a right half plane

Engel–Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Corollary V.3.2: if a
`C₀`-semigroup `S` with generator `G` is eventually compact, then every right half plane
`{Re z ≥ a}` contains only finitely many points of `σ(G)`.  This module proves the statement for an
analytic semigroup whose generator has a compact resolvent, the case of the paper's Lemma A.1
(`lem:semigroup-spectral-growth`), and the consequence that the paper draws from it.

* `not_linearIndependent_of_isCompactOperator`: a compact operator has no
  linearly independent sequence of eigenvectors whose eigenvalues stay away from `0` (the
  Riesz–Schauder argument with Riesz's lemma).
* `IsAnalyticSemigroup.finite_spectrum_re_ge`: only finitely many spectral points of `G` lie in
  `{Re z ≥ a}`.  Eigenvectors of `G` with distinct eigenvalues `λ` are linearly independent
  eigenvectors of the compact operator `S(1)` with eigenvalues of modulus `e^{Re λ} ≥ e^a`.
* `IsAnalyticSemigroup.exists_mem_spectrum_isMax_re`: if `σ(G)` is nonempty, then
  `max {Re λ : λ ∈ σ(G)}` exists.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open Filter Topology Metric

universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- **Eigenvectors of a compact operator** (Riesz–Schauder).  If `T` is compact, there is no linearly
independent sequence of eigenvectors `T xₙ = μₙ xₙ` with `‖μₙ‖ ≥ c > 0` for all `n`.  With
`Vₙ = span {x₀, …, xₙ₋₁}`, Riesz's lemma gives unit vectors `zₙ ∈ Vₙ₊₁` at distance at least `1/2`
from `Vₙ`; since `(T - μₙ) Vₙ₊₁ ⊆ Vₙ`, the vectors `T zₙ` have mutual distance at least `c / 2`. -/
theorem not_linearIndependent_of_isCompactOperator {T : X →L[ℂ] X}
    (hT : IsCompactOperator T) {c : ℝ} (hc : 0 < c) {x : ℕ → X} {μ : ℕ → ℂ}
    (hx : ∀ n, T (x n) = μ n • x n) (hμ : ∀ n, c ≤ ‖μ n‖) : ¬ LinearIndependent ℂ x := by
  intro hli
  let V : ℕ → Submodule ℂ X := fun n ↦ Submodule.span ℂ (x '' Set.Iio n)
  have hVmono : Monotone V := fun m n hmn ↦
    Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hmn))
  have hfin : ∀ n, FiniteDimensional ℂ (V n) := fun n ↦
    FiniteDimensional.span_of_finite ℂ ((Set.finite_Iio n).image x)
  have hxV : ∀ n, x n ∈ V (n + 1) := fun n ↦
    Submodule.subset_span ⟨n, Nat.lt_succ_self n, rfl⟩
  have hxV' : ∀ n, x n ∉ V n := fun n ↦
    hli.notMem_span_image (by simp)
  have hTV : ∀ n, ∀ v ∈ V n, T v ∈ V n := by
    intro n v hv
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m, hm, rfl⟩ := hy
      rw [hx m]
      exact (V n).smul_mem _ (Submodule.subset_span ⟨m, hm, rfl⟩)
    | zero => rw [map_zero]; exact (V n).zero_mem
    | add y z _ _ hy hz => rw [map_add]; exact (V n).add_mem hy hz
    | smul a y _ hy => rw [map_smul]; exact (V n).smul_mem _ hy
  have hTμ : ∀ n, ∀ v ∈ V (n + 1), T v - μ n • v ∈ V n := by
    intro n v hv
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m, hm, rfl⟩ := hy
      rcases (Nat.lt_succ_iff.1 hm).lt_or_eq with h | rfl
      · rw [hx m, ← sub_smul]
        exact (V n).smul_mem _ (Submodule.subset_span ⟨m, h, rfl⟩)
      · rw [hx m, sub_self]
        exact (V m).zero_mem
    | zero => rw [map_zero, smul_zero, sub_zero]; exact (V n).zero_mem
    | add y z _ _ hy hz =>
      rw [map_add, smul_add, add_sub_add_comm]
      exact (V n).add_mem hy hz
    | smul a y _ hy =>
      rw [map_smul, smul_comm, ← smul_sub]
      exact (V n).smul_mem _ hy
  have hz : ∀ n, ∃ z ∈ V (n + 1), ‖z‖ = 1 ∧ ∀ y ∈ V n, (1 / 2 : ℝ) ≤ ‖z - y‖ := by
    intro n
    let F : Submodule ℂ (V (n + 1)) := (V n).comap (V (n + 1)).subtype
    have hFc : IsClosed (F : Set (V (n + 1))) :=
      (Submodule.closed_of_finiteDimensional (V n)).preimage continuous_subtype_val
    obtain ⟨z, -, hz1, hzF⟩ := riesz_lemma_of_lt_one (𝕜 := ℂ) hFc ⟨⟨x n, hxV n⟩, hxV' n⟩
      (r := 1 / 2) (by norm_num)
    exact ⟨z, z.2, hz1, fun y hy ↦ hzF ⟨y, hVmono n.le_succ hy⟩ hy⟩
  choose z hzV hz1 hzd using hz
  have hsep : ∀ m n, m < n → c / 2 ≤ ‖T (z n) - T (z m)‖ := by
    intro m n hmn
    have hμ0 : μ n ≠ 0 := norm_pos_iff.1 (hc.trans_le (hμ n))
    have hv : T (z m) - (T (z n) - μ n • z n) ∈ V n :=
      (V n).sub_mem (hVmono (Nat.succ_le_of_lt hmn) (hTV _ _ (hzV m))) (hTμ n _ (hzV n))
    have hd := hzd n _ ((V n).smul_mem (μ n)⁻¹ hv)
    have heq : T (z n) - T (z m) =
        μ n • (z n - (μ n)⁻¹ • (T (z m) - (T (z n) - μ n • z n))) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hμ0, one_smul]
      abel
    rw [heq, norm_smul]
    calc c / 2 = c * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul (hμ n) hd (by norm_num) (norm_nonneg _)
  obtain ⟨a, -, φ, hφ, hlim⟩ := (hT.isCompact_closure_image_closedBall 1).tendsto_subseq
    (x := fun n ↦ T (z n)) fun n ↦ subset_closure ⟨z n, by simp [hz1 n], rfl⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq (c / 2) (by positivity)
  have h := hN (N + 1) (Nat.le_succ N) N le_rfl
  rw [dist_eq_norm] at h
  exact absurd (hsep _ _ (hφ (Nat.lt_succ_self N))) (not_le.2 h)

namespace IsAnalyticSemigroup

variable [CompleteSpace X] {S : StronglyContinuousSemigroup X} {δ : ℝ}
  (hS : IsAnalyticSemigroup S δ) {r : ℂ} {R : X →L[ℂ] X}
  (hR : LinearPMap.IsResolvent S.generator r R) (hc : IsCompactOperator R)

include hS hR hc

/-- **Only finitely many spectral points in a right half plane** (Engel–Nagel, Corollary V.3.2). -/
theorem finite_spectrum_re_ge (a : ℝ) :
    {lam : ℂ | lam ∈ LinearPMap.spectrum S.generator ∧ a ≤ lam.re}.Finite := by
  by_contra hinf
  let lam : ℕ → ℂ := fun n ↦ (Set.Infinite.natEmbedding _ hinf n : ℂ)
  have hlam_inj : Function.Injective lam := fun m n h ↦
    (Set.Infinite.natEmbedding _ hinf).injective (Subtype.ext h)
  have hlam : ∀ n, lam n ∈ LinearPMap.spectrum S.generator ∧ a ≤ (lam n).re := fun n ↦
    (Set.Infinite.natEmbedding _ hinf n).2
  choose x hx0 hx using fun n ↦ LinearPMap.exists_eigenvector_of_mem_spectrum hR hc (hlam n).1
  -- the eigenvectors are eigenvectors of the resolvent with distinct eigenvalues
  have hRx : ∀ n, (r - lam n) • R (x n : X) = x n := fun n ↦ by
    have h := hR.2 (x n)
    rwa [hx n, ← sub_smul, map_smul] at h
  have hne : ∀ n, r - lam n ≠ 0 := fun n h0 ↦ hx0 n (by rw [← hRx n, h0, zero_smul])
  have hli : LinearIndependent ℂ fun n ↦ (x n : X) := by
    refine Module.End.eigenvectors_linearIndependent' (R : Module.End ℂ X)
      (fun n ↦ (r - lam n)⁻¹) (fun m n h ↦ hlam_inj (sub_right_injective (inv_injective h))) _
      fun n ↦ Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 ?_, hx0 n⟩
    exact (eq_inv_smul_iff₀ (hne n)).2 (hRx n)
  refine not_linearIndependent_of_isCompactOperator (hS.isCompactOperator hR hc zero_lt_one)
    (Real.exp_pos a) (μ := fun n ↦ Complex.exp ((((1 : NNReal) : ℝ) : ℂ) * lam n))
    (fun n ↦ S.apply_eq_cexp_smul_of_generator_eq_smul (x n) (lam n) (hx n) 1) (fun n ↦ ?_) hli
  rw [Complex.norm_exp, NNReal.coe_one, Complex.ofReal_one, one_mul]
  exact Real.exp_le_exp.2 (hlam n).2

/-- **The spectral bound is attained**: if `σ(G)` is nonempty, some `λ ∈ σ(G)` has the largest real
part, because the half plane to the right of a spectral point contains only finitely many of
them. -/
theorem exists_mem_spectrum_isMax_re (hne : (LinearPMap.spectrum S.generator).Nonempty) :
    ∃ lam ∈ LinearPMap.spectrum S.generator,
      ∀ z ∈ LinearPMap.spectrum S.generator, z.re ≤ lam.re := by
  obtain ⟨lam₀, h₀⟩ := hne
  obtain ⟨lam, hlam, hmax⟩ := Set.exists_max_image _ Complex.re
    (hS.finite_spectrum_re_ge hR hc lam₀.re) ⟨lam₀, h₀, le_rfl⟩
  refine ⟨lam, hlam.1, fun z hz ↦ ?_⟩
  rcases le_total lam₀.re z.re with h | h
  · exact hmax z ⟨hz, h⟩
  · exact h.trans (hmax lam₀ ⟨h₀, le_rfl⟩)

end IsAnalyticSemigroup

end

end FastDynamo
