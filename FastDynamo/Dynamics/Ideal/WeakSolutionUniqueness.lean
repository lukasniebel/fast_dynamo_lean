/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Dynamics.Ideal.CharacteristicIdentity

/-!
# Uniqueness of weak solutions of the ideal induction equation

The proof of `cor:ideal-growth` (Corollary 4.2) identifies the ideal Cauchy group `𝒯₀` as *the*
solution group of the ideal induction equation `∂ₜB + (u·∇)B − (B·∇)u = 0`: distributional
solutions in `C([−T, T]; L²)` are unique.  This module proves the uniqueness for the velocity of
the paper, in the weak form `IsIdealWeakSolution` of `FastDynamo/Dynamics/IdealWeakForm.lean`.

The argument is the paper's.  The difference `W` of two solutions with the same initial value is a
solution with `W(0) = 0`; it satisfies the characteristic identity
`W(t, Φ_t(a)) = ∫₀ᵗ (∇u)(Φ_s(a)) W(s, Φ_s(a)) ds`
(`FastDynamo/Dynamics/Ideal/CharacteristicIdentity.lean`), whence
`‖W(t)‖₂ ≤ ‖∇u‖ |∫₀ᵗ ‖W(s)‖₂ ds|` because the flow preserves the measure, and Grönwall's
inequality, forward and backward in time, gives `W = 0`.

## Contents

* `norm_le_mul_abs_intervalIntegral` — the bound of `‖W(t)‖₂` from the characteristic identity.
* `IsIdealWeakSolution.eq_zero` — a weak solution vanishing at time `0` vanishes on `[−T, T]`.
* `IsIdealSolutionGroup.eq_idealGroup` — every solution group is `idealGroup`.
* `existsUnique_isIdealSolutionGroup` — the solution group exists and is unique.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open MeasureTheory Filter Set
open scoped Topology Interval

/-- **Grönwall's argument.**  A nonnegative function, continuous on `[0, T]`, with
`w t ≤ M |∫₀ᵗ w|` on `[0, T]`, vanishes on `[0, T]`: `e^{−Mt} ∫₀ᵗ w` is antitone and starts at
`0`. -/
theorem eq_zero_of_le_mul_abs_intervalIntegral {w : ℝ → ℝ} {M T : ℝ}
    (hw : ContinuousOn w (Icc 0 T)) (hw0 : ∀ t ∈ Icc 0 T, 0 ≤ w t)
    (hle : ∀ t ∈ Icc 0 T, w t ≤ M * |∫ s in 0..t, w s|) : ∀ t ∈ Icc 0 T, w t = 0 := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hw' : ContinuousOn w (uIcc 0 T) := by rwa [uIcc_of_le hT]
  have hint : IntervalIntegrable w volume 0 T := hw'.intervalIntegrable
  set F : ℝ → ℝ := fun t ↦ ∫ s in 0..t, w s with hF
  have hFnn : ∀ x ∈ Icc 0 T, 0 ≤ F x := fun x hx ↦
    intervalIntegral.integral_nonneg hx.1 fun s hs ↦ hw0 s ⟨hs.1, hs.2.trans hx.2⟩
  have hFc : ContinuousOn F (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    rwa [uIcc_of_le hT] at this
  have hFd : ∀ x ∈ Ioo 0 T, HasDerivAt F (w x) x := fun x hx ↦
    intervalIntegral.integral_hasDerivAt_right
      (hint.mono_set (by
        rw [uIcc_of_le hx.1.le, uIcc_of_le hT]
        exact Icc_subset_Icc le_rfl hx.2.le))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hw.mono Ioo_subset_Icc_self) x hx)
      (hw.continuousAt (Icc_mem_nhds hx.1 hx.2))
  set g : ℝ → ℝ := fun x ↦ Real.exp (-M * x) * F x with hg
  have hgd : ∀ x ∈ Ioo 0 T, HasDerivAt g
      (Real.exp (-M * x) * (-M) * F x + Real.exp (-M * x) * w x) x := by
    intro x hx
    have he : HasDerivAt (fun x ↦ Real.exp (-M * x)) (Real.exp (-M * x) * (-M)) x := by
      simpa using ((hasDerivAt_id x).const_mul (-M)).exp
    exact he.mul (hFd x hx)
  have hanti : AntitoneOn g (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (f' := fun x ↦ Real.exp (-M * x) * (-M) * F x + Real.exp (-M * x) * w x)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hFc)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Icc] at hx
      exact (hgd x hx).hasDerivWithinAt
    · rw [interior_Icc] at hx
      have h1 := hle x (Ioo_subset_Icc_self hx)
      rw [abs_of_nonneg (hFnn x (Ioo_subset_Icc_self hx))] at h1
      have e : Real.exp (-M * x) * (-M) * F x + Real.exp (-M * x) * w x =
          Real.exp (-M * x) * (w x - M * F x) := by ring
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hgt : g t ≤ g 0 := hanti ⟨le_rfl, hT⟩ ht ht.1
  have hg0 : g 0 = 0 := by simp [hg, hF]
  have hFt : F t = 0 := by
    rw [hg0, hg] at hgt
    exact le_antisymm (nonpos_of_mul_nonpos_right hgt (Real.exp_pos _)) (hFnn t ht)
  have : w t ≤ M * |F t| := hle t ht
  rw [hFt, abs_zero, mul_zero] at this
  exact le_antisymm this (hw0 t ht)

/-- The weak identity is linear in the solution: it passes to the difference of two solutions
continuous on the time interval. -/
theorem IdealWeakIdentity.sub {v : Torus 3 → R3} {W₁ W₂ : ℝ → LiteralC3L2} {s t : ℝ}
    {φ ψ : LiteralC3L2} (hW₁ : ContinuousOn W₁ (uIcc s t)) (hW₂ : ContinuousOn W₂ (uIcc s t))
    (h₁ : IdealWeakIdentity v W₁ s t φ ψ) (h₂ : IdealWeakIdentity v W₂ s t φ ψ) :
    IdealWeakIdentity v (fun τ ↦ W₁ τ - W₂ τ) s t φ ψ := by
  have hi : ∀ {W : ℝ → LiteralC3L2}, ContinuousOn W (uIcc s t) →
      IntervalIntegrable (fun τ ↦ inner ℂ φ (literalStretchL2 v (W τ)) + inner ℂ ψ (W τ))
        volume s t := fun hW ↦
    ((continuousOn_const.inner ((literalStretchL2 v).continuous.comp_continuousOn hW)).add
      (continuousOn_const.inner hW)).intervalIntegrable
  have e : (∫ τ in s..t, (inner ℂ φ (literalStretchL2 v (W₁ τ - W₂ τ)) +
      inner ℂ ψ (W₁ τ - W₂ τ))) =
      (∫ τ in s..t, (inner ℂ φ (literalStretchL2 v (W₁ τ)) + inner ℂ ψ (W₁ τ))) -
        ∫ τ in s..t, (inner ℂ φ (literalStretchL2 v (W₂ τ)) + inner ℂ ψ (W₂ τ)) := by
    rw [← intervalIntegral.integral_sub (hi hW₁) (hi hW₂)]
    congr 1
    funext τ
    rw [map_sub, inner_sub_right, inner_sub_right]
    ring
  rw [IdealWeakIdentity] at h₁ h₂ ⊢
  rw [e, ← h₁, ← h₂, inner_sub_right, inner_sub_right]
  ring

namespace ScaleFamily.TorusCellPlacement

open FullVelocityConcrete

variable {p : LocalSeedParameters} {r : ScaleRatios p}
variable (h : PonomarenkoSmoothingWidth)
variable (P : TorusCellPlacement (r := r) (1 + (h : ℝ)))
variable (angularSpeed axialSpeed tau : ℝ)

/-- The velocity of the paper on the literal torus. -/
local notation "𝐮" => literalVelocity
  (parameterizedFullGlobalRealTorusSource h P angularSpeed axialSpeed tau)

/-! ## The bound from the characteristic identity -/

/-- **The bound `‖W t‖ ≤ ‖∇u‖ |∫₀ᵗ ‖W s‖ ds|`** on `[−T, T]`, for a weak solution `W` with
`W 0 = 0`: the norm of the characteristic identity, composition with the flow being an isometry of
`L²`. -/
theorem norm_le_mul_abs_intervalIntegral (htau : 0 ≤ tau) {T : ℝ} {W : ℝ → LiteralC3L2}
    (hW : IsIdealWeakSolution 𝐮 T W) (h0 : W 0 = 0) {t : ℝ} (ht : t ∈ Icc (-T) T) :
    ‖W t‖ ≤ ‖literalStretchL2 𝐮‖ * |∫ s in 0..t, ‖W s‖| := by
  have h0T : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have hintW : IntervalIntegrable (fun s ↦ ‖literalStretchL2 𝐮‖ * ‖W s‖) volume 0 t :=
    ((hW.continuousOn.norm.mono (uIcc_subset_Icc h0T ht)).intervalIntegrable).const_mul _
  rw [← norm_flowCompL2_apply h P angularSpeed axialSpeed tau (-t) (W t),
    IsIdealWeakSolution.flowCompL2_neg_eq_intervalIntegral h P angularSpeed axialSpeed tau htau hW
      h0 ht,
    ← abs_of_nonneg (norm_nonneg (literalStretchL2 𝐮)), ← abs_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_abs_of_norm_le (ae_of_all _ fun s ↦ ?_) hintW
  rw [norm_flowCompL2_apply]
  exact (literalStretchL2 𝐮).le_opNorm _

/-! ## Uniqueness of weak solutions and of the solution group -/

/-- **Uniqueness of weak solutions** of the ideal induction equation (proof of
`cor:ideal-growth`): a weak solution on `[−T, T]` vanishing at time `0` vanishes on `[−T, T]`, by
the characteristic identity and Grönwall's inequality forward and backward in time. -/
theorem IsIdealWeakSolution.eq_zero (htau : 0 ≤ tau) {T : ℝ} {W : ℝ → LiteralC3L2}
    (hW : IsIdealWeakSolution 𝐮 T W) (h0 : W 0 = 0) :
    ∀ t ∈ Set.Icc (-T) T, W t = 0 := by
  intro t ht
  have hc := hW.continuousOn
  have hb := fun s (hs : s ∈ Icc (-T) T) ↦
    norm_le_mul_abs_intervalIntegral h P angularSpeed axialSpeed tau htau hW h0 hs
  have hpos : ∀ s ∈ Icc 0 T, ‖W s‖ = 0 :=
    eq_zero_of_le_mul_abs_intervalIntegral (w := fun s ↦ ‖W s‖)
      (hc.norm.mono (Icc_subset_Icc (by linarith [ht.1, ht.2]) le_rfl))
      (fun s _ ↦ norm_nonneg _) (fun s hs ↦ hb s ⟨by linarith [hs.1, ht.1, ht.2], hs.2⟩)
  have hneg : ∀ s ∈ Icc 0 T, ‖W (-s)‖ = 0 := by
    refine eq_zero_of_le_mul_abs_intervalIntegral (w := fun s ↦ ‖W (-s)‖)
      (M := ‖literalStretchL2 𝐮‖)
      (hc.norm.comp continuousOn_neg fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1, hs.2]⟩)
      (fun s _ ↦ norm_nonneg _) fun s hs ↦ ?_
    have := hb (-s) ⟨by linarith [hs.2], by linarith [hs.1, hs.2]⟩
    have e : ∫ τ in 0..s, ‖W (-τ)‖ = -∫ τ in 0..-s, ‖W τ‖ := by
      rw [intervalIntegral.integral_comp_neg (fun τ ↦ ‖W τ‖), neg_zero,
        intervalIntegral.integral_symm]
    rw [e, abs_neg]
    exact this
  rcases le_total 0 t with hle | hle
  · exact norm_eq_zero.1 (hpos t ⟨hle, ht.2⟩)
  · have := hneg (-t) ⟨by linarith, by linarith [ht.1]⟩
    rw [neg_neg] at this
    exact norm_eq_zero.1 this

/-- The difference of two weak solutions is a weak solution. -/
theorem IsIdealWeakSolution.sub (htau : 0 ≤ tau) {T : ℝ} {W₁ W₂ : ℝ → LiteralC3L2}
    (h₁ : IsIdealWeakSolution 𝐮 T W₁) (h₂ : IsIdealWeakSolution 𝐮 T W₂) :
    IsIdealWeakSolution 𝐮 T fun t ↦ W₁ t - W₂ t where
  continuousOn := h₁.continuousOn.sub h₂.continuousOn
  weak φ hφ s hs t ht := by
    have hφL : MemLp φ 2 volume := by
      obtain ⟨C, hC⟩ := exists_norm_le_of_continuous_lift hφ.continuous
      exact MemLp.of_bound (measurable_of_continuous_lift hφ.continuous).aestronglyMeasurable C
        (ae_of_all _ hC)
    have hχL : MemLp (literalAdvection 𝐮 φ) 2 volume := by
      obtain ⟨C, hC⟩ := exists_norm_literalAdvection_le h P angularSpeed axialSpeed tau htau hφ
      exact MemLp.of_bound (aestronglyMeasurable_literalAdvection h P angularSpeed axialSpeed tau
        htau hφ) C (ae_of_all _ hC)
    exact (idealWeakIdentity_toLp_iff h P angularSpeed axialSpeed tau htau _ hφL hχL s t).1
      (IdealWeakIdentity.sub (h₁.continuousOn.mono (uIcc_subset_Icc hs ht))
        (h₂.continuousOn.mono (uIcc_subset_Icc hs ht))
        (idealWeakIdentity_of_isIdealTestField h P angularSpeed axialSpeed tau htau h₁ hφ hφL hχL
          hs ht)
        (idealWeakIdentity_of_isIdealTestField h P angularSpeed axialSpeed tau htau h₂ hφ hφL hχL
          hs ht))

/-- **Uniqueness of the solution group** (proof of `cor:ideal-growth`): every solution group of
the ideal induction equation on `L²_σ` is the ideal Cauchy group `idealGroup`.  The difference
of the two orbits of a datum is a weak solution that vanishes at time `0`. -/
theorem IsIdealSolutionGroup.eq_idealGroup (htau : 0 ≤ tau)
    {G : ℝ → literalSolenoidalSubspace →L[ℂ] literalSolenoidalSubspace}
    (hG : IsIdealSolutionGroup 𝐮 G) : G = idealGroup h P angularSpeed axialSpeed tau := by
  have hI := isIdealSolutionGroup_idealGroup h P angularSpeed axialSpeed tau htau
  funext t
  refine ContinuousLinearMap.ext fun B ↦ Subtype.ext ?_
  have hW := IsIdealWeakSolution.sub h P angularSpeed axialSpeed tau htau
    (hG.weakSolution B |t|) (hI.weakSolution B |t|)
  exact sub_eq_zero.1 (IsIdealWeakSolution.eq_zero h P angularSpeed axialSpeed tau htau hW
    (by simp [hG.group_zero, hI.group_zero]) t ⟨neg_abs_le t, le_abs_self t⟩)

/-- **The solution group exists and is unique** (proof of `cor:ideal-growth`): `idealGroup` is a
solution group of the ideal induction equation on `L²_σ`, and the only one. -/
theorem existsUnique_isIdealSolutionGroup (htau : 0 ≤ tau) :
    ∃! G : ℝ → literalSolenoidalSubspace →L[ℂ] literalSolenoidalSubspace,
      IsIdealSolutionGroup 𝐮 G :=
  ⟨idealGroup h P angularSpeed axialSpeed tau,
    isIdealSolutionGroup_idealGroup h P angularSpeed axialSpeed tau htau,
    fun _ hG ↦ IsIdealSolutionGroup.eq_idealGroup h P angularSpeed axialSpeed tau htau hG⟩

end ScaleFamily.TorusCellPlacement

end

end FastDynamo
