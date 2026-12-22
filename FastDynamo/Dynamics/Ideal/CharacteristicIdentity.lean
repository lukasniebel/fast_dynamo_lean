/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Analysis.LiteralL2Curve
public import FastDynamo.Dynamics.Ideal.WeakSolution
public import FastDynamo.Dynamics.Ideal.LipschitzTestFields

/-!
# The characteristic identity for weak solutions of the ideal induction equation

The proof of `cor:ideal-growth` (Corollary 4.2) shows that a distributional solution
`W ∈ C([−T, T]; L²)` of the ideal induction equation `∂ₜW + (u·∇)W − (W·∇)u = 0` with `W(0) = 0`
satisfies

```
  W(t, Φ_t(a)) = ∫₀ᵗ (∇u)(Φ_s(a)) W(s, Φ_s(a)) ds        for almost every a.
```

The paper cites Ambrosio–Crippa, Proposition 2.3, for this step.  This module proves it for the
velocity of the paper, in the weak form `IsIdealWeakSolution` of
`FastDynamo/Dynamics/IdealWeakForm.lean`.

## The argument

Let `ψ` be a smooth test field and `χ = (u·∇)ψ`.  For every `σ` the field `ψ ∘ Φ_{-σ}` has a
Lipschitz, everywhere differentiable lift, and its advection is `χ ∘ Φ_{-σ}` at every point
(`DΦ_σ(a) u(a) = u(Φ_σ a)`), so the weak identity holds with the test pair
`(P σ, Q σ) = (ψ ∘ Φ_{-σ}, χ ∘ Φ_{-σ})` (`FastDynamo/Dynamics/Ideal/LipschitzTestFields.lean`).
Moreover `d/dσ ⟪P σ, Y⟫ = −⟪Q σ, Y⟫` for every `Y ∈ L²` (differentiation under the integral sign).
For `f(t) = ⟪P t, W t⟫` the two advection terms cancel (`hasDerivAt_diag_of_eq_intervalIntegral`
isolates the two-parameter limit), so `f(t) = ∫₀ᵗ ⟪P τ, (W τ·∇)u⟫ dτ`.  After the change of
variables `x = Φ_τ(a)` this is the characteristic identity tested against `ψ`; the test fields are
dense, which gives it in `L²`, and a jointly measurable representative of `W`
(`FastDynamo/Analysis/LiteralL2Curve.lean`) gives it for almost every `a`.

## Contents

* `inner_flowCompL2_eq_intervalIntegral` — the identity tested against `ψ`.
* `IsIdealWeakSolution.flowCompL2_neg_eq_intervalIntegral` — the identity in `L²(T³; ℂ³)`:
  `W t ∘ Φ_t = ∫₀ᵗ ((W s·∇)u) ∘ Φ_s ds`.
* **`IsIdealWeakSolution.ae_eq_intervalIntegral_literalFlow`** — the identity of the paper, for
  every time `t` and almost every `a`, for every jointly measurable representative of `W`;
  `IsIdealWeakSolution.exists_characteristic_identity` supplies such a representative.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal Interval

/-! ## The derivative along the diagonal -/

/-- **The derivative along the diagonal.**  If `G σ σ − G σ t = ∫ₜ^σ A σ τ dτ` near `t`, `A` is
continuous at `(t, t)` and `σ ↦ G σ t` has derivative `B` at `t`, then `σ ↦ G σ σ` has
derivative `A t t + B` at `t`. -/
theorem hasDerivAt_diag_of_eq_intervalIntegral {G A : ℝ → ℝ → ℂ} {B : ℂ} {t : ℝ}
    (hG : ∀ᶠ σ in 𝓝 t, G σ σ - G σ t = ∫ τ in t..σ, A σ τ)
    (hint : ∀ᶠ σ in 𝓝 t, IntervalIntegrable (A σ) volume t σ)
    (hA : ContinuousAt (Function.uncurry A) (t, t))
    (hB : HasDerivAt (fun σ ↦ G σ t) B t) :
    HasDerivAt (fun σ ↦ G σ σ) (A t t + B) t := by
  have h1 : HasDerivAt (fun σ ↦ G σ σ - G σ t) (A t t) t := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.1 hA c hc
    filter_upwards [hG, hint, Metric.ball_mem_nhds t hη] with σ hσ hi hση
    have hconst : (σ - t) • A t t = ∫ _ in t..σ, A t t := (intervalIntegral.integral_const _).symm
    rw [hσ, sub_self, sub_zero, hconst, ← intervalIntegral.integral_sub hi intervalIntegrable_const,
      Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hση
    have hτt : dist τ t < η := by
      rw [Real.dist_eq]
      rcases Set.mem_uIoc.1 hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_lt] at hση ⊢
        constructor <;> linarith
      · rw [abs_lt] at hση ⊢
        constructor <;> linarith
    have hd : dist ((σ, τ) : ℝ × ℝ) (t, t) < η := by
      rw [Prod.dist_eq]
      exact max_lt (by rwa [Real.dist_eq]) hτt
    have := hball hd
    rw [dist_eq_norm] at this
    exact this.le
  have e : (fun σ ↦ G σ σ) = (fun σ ↦ G σ σ - G σ t) + fun σ ↦ G σ t := by
    funext σ
    simp
  rw [e]
  exact h1.add hB

namespace ScaleFamily.TorusCellPlacement

open FullVelocityConcrete

variable {p : LocalSeedParameters} {r : ScaleRatios p}
variable (h : PonomarenkoSmoothingWidth)
variable (P : TorusCellPlacement (r := r) (1 + (h : ℝ)))
variable (angularSpeed axialSpeed tau : ℝ)

/-- The velocity of the paper on the literal torus. -/
local notation "𝐮" => literalVelocity
  (parameterizedFullGlobalRealTorusSource h P angularSpeed axialSpeed tau)

/-! ## Transport of test fields by the flow -/

/-- The almost everywhere representative of `flowCompL2 … σ` applied to the class of a field. -/
theorem flowCompL2_toLp_coe_ae (σ : ℝ) {g : Torus 3 → C3} (hg : MemLp g 2 volume) :
    (flowCompL2 h P angularSpeed axialSpeed tau σ (hg.toLp g) : Torus 3 → C3) =ᵐ[volume]
      fun x ↦ g (literalFlow h P angularSpeed axialSpeed tau (-σ) x) := by
  filter_upwards [flowCompL2_coe_ae h P angularSpeed axialSpeed tau σ (hg.toLp g),
    (quasiMeasurePreserving_literalFlow h P angularSpeed axialSpeed tau (-σ)).ae
      hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]

/-- The adjoint of composition with `Φ_{-t}` is composition with `Φ_t`. -/
theorem inner_flowCompL2 (t : ℝ) (a b : LiteralC3L2) :
    inner ℂ (flowCompL2 h P angularSpeed axialSpeed tau t a) b =
      inner ℂ a (flowCompL2 h P angularSpeed axialSpeed tau (-t) b) := by
  have hinv : flowCompL2 h P angularSpeed axialSpeed tau t
      (flowCompL2 h P angularSpeed axialSpeed tau (-t) b) = b := by
    refine Lp.ext ?_
    filter_upwards [flowCompL2_coe_ae h P angularSpeed axialSpeed tau t _,
      (quasiMeasurePreserving_literalFlow h P angularSpeed axialSpeed tau (-t)).ae
        (flowCompL2_coe_ae h P angularSpeed axialSpeed tau (-t) b)] with x h1 h2
    rw [h1, h2, literalFlow_neg_literalFlow]
  conv_lhs => rw [← hinv]
  exact (Lp.compMeasurePreservingₗᵢ ℂ (E := C3) (p := 2)
    (literalFlow h P angularSpeed axialSpeed tau (-t))
    (measurePreserving_literalFlow h P angularSpeed axialSpeed tau (-t))).inner_map_map _ _

/-- **The derivative of a transported test field**: `d/dσ ⟪ψ ∘ Φ_{-σ}, Y⟫ = −⟪χ ∘ Φ_{-σ}, Y⟫`
with `χ = (u·∇)ψ`, for every `Y ∈ L²`, by differentiation under the integral sign. -/
theorem hasDerivAt_inner_flowCompL2 (htau : 0 ≤ tau) {ψ : Torus 3 → C3}
    (hψ : IsIdealTestField ψ) (hψL : MemLp ψ 2 volume)
    (hχL : MemLp (literalAdvection 𝐮 ψ) 2 volume) (Y : LiteralC3L2) (s : ℝ) :
    HasDerivAt (fun σ ↦ inner ℂ (flowCompL2 h P angularSpeed axialSpeed tau σ (hψL.toLp ψ)) Y)
      (-inner ℂ (flowCompL2 h P angularSpeed axialSpeed tau s (hχL.toLp _)) Y) s := by
  have hmp := measurePreserving_literalFlow h P angularSpeed axialSpeed tau
  set F : ℝ → Torus 3 → ℂ := fun σ x ↦
    inner ℂ (ψ (literalFlow h P angularSpeed axialSpeed tau (-σ) x)) ((Y : Torus 3 → C3) x)
    with hF
  set F' : ℝ → Torus 3 → ℂ := fun σ x ↦
    -inner ℂ (literalAdvection 𝐮 ψ (literalFlow h P angularSpeed axialSpeed tau (-σ) x))
      ((Y : Torus 3 → C3) x) with hF'
  -- the pointwise derivative
  have hpt : ∀ (x : Torus 3) (σ : ℝ),
      HasDerivAt (fun σ ↦ ψ (literalFlow h P angularSpeed axialSpeed tau (-σ) x))
        (-literalAdvection 𝐮 ψ (literalFlow h P angularSpeed axialSpeed tau (-σ) x)) σ := by
    intro x σ
    set b := literalIocRepresentative x
    have hb : ∀ σ : ℝ, literalFlow h P angularSpeed axialSpeed tau (-σ) x =
        literalTorusPoint (literalFlowLift h P angularSpeed axialSpeed tau (-σ) b) := fun σ ↦ by
      rw [literalTorusPoint_literalFlowLift, literalTorusPoint_literalIocRepresentative]
    have hcurve : HasDerivAt (fun σ ↦ literalFlowLift h P angularSpeed axialSpeed tau (-σ) b)
        (-𝐮 (literalTorusPoint (literalFlowLift h P angularSpeed axialSpeed tau (-σ) b))) σ := by
      have := (hasDerivAt_literalFlowLift h P angularSpeed axialSpeed tau (-σ) b).scomp σ
        (hasDerivAt_neg σ)
      exact this.congr_deriv (by simp)
    simp_rw [hb]
    rw [literalAdvection_literalTorusPoint, ← map_neg]
    exact ((hψ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt σ hcurve
  -- bounds and measurability
  have hψm : Measurable ψ := measurable_of_continuous_lift hψ.continuous
  obtain ⟨Cψ, hCψ⟩ := exists_norm_le_of_continuous_lift hψ.continuous
  obtain ⟨Cχ, hCχ⟩ := exists_norm_literalAdvection_le h P angularSpeed axialSpeed tau htau hψ
  have hYint : Integrable (fun x ↦ ‖(Y : Torus 3 → C3) x‖) volume :=
    ((Lp.memLp Y).integrable one_le_two).norm
  have hFm : ∀ σ, AEStronglyMeasurable (F σ) volume := fun σ ↦
    (hψm.comp (hmp (-σ)).measurable).aestronglyMeasurable.inner (Lp.aestronglyMeasurable Y)
  have hF'm : AEStronglyMeasurable (F' s) volume :=
    (((aestronglyMeasurable_literalAdvection h P angularSpeed axialSpeed tau htau
      hψ).comp_measurePreserving (hmp (-s))).inner (Lp.aestronglyMeasurable Y)).neg
  have hFint : Integrable (F s) volume :=
    (hYint.const_mul Cψ).mono' (hFm s) (ae_of_all _ fun x ↦ (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hCψ _) (norm_nonneg _)))
  obtain ⟨-, hD⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun x ↦ Cχ * ‖(Y : Torus 3 → C3) x‖) Filter.univ_mem
    (Eventually.of_forall hFm) hFint hF'm
    (ae_of_all _ fun x σ _ ↦ by
      rw [hF', norm_neg]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hCχ _) (norm_nonneg _)))
    (hYint.const_mul Cχ)
    (ae_of_all _ fun x σ _ ↦ by
      have := (hpt x σ).inner ℂ (hasDerivAt_const σ ((Y : Torus 3 → C3) x))
      simpa [hF, hF', inner_neg_left] using this)
  have e1 : (fun σ ↦ inner ℂ (flowCompL2 h P angularSpeed axialSpeed tau σ (hψL.toLp ψ)) Y) =
      fun σ ↦ ∫ x, F σ x := by
    funext σ
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [flowCompL2_toLp_coe_ae h P angularSpeed axialSpeed tau σ hψL] with x hx
    rw [hx]
  have e2 : -inner ℂ (flowCompL2 h P angularSpeed axialSpeed tau s (hχL.toLp _)) Y =
      ∫ x, F' s x := by
    rw [L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [flowCompL2_toLp_coe_ae h P angularSpeed axialSpeed tau s hχL] with x hx
    rw [hx]
  rw [e1, e2]
  exact hD

/-- **The weak identity with transported test fields.**  For a weak solution `W`, a test field
`ψ` and every `σ`, `W` satisfies the weak identity with the test pair
`(ψ ∘ Φ_{-σ}, ((u·∇)ψ) ∘ Φ_{-σ})`: the lift of `ψ ∘ Φ_{-σ}` is Lipschitz and differentiable
everywhere, and its advection is `((u·∇)ψ) ∘ Φ_{-σ}` because `DΦ_{-σ}(a) u(a) = u(Φ_{-σ} a)`. -/
theorem idealWeakIdentity_flowCompL2_of_isIdealWeakSolution (htau : 0 ≤ tau) {T : ℝ}
    {W : ℝ → LiteralC3L2} (hW : IsIdealWeakSolution 𝐮 T W) {ψ : Torus 3 → C3}
    (hψ : IsIdealTestField ψ) (hψL : MemLp ψ 2 volume)
    (hχL : MemLp (literalAdvection 𝐮 ψ) 2 volume) (σ : ℝ) {s t : ℝ}
    (hs : s ∈ Icc (-T) T) (ht : t ∈ Icc (-T) T) :
    IdealWeakIdentity 𝐮 W s t (flowCompL2 h P angularSpeed axialSpeed tau σ (hψL.toLp ψ))
      (flowCompL2 h P angularSpeed axialSpeed tau σ (hχL.toLp _)) := by
  set φ : Torus 3 → C3 := fun x ↦ ψ (literalFlow h P angularSpeed axialSpeed tau (-σ) x)
    with hφdef
  have hlift : (fun a : R3 ↦ φ (literalTorusPoint a)) =
      fun a ↦ ψ (literalTorusPoint (literalFlowLift h P angularSpeed axialSpeed tau (-σ) a)) := by
    funext a
    rw [hφdef, literalTorusPoint_literalFlowLift]
  have hfd : ∀ a : R3, HasFDerivAt (fun a : R3 ↦ φ (literalTorusPoint a))
      ((fderiv ℝ (fun c : R3 ↦ ψ (literalTorusPoint c))
        (literalFlowLift h P angularSpeed axialSpeed tau (-σ) a)).comp
          (flowFDeriv h P angularSpeed axialSpeed tau (-σ) (literalTorusPoint a))) a := by
    intro a
    rw [hlift]
    exact ((hψ.differentiable (by simp)) _).hasFDerivAt.comp a
      (hasFDerivAt_literalFlowLift h P angularSpeed axialSpeed tau (-σ) a)
  have hdiff : Differentiable ℝ fun a : R3 ↦ φ (literalTorusPoint a) := fun a ↦
    (hfd a).differentiableAt
  -- the lift is Lipschitz
  obtain ⟨C, hC⟩ := exists_bound_comp_literalIocRepresentative (hψ.continuous_fderiv (by simp))
  have hC' : ∀ c : R3, ‖fderiv ℝ (fun c : R3 ↦ ψ (literalTorusPoint c)) c‖ ≤ C := fun c ↦ by
    rw [fderiv_literalLift_congr ψ
      (literalTorusPoint_literalIocRepresentative (literalTorusPoint c)).symm]
    exact hC _
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC' 0)
  have hD0 := flowDerivativeBound_nonneg h P angularSpeed axialSpeed tau htau (-σ)
  have hlip : LipschitzWith (Real.toNNReal
      (C * flowDerivativeBound h P angularSpeed axialSpeed tau (-σ)))
      fun a : R3 ↦ φ (literalTorusPoint a) := by
    refine lipschitzWith_of_nnnorm_fderiv_le hdiff fun a ↦ ?_
    refine NNReal.coe_le_coe.1 ?_
    rw [coe_nnnorm, (hfd a).fderiv, Real.coe_toNNReal _ (mul_nonneg hC0 hD0)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hC' _)
      (norm_flowFDeriv_le_of_mem_uIcc h P angularSpeed axialSpeed tau htau right_mem_uIcc _)
      (norm_nonneg _) hC0)
  -- the classes of the transported field and of its advection
  have hφae : (flowCompL2 h P angularSpeed axialSpeed tau σ (hψL.toLp ψ) : Torus 3 → C3)
      =ᵐ[volume] φ := flowCompL2_toLp_coe_ae h P angularSpeed axialSpeed tau σ hψL
  have hφL : MemLp φ 2 volume := (Lp.memLp _).ae_eq hφae
  have hadv : ∀ x, literalAdvection 𝐮 φ x =
      literalAdvection 𝐮 ψ (literalFlow h P angularSpeed axialSpeed tau (-σ) x) := by
    intro x
    obtain ⟨a, rfl⟩ := literalTorusPoint_surjective x
    rw [literalAdvection_literalTorusPoint, (hfd a).fderiv, ContinuousLinearMap.comp_apply,
      flowFDeriv_apply_literalVelocity, ← literalTorusPoint_literalFlowLift,
      literalAdvection_literalTorusPoint]
  have hχae : (flowCompL2 h P angularSpeed axialSpeed tau σ (hχL.toLp _) : Torus 3 → C3)
      =ᵐ[volume] literalAdvection 𝐮 φ := by
    filter_upwards [flowCompL2_toLp_coe_ae h P angularSpeed axialSpeed tau σ hχL] with x hx
    rw [hx, hadv]
  have hadvL : MemLp (literalAdvection 𝐮 φ) 2 volume := (Lp.memLp _).ae_eq hχae
  have key := IsIdealWeakSolution.weakIdentity_of_lipschitz h P angularSpeed axialSpeed tau htau
    hW hdiff hlip hφL hadvL hs ht
  have e1 : hφL.toLp φ = flowCompL2 h P angularSpeed axialSpeed tau σ (hψL.toLp ψ) :=
    Lp.ext (hφL.coeFn_toLp.trans hφae.symm)
  have e2 : hadvL.toLp _ = flowCompL2 h P angularSpeed axialSpeed tau σ (hχL.toLp _) :=
    Lp.ext (hadvL.coeFn_toLp.trans hχae.symm)
  rwa [e1, e2] at key

/-! ## The characteristic identity -/

/-- **The pulled-back pairing.**  If `W` is a weak solution on `[−T, T]` with `W 0 = 0`, then
`⟪ψ ∘ Φ_{-t}, W t⟫ = ∫₀ᵗ ⟪ψ ∘ Φ_{-τ}, (W τ·∇)u⟫ dτ` on `[−T, T]` for every test field `ψ`: in the
derivative of `t ↦ ⟪ψ ∘ Φ_{-t}, W t⟫` the two advection terms cancel. -/
theorem inner_flowCompL2_eq_intervalIntegral (htau : 0 ≤ tau) {T : ℝ} {W : ℝ → LiteralC3L2}
    (hW : IsIdealWeakSolution 𝐮 T W) (h0 : W 0 = 0) {ψ : Torus 3 → C3} (hψ : IsIdealTestField ψ)
    (hψL : MemLp ψ 2 volume) {t : ℝ} (ht : t ∈ Icc (-T) T) :
    inner ℂ (flowCompL2 h P angularSpeed axialSpeed tau t (hψL.toLp ψ)) (W t) =
      ∫ τ in 0..t, inner ℂ (flowCompL2 h P angularSpeed axialSpeed tau τ (hψL.toLp ψ))
        (literalStretchL2 𝐮 (W τ)) := by
  have hc := hW.continuousOn
  have hχL : MemLp (literalAdvection 𝐮 ψ) 2 volume := by
    obtain ⟨C, hC⟩ := exists_norm_literalAdvection_le h P angularSpeed axialSpeed tau htau hψ
    exact MemLp.of_bound (aestronglyMeasurable_literalAdvection h P angularSpeed axialSpeed tau
      htau hψ) C (ae_of_all _ hC)
  set S := literalStretchL2 𝐮
  set Pf : ℝ → LiteralC3L2 := fun σ ↦ flowCompL2 h P angularSpeed axialSpeed tau σ (hψL.toLp ψ)
    with hPf
  set Qf : ℝ → LiteralC3L2 := fun σ ↦ flowCompL2 h P angularSpeed axialSpeed tau σ (hχL.toLp _)
    with hQf
  have hPc : Continuous Pf := continuous_flowCompL2_apply h P angularSpeed axialSpeed tau _
  have hQc : Continuous Qf := continuous_flowCompL2_apply h P angularSpeed axialSpeed tau _
  have h0T : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have hfc : ContinuousOn (fun σ ↦ inner ℂ (Pf σ) (W σ)) (Icc (-T) T) :=
    hPc.continuousOn.inner hc
  have hf'c : ContinuousOn (fun σ ↦ inner ℂ (Pf σ) (S (W σ))) (Icc (-T) T) :=
    hPc.continuousOn.inner (S.continuous.comp_continuousOn hc)
  have hderiv : ∀ τ ∈ Ioo (-T) T,
      HasDerivAt (fun σ ↦ inner ℂ (Pf σ) (W σ)) (inner ℂ (Pf τ) (S (W τ))) τ := by
    intro τ hτ
    have hnhds : Icc (-T) T ∈ 𝓝 τ := Icc_mem_nhds hτ.1 hτ.2
    have hWτ : ContinuousAt W τ := hc.continuousAt hnhds
    have hW2 : ContinuousAt (fun q : ℝ × ℝ ↦ W q.2) (τ, τ) :=
      ContinuousAt.comp (x := (τ, τ)) hWτ continuousAt_snd
    have key := hasDerivAt_diag_of_eq_intervalIntegral (G := fun σ ρ ↦ inner ℂ (Pf σ) (W ρ))
      (A := fun σ ρ ↦ inner ℂ (Pf σ) (S (W ρ)) + inner ℂ (Qf σ) (W ρ))
      (B := -inner ℂ (Qf τ) (W τ)) (t := τ) ?_ ?_ ?_ ?_
    · simpa using key
    · filter_upwards [hnhds] with σ hσ
      exact idealWeakIdentity_flowCompL2_of_isIdealWeakSolution h P angularSpeed axialSpeed tau
        htau hW hψ hψL hχL σ (Ioo_subset_Icc_self hτ) hσ
    · filter_upwards [hnhds] with σ hσ
      exact (((continuousOn_const.inner (S.continuous.comp_continuousOn hc)).add
        (continuousOn_const.inner hc)).mono
          (uIcc_subset_Icc (Ioo_subset_Icc_self hτ) hσ)).intervalIntegrable
    · exact ((hPc.continuousAt.comp continuousAt_fst).inner
        (S.continuous.continuousAt.comp hW2)).add
          ((hQc.continuousAt.comp continuousAt_fst).inner hW2)
    · exact hasDerivAt_inner_flowCompL2 h P angularSpeed axialSpeed tau htau hψ hψL hχL (W τ) τ
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (f := fun σ ↦ inner ℂ (Pf σ) (W σ)) (hfc.mono (uIcc_subset_Icc h0T ht))
    (fun x hx ↦ (hderiv x ⟨lt_of_le_of_lt (le_min (by linarith [ht.1, ht.2]) ht.1) hx.1,
      lt_of_lt_of_le hx.2 (max_le (by linarith [ht.1, ht.2]) ht.2)⟩).hasDerivWithinAt)
    (hf'c.mono (uIcc_subset_Icc h0T ht)).intervalIntegrable
  rw [hFTC, h0, inner_zero_right, sub_zero]

/-- The pull-back `τ ↦ Y τ ∘ Φ_τ` of a continuous curve in `L²` is continuous: composition with the
flow is an isometry and strongly continuous. -/
theorem continuousOn_flowCompL2_neg {Y : ℝ → LiteralC3L2} {I : Set ℝ} (hY : ContinuousOn Y I) :
    ContinuousOn (fun τ ↦ flowCompL2 h P angularSpeed axialSpeed tau (-τ) (Y τ)) I := by
  intro t₀ ht₀
  have h1 : Tendsto (fun τ ↦ flowCompL2 h P angularSpeed axialSpeed tau (-τ) (Y t₀)) (𝓝[I] t₀)
      (𝓝 (flowCompL2 h P angularSpeed axialSpeed tau (-t₀) (Y t₀))) :=
    (((continuous_flowCompL2_apply h P angularSpeed axialSpeed tau (Y t₀)).comp
      continuous_neg).tendsto t₀).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun τ ↦ flowCompL2 h P angularSpeed axialSpeed tau (-τ) (Y τ - Y t₀))
      (𝓝[I] t₀) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_flowCompL2_apply]
    exact tendsto_iff_norm_sub_tendsto_zero.1 (hY t₀ ht₀)
  have h3 := h2.add h1
  rw [zero_add] at h3
  exact h3.congr fun τ ↦ by rw [map_sub, sub_add_cancel]

/-- **The characteristic identity in `L²`** (uniqueness paragraph of the proof of
`cor:ideal-growth`): a weak solution `W` on `[−T, T]` with `W 0 = 0` satisfies
`W t ∘ Φ_t = ∫₀ᵗ ((W s·∇)u) ∘ Φ_s ds` in `L²(T³; ℂ³)`, for every `t ∈ [−T, T]`. -/
theorem IsIdealWeakSolution.flowCompL2_neg_eq_intervalIntegral (htau : 0 ≤ tau) {T : ℝ}
    {W : ℝ → LiteralC3L2} (hW : IsIdealWeakSolution 𝐮 T W) (h0 : W 0 = 0) {t : ℝ}
    (ht : t ∈ Icc (-T) T) :
    flowCompL2 h P angularSpeed axialSpeed tau (-t) (W t) =
      ∫ s in 0..t, flowCompL2 h P angularSpeed axialSpeed tau (-s) (literalStretchL2 𝐮 (W s)) := by
  have h0T : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have hint : IntervalIntegrable (fun s ↦ flowCompL2 h P angularSpeed axialSpeed tau (-s)
      (literalStretchL2 𝐮 (W s))) volume 0 t :=
    ((continuousOn_flowCompL2_neg h P angularSpeed axialSpeed tau
      ((literalStretchL2 𝐮).continuous.comp_continuousOn hW.continuousOn)).mono
        (uIcc_subset_Icc h0T ht)).intervalIntegrable
  -- the two sides agree against the dense set of test fields
  refine ext_inner_left ℂ fun θ ↦ ?_
  refine congrFun (Continuous.ext_on dense_idealTestFieldL2 (continuous_id.inner continuous_const)
    (continuous_id.inner continuous_const) ?_) θ
  rintro _ ⟨ψ, hψ, hψL, rfl⟩
  have hcomm := (innerSL ℂ (hψL.toLp ψ)).intervalIntegral_comp_comm hint
  simp only [innerSL_apply_apply] at hcomm
  show inner ℂ (hψL.toLp ψ) _ = inner ℂ (hψL.toLp ψ) _
  rw [← hcomm, ← inner_flowCompL2,
    inner_flowCompL2_eq_intervalIntegral h P angularSpeed axialSpeed tau htau hW h0 hψ hψL ht]
  simp_rw [inner_flowCompL2]

/-- The flow is jointly continuous in the time and the point. -/
theorem continuous_uncurry_literalFlow (htau : 0 ≤ tau) :
    Continuous fun z : ℝ × Torus 3 ↦ literalFlow h P angularSpeed axialSpeed tau z.1 z.2 := by
  refine continuous_prod_of_continuous_lipschitzWith (fun z : ℝ × Torus 3 ↦
    literalFlow h P angularSpeed axialSpeed tau z.1 z.2)
    (Real.toNNReal (flowTimeSpeedBound h P angularSpeed axialSpeed tau))
    (fun t ↦ (lipschitzWith_literalFlow h P angularSpeed axialSpeed tau htau t).continuous)
    fun x ↦ LipschitzWith.of_dist_le_mul fun t s ↦ ?_
  rw [Real.coe_toNNReal _ (flowTimeSpeedBound_nonneg h P angularSpeed axialSpeed tau),
    Real.dist_eq]
  exact dist_literalFlow_le h P angularSpeed axialSpeed tau s t x

/-- **The characteristic identity** (uniqueness paragraph of the proof of `cor:ideal-growth`;
Ambrosio–Crippa, Proposition 2.3).  Let `W` be a weak solution on `[−T, T]` with `W 0 = 0` and `w`
a jointly measurable representative of it.  Then for every `t ∈ [−T, T]` and almost every `a`,

```
  w(t, Φ_t(a)) = ∫₀ᵗ (∇u)(Φ_s(a)) w(s, Φ_s(a)) ds .
``` -/
theorem IsIdealWeakSolution.ae_eq_intervalIntegral_literalFlow (htau : 0 ≤ tau) {T : ℝ}
    {W : ℝ → LiteralC3L2} (hW : IsIdealWeakSolution 𝐮 T W) (h0 : W 0 = 0)
    {w : ℝ → Torus 3 → C3} (hw : Measurable (Function.uncurry w))
    (hwW : ∀ s ∈ Icc (-T) T, w s =ᵐ[volume] W s) {t : ℝ} (ht : t ∈ Icc (-T) T) :
    ∀ᵐ a : Torus 3, w t (literalFlow h P angularSpeed axialSpeed tau t a) =
      ∫ s in 0..t, r3Complexify
        (literalFDeriv 𝐮 (literalFlow h P angularSpeed axialSpeed tau s a))
          (w s (literalFlow h P angularSpeed axialSpeed tau s a)) := by
  set Φ := literalFlow h P angularSpeed axialSpeed tau
  have h0T : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have hsub : uIcc 0 t ⊆ Icc (-T) T := uIcc_subset_Icc h0T ht
  have hq := fun s ↦ quasiMeasurePreserving_literalFlow h P angularSpeed axialSpeed tau s
  have hΦ : Measurable fun z : ℝ × Torus 3 ↦ Φ z.1 z.2 :=
    (continuous_uncurry_literalFlow h P angularSpeed axialSpeed tau htau).measurable
  -- the integrand is jointly measurable and represents the integrand of the `L²` identity
  have hf : Measurable (Function.uncurry fun (s : ℝ) (a : Torus 3) ↦
      r3Complexify (literalFDeriv 𝐮 (Φ s a)) (w s (Φ s a))) := by
    have happ : Continuous fun p : (C3 →L[ℂ] C3) × C3 ↦ p.1 p.2 :=
      continuous_fst.clm_apply continuous_snd
    exact happ.measurable.comp ((continuous_r3Complexify.measurable.comp
      ((measurable_literalFDeriv_literalVelocity h P angularSpeed axialSpeed tau).comp hΦ)).prodMk
        (hw.comp (measurable_fst.prodMk hΦ)))
  have hfF : ∀ s ∈ uIcc 0 t, (fun a ↦ r3Complexify (literalFDeriv 𝐮 (Φ s a)) (w s (Φ s a)))
      =ᵐ[volume] flowCompL2 h P angularSpeed axialSpeed tau (-s) (literalStretchL2 𝐮 (W s)) := by
    intro s hs
    filter_upwards [flowCompL2_neg_coe_ae h P angularSpeed axialSpeed tau s
        (literalStretchL2 𝐮 (W s)),
      (hq s).ae (literalStretchL2_coe_ae h P angularSpeed axialSpeed tau htau (W s)),
      (hq s).ae (hwW s (hsub hs))] with a h1 h2 h3
    rw [h1, h2, literalStretch, h3]
  have hF : ContinuousOn (fun s ↦ flowCompL2 h P angularSpeed axialSpeed tau (-s)
      (literalStretchL2 𝐮 (W s))) (uIcc 0 t) :=
    (continuousOn_flowCompL2_neg h P angularSpeed axialSpeed tau
      ((literalStretchL2 𝐮).continuous.comp_continuousOn hW.continuousOn)).mono hsub
  have hcoe := intervalIntegral_literalC3L2_coe_ae hF hf hfF
  rw [← IsIdealWeakSolution.flowCompL2_neg_eq_intervalIntegral h P angularSpeed axialSpeed tau
    htau hW h0 ht] at hcoe
  filter_upwards [hcoe, flowCompL2_neg_coe_ae h P angularSpeed axialSpeed tau t (W t),
    (hq t).ae (hwW t ht)] with a h1 h2 h3
  rw [h3, ← h2, h1]

/-- **The characteristic identity, with the representative supplied**: a weak solution `W` on
`[−T, T]` with `W 0 = 0` has a jointly measurable representative `w`, equal to `W s` almost
everywhere for every `s ∈ [−T, T]`, and `w(t, Φ_t(a)) = ∫₀ᵗ (∇u)(Φ_s(a)) w(s, Φ_s(a)) ds` for every
`t ∈ [−T, T]` and almost every `a`. -/
theorem IsIdealWeakSolution.exists_characteristic_identity (htau : 0 ≤ tau) {T : ℝ} (hT : 0 ≤ T)
    {W : ℝ → LiteralC3L2} (hW : IsIdealWeakSolution 𝐮 T W) (h0 : W 0 = 0) :
    ∃ w : ℝ → Torus 3 → C3, Measurable (Function.uncurry w) ∧
      (∀ s ∈ Icc (-T) T, w s =ᵐ[volume] W s) ∧
      ∀ t ∈ Icc (-T) T, ∀ᵐ a : Torus 3, w t (literalFlow h P angularSpeed axialSpeed tau t a) =
        ∫ s in 0..t, r3Complexify
          (literalFDeriv 𝐮 (literalFlow h P angularSpeed axialSpeed tau s a))
            (w s (literalFlow h P angularSpeed axialSpeed tau s a)) := by
  obtain ⟨w, hw, hwW⟩ := exists_measurable_uncurry_of_continuousOn (by linarith) hW.continuousOn
  exact ⟨w, hw, hwW, fun t ht ↦ IsIdealWeakSolution.ae_eq_intervalIntegral_literalFlow h P
    angularSpeed axialSpeed tau htau hW h0 hw hwW ht⟩

end ScaleFamily.TorusCellPlacement

end

end FastDynamo
