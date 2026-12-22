/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Dynamics.Flow.VariationalEquation
public import FastDynamo.Dynamics.Ideal.FlowComposition
public import FastDynamo.Dynamics.Ideal.LipschitzTestFields
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Strong continuity of the ideal Cauchy transport group

The `strongly_continuous` clause of `IsIdealInductionGroup`
(`FastDynamo/Dynamics/ParticleFlow.lean`) asks that `t ↦ 𝒯₀(t)B` be continuous in `L²` for every
datum `B`.  The proof is the one of the paper (the strong-continuity paragraph of the proof of
`cor:ideal-growth`).

1. **The flow near the time zero.**  The flow equation gives `‖Φ_t - id‖_∞ ≤ ‖u‖_∞ |t|`
   (`norm_literalFlowLift_sub_le`), and the variational equation `eq:flow-variational-equation`
   with Grönwall's inequality gives `‖DΦ_t - id‖_∞ ≤ e^{L|t|} - 1`, `L = ‖∇u‖_∞`
   (`norm_flowFDeriv_sub_id_le`).
2. **Smooth fields.**  The Cauchy formula and the change of variables `x = Φ_t(a)` give
   `‖𝒯₀(t)B - B‖₂² = ∫ |DΦ_t(a)B(a) - B(Φ_t(a))|² da` (`sq_norm_idealTransport_sub`).  For a smooth
   `B` the integrand is at most `(‖B‖_∞ (e^{L|t|} - 1) + Lip(B) ‖u‖_∞ |t|)²` by 1, and the
   right-hand side tends to zero with `t` (`norm_idealTransport_toLp_sub_le`,
   `tendsto_idealTransport_toLp_zero`).
3. **Density.**  Smooth fields are dense in `L²` (`dense_idealTestFieldL2`), and the operators
   `𝒯₀(t)`, `|t| ≤ 1`, are uniformly bounded, so `𝒯₀(t)B → B` for every `B ∈ L²`
   (`tendsto_idealTransport_zero`).
4. **The group law** `𝒯₀(t) = 𝒯₀(t - t₀) 𝒯₀(t₀)` gives the continuity at every time `t₀`
   (`strongly_continuous_idealTransport`), which is the delivered clause.

The final statement is on the whole of `LiteralC3L2`; the restriction to
`literalSolenoidalSubspace` is performed by the assembly module, the corestriction of a
continuous map being continuous.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ScaleFamily.TorusCellPlacement

open FullVelocityConcrete

variable {p : LocalSeedParameters} {r : ScaleRatios p}
variable (h : PonomarenkoSmoothingWidth)
variable (P : TorusCellPlacement (r := r) (1 + (h : ℝ)))
variable (angularSpeed axialSpeed tau : ℝ)

/-! ## The flow near the time zero -/

/-- **`‖Φ_t - id‖_∞ ≤ ‖u‖_∞ |t|`**, read on the periodic lift: the flow equation and the mean value
inequality. -/
theorem norm_literalFlowLift_sub_le {U : ℝ}
    (hU : ∀ x, ‖literalVelocity
      (parameterizedFullGlobalRealTorusSource h P angularSpeed axialSpeed tau) x‖ ≤ U)
    (t : ℝ) (a : R3) :
    ‖literalFlowLift h P angularSpeed axialSpeed tau t a - a‖ ≤ U * |t| := by
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ ↦ literalFlowLift h P angularSpeed axialSpeed tau s a)
    (fun s _ ↦ (hasDerivAt_literalFlowLift h P angularSpeed axialSpeed tau s a).hasDerivWithinAt)
    (fun s _ ↦ hU _) (mem_univ 0) (mem_univ t)
  simpa only [literalFlowLift_zero, sub_zero, Real.norm_eq_abs] using this

/-- **`‖DΦ_t - id‖_∞ ≤ e^{L|t|} - 1`**, `L = ‖∇u‖_∞`: Grönwall's inequality for the variational
equation `eq:flow-variational-equation`, forward and backward in time. -/
theorem norm_flowFDeriv_sub_id_le (htau : 0 ≤ tau) {L : ℝ}
    (hL : ∀ x, ‖literalFDeriv (literalVelocity
      (parameterizedFullGlobalRealTorusSource h P angularSpeed axialSpeed tau)) x‖ ≤ L)
    (t : ℝ) (x : Torus 3) :
    ‖flowFDeriv h P angularSpeed axialSpeed tau t x - ContinuousLinearMap.id ℝ R3‖ ≤
      Real.exp (L * |t|) - 1 := by
  set A : Torus 3 → (R3 →L[ℝ] R3) := literalFDeriv (literalVelocity
    (parameterizedFullGlobalRealTorusSource h P angularSpeed axialSpeed tau))
  set Φ := literalFlow h P angularSpeed axialSpeed tau
  set D : ℝ → (R3 →L[ℝ] R3) := fun s ↦ flowFDeriv h P angularSpeed axialSpeed tau s x with hD
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hD0 : D 0 = ContinuousLinearMap.id ℝ R3 := by
    rw [hD]
    exact congrFun (fullFlowData h P angularSpeed axialSpeed tau).flowFDeriv_zero x
  -- the estimate for the solution read at `s ↦ D (σ s)`, `σ = ± 1`
  have key : ∀ σ : ℝ, |σ| = 1 → ∀ T : ℝ, 0 ≤ T →
      ‖D (σ * T) - ContinuousLinearMap.id ℝ R3‖ ≤ Real.exp (L * T) - 1 := by
    intro σ hσ T hT
    have hderiv : ∀ s : ℝ, HasDerivAt (fun s ↦ D (σ * s) - ContinuousLinearMap.id ℝ R3)
        (σ • (A (Φ (σ * s) x)).comp (D (σ * s))) s := fun s ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ σ * s) σ s := by
        simpa using (hasDerivAt_id s).const_mul σ
      exact ((hasDerivAt_flowFDeriv h P angularSpeed axialSpeed tau htau (σ * s) x).scomp s
        hlin).sub_const _
    have hbound : ∀ s ∈ Ico 0 T, ‖σ • (A (Φ (σ * s) x)).comp (D (σ * s))‖ ≤
        L * ‖D (σ * s) - ContinuousLinearMap.id ℝ R3‖ + L := fun s _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, hσ, one_mul]
      have hDs : ‖D (σ * s)‖ ≤ ‖D (σ * s) - ContinuousLinearMap.id ℝ R3‖ + 1 := by
        have := norm_add_le (D (σ * s) - ContinuousLinearMap.id ℝ R3) (ContinuousLinearMap.id ℝ R3)
        rw [sub_add_cancel] at this
        exact this.trans (add_le_add_right ContinuousLinearMap.norm_id_le _)
      calc _ ≤ ‖A (Φ (σ * s) x)‖ * ‖D (σ * s)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ L * (‖D (σ * s) - ContinuousLinearMap.id ℝ R3‖ + 1) :=
          mul_le_mul (hL _) hDs (norm_nonneg _) hL0
        _ = _ := by ring
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0)
      (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hderiv s).hasDerivWithinAt) (by simp [hD0]) hbound T ⟨hT, le_rfl⟩
    refine hgr.trans_eq ?_
    rcases hL0.eq_or_lt with h0 | h0
    · simp [← h0, gronwallBound_K0]
    · simp [gronwallBound_of_K_ne_0 h0.ne', div_self h0.ne']
  rcases le_total 0 t with ht | ht
  · simpa [abs_of_nonneg ht] using key 1 (by simp) t ht
  · simpa [abs_of_nonpos ht] using key (-1) (by simp) (-t) (by linarith)

/-- The complexified form of `norm_flowFDeriv_sub_id_le`. -/
theorem norm_flowFDerivC_sub_id_le (htau : 0 ≤ tau) {L : ℝ}
    (hL : ∀ x, ‖literalFDeriv (literalVelocity
      (parameterizedFullGlobalRealTorusSource h P angularSpeed axialSpeed tau)) x‖ ≤ L)
    (t : ℝ) (x : Torus 3) :
    ‖flowFDerivC h P angularSpeed axialSpeed tau t x - ContinuousLinearMap.id ℂ C3‖ ≤
      Real.exp (L * |t|) - 1 := by
  rw [flowFDerivC_eq, ← r3Complexify_id, ← r3Complexify_sub]
  exact (opNorm_r3Complexify_le _).trans
    (norm_flowFDeriv_sub_id_le h P angularSpeed axialSpeed tau htau hL t x)

/-! ## Smooth fields -/

/-- **`‖𝒯₀(t)B - B‖₂² = ∫ |DΦ_t(a)B(a) - B(Φ_t(a))|² da`** (the strong-continuity paragraph of the
proof of `cor:ideal-growth`): the Cauchy formula and the preservation of the measure under
`x = Φ_t(a)`, for every `B ∈ L²`. -/
theorem sq_norm_idealTransport_sub (htau : 0 ≤ tau) (t : ℝ) (B : LiteralC3L2) :
    ‖idealTransport h P angularSpeed axialSpeed tau t B - B‖ ^ 2 =
      ∫ a : Torus 3, ‖flowFDerivC h P angularSpeed axialSpeed tau t a ((B : Torus 3 → C3) a) -
        (B : Torus 3 → C3) (literalFlow h P angularSpeed axialSpeed tau t a)‖ ^ 2 := by
  rw [← norm_flowCompL2_apply h P angularSpeed axialSpeed tau (-t), sq_norm_literalC3L2_eq_integral]
  refine integral_congr_ae ?_
  have hq := quasiMeasurePreserving_literalFlow h P angularSpeed axialSpeed tau t
  filter_upwards [flowCompL2_neg_coe_ae h P angularSpeed axialSpeed tau t
      (idealTransport h P angularSpeed axialSpeed tau t B - B),
    hq.ae (Lp.coeFn_sub (idealTransport h P angularSpeed axialSpeed tau t B) B),
    hq.ae (idealTransport_coe_ae h P angularSpeed axialSpeed tau htau t B)] with a h1 h2 h3
  rw [h1, h2, Pi.sub_apply, h3, idealSymbol_eq, literalFlow_neg_literalFlow]

/-- **The quantitative estimate for smooth fields**: with `U ≥ ‖u‖_∞`, `L ≥ ‖∇u‖_∞`, `M ≥ ‖φ‖_∞`
and a Lipschitz constant `K` of the lift of `φ`,

```
  ‖𝒯₀(t)φ - φ‖₂ ≤ (e^{L|t|} - 1) M + K U |t| .
``` -/
theorem norm_idealTransport_toLp_sub_le (htau : 0 ≤ tau) {U L M : ℝ} {K : ℝ≥0}
    (hU : ∀ x, ‖literalVelocity
      (parameterizedFullGlobalRealTorusSource h P angularSpeed axialSpeed tau) x‖ ≤ U)
    (hL : ∀ x, ‖literalFDeriv (literalVelocity
      (parameterizedFullGlobalRealTorusSource h P angularSpeed axialSpeed tau)) x‖ ≤ L)
    {φ : Torus 3 → C3} (hφ : MemLp φ 2 volume) (hM : ∀ x, ‖φ x‖ ≤ M)
    (hK : LipschitzWith K fun a : R3 ↦ φ (literalTorusPoint a)) (t : ℝ) :
    ‖idealTransport h P angularSpeed axialSpeed tau t (hφ.toLp φ) - hφ.toLp φ‖ ≤
      (Real.exp (L * |t|) - 1) * M + K * (U * |t|) := by
  set R := (Real.exp (L * |t|) - 1) * M + K * (U * |t|)
  have hDid := norm_flowFDerivC_sub_id_le h P angularSpeed axialSpeed tau htau hL t
  have hE0 : 0 ≤ Real.exp (L * |t|) - 1 := (norm_nonneg _).trans (hDid 0)
  have hR : 0 ≤ R := add_nonneg (mul_nonneg hE0 ((norm_nonneg _).trans (hM 0)))
    (mul_nonneg K.2 (mul_nonneg ((norm_nonneg _).trans (hU 0)) (abs_nonneg t)))
  -- the pointwise bound of the integrand
  have hpt : ∀ a : Torus 3, ‖flowFDerivC h P angularSpeed axialSpeed tau t a (φ a) -
      φ (literalFlow h P angularSpeed axialSpeed tau t a)‖ ≤ R := by
    intro a
    have h1 : ‖(flowFDerivC h P angularSpeed axialSpeed tau t a - ContinuousLinearMap.id ℂ C3)
        (φ a)‖ ≤ (Real.exp (L * |t|) - 1) * M :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hDid a) (hM a) (norm_nonneg _) hE0)
    have h2 : ‖φ a - φ (literalFlow h P angularSpeed axialSpeed tau t a)‖ ≤ K * (U * |t|) := by
      obtain ⟨b, rfl⟩ := literalTorusPoint_surjective a
      rw [← literalTorusPoint_literalFlowLift, norm_sub_rev]
      exact (hK.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left
        (norm_literalFlowLift_sub_le h P angularSpeed axialSpeed tau hU t b) K.2)
    have e : flowFDerivC h P angularSpeed axialSpeed tau t a (φ a) -
        φ (literalFlow h P angularSpeed axialSpeed tau t a) =
        (flowFDerivC h P angularSpeed axialSpeed tau t a - ContinuousLinearMap.id ℂ C3) (φ a) +
          (φ a - φ (literalFlow h P angularSpeed axialSpeed tau t a)) := by
      rw [_root_.sub_apply, ContinuousLinearMap.id_apply]
      abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  refine le_of_sq_le_sq ?_ hR
  rw [sq_norm_idealTransport_sub h P angularSpeed axialSpeed tau htau]
  have hle : ∀ᵐ a : Torus 3, ‖flowFDerivC h P angularSpeed axialSpeed tau t a
      ((hφ.toLp φ : Torus 3 → C3) a) - (hφ.toLp φ : Torus 3 → C3)
        (literalFlow h P angularSpeed axialSpeed tau t a)‖ ^ 2 ≤ R ^ 2 := by
    filter_upwards [hφ.coeFn_toLp,
      (quasiMeasurePreserving_literalFlow h P angularSpeed axialSpeed tau t).ae hφ.coeFn_toLp]
      with a h1 h2
    rw [h1, h2]
    exact pow_le_pow_left₀ (norm_nonneg _) (hpt a) 2
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) (integrable_const _)
    hle).trans_eq ?_
  have hvol : (volume : Measure (Torus 3)) univ = 1 := by
    rw [volume_pi, Measure.pi_univ]
    simp
  simp [Measure.real, hvol]

/-- **`𝒯₀(t)φ → φ` in `L²` as `t → 0`, for smooth `φ`.** -/
theorem tendsto_idealTransport_toLp_zero (htau : 0 ≤ tau) {φ : Torus 3 → C3}
    (hφt : IsIdealTestField φ) (hφ : MemLp φ 2 volume) :
    Tendsto (fun t : ℝ ↦ idealTransport h P angularSpeed axialSpeed tau t (hφ.toLp φ)) (𝓝 (0 : ℝ))
      (𝓝 (hφ.toLp φ)) := by
  obtain ⟨U, hU⟩ := exists_norm_le_of_continuous_lift
    (differentiable_literalVelocity_lift h P angularSpeed axialSpeed tau htau).continuous
  obtain ⟨M, hM⟩ := exists_norm_le_of_continuous_lift hφt.continuous
  obtain ⟨K, hK⟩ := hφt.exists_lipschitzWith
  set L := globalVelocityLipschitzBound h P angularSpeed axialSpeed tau
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (norm_idealTransport_toLp_sub_le h P angularSpeed
    axialSpeed tau htau hU
    (norm_literalFDeriv_literalVelocity_le h P angularSpeed axialSpeed tau htau) hφ hM hK) ?_
  have hc : Continuous fun t : ℝ ↦ (Real.exp (L * |t|) - 1) * M + K * (U * |t|) := by fun_prop
  simpa using hc.tendsto 0

/-! ## Strong continuity -/

/-- **Strong continuity at the origin**: `𝒯₀(t)B → B` in `L²` as `t → 0` (the strong-continuity
paragraph of the proof of `cor:ideal-growth`), from smooth fields by density and the bound of
`𝒯₀(t)` near the time zero. -/
theorem tendsto_idealTransport_zero (htau : 0 ≤ tau) (B : LiteralC3L2) :
    Tendsto (fun t : ℝ ↦ idealTransport h P angularSpeed axialSpeed tau t B) (𝓝 (0 : ℝ))
      (𝓝 B) := by
  set C := flowDerivativeBound h P angularSpeed axialSpeed tau 1
  have hC0 : 0 ≤ C := flowDerivativeBound_nonneg h P angularSpeed axialSpeed tau htau 1
  -- the operator bound near zero
  have hop : ∀ t : ℝ, |t| ≤ 1 → ∀ X : LiteralC3L2,
      ‖idealTransport h P angularSpeed axialSpeed tau t X‖ ≤ C * ‖X‖ := fun t ht X ↦ by
    refine (norm_idealTransport_apply_le h P angularSpeed axialSpeed tau htau t X).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    show _ ≤ flowDerivativeBound h P angularSpeed axialSpeed tau 1
    rw [flowDerivativeBound_eq, flowDerivativeBound_eq, abs_one]
    have := mul_le_mul_of_nonneg_right ht
      (flowLipschitzSlope_nonneg h P angularSpeed axialSpeed tau htau)
    linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_, hB', φ, hφt, hφ, rfl⟩ :=
    Metric.dense_iff.1 dense_idealTestFieldL2 B (ε / (C + 2)) (by positivity)
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hB'
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_idealTransport_toLp_zero h P angularSpeed
      axialSpeed tau htau hφt hφ) (ε / (C + 2)) (by positivity),
    Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t h1 h2
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h2
  rw [dist_eq_norm] at h1 ⊢
  have e : idealTransport h P angularSpeed axialSpeed tau t B - B =
      idealTransport h P angularSpeed axialSpeed tau t (B - hφ.toLp φ) +
        (idealTransport h P angularSpeed axialSpeed tau t (hφ.toLp φ) - hφ.toLp φ) -
          (B - hφ.toLp φ) := by
    rw [map_sub]
    abel
  rw [e]
  calc _ ≤ ‖idealTransport h P angularSpeed axialSpeed tau t (B - hφ.toLp φ)‖ +
          ‖idealTransport h P angularSpeed axialSpeed tau t (hφ.toLp φ) - hφ.toLp φ‖ +
            ‖B - hφ.toLp φ‖ := (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < C * (ε / (C + 2)) + ε / (C + 2) + ε / (C + 2) := by
        have := (hop t h2 (B - hφ.toLp φ)).trans (mul_le_mul_of_nonneg_left hB'.le hC0)
        linarith
    _ = ε := by field_simp; ring

/-- **The `strongly_continuous` clause of `IsIdealInductionGroup`, on the whole of
`LiteralC3L2`** (the strong-continuity paragraph of the proof of `cor:ideal-growth`).
Continuity at a general time follows from continuity at the origin and the group law
`𝒯₀(t) = 𝒯₀(t - t₀) 𝒯₀(t₀)`. -/
theorem strongly_continuous_idealTransport (htau : 0 ≤ tau) (B : LiteralC3L2) :
    Continuous fun t : ℝ ↦ idealTransport h P angularSpeed axialSpeed tau t B := by
  refine continuous_iff_continuousAt.2 fun t₀ ↦ ?_
  have hzero := tendsto_idealTransport_zero h P angularSpeed axialSpeed tau htau
    (idealTransport h P angularSpeed axialSpeed tau t₀ B)
  have hshift : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝 t₀) (𝓝 (0 : ℝ)) := by
    have hc : Continuous fun t : ℝ ↦ t - t₀ := continuous_id.sub continuous_const
    simpa using hc.tendsto t₀
  have hcomp := hzero.comp hshift
  refine hcomp.congr fun t ↦ ?_
  show idealTransport h P angularSpeed axialSpeed tau (t - t₀)
      (idealTransport h P angularSpeed axialSpeed tau t₀ B) =
    idealTransport h P angularSpeed axialSpeed tau t B
  rw [← ContinuousLinearMap.comp_apply,
    ← idealTransport_add h P angularSpeed axialSpeed tau htau (t - t₀) t₀, sub_add_cancel]

end ScaleFamily.TorusCellPlacement

end

end FastDynamo
