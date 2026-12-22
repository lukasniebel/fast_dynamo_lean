module

public import FastDynamo.Dynamics.Ideal.CauchyOperator

/-!
# Composition with the flow as an operator on `L²(T³; ℂ³)`

`flowCompL2 … t B = B ∘ Φ_{-t}`, the measure-preserving substitution in the Cauchy transport
`𝒯₀(t)B = DΦ_t(Φ_{-t} ·) B(Φ_{-t} ·)`.  At the time `-t` it carries out the change of variables
`x = Φ_t(a)` in the proof of `cor:ideal-growth`
(`FastDynamo/Dynamics/Ideal/StrongContinuity.lean`,
`FastDynamo/Dynamics/Ideal/CharacteristicIdentity.lean`).

## Contents

* `dist_literalFlow_le` — `‖Φ_t - Φ_s‖_∞ ≤ C |t - s|`, the descent of the plane estimates of
  `FastDynamo/Dynamics/Flow/PlaneFlowLipschitz.lean`.
* `flowCompL2`, `flowCompL2_coe_ae`, `norm_flowCompL2_apply` — the operator, its representative and
  the isometry, because the flow preserves the volume.
* `continuous_flowCompL2_apply` — `t ↦ B ∘ Φ_{-t}` is continuous in `L²` for every `B`: this holds
  for continuous data, by `dist_literalFlow_le` and uniform continuity on the compact torus, and
  continuous data are dense in `L²` (`ContinuousMap.toLp_denseRange`).
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ScaleFamily.TorusCellPlacement

variable {p : LocalSeedParameters} {r : ScaleRatios p}
variable (h : PonomarenkoSmoothingWidth)
variable (P : TorusCellPlacement (r := r) (1 + (h : ℝ)))
variable (angularSpeed axialSpeed tau : ℝ)

/-! ## The flow is Lipschitz in the time, uniformly in the point -/

/-- **The uniform speed of the literal flow**: the larger of the transverse and the axial plane
speed bounds of `FastDynamo/Dynamics/Flow/PlaneFlow.lean`.  No hypothesis on `tau` enters: neither
plane bound has one. -/
def flowTimeSpeedBound : ℝ :=
  max (planeTransverseSpeedBound h P angularSpeed) (planeAxialSpeedBound h P axialSpeed tau)

/-- The transverse plane speed bound is at most the uniform flow speed bound. -/
theorem planeTransverseSpeedBound_le_flowTimeSpeedBound :
    planeTransverseSpeedBound h P angularSpeed ≤
      flowTimeSpeedBound h P angularSpeed axialSpeed tau := by
  rw [flowTimeSpeedBound]
  exact le_max_left _ _

/-- The axial plane speed bound is at most the uniform flow speed bound. -/
theorem planeAxialSpeedBound_le_flowTimeSpeedBound :
    planeAxialSpeedBound h P axialSpeed tau ≤
      flowTimeSpeedBound h P angularSpeed axialSpeed tau := by
  rw [flowTimeSpeedBound]
  exact le_max_right _ _

/-- The uniform flow speed bound is nonnegative. -/
theorem flowTimeSpeedBound_nonneg :
    0 ≤ flowTimeSpeedBound h P angularSpeed axialSpeed tau :=
  le_trans (planeTransverseSpeedBound_nonneg h P angularSpeed)
    (planeTransverseSpeedBound_le_flowTimeSpeedBound h P angularSpeed axialSpeed tau)

/-- The transverse torus flow is Lipschitz in the time, uniformly in the point: the descent of
`dist_planePeriodizedTransverseFlow_le` through the `1`-Lipschitz quotient map
`transverseTorusPoint`. -/
theorem dist_torusTransverseFlow_le (s t : ℝ) (y : TransverseTorus) :
    dist (torusTransverseFlow h P angularSpeed t y) (torusTransverseFlow h P angularSpeed s y) ≤
      planeTransverseSpeedBound h P angularSpeed * |t - s| := by
  obtain ⟨x, rfl⟩ := transverseTorusPoint_surjective y
  rw [torusTransverseFlow_transverseTorusPoint, torusTransverseFlow_transverseTorusPoint]
  refine le_trans ?_ (dist_planePeriodizedTransverseFlow_le h P angularSpeed s t x)
  simpa using lipschitzWith_transverseTorusPoint.dist_le_mul
    (planePeriodizedTransverseFlow h P angularSpeed t x)
    (planePeriodizedTransverseFlow h P angularSpeed s x)

/-- The axial torus shear is Lipschitz in the time, uniformly in the point: the descent of
`abs_planePeriodizedAxialShift_sub_le`. -/
theorem abs_torusAxialShift_sub_le (s t : ℝ) (y : TransverseTorus) :
    |torusAxialShift h P axialSpeed tau t y - torusAxialShift h P axialSpeed tau s y| ≤
      planeAxialSpeedBound h P axialSpeed tau * |t - s| := by
  obtain ⟨x, rfl⟩ := transverseTorusPoint_surjective y
  rw [torusAxialShift_transverseTorusPoint, torusAxialShift_transverseTorusPoint]
  exact abs_planePeriodizedAxialShift_sub_le h P axialSpeed tau s t x

/-- **The literal flow is Lipschitz in the time, uniformly in the point**
(`‖Φ_t - Φ_s‖_∞ ≤ C |t - s|`, cf. the bound `‖Φ_t - id‖_∞ ≤ ‖u‖_∞ |t|` of
the strong-continuity paragraph of the proof of `cor:ideal-growth`).  The transverse coordinates
inherit the plane estimate through the `1`-Lipschitz quotient map, and the axial coordinate
through translation invariance of the circle distance and the `1`-Lipschitz coercion
`ℝ → UnitAddCircle`; the supremum metric of `Torus 3` therefore costs nothing beyond the
maximum of the two plane constants. -/
theorem dist_literalFlow_le (s t : ℝ) (x : Torus 3) :
    dist (literalFlow h P angularSpeed axialSpeed tau t x)
        (literalFlow h P angularSpeed axialSpeed tau s x) ≤
      flowTimeSpeedBound h P angularSpeed axialSpeed tau * |t - s| := by
  have hK : 0 ≤ flowTimeSpeedBound h P angularSpeed axialSpeed tau :=
    flowTimeSpeedBound_nonneg h P angularSpeed axialSpeed tau
  refine (dist_pi_le_iff (mul_nonneg hK (abs_nonneg _))).2 fun j ↦ ?_
  refine Fin.lastCases ?_ ?_ j
  · rw [literalFlow_apply_last, literalFlow_apply_last, dist_add_left]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (planeAxialSpeedBound_le_flowTimeSpeedBound h P angularSpeed axialSpeed tau)
      (abs_nonneg (t - s)))
    refine le_trans (by
      simpa using lipschitzWith_unitAddCircle_coe.dist_le_mul
        (torusAxialShift h P axialSpeed tau t fun i : Fin 2 ↦ x i.castSucc)
        (torusAxialShift h P axialSpeed tau s fun i : Fin 2 ↦ x i.castSucc)) ?_
    rw [Real.dist_eq]
    exact abs_torusAxialShift_sub_le h P axialSpeed tau s t _
  · intro i
    rw [literalFlow_apply_castSucc, literalFlow_apply_castSucc]
    refine le_trans (dist_le_pi_dist _ _ i) ?_
    refine le_trans (dist_torusTransverseFlow_le h P angularSpeed s t _) ?_
    exact mul_le_mul_of_nonneg_right
      (planeTransverseSpeedBound_le_flowTimeSpeedBound h P angularSpeed axialSpeed tau)
      (abs_nonneg (t - s))

/-! ## The flow as a bundled continuous map, and its continuity in the time -/

/-- The literal flow at time `t` as a bundled continuous self-map of `Torus 3`. -/
def literalFlowCM (t : ℝ) : C(Torus 3, Torus 3) :=
  ⟨literalFlow h P angularSpeed axialSpeed tau t,
    continuous_literalFlow h P angularSpeed axialSpeed tau t⟩

/-- The bundled continuous map acts as the flow. -/
@[simp]
theorem literalFlowCM_apply (t : ℝ) (x : Torus 3) :
    literalFlowCM h P angularSpeed axialSpeed tau t x =
      literalFlow h P angularSpeed axialSpeed tau t x := rfl

/-- **Precomposition with the backward flow is continuous in the time on continuous data.**  The
supremum distance of `g ∘ Φ_{-t}` and `g ∘ Φ_{-t₀}` is controlled by the modulus of uniform
continuity of `g` on the compact torus evaluated at `C |t - t₀|`. -/
theorem continuous_comp_literalFlowCM (g : C(Torus 3, C3)) :
    Continuous fun t : ℝ ↦ g.comp (literalFlowCM h P angularSpeed axialSpeed tau (-t)) := by
  have hK : 0 ≤ flowTimeSpeedBound h P angularSpeed axialSpeed tau :=
    flowTimeSpeedBound_nonneg h P angularSpeed axialSpeed tau
  have hK1 : 0 < flowTimeSpeedBound h P angularSpeed axialSpeed tau + 1 := by linarith
  refine Metric.continuous_iff.2 fun t₀ ε hε ↦ ?_
  obtain ⟨delta, hdelta, hgd⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous g.continuous) (ε / 2) (by positivity)
  refine ⟨delta / (flowTimeSpeedBound h P angularSpeed axialSpeed tau + 1), by positivity,
    fun t ht ↦ ?_⟩
  have hstep : dist (g.comp (literalFlowCM h P angularSpeed axialSpeed tau (-t)))
      (g.comp (literalFlowCM h P angularSpeed axialSpeed tau (-t₀))) ≤ ε / 2 := by
    refine (ContinuousMap.dist_le (by positivity)).2 fun x ↦ ?_
    refine le_of_lt (hgd ?_)
    have hb := dist_literalFlow_le h P angularSpeed axialSpeed tau (-t₀) (-t) x
    have habs : |(-t) - -t₀| = dist t t₀ := by
      rw [Real.dist_eq, show (-t) - -t₀ = -(t - t₀) by ring, abs_neg]
    rw [habs] at hb
    refine lt_of_le_of_lt hb ?_
    calc flowTimeSpeedBound h P angularSpeed axialSpeed tau * dist t t₀
        ≤ (flowTimeSpeedBound h P angularSpeed axialSpeed tau + 1) * dist t t₀ := by
          have := dist_nonneg (x := t) (y := t₀)
          nlinarith
      _ < (flowTimeSpeedBound h P angularSpeed axialSpeed tau + 1) *
            (delta / (flowTimeSpeedBound h P angularSpeed axialSpeed tau + 1)) :=
          by exact mul_lt_mul_of_pos_left ht hK1
      _ = delta := by field_simp
  linarith

/-! ## Composition with the backward flow as an operator on `L²` -/

/-- **Composition with the backward flow** `B ↦ B ∘ Φ_{-t}`, the second factor of the Cauchy
transport `idealTransport … t`.  It is an isometry of `L²(T³; ℂ³)` because the flow preserves the
volume. -/
def flowCompL2 (t : ℝ) : LiteralC3L2 →L[ℂ] LiteralC3L2 :=
  (Lp.compMeasurePreservingₗᵢ ℂ (literalFlow h P angularSpeed axialSpeed tau (-t))
    (measurePreserving_literalFlow h P angularSpeed axialSpeed tau (-t))).toContinuousLinearMap

/-- The almost everywhere representative of the substitution. -/
theorem flowCompL2_coe_ae (t : ℝ) (B : LiteralC3L2) :
    (flowCompL2 h P angularSpeed axialSpeed tau t B : Torus 3 → C3) =ᵐ[volume]
      fun x ↦ (B : Torus 3 → C3) (literalFlow h P angularSpeed axialSpeed tau (-t) x) :=
  coeFn_compMeasurePreservingCLM
    (measurePreserving_literalFlow h P angularSpeed axialSpeed tau (-t)) B

/-- The almost everywhere representative of the substitution at a negated time, with the double
negation already removed. -/
theorem flowCompL2_neg_coe_ae (t : ℝ) (B : LiteralC3L2) :
    (flowCompL2 h P angularSpeed axialSpeed tau (-t) B : Torus 3 → C3) =ᵐ[volume]
      fun x ↦ (B : Torus 3 → C3) (literalFlow h P angularSpeed axialSpeed tau t x) := by
  have hrep := flowCompL2_coe_ae h P angularSpeed axialSpeed tau (-t) B
  rw [neg_neg] at hrep
  exact hrep

/-- The substitution is an isometry. -/
theorem norm_flowCompL2_apply (t : ℝ) (B : LiteralC3L2) :
    ‖flowCompL2 h P angularSpeed axialSpeed tau t B‖ = ‖B‖ :=
  norm_compMeasurePreservingCLM
    (measurePreserving_literalFlow h P angularSpeed axialSpeed tau (-t)) B

/-- On a continuous datum the substitution is precomposition of continuous maps. -/
theorem flowCompL2_toLp (t : ℝ) (g : C(Torus 3, C3)) :
    flowCompL2 h P angularSpeed axialSpeed tau t
        (ContinuousMap.toLp 2 (volume : Measure (Torus 3)) ℂ g) =
      ContinuousMap.toLp 2 (volume : Measure (Torus 3)) ℂ
        (g.comp (literalFlowCM h P angularSpeed axialSpeed tau (-t))) := by
  refine Lp.ext ?_
  have h1 := flowCompL2_coe_ae h P angularSpeed axialSpeed tau t
    (ContinuousMap.toLp 2 (volume : Measure (Torus 3)) ℂ g)
  have h2 := (quasiMeasurePreserving_literalFlow h P angularSpeed axialSpeed tau (-t)).ae
    (ContinuousMap.coeFn_toLp (E := C3) (p := 2) (volume : Measure (Torus 3)) (𝕜 := ℂ) g)
  have h3 := ContinuousMap.coeFn_toLp (E := C3) (p := 2) (volume : Measure (Torus 3)) (𝕜 := ℂ)
    (g.comp (literalFlowCM h P angularSpeed axialSpeed tau (-t)))
  filter_upwards [h1, h2, h3] with x hx hx2 hx3
  rw [hx, hx2, hx3]
  rfl

/-- **The substitution is strongly continuous.**  Continuous data are dense in `L²`
(`ContinuousMap.toLp_denseRange`), on them the orbit is continuous by
`continuous_comp_literalFlowCM`, and the approximation is uniform in the time because every
`flowCompL2 … t` is an isometry; a uniform limit of continuous functions is continuous. -/
theorem continuous_flowCompL2_apply (B : LiteralC3L2) :
    Continuous fun t : ℝ ↦ flowCompL2 h P angularSpeed axialSpeed tau t B := by
  refine continuous_of_uniform_approx_of_continuous ?_
  intro u hu
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨g, hg⟩ := Metric.denseRange_iff.1
    (ContinuousMap.toLp_denseRange C3 (volume : Measure (Torus 3)) ℂ (by simp)) B ε hε
  refine ⟨fun t : ℝ ↦ flowCompL2 h P angularSpeed axialSpeed tau t
    (ContinuousMap.toLp 2 (volume : Measure (Torus 3)) ℂ g), ?_, fun t ↦ hsub ?_⟩
  · have heq : (fun t : ℝ ↦ flowCompL2 h P angularSpeed axialSpeed tau t
        (ContinuousMap.toLp 2 (volume : Measure (Torus 3)) ℂ g)) =
        fun t : ℝ ↦ ContinuousMap.toLp 2 (volume : Measure (Torus 3)) ℂ
          (g.comp (literalFlowCM h P angularSpeed axialSpeed tau (-t))) := by
      funext t
      exact flowCompL2_toLp h P angularSpeed axialSpeed tau t g
    rw [heq]
    exact (ContinuousMap.toLp (E := C3) 2 (volume : Measure (Torus 3)) ℂ).continuous.comp
      (continuous_comp_literalFlowCM h P angularSpeed axialSpeed tau g)
  · rw [dist_eq_norm, ← ContinuousLinearMap.map_sub,
      norm_flowCompL2_apply h P angularSpeed axialSpeed tau t, ← dist_eq_norm]
    exact hg

end ScaleFamily.TorusCellPlacement

end

end FastDynamo
