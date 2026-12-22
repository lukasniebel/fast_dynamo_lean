/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Dynamics.Ideal.GradientOrthogonality
public import FastDynamo.Dynamics.Ideal.CauchyOperator

/-!
# The Cauchy transport preserves the divergence constraint

This module proves that the Cauchy transport `𝒯₀(t)` maps `L²_σ(T³)` into itself (the paragraph
"The formula preserves the divergence constraint" of the proof of `cor:ideal-growth`) and packages
its consequence, the ideal induction group acting on `L²_σ(T³)`.

The proof is the paper's.  For a test function `ψ`,

```
  ∫_{T³} 𝒯₀(t)B · ∇ψ dx = ∫_{T³} DΦ_t(a) B(a) · ∇ψ(Φ_t a) da
                        = ∫_{T³} B(a) · ∇(ψ ∘ Φ_t)(a) da = 0:
```

the first equality is the Cauchy formula and the change of variables `x = Φ_t(a)`, the second the
chain rule (`torusGradient_comp_apply`), and the last one holds because `ψ ∘ Φ_t` is Lipschitz and
the divergence identity of `B ∈ L²_σ` extends to such functions by density
(`inner_gradient_eq_zero_of_lipschitzWith`,
`FastDynamo/Dynamics/Ideal/GradientOrthogonality.lean`).  The lift of `Φ_t` is differentiable at
every point (`hasFDerivAt_literalFlowLift`), so the chain rule holds everywhere.  The pairings are
written with the complex conjugate of `∇ψ`, i.e. for `ψ̄` in place of the paper's `ψ`.

## Contents

* `torusGradient_comp_apply` — the chain rule for `ψ ∘ Φ`.
* `inner_flatTorus3FourierBasis_literalCoordL2`, `integrable_conj_mFourier_mul_literalCoord`,
  `productSolenoidalFunctional_eq_sum_inner`, `productSolenoidalFunctional_eq_sum_inner_snoc`,
  `mem_literalSolenoidalSubspace_of_sum_inner_eq_zero` — the Fourier criterion for membership of
  `L²_σ`, the converse of `sum_inner_flatTorus3FourierBasis_eq_zero`.
* **`mem_literalSolenoidalSubspace_iff_forall_integral_gradient_eq_zero`** — `L²_σ(T³)` is the
  space of the paper: the fields with vanishing distributional divergence, tested against
  `ψ ∈ C^∞(T³)`.
* `integral_gradient_eq_of_cauchy_formula`, `mem_literalSolenoidalSubspace_of_cauchy_formula` —
  the displayed computation, for a measure-preserving self-map with a Lipschitz, everywhere
  differentiable lift.
* `integral_gradient_idealTransport_eq`, **`idealTransport_mem_literalSolenoidalSubspace`** — the
  computation for the flow, and the invariance of `L²_σ`.
* **`idealGroup`**, `idealGroup_coe`, `idealGroup_zero`, `idealGroup_add`,
  `norm_idealGroup_apply_le`, `norm_le_mul_norm_idealGroup` — the group on `L²_σ`.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open MeasureTheory
open scoped NNReal

/-! ## The chain rule for a test function composed with a self-map of the torus -/

/-- **The chain rule on the torus**: if `Φ` has the periodic lift `L` with derivative `D x` at
every representative of `x`, then `∂ⱼ(ψ ∘ Φ)(x) = ∑ₖ (D x)ₖⱼ ∂ₖψ(Φ x)`. -/
theorem torusGradient_comp_apply {Φ : Torus 3 → Torus 3} {L : R3 → R3}
    {D : Torus 3 → (R3 →L[ℝ] R3)} (hL : IsLiteralTorusLift Φ L)
    (hD : ∀ a : R3, HasFDerivAt L (D (literalTorusPoint a)) a) {ψ : Torus 3 → ℂ}
    (hψ : Differentiable ℝ (torusLift ψ)) (x : Torus 3) (j : Fin 3) :
    torusGradient (fun y ↦ ψ (Φ y)) x j =
      ∑ k : Fin 3, ((D x (EuclideanSpace.single j (1 : ℝ)) k : ℝ) : ℂ) *
        torusGradient ψ (Φ x) k := by
  obtain ⟨a, rfl⟩ := literalTorusPoint_surjective x
  have hlift : torusLift (fun y ↦ ψ (Φ y)) = torusLift ψ ∘ L := by
    funext b
    simp only [torusLift, Function.comp_apply, hL b]
  set v : R3 := D (literalTorusPoint a) (EuclideanSpace.single j (1 : ℝ))
  have hv : v = ∑ k : Fin 3, v k • EuclideanSpace.single k (1 : ℝ) := by
    refine PiLp.ext fun i ↦ ?_
    simp [Pi.single_apply, Finset.sum_ite_eq]
  rw [torusGradient_literalTorusPoint, hlift, ((hψ (L a)).hasFDerivAt.comp a (hD a)).fderiv,
    ContinuousLinearMap.comp_apply, hL a]
  show fderiv ℝ (torusLift ψ) (L a) v = _
  conv_lhs => rw [hv, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, torusGradient_literalTorusPoint, Complex.real_smul]

/-! ## Criteria for membership of the literal solenoidal subspace -/

/-- Pairing the `m`-th character with the `i`-th component of a vector field is integration of
that component against the conjugate character. -/
theorem inner_flatTorus3FourierBasis_literalCoordL2 (m : Fin 3 → ℤ) (i : Fin 3)
    (C : LiteralC3L2) :
    inner ℂ (flatTorus3FourierBasis m) (literalCoordL2 i C) =
      ∫ x : Torus 3, (starRingEnd ℂ) (UnitAddTorus.mFourier m x) * (C : Torus 3 → C3) x i := by
  rw [inner_flatTorus3FourierBasis]
  refine integral_congr_ae ?_
  filter_upwards [literalCoordL2_coe_ae i C] with x hx
  rw [hx]

/-- A component of an `L²` vector field, tested against a character, is integrable: the torus
volume is finite and the character is bounded. -/
theorem integrable_conj_mFourier_mul_literalCoord (m : Fin 3 → ℤ) (i : Fin 3) (C : LiteralC3L2) :
    Integrable (fun x : Torus 3 ↦ (starRingEnd ℂ) (UnitAddTorus.mFourier m x) *
      (C : Torus 3 → C3) x i) (volume : Measure (Torus 3)) := by
  refine (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (flatTorus3FourierBasis m)
    (literalCoordL2 i C)).congr ?_
  filter_upwards [flatTorus3FourierBasis_coe_ae m, literalCoordL2_coe_ae i C] with x h1 h2
  rw [RCLike.inner_apply', h1, h2]

/-- **The solenoidality functional, read on the literal three-torus.**  This is the identity
behind `sum_inner_flatTorus3FourierBasis_eq_zero`
(`FastDynamo/Dynamics/Ideal/GradientOrthogonality.lean`), isolated so that it can also be run
backwards. -/
theorem productSolenoidalFunctional_eq_sum_inner (m : Fin 3 → ℤ) (V : ProductC3L2) :
    productSolenoidalFunctional (fun j : Fin 2 ↦ m j.castSucc) (m (Fin.last 2)) V =
      ∑ i : Fin 3, 2 * Real.pi * Complex.I * (m i : ℂ) *
        inner ℂ (flatTorus3FourierBasis m) (literalCoordL2 i (toLiteralC3L2 V)) := by
  rw [productSolenoidalFunctional_apply]
  simp only [productCoeffCLM_eq_inner_flatTorus3FourierBasis]
  simp [Fin.sum_univ_two, Fin.sum_univ_three]

/-- The same identity, indexed by a transverse frequency and an axial frequency instead of by a
flat frequency. -/
theorem productSolenoidalFunctional_eq_sum_inner_snoc (n : TransverseFrequency) (k : ℤ)
    (V : ProductC3L2) :
    productSolenoidalFunctional n k V =
      ∑ i : Fin 3, 2 * Real.pi * Complex.I * ((Fin.snoc n k : Fin 3 → ℤ) i : ℂ) *
        inner ℂ (flatTorus3FourierBasis (Fin.snoc n k))
          (literalCoordL2 i (toLiteralC3L2 V)) := by
  have hn : (fun j : Fin 2 ↦ (Fin.snoc n k : Fin 3 → ℤ) j.castSucc) = n := by
    funext j
    simp
  have hk : (Fin.snoc n k : Fin 3 → ℤ) (Fin.last 2) = k := Fin.snoc_last ..
  have hgen := productSolenoidalFunctional_eq_sum_inner (Fin.snoc n k) V
  rw [hn, hk] at hgen
  exact hgen

/-- **The Fourier criterion, in inner-product form.**  A field of `L²(T³;ℂ³)` whose components
satisfy the single scalar constraint `∑_{i<3} 2πi mᵢ ⟪e_m, Cᵢ⟫ = 0` at every flat frequency `m`
lies in `literalSolenoidalSubspace`.  This is the converse of
`sum_inner_flatTorus3FourierBasis_eq_zero`
(`FastDynamo/Dynamics/Ideal/GradientOrthogonality.lean`). -/
theorem mem_literalSolenoidalSubspace_of_sum_inner_eq_zero {C : LiteralC3L2}
    (h : ∀ m : Fin 3 → ℤ, (∑ i : Fin 3, 2 * Real.pi * Complex.I * (m i : ℂ) *
      inner ℂ (flatTorus3FourierBasis m) (literalCoordL2 i C)) = 0) :
    C ∈ literalSolenoidalSubspace := by
  have hmemV : toLiteralC3L2.symm C ∈ productSolenoidalSubspace := by
    rw [productSolenoidalSubspace, Submodule.mem_iInf]
    intro n
    rw [Submodule.mem_iInf]
    intro k
    change productSolenoidalFunctional n k (toLiteralC3L2.symm C) = 0
    rw [productSolenoidalFunctional_eq_sum_inner_snoc n k, toLiteralC3L2.apply_symm_apply]
    exact h (Fin.snoc n k)
  exact ⟨toLiteralC3L2.symm C, hmemV, by simp⟩

/-- A field that is orthogonal to the gradients of the characters is solenoidal. -/
theorem mem_literalSolenoidalSubspace_of_integral_gradient_mFourier_eq_zero {C : LiteralC3L2}
    (h : ∀ m : Fin 3 → ℤ, (∫ x : Torus 3, ∑ i : Fin 3,
      (starRingEnd ℂ) (torusGradient (UnitAddTorus.mFourier m) x i) *
        (C : Torus 3 → C3) x i) = 0) :
    C ∈ literalSolenoidalSubspace := by
  refine mem_literalSolenoidalSubspace_of_sum_inner_eq_zero fun m ↦ ?_
  have hgrad : ∀ (i : Fin 3) (x : Torus 3),
      (starRingEnd ℂ) (torusGradient (UnitAddTorus.mFourier m) x i) * (C : Torus 3 → C3) x i =
        -(2 * Real.pi * Complex.I * (m i : ℂ)) *
          ((starRingEnd ℂ) (UnitAddTorus.mFourier m x) * (C : Torus 3 → C3) x i) := fun i x ↦ by
    rw [torusGradient_mFourier]
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
    ring
  have hm := h m
  simp only [hgrad] at hm
  rw [integral_finsetSum _ fun i _ ↦
    (integrable_conj_mFourier_mul_literalCoord m i C).const_mul _] at hm
  simp only [integral_const_mul, ← inner_flatTorus3FourierBasis_literalCoordL2] at hm
  simpa only [neg_mul, Finset.sum_neg_distrib, neg_eq_zero] using hm

/-- **`L²_σ(T³)` in distributional form.**  `literalSolenoidalSubspace` consists of the fields
`B ∈ L²(T³; ℂ³)` with `∫ ∇ψ̄ · B = 0` for every `ψ ∈ C^∞(T³)`, i.e. `Div B = 0` in the sense of
distributions. -/
theorem mem_literalSolenoidalSubspace_iff_forall_integral_gradient_eq_zero {B : LiteralC3L2} :
    B ∈ literalSolenoidalSubspace ↔
      ∀ ψ : Torus 3 → ℂ, ContDiff ℝ (⊤ : ℕ∞) (torusLift ψ) →
        (∫ x : Torus 3, ∑ i : Fin 3,
          (starRingEnd ℂ) (torusGradient ψ x i) * (B : Torus 3 → C3) x i) = 0 :=
  ⟨fun hB _ hψ ↦ inner_gradient_eq_zero_of_mem_literalSolenoidalSubspace hB (fun _ ↦ rfl)
      (hψ.of_le (by simp)),
    fun h ↦ mem_literalSolenoidalSubspace_of_integral_gradient_mFourier_eq_zero fun m ↦
      h _ (contDiff_torusLift_mFourier m)⟩

/-! ## The transport of the divergence identity -/

/-- **The change of variables and the chain rule** of the divergence-constraint paragraph of the
proof of `cor:ideal-growth`, for a measure-preserving self-map `Φ` with an everywhere
differentiable lift.  If `C(Φ a) = DΦ(a) B(a)` for almost every `a`, then

```
  ∫ C · ∇ψ dx = ∫ DΦ(a)B(a) · ∇ψ(Φ a) da = ∫ B(a) · ∇(ψ ∘ Φ)(a) da .
``` -/
theorem integral_gradient_eq_of_cauchy_formula {Φ : Torus 3 → Torus 3} {L : R3 → R3}
    {D : Torus 3 → (R3 →L[ℝ] R3)} (hL : IsLiteralTorusLift Φ L)
    (hD : ∀ a : R3, HasFDerivAt L (D (literalTorusPoint a)) a)
    (hmp : MeasurePreserving Φ (volume : Measure (Torus 3)) volume)
    (hemb : MeasurableEmbedding Φ) {B C : LiteralC3L2}
    (hcauchy : ∀ᵐ a : Torus 3, ∀ i : Fin 3, (C : Torus 3 → C3) (Φ a) i =
      ∑ j : Fin 3, ((D a (EuclideanSpace.single j (1 : ℝ)) i : ℝ) : ℂ) *
        (B : Torus 3 → C3) a j)
    {ψ : Torus 3 → ℂ} (hψ : Differentiable ℝ (torusLift ψ)) :
    (∫ x : Torus 3, ∑ i : Fin 3,
      (starRingEnd ℂ) (torusGradient ψ x i) * (C : Torus 3 → C3) x i) =
      ∫ a : Torus 3, ∑ j : Fin 3,
        (starRingEnd ℂ) (torusGradient (fun y ↦ ψ (Φ y)) a j) * (B : Torus 3 → C3) a j := by
  rw [← hmp.integral_comp hemb (fun x : Torus 3 ↦ ∑ i : Fin 3,
    (starRingEnd ℂ) (torusGradient ψ x i) * (C : Torus 3 → C3) x i)]
  refine integral_congr_ae ?_
  filter_upwards [hcauchy] with a ha
  simp only [ha, torusGradient_comp_apply hL hD hψ a, map_sum, map_mul, Complex.conj_ofReal,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- **The Cauchy formula preserves the divergence constraint** (the divergence-constraint
paragraph of the proof of `cor:ideal-growth`), for a measure-preserving self-map `Φ` of the torus
with a Lipschitz, everywhere differentiable lift: if `B` is solenoidal and
`C(Φ a) = DΦ(a) B(a)` for almost every `a`, then `C` is solenoidal.  For a test function `ψ` the
composite `ψ ∘ Φ` has a Lipschitz, everywhere differentiable lift, so
`∫ C · ∇ψ = ∫ B · ∇(ψ ∘ Φ) = 0`. -/
theorem mem_literalSolenoidalSubspace_of_cauchy_formula {Φ : Torus 3 → Torus 3} {L : R3 → R3}
    {D : Torus 3 → (R3 →L[ℝ] R3)} {K : ℝ≥0} (hL : IsLiteralTorusLift Φ L)
    (hLlip : LipschitzWith K L) (hD : ∀ a : R3, HasFDerivAt L (D (literalTorusPoint a)) a)
    (hmp : MeasurePreserving Φ (volume : Measure (Torus 3)) volume)
    (hemb : MeasurableEmbedding Φ) {B C : LiteralC3L2} (hB : B ∈ literalSolenoidalSubspace)
    (hcauchy : ∀ᵐ a : Torus 3, ∀ i : Fin 3, (C : Torus 3 → C3) (Φ a) i =
      ∑ j : Fin 3, ((D a (EuclideanSpace.single j (1 : ℝ)) i : ℝ) : ℂ) *
        (B : Torus 3 → C3) a j) :
    C ∈ literalSolenoidalSubspace := by
  rw [mem_literalSolenoidalSubspace_iff_forall_integral_gradient_eq_zero]
  intro ψ hψ
  obtain ⟨M, hM⟩ := exists_lipschitzWith_torusLift (hψ.of_le (by simp))
  have hψd : Differentiable ℝ (torusLift ψ) := hψ.differentiable (by simp)
  have hlift : torusLift (fun y ↦ ψ (Φ y)) = torusLift ψ ∘ L := by
    funext b
    simp only [torusLift, Function.comp_apply, hL b]
  rw [integral_gradient_eq_of_cauchy_formula hL hD hmp hemb hcauchy hψd]
  refine inner_gradient_eq_zero_of_lipschitzWith (K := M * K) hB ?_ ?_
  · rw [hlift]
    exact hψd.comp fun a ↦ (hD a).differentiableAt
  · rw [hlift]
    exact hM.comp hLlip

namespace ScaleFamily.TorusCellPlacement

variable {p : LocalSeedParameters} {r : ScaleRatios p}
variable (h : PonomarenkoSmoothingWidth)
variable (P : TorusCellPlacement (r := r) (1 + (h : ℝ)))
variable (angularSpeed axialSpeed tau : ℝ)

/-- The periodic lift of `Φ_t` is Lipschitz on Euclidean `ℝ³`, with the constant
`flowDerivativeBound … t = 4 (1 + |t| · slope)`. -/
theorem lipschitzWith_literalFlowLift (htau : 0 ≤ tau) (t : ℝ) :
    LipschitzWith (Real.toNNReal (flowDerivativeBound h P angularSpeed axialSpeed tau t))
      (literalFlowLift h P angularSpeed axialSpeed tau t) := by
  refine lipschitzWith_of_nnnorm_fderiv_le (fun a ↦
    (hasFDerivAt_literalFlowLift h P angularSpeed axialSpeed tau t a).differentiableAt) fun a ↦ ?_
  rw [(hasFDerivAt_literalFlowLift h P angularSpeed axialSpeed tau t a).fderiv, ← norm_toNNReal]
  exact Real.toNNReal_le_toNNReal (opNorm_flowFDeriv_le h P angularSpeed axialSpeed tau htau t _)

/-- **`∫ 𝒯₀(t)B · ∇ψ dx = ∫ B · ∇(ψ ∘ Φ_t) da`** for `B ∈ L²(T³; ℂ³)` and `ψ ∈ C^∞(T³)` (the
display of the divergence-constraint paragraph of the proof of `cor:ideal-growth`). -/
theorem integral_gradient_idealTransport_eq (htau : 0 ≤ tau) (t : ℝ) (B : LiteralC3L2)
    {ψ : Torus 3 → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) (torusLift ψ)) :
    (∫ x : Torus 3, ∑ i : Fin 3, (starRingEnd ℂ) (torusGradient ψ x i) *
      (idealTransport h P angularSpeed axialSpeed tau t B : Torus 3 → C3) x i) =
      ∫ a : Torus 3, ∑ j : Fin 3,
        (starRingEnd ℂ) (torusGradient
          (fun y ↦ ψ (literalFlow h P angularSpeed axialSpeed tau t y)) a j) *
            (B : Torus 3 → C3) a j :=
  integral_gradient_eq_of_cauchy_formula
    (isLiteralTorusLift_literalFlow h P angularSpeed axialSpeed tau t)
    (hasFDerivAt_literalFlowLift h P angularSpeed axialSpeed tau t)
    (measurePreserving_literalFlow h P angularSpeed axialSpeed tau t)
    ((fullFlowData h P angularSpeed axialSpeed tau).measurableEmbedding_literalFlow t)
    (idealTransport_cauchy h P angularSpeed axialSpeed tau htau t B)
    (hψ.differentiable (by simp))

/-- **Invariance of `L²_σ(T³)` under the ideal Cauchy transport** (the divergence-constraint
paragraph of the proof of `cor:ideal-growth`): `∫ 𝒯₀(t)B · ∇ψ = ∫ B · ∇(ψ ∘ Φ_t) = 0` for every
`ψ ∈ C^∞(T³)`, the composite `ψ ∘ Φ_t` being Lipschitz. -/
theorem idealTransport_mem_literalSolenoidalSubspace (htau : 0 ≤ tau) (t : ℝ) {B : LiteralC3L2}
    (hB : B ∈ literalSolenoidalSubspace) :
    idealTransport h P angularSpeed axialSpeed tau t B ∈ literalSolenoidalSubspace :=
  mem_literalSolenoidalSubspace_of_cauchy_formula
    (isLiteralTorusLift_literalFlow h P angularSpeed axialSpeed tau t)
    (lipschitzWith_literalFlowLift h P angularSpeed axialSpeed tau htau t)
    (hasFDerivAt_literalFlowLift h P angularSpeed axialSpeed tau t)
    (measurePreserving_literalFlow h P angularSpeed axialSpeed tau t)
    ((fullFlowData h P angularSpeed axialSpeed tau).measurableEmbedding_literalFlow t) hB
    (idealTransport_cauchy h P angularSpeed axialSpeed tau htau t B)

/-! ## The ideal induction group on the solenoidal subspace -/

/-- **The ideal induction group of `cor:ideal-growth`**, as an operator on `L²_σ(T³)`: the
corestriction of `idealTransport … t` to `literalSolenoidalSubspace`, legitimate by
`idealTransport_mem_literalSolenoidalSubspace`, which the tree proves only under `0 ≤ tau`.
Following the convention of `FastDynamo/Conventions.lean` the definition does not take that
hypothesis as an argument but branches on the invariance itself; `idealGroup_eq_codRestrict`
recovers the corestriction from it, and `idealGroup_coe` is the form every consumer uses. -/
def idealGroup (t : ℝ) :
    literalSolenoidalSubspace →L[ℂ] literalSolenoidalSubspace :=
  @dite _ (∀ B ∈ literalSolenoidalSubspace,
      idealTransport h P angularSpeed axialSpeed tau t B ∈ literalSolenoidalSubspace)
    (Classical.propDecidable _)
    (fun hinv ↦ ContinuousLinearMap.codRestrict
      ((idealTransport h P angularSpeed axialSpeed tau t).comp
        (Submodule.subtypeL literalSolenoidalSubspace)) literalSolenoidalSubspace
      fun B ↦ hinv (B : LiteralC3L2) B.2)
    fun _ ↦ 0

/-- Whenever the transport preserves the solenoidal subspace, the group is its corestriction. -/
theorem idealGroup_eq_codRestrict {t : ℝ}
    (hinv : ∀ B ∈ literalSolenoidalSubspace,
      idealTransport h P angularSpeed axialSpeed tau t B ∈ literalSolenoidalSubspace) :
    idealGroup h P angularSpeed axialSpeed tau t =
      ContinuousLinearMap.codRestrict
        ((idealTransport h P angularSpeed axialSpeed tau t).comp
          (Submodule.subtypeL literalSolenoidalSubspace)) literalSolenoidalSubspace
        fun B ↦ hinv (B : LiteralC3L2) B.2 :=
  dite_eq_left hinv

/-- The group acts by the ideal transport. -/
theorem idealGroup_coe (htau : 0 ≤ tau) (t : ℝ) (B : literalSolenoidalSubspace) :
    ((idealGroup h P angularSpeed axialSpeed tau t B : literalSolenoidalSubspace) :
        LiteralC3L2) =
      idealTransport h P angularSpeed axialSpeed tau t (B : LiteralC3L2) := by
  rw [idealGroup_eq_codRestrict h P angularSpeed axialSpeed tau
    (fun _ hB ↦ idealTransport_mem_literalSolenoidalSubspace h P angularSpeed axialSpeed tau htau
      t hB)]
  rfl

/-- The group at time zero is the identity of `L²_σ`. -/
theorem idealGroup_zero (htau : 0 ≤ tau) :
    idealGroup h P angularSpeed axialSpeed tau 0 =
      ContinuousLinearMap.id ℂ literalSolenoidalSubspace := by
  refine ContinuousLinearMap.ext fun B ↦ Subtype.ext ?_
  rw [idealGroup_coe h P angularSpeed axialSpeed tau htau, idealTransport_zero]
  rfl

/-- The group law of the ideal induction group on `L²_σ`. -/
theorem idealGroup_add (htau : 0 ≤ tau) (s t : ℝ) :
    idealGroup h P angularSpeed axialSpeed tau (s + t) =
      (idealGroup h P angularSpeed axialSpeed tau s).comp
        (idealGroup h P angularSpeed axialSpeed tau t) := by
  refine ContinuousLinearMap.ext fun B ↦ Subtype.ext ?_
  rw [idealGroup_coe h P angularSpeed axialSpeed tau htau,
    idealTransport_add h P angularSpeed axialSpeed tau htau s t,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← idealGroup_coe h P angularSpeed axialSpeed tau htau t B,
    ← idealGroup_coe h P angularSpeed axialSpeed tau htau s]

/-- **The per-datum upper bound** of `cor:ideal-growth` (proved in the last step of its
proof), on the solenoidal subspace. -/
theorem norm_idealGroup_apply_le (htau : 0 ≤ tau) (t : ℝ) (B : literalSolenoidalSubspace) :
    ‖idealGroup h P angularSpeed axialSpeed tau t B‖ ≤
      flowDerivativeBound h P angularSpeed axialSpeed tau t * ‖B‖ := by
  rw [← Submodule.norm_coe, ← Submodule.norm_coe (x := B),
    idealGroup_coe h P angularSpeed axialSpeed tau htau]
  exact norm_idealTransport_apply_le h P angularSpeed axialSpeed tau htau t (B : LiteralC3L2)

/-- **The per-datum lower bound** of `cor:ideal-growth` (proved in the last step of its
proof), on the solenoidal subspace.  The constant may be read at `t` instead of `-t` through
`flowDerivativeBound_neg`. -/
theorem norm_le_mul_norm_idealGroup (htau : 0 ≤ tau) (t : ℝ) (B : literalSolenoidalSubspace) :
    ‖B‖ ≤ flowDerivativeBound h P angularSpeed axialSpeed tau (-t) *
      ‖idealGroup h P angularSpeed axialSpeed tau t B‖ := by
  rw [← Submodule.norm_coe (x := B), ← Submodule.norm_coe,
    idealGroup_coe h P angularSpeed axialSpeed tau htau]
  exact norm_le_mul_norm_idealTransport h P angularSpeed axialSpeed tau htau t (B : LiteralC3L2)

end ScaleFamily.TorusCellPlacement

end

end FastDynamo
