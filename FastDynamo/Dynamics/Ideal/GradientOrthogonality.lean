module

public import FastDynamo.Analysis.LiteralThreeTorusGradient
public import FastDynamo.Dynamics.ParticleFlow

/-!
# Gradients are orthogonal to the solenoidal subspace of `L²(T³;ℂ³)`

The proof of `cor:ideal-growth` shows that the Cauchy formula preserves the divergence constraint
by testing the transported field against `∇ψ`, `ψ ∈ C^∞(T³)`, and moving the flow onto `ψ`; the
composite `ψ ∘ Φ_t` is only Lipschitz, and "the distributional divergence identity extends to such
test functions by density".  This module proves that extension: for every `B` in
`literalSolenoidalSubspace` and every function `w` on `T³` whose periodic lift is Lipschitz and
differentiable at every point,

```
  ∫_{T³} ∑_{i<3} conj(∂ᵢ w(x)) B(x)ᵢ dx = 0.
```

In this library `L²_σ(T³)` is `productSolenoidalSubspace.map toLiteralC3L2`
(`FastDynamo/Dynamics/Assembly/MainGrowthRate.lean`), and `productSolenoidalSubspace` is the
intersection of the kernels of the Fourier functionals `productSolenoidalFunctional n k`
(`FastDynamo/Dynamics/Assembly/SolenoidalSubspace.lean`), i.e. the divergence identity is imposed
for the characters.  The steps are:

1. **Transport of the constraint.**  The isometric transport `toLiteralC3L2` carries the split
   monomial `productMonomialL2 n k` to the three-torus character of frequency `Fin.snoc n k`
   and commutes with taking a vector component, so the vanishing of
   `productSolenoidalFunctional` reads on the literal torus as
   `∑_{i<3} 2πi mᵢ ⟪e_m, Bᵢ⟫ = 0` for every frequency `m : Fin 3 → ℤ`
   (`sum_inner_flatTorus3FourierBasis_eq_zero`).
2. **Density.**  The Fourier partial sums of `w` are smooth, and their gradients converge to `∇w`
   in `L²` (`hasSum_torusGradientL2`, `FastDynamo/Analysis/LiteralThreeTorusGradient.lean`); by 1
   the gradient of each partial sum is orthogonal to `B`, and the identity passes to the limit
   (`sum_inner_torusGradientL2_literalCoordL2_eq_zero`).

## Contents

* `literalCoordL2`, the component of a vector field on `Torus 3` as a scalar `L²` class, and its
  compatibility with the transport from the product model.
* `productCoeffCLM_eq_inner_flatTorus3FourierBasis`, the dictionary of step 1, and
  `sum_inner_flatTorus3FourierBasis_eq_zero`, the transported solenoidality constraint.
* `sum_inner_torusGradientL2_literalCoordL2_eq_zero`, the density argument.
* **`inner_gradient_eq_zero_of_lipschitzWith`** — the orthogonality for Lipschitz, everywhere
  differentiable lifts, and `inner_gradient_eq_zero_of_mem_literalSolenoidalSubspace` for `C¹`
  lifts.
* `torusGradient_eq_fderiv_of_lift`, which computes `torusGradient` from an explicit lift.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open MeasureTheory Filter
open scoped NNReal Topology

/-! ## Components of a vector field on the literal three-torus -/

/-- The `i`-th scalar component of a complex vector field on the literal three-torus, as an `L²`
class.  This is the literal-model companion of `productCoordL2`. -/
def literalCoordL2 (i : Fin 3) : LiteralC3L2 →L[ℂ] FlatTorus3ScalarL2 :=
  (EuclideanSpace.proj i).compLpL 2 (volume : Measure (Torus 3))

/-- The component class is represented by the component of a representative. -/
theorem literalCoordL2_coe_ae (i : Fin 3) (B : LiteralC3L2) :
    (literalCoordL2 i B : Torus 3 → ℂ) =ᵐ[(volume : Measure (Torus 3))]
      fun x ↦ (B : Torus 3 → C3) x i :=
  (EuclideanSpace.proj (𝕜 := ℂ) i).coeFn_compLpL B

/-- Taking a component commutes with the isometric transport to the literal three-torus. -/
theorem productScalarL2ToFlat_productCoordL2 (i : Fin 3) (V : ProductC3L2) :
    productScalarL2ToFlat (productCoordL2 i V) = literalCoordL2 i (toLiteralC3L2 V) := by
  apply Lp.ext
  have h1 : (productScalarL2ToFlat (productCoordL2 i V) : Torus 3 → ℂ)
      =ᵐ[(volume : Measure (Torus 3))]
        fun x ↦ (productCoordL2 i V : ProductTorus3 → ℂ) (productToLiteral.symm x) :=
    Lp.coeFn_compMeasurePreserving (productCoordL2 i V)
      (measurePreserving_productToLiteral.symm productToLiteral)
  have h2 : ((productCoordL2 i V : ProductScalarL2) : ProductTorus3 → ℂ)
      =ᵐ[productMeasure] fun y ↦ (V : ProductTorus3 → C3) y i :=
    (EuclideanSpace.proj (𝕜 := ℂ) i).coeFn_compLpL V
  have h3 := (measurePreserving_productToLiteral.symm
    productToLiteral).quasiMeasurePreserving.ae h2
  filter_upwards [h1, h3, literalCoordL2_coe_ae i (toLiteralC3L2 V), toLiteralC3L2_coe_ae V]
    with x hx1 hx3 hx4 hx5
  rw [hx1, hx3, hx4, hx5, productToLiteral_symm_apply]

/-! ## The solenoidality constraint, read on the literal three-torus -/

/-- **Dictionary for the Fourier constraint.**  A product-model Fourier coefficient of a field is
the pairing of the transported field's component with the three-torus character of the
corresponding flat frequency. -/
theorem productCoeffCLM_eq_inner_flatTorus3FourierBasis (i : Fin 3) (m : Fin 3 → ℤ)
    (V : ProductC3L2) :
    productCoeffCLM (fun j : Fin 2 ↦ m j.castSucc) (m (Fin.last 2)) i V =
      inner ℂ (flatTorus3FourierBasis m) (literalCoordL2 i (toLiteralC3L2 V)) := by
  have hsnoc : Fin.snoc (fun j : Fin 2 ↦ m j.castSucc) (m (Fin.last 2)) = m :=
    Fin.snoc_init_self m
  rw [show productCoeffCLM (fun j : Fin 2 ↦ m j.castSucc) (m (Fin.last 2)) i V =
      inner ℂ (productMonomialL2 (fun j : Fin 2 ↦ m j.castSucc) (m (Fin.last 2)))
        (productCoordL2 i V) from rfl,
    ← productScalarL2ToFlat.inner_map_map, productScalarL2ToFlat_productMonomial,
    productScalarL2ToFlat_productCoordL2, hsnoc]

/-- **The solenoidality constraint on the literal three-torus.**  A field of
`literalSolenoidalSubspace` satisfies, at every flat frequency `m`, the single scalar constraint
`∑_{i<3} 2πi mᵢ ⟪e_m, Bᵢ⟫ = 0`. -/
theorem sum_inner_flatTorus3FourierBasis_eq_zero {B : LiteralC3L2}
    (hB : B ∈ literalSolenoidalSubspace) (m : Fin 3 → ℤ) :
    (∑ i : Fin 3, 2 * Real.pi * Complex.I * (m i : ℂ) *
      inner ℂ (flatTorus3FourierBasis m) (literalCoordL2 i B)) = 0 := by
  obtain ⟨V, hV, hVB⟩ := hB
  have hVB' : toLiteralC3L2 V = B := hVB
  have hfun : productSolenoidalFunctional (fun j : Fin 2 ↦ m j.castSucc) (m (Fin.last 2)) V = 0 :=
    (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hV _) _
  rw [productSolenoidalFunctional_apply] at hfun
  simp only [productCoeffCLM_eq_inner_flatTorus3FourierBasis, hVB'] at hfun
  rw [← hfun]
  simp [Fin.sum_univ_two, Fin.sum_univ_three]

/-! ## The orthogonality, by density -/

/-- **The density argument.**  The gradient of a function `w` with a Lipschitz, everywhere
differentiable lift is orthogonal to every field of `literalSolenoidalSubspace`, in the
componentwise `L²` pairing: this holds for the Fourier partial sums of `w`, whose gradients
converge to `∇w` in `L²`. -/
theorem sum_inner_torusGradientL2_literalCoordL2_eq_zero {B : LiteralC3L2}
    (hB : B ∈ literalSolenoidalSubspace) {w : Torus 3 → ℂ} {K : ℝ≥0}
    (hd : Differentiable ℝ (torusLift w)) (hw : LipschitzWith K (torusLift w)) :
    (∑ i : Fin 3, inner ℂ (torusGradientL2 hw i) (literalCoordL2 i B)) = 0 := by
  set c : (Fin 3 → ℤ) → ℂ := fun m ↦
    inner ℂ (flatTorus3FourierBasis m) (torusTestL2 hd.continuous)
  -- the gradients of the partial sums converge
  have hlim : Tendsto (fun F : Finset (Fin 3 → ℤ) ↦ ∑ i : Fin 3,
      inner ℂ (∑ m ∈ F, (2 * Real.pi * Complex.I * (m i : ℂ) * c m) • flatTorus3FourierBasis m)
        (literalCoordL2 i B)) atTop
      (𝓝 (∑ i : Fin 3, inner ℂ (torusGradientL2 hw i) (literalCoordL2 i B))) :=
    tendsto_finsetSum _ fun i _ ↦ (hasSum_torusGradientL2 hd hw i).inner tendsto_const_nhds
  -- they are orthogonal to `B`, by the constraint at every character
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun F ↦ ?_)
  simp only [sum_inner, inner_smul_left]
  rw [Finset.sum_comm]
  refine (Finset.sum_eq_zero fun m _ ↦ ?_).symm
  have hfact : ∀ i : Fin 3, (starRingEnd ℂ) (2 * Real.pi * Complex.I * (m i : ℂ) * c m) *
      inner ℂ (flatTorus3FourierBasis m) (literalCoordL2 i B) =
      -(starRingEnd ℂ) (c m) * (2 * Real.pi * Complex.I * (m i : ℂ) *
        inner ℂ (flatTorus3FourierBasis m) (literalCoordL2 i B)) := fun i ↦ by
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
    ring
  simp only [hfact]
  rw [← Finset.mul_sum, sum_inner_flatTorus3FourierBasis_eq_zero hB m, mul_zero]

/-- **The distributional divergence identity for Lipschitz test functions** (proof of
`cor:ideal-growth`: "the distributional divergence identity extends to such test functions by
density"): the gradient of a function on `Torus 3` with a Lipschitz, everywhere differentiable
lift is orthogonal to `literalSolenoidalSubspace`. -/
theorem inner_gradient_eq_zero_of_lipschitzWith {B : LiteralC3L2}
    (hB : B ∈ literalSolenoidalSubspace) {w : Torus 3 → ℂ} {K : ℝ≥0}
    (hd : Differentiable ℝ (torusLift w)) (hw : LipschitzWith K (torusLift w)) :
    (∫ x : Torus 3, ∑ i : Fin 3,
      (starRingEnd ℂ) (torusGradient w x i) * ((B : Torus 3 → C3) x i)) = 0 := by
  have hae : ∀ i : Fin 3, (fun x ↦ inner ℂ ((torusGradientL2 hw i : Torus 3 → ℂ) x)
      ((literalCoordL2 i B : Torus 3 → ℂ) x)) =ᵐ[volume]
      fun x ↦ (starRingEnd ℂ) (torusGradient w x i) * ((B : Torus 3 → C3) x i) := fun i ↦ by
    filter_upwards [torusGradientL2_coe_ae hw i, literalCoordL2_coe_ae i B] with x h1 h2
    rw [RCLike.inner_apply', h1, h2]
  have hInt : ∀ i : Fin 3, Integrable
      (fun x : Torus 3 ↦ (starRingEnd ℂ) (torusGradient w x i) * ((B : Torus 3 → C3) x i))
      (volume : Measure (Torus 3)) := fun i ↦
    (L2.integrable_inner (𝕜 := ℂ) (torusGradientL2 hw i) (literalCoordL2 i B)).congr (hae i)
  rw [integral_finsetSum _ fun i _ ↦ hInt i,
    ← sum_inner_torusGradientL2_literalCoordL2_eq_zero hB hd hw]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [L2.inner_def]
  exact integral_congr_ae (hae i).symm

/-- **The distributional divergence identity for `C¹` test functions**: the gradient of a function
on the literal three-torus with a `C¹` periodic lift annihilates `literalSolenoidalSubspace`.

The test function is presented, as the paper presents maps of the torus in the proof of
`cor:ideal-growth`, by a periodic lift: `hlift` says that `W` is a lift of `w`, and `hW` that
this lift is `C¹`.  The gradient is `torusGradient` of
`FastDynamo/Analysis/LiteralThreeTorusGradient.lean`, computed from `W` by
`torusGradient_eq_fderiv_of_lift`. -/
theorem inner_gradient_eq_zero_of_mem_literalSolenoidalSubspace {B : LiteralC3L2}
    (hB : B ∈ literalSolenoidalSubspace) {w : Torus 3 → ℂ} {W : R3 → ℂ}
    (hlift : ∀ a : R3, w (literalTorusPoint a) = W a) (hW : ContDiff ℝ 1 W) :
    (∫ x : Torus 3, ∑ i : Fin 3,
      (starRingEnd ℂ) (torusGradient w x i) * ((B : Torus 3 → C3) x i)) = 0 := by
  have hw : ContDiff ℝ 1 (torusLift w) := by
    rw [show torusLift w = W from funext hlift]
    exact hW
  obtain ⟨K, hK⟩ := exists_lipschitzWith_torusLift hw
  exact inner_gradient_eq_zero_of_lipschitzWith hB (hw.differentiable one_ne_zero) hK

/-- **How to compute the gradient from a lift.**  If `W` is a periodic lift of `w`, the torus
gradient of `w` at the class of `a` is the directional derivative of `W` at `a`. -/
theorem torusGradient_eq_fderiv_of_lift {w : Torus 3 → ℂ} {W : R3 → ℂ}
    (hlift : ∀ a : R3, w (literalTorusPoint a) = W a) (a : R3) (i : Fin 3) :
    torusGradient w (literalTorusPoint a) i = fderiv ℝ W a (EuclideanSpace.single i 1) := by
  rw [torusGradient_literalTorusPoint, show torusLift w = W from funext hlift]

end

end FastDynamo
