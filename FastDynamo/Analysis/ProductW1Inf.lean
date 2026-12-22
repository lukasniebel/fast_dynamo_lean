module

public import FastDynamo.Analysis.InductionDivergence

/-!
# Three-dimensional `W^{1,∞}` velocities on the product torus

The paper's Lemma A.1 (`lem:semigroup-spectral-growth`) is stated for every divergence-free
velocity `u ∈ W^{1,∞}(T³; ℝ³)`.  This module introduces these velocities in the product model
`T² × T` of `T³` and proves the weak Leibniz rule that the operator `B ↦ curl (u × B)` needs.

* `HasProductScalarFlatDerivative l f df`: `df` is the `l`-th weak derivative of `f`, `l : Fin 3`,
  defined through the Fourier coefficients.  For `l = j.castSucc` and `l = Fin.last 2` it is the
  transverse and the axial relation of `WeakLeibniz.lean` and `WeakLeibnizAxial.lean`.
* `hasProductFlatDerivative_scalarMul`: the weak Leibniz rule `∂_l (a f) = (∂_l a) f + a ∂_l f`
  for `a, ∂_l a ∈ L^∞` and `f, ∂_l f ∈ L²`.
* `ProductRealW1Inf`: a real vector field in `L^∞` whose three weak derivatives lie in `L^∞`.
* `IsProductDivergenceFree`: the trace of the weak gradient vanishes.
* `ProductRealW1Inf.ofTransverse`: an axially independent velocity as a `ProductRealW1Inf`, with
  vanishing axial derivative; `isProductDivergenceFree_ofTransverse_iff` compares the two notions of
  divergence-free velocity.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal

/-! ## Weak derivatives in the three directions -/

/-- `df` is the `l`-th weak derivative of `f` on the product torus: at every frequency `m` its
Fourier coefficient is `2πi m_l` times that of `f`. -/
def HasProductScalarFlatDerivative (l : Fin 3) (f df : ProductScalarL2) : Prop :=
  ∀ m : FlatTorus3Frequency,
    productScalarFourierAnalysisFlat df m =
      (2 * Real.pi * Complex.I * (m l : ℂ)) * productScalarFourierAnalysisFlat f m

/-- For a transverse direction the relation is `HasProductScalarFlatTransverseDerivative`. -/
theorem hasProductScalarFlatDerivative_castSucc_iff (j : Fin 2) (f df : ProductScalarL2) :
    HasProductScalarFlatDerivative j.castSucc f df ↔
      HasProductScalarFlatTransverseDerivative j f df :=
  Iff.rfl

/-- For the axial direction the relation is `HasProductScalarFlatAxialDerivative`. -/
theorem hasProductScalarFlatDerivative_last_iff (f df : ProductScalarL2) :
    HasProductScalarFlatDerivative (Fin.last 2) f df ↔ HasProductScalarFlatAxialDerivative f df :=
  Iff.rfl

namespace HasProductScalarFlatDerivative

variable {l : Fin 3} {f g df dg : ProductScalarL2}

/-- The relation read through the continuous coefficient functionals. -/
theorem iff_coeffCLM : HasProductScalarFlatDerivative l f df ↔ ∀ m : FlatTorus3Frequency,
    productFlatScalarCoeffCLM m df =
      (2 * Real.pi * Complex.I * (m l : ℂ)) * productFlatScalarCoeffCLM m f :=
  Iff.rfl

/-- Weak derivatives add. -/
protected theorem add (hf : HasProductScalarFlatDerivative l f df)
    (hg : HasProductScalarFlatDerivative l g dg) :
    HasProductScalarFlatDerivative l (f + g) (df + dg) := by
  rw [iff_coeffCLM] at *
  intro m
  rw [map_add, map_add, hf m, hg m, mul_add]

/-- Weak derivatives subtract. -/
protected theorem sub (hf : HasProductScalarFlatDerivative l f df)
    (hg : HasProductScalarFlatDerivative l g dg) :
    HasProductScalarFlatDerivative l (f - g) (df - dg) := by
  rw [iff_coeffCLM] at *
  intro m
  rw [map_sub, map_sub, hf m, hg m, mul_sub]

/-- Weak derivatives are homogeneous. -/
protected theorem smul (hf : HasProductScalarFlatDerivative l f df) (c : ℂ) :
    HasProductScalarFlatDerivative l (c • f) (c • df) := by
  rw [iff_coeffCLM] at *
  intro m
  rw [map_smul, map_smul, hf m, smul_eq_mul, smul_eq_mul]
  ring

/-- Weak derivatives of finite sums. -/
protected theorem sum {ι : Type*} {F dF : ι → ProductScalarL2} (s : Finset ι)
    (h : ∀ i ∈ s, HasProductScalarFlatDerivative l (F i) (dF i)) :
    HasProductScalarFlatDerivative l (∑ i ∈ s, F i) (∑ i ∈ s, dF i) := by
  rw [iff_coeffCLM]
  intro m
  rw [map_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi ↦ h i hi m

/-- The graph of the weak derivative is closed in `L² × L²`. -/
theorem closed_of_tendsto {ι : Type*} {L : Filter ι} [L.NeBot] {F dF : ι → ProductScalarL2}
    (h : ∀ i, HasProductScalarFlatDerivative l (F i) (dF i)) (hF : Tendsto F L (𝓝 f))
    (hdF : Tendsto dF L (𝓝 df)) : HasProductScalarFlatDerivative l f df := by
  rw [iff_coeffCLM]
  intro m
  refine tendsto_nhds_unique (((productFlatScalarCoeffCLM m).continuous.tendsto df).comp hdF) ?_
  refine ((((productFlatScalarCoeffCLM m).continuous.tendsto f).comp hF).const_mul
    (2 * Real.pi * Complex.I * (m l : ℂ))).congr fun i ↦ (h i m).symm

end HasProductScalarFlatDerivative

/-! ## The weak Leibniz rule -/

/-- Inclusion of the scalar `L^∞` coefficients in `L²`. -/
def productScalarLInfToL2 : ProductScalarLInf →L[ℂ] ProductScalarL2 := linftyToL2 productMeasure

/-- The inclusion `L^∞ → L²` does not change representatives. -/
theorem productScalarLInfToL2_coe_ae (a : ProductScalarLInf) :
    (productScalarLInfToL2 a : ProductTorus3 → ℂ) =ᵐ[productMeasure] a :=
  linftyToL2_coe_ae productMeasure a

/-- The Fourier basis vector at the frequency `m` is the character
`x ↦ e^{2πi (m₀, m₁)·x'} e^{2πi m₂ x₃}`. -/
theorem productScalarFourierBasisFlat_coe_ae (m : FlatTorus3Frequency) :
    (productScalarFourierBasisFlat m : ProductTorus3 → ℂ) =ᵐ[productMeasure]
      fun x ↦ axialCharacter (m (Fin.last 2)) x.2 * UnitAddTorus.mFourier (Fin.init m) x.1 := by
  rw [productScalarFourierBasisFlat_eq_productMonomial]
  have h := scalarAxialLiftL2Fun_ae (m (Fin.last 2)) (transverseMonomialL2 (Fin.init m))
  have h' := (measurePreserving_fst (μ := transverseMeasure) (ν := axialMeasure))
    |>.quasiMeasurePreserving.ae_eq_comp (transverseMonomialL2_coe_ae (Fin.init m))
  filter_upwards [h, h'] with x hx hx'
  exact hx.trans (congrArg (axialCharacter (m (Fin.last 2)) x.2 * ·) hx')

/-- Multiplication by the Fourier basis vector at `n` shifts the Fourier coefficients of a bounded
coefficient by `n`. -/
theorem productScalarFourierAnalysisFlat_scalarMul_basis (a : ProductScalarLInf)
    (n m : FlatTorus3Frequency) :
    productScalarFourierAnalysisFlat (scalarMulProduct a (productScalarFourierBasisFlat n)) m =
      productScalarFourierAnalysisFlat (productScalarLInfToL2 a) (m - n) := by
  rw [← productScalarFourierBasisFlat_repr_apply, ← productScalarFourierBasisFlat_repr_apply,
    HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [productScalarFourierBasisFlat_coe_ae m, productScalarFourierBasisFlat_coe_ae n,
    productScalarFourierBasisFlat_coe_ae (m - n),
    scalarMulProduct_coe_ae a (productScalarFourierBasisFlat n), productScalarLInfToL2_coe_ae a]
    with x hm hn hmn hmul ha
  rw [hm, hmul, hn, hmn, ha]
  have hax : axialCharacter ((m - n) (Fin.last 2)) x.2 =
      axialCharacter (m (Fin.last 2)) x.2 * axialCharacter (-(n (Fin.last 2))) x.2 := by
    rw [Pi.sub_apply, sub_eq_add_neg]
    exact fourier_add
  have htr : UnitAddTorus.mFourier (Fin.init (m - n) : TransverseFrequency) x.1 =
      UnitAddTorus.mFourier (Fin.init m) x.1 * UnitAddTorus.mFourier (-(Fin.init n)) x.1 := by
    rw [show (Fin.init (m - n) : TransverseFrequency) = Fin.init m + -(Fin.init n) from by
      funext j; simp [Fin.init, sub_eq_add_neg]]
    exact UnitAddTorus.mFourier_add
  rw [hax, htr, axialCharacter_neg, UnitAddTorus.mFourier_neg]
  simp only [RCLike.inner_apply, map_mul, RCLike.star_def, Complex.conj_conj]
  ring

/-- **Weak Leibniz rule** on the product torus: if `a` and `∂_l a` are bounded and `f`, `∂_l f`
are square integrable, then `∂_l (a f) = (∂_l a) f + a ∂_l f`.  It holds for the Fourier basis
vectors, for the Fourier partial sums of `f` by linearity, and for `f` because the partial sums
of `f` and of `∂_l f` converge in `L²`. -/
theorem hasProductFlatDerivative_scalarMul {l : Fin 3} {a da : ProductScalarLInf}
    (ha : HasProductScalarFlatDerivative l (productScalarLInfToL2 a) (productScalarLInfToL2 da))
    {f df : ProductScalarL2} (hf : HasProductScalarFlatDerivative l f df) :
    HasProductScalarFlatDerivative l (scalarMulProduct a f)
      (scalarMulProduct da f + scalarMulProduct a df) := by
  have hbasis : ∀ n : FlatTorus3Frequency, HasProductScalarFlatDerivative l
      (scalarMulProduct a (productScalarFourierBasisFlat n))
      (scalarMulProduct da (productScalarFourierBasisFlat n) +
        (2 * Real.pi * Complex.I * (n l : ℂ)) •
          scalarMulProduct a (productScalarFourierBasisFlat n)) := by
    intro n
    rw [HasProductScalarFlatDerivative.iff_coeffCLM]
    intro m
    rw [map_add, map_smul, productFlatScalarCoeffCLM_apply, productFlatScalarCoeffCLM_apply,
      productScalarFourierAnalysisFlat_scalarMul_basis,
      productScalarFourierAnalysisFlat_scalarMul_basis, ha (m - n), smul_eq_mul, Pi.sub_apply]
    push_cast
    ring
  have hsum : ∀ g : ProductScalarL2, Tendsto (fun s : Finset FlatTorus3Frequency ↦
      ∑ m ∈ s, productScalarFourierAnalysisFlat g m • productScalarFourierBasisFlat m)
      (SummationFilter.unconditional FlatTorus3Frequency).filter (𝓝 g) := fun g ↦ by
    simpa only [productFlatTrigPolynomialToL2_fourierPartial] using
      productFlatFourierPartial_tendsto g
  refine HasProductScalarFlatDerivative.closed_of_tendsto (fun s ↦ ?_)
    (((scalarMulProduct a).continuous.tendsto f).comp (hsum f))
    ((((scalarMulProduct da).continuous.tendsto f).comp (hsum f)).add
      (((scalarMulProduct a).continuous.tendsto df).comp (hsum df)))
  simp only [Function.comp_apply, map_sum, ← Finset.sum_add_distrib]
  refine HasProductScalarFlatDerivative.sum s fun m _ ↦ ?_
  convert (hbasis m).smul (productScalarFourierAnalysisFlat f m) using 1
  · rw [map_smul]
  · rw [map_smul, map_smul, hf m, smul_add, smul_smul,
      mul_comm (2 * Real.pi * Complex.I * (m l : ℂ))]

/-! ## The velocities -/

/-- Essentially bounded real vector fields on the product torus. -/
abbrev ProductR3LInf := Lp R3 ∞ productMeasure

/-- The `i`-th coordinate of an essentially bounded real vector field, as a complex scalar
coefficient. -/
def productRealCoordLInf (i : Fin 3) : ProductR3LInf →L[ℝ] ProductScalarLInf :=
  ((productCoordLInf i).restrictScalars ℝ).comp (complexifyR3.compLpL ∞ productMeasure)

/-- The coordinate of a real field is represented by the coordinate of a representative. -/
theorem productRealCoordLInf_coe_ae (i : Fin 3) (v : ProductR3LInf) :
    (productRealCoordLInf i v : ProductTorus3 → ℂ) =ᵐ[productMeasure]
      fun x ↦ ((v x i : ℝ) : ℂ) := by
  have h₁ := complexifyR3.coeFn_compLpL (p := ∞) (μ := productMeasure) v
  have h₂ := (EuclideanSpace.proj (𝕜 := ℂ) i).coeFn_compLpL (p := ∞) (μ := productMeasure)
    (complexifyR3.compLpL ∞ productMeasure v)
  filter_upwards [h₁, h₂] with x hx₁ hx₂
  refine hx₂.trans ?_
  rw [hx₁]
  rfl

/-- **Velocities `u ∈ W^{1,∞}(T³; ℝ³)`** in the product model: a real vector field `u ∈ L^∞`
together with its three weak derivatives `∂_l u ∈ L^∞`, `l : Fin 3`. -/
structure ProductRealW1Inf where
  /-- The velocity field `u`. -/
  value : ProductR3LInf
  /-- The weak derivatives `∂_l u`. -/
  deriv : Fin 3 → ProductR3LInf
  /-- The stored derivatives are the weak derivatives of the coordinates of `u`. -/
  weakDeriv : ∀ l i, HasProductScalarFlatDerivative l
    (productScalarLInfToL2 (productRealCoordLInf i value))
    (productScalarLInfToL2 (productRealCoordLInf i (deriv l)))

/-- The velocity is divergence-free: `∂₀u₀ + ∂₁u₁ + ∂₂u₂ = 0`. -/
def IsProductDivergenceFree (u : ProductRealW1Inf) : Prop :=
  ∑ l, productRealCoordLInf l (u.deriv l) = 0

/-! ## Axially independent velocities -/

/-- Pull an essentially bounded real transverse field back to the product torus. -/
def pullTransverseRealLInf : TransverseR3LInf →L[ℝ] ProductR3LInf :=
  (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst measurePreserving_fst).toContinuousLinearMap

/-- Taking coordinates commutes with the pullback. -/
theorem productRealCoordLInf_pullTransverseRealLInf (i : Fin 3) (v : TransverseR3LInf) :
    productRealCoordLInf i (pullTransverseRealLInf v) =
      pullTransverseScalarLInf (transverseCoordLInf i (complexifyR3LInf v)) := by
  apply Lp.ext
  have h₁ := productRealCoordLInf_coe_ae i (pullTransverseRealLInf v)
  have h₂ : (pullTransverseRealLInf v : ProductTorus3 → R3) =ᵐ[productMeasure] fun x ↦ v x.1 :=
    Lp.coeFn_compMeasurePreserving v
      (measurePreserving_fst (μ := transverseMeasure) (ν := axialMeasure))
  have h₃ := pullTransverseScalarLInf_coe_ae (transverseCoordLInf i (complexifyR3LInf v))
  have h₄ : (transverseCoordLInf i (complexifyR3LInf v) : TransverseTorus → ℂ)
      =ᵐ[transverseMeasure] fun y ↦ ((v y i : ℝ) : ℂ) := by
    have h₅ := complexifyR3.coeFn_compLpL (p := ∞) (μ := transverseMeasure) v
    have h₆ := (EuclideanSpace.proj (𝕜 := ℂ) i).coeFn_compLpL (p := ∞) (μ := transverseMeasure)
      (complexifyR3LInf v)
    filter_upwards [h₅, h₆] with y hy₅ hy₆
    refine hy₆.trans ?_
    rw [show (complexifyR3LInf v : TransverseTorus → C3) y = _ from hy₅]
    rfl
  have h₄' := (measurePreserving_fst (μ := transverseMeasure) (ν := axialMeasure))
    |>.quasiMeasurePreserving.ae_eq_comp h₄
  filter_upwards [h₁, h₂, h₃, h₄'] with x hx₁ hx₂ hx₃ hx₄
  rw [hx₁, hx₂, hx₃]
  exact hx₄.symm

/-- Pullback and the inclusion `L^∞ → L²` combine to the axial lift at frequency zero. -/
theorem productScalarLInfToL2_pullTransverseScalarLInf (a : TransverseScalarLInf) :
    productScalarLInfToL2 (pullTransverseScalarLInf a) =
      scalarAxialLiftL2 0 (transverseScalarLInfToL2 a) := by
  apply Lp.ext
  have h₁ := productScalarLInfToL2_coe_ae (pullTransverseScalarLInf a)
  have h₂ := pullTransverseScalarLInf_coe_ae a
  have h₃ := scalarAxialLiftL2_coe_ae 0 (transverseScalarLInfToL2 a)
  have h₄ := (measurePreserving_fst (μ := transverseMeasure) (ν := axialMeasure))
    |>.quasiMeasurePreserving.ae_eq_comp (transverseScalarLInfToL2_coe_ae a)
  filter_upwards [h₁, h₂, h₃, h₄] with x hx₁ hx₂ hx₃ hx₄
  rw [hx₁, hx₂, hx₃, show (transverseScalarLInfToL2 a : TransverseTorus → ℂ) x.1 = a x.1 from hx₄]
  simp [axialCharacter]

/-- **An axially independent velocity as a three-dimensional one**: the pullback of `u` and of its
transverse derivatives, with vanishing axial derivative. -/
def ProductRealW1Inf.ofTransverse (u : TransverseRealW1Inf) : ProductRealW1Inf where
  value := pullTransverseRealLInf (transverseW1InfValue u)
  deriv := Fin.lastCases 0 fun j ↦ pullTransverseRealLInf (transverseW1InfDeriv j u)
  weakDeriv := by
    intro l i
    induction l using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last, map_zero, map_zero,
        productRealCoordLInf_pullTransverseRealLInf, productScalarLInfToL2_pullTransverseScalarLInf]
      have h := scalarAxialLift_hasFlatAxialDerivative 0
        (transverseScalarLInfToL2
          (transverseCoordLInf i (complexifyR3LInf (transverseW1InfValue u))))
      rw [Int.cast_zero, mul_zero, zero_smul] at h
      exact h
    | cast j =>
      rw [Fin.lastCases_castSucc, productRealCoordLInf_pullTransverseRealLInf,
        productRealCoordLInf_pullTransverseRealLInf,
        productScalarLInfToL2_pullTransverseScalarLInf,
        productScalarLInfToL2_pullTransverseScalarLInf]
      exact (hasProductNestedDerivative_iff_flat j _ _).1
        ((transverseW1InfCoord_hasScalarFourierDerivative u j i).axialLift 0)

/-- The coordinates of `ProductRealW1Inf.ofTransverse u` are the pulled-back coordinates of `u`. -/
theorem productRealCoordLInf_ofTransverse_value (u : TransverseRealW1Inf)
    (i : Fin 3) : productRealCoordLInf i (ProductRealW1Inf.ofTransverse u).value =
      pullTransverseScalarLInf (transverseW1InfComplexValueCoordLInf i u) :=
  productRealCoordLInf_pullTransverseRealLInf i _

/-- For axially independent velocities the two notions of divergence-free agree. -/
theorem isProductDivergenceFree_ofTransverse_iff (u : TransverseRealW1Inf) :
    IsProductDivergenceFree (ProductRealW1Inf.ofTransverse u) ↔ IsTransverseDivergenceFree u := by
  have h : ∑ l, productRealCoordLInf l ((ProductRealW1Inf.ofTransverse u).deriv l) =
      pullTransverseScalarLInf (transverseW1InfComplexDerivCoordLInf 0 0 u +
        transverseW1InfComplexDerivCoordLInf 1 1 u) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_two, map_add]
    simp only [ProductRealW1Inf.ofTransverse, Fin.lastCases_last, Fin.lastCases_castSucc,
      productRealCoordLInf_pullTransverseRealLInf, map_zero, add_zero]
    rfl
  rw [IsProductDivergenceFree, h, IsTransverseDivergenceFree]
  exact map_eq_zero_iff _ pullTransverseScalarLInf.injective

end

end FastDynamo
