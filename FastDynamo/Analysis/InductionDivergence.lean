/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Analysis.ProductVectorH1
public import FastDynamo.Operator.Product

/-!
# The curl identity for `u × V` and the divergence of the product induction action

For an `x₃`-independent divergence-free velocity `u ∈ W^{1,∞}` and `V ∈ H¹(T³; ℂ³)`,

`curl(u × V) = (V·∇)u - (u·∇)V + u Div V`

in distributions, both sides being `L²` fields
(`productTransportStretching_add_velocityDiv_eq_curl`).  For `Div V = 0` this is the identity of
the proof of `lem:axial-recovery`, `curl(u × V) = (V·∇)u - (u·∇)V`
(`productVelocityCrossCurl_eq_of_divergenceFree`).

For `H²` fields `B` the right-hand side is the lower-order part of the induction action.  Its weak
divergence is therefore `-Div(u Div B)`, and the divergence of the full induction action is the
scalar diffusion term minus the weak divergence of `u Div B`.  This last identity feeds the
auxiliary solenoidality argument of `FastDynamo.Finish.RealSolution`, a result of the
formalisation that the paper does not contain.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open MeasureTheory
open scoped ENNReal

/-! ## Scalar coordinate notation -/

/-- One scalar product `uᵢ f`. -/
def productVelocityMul (u : TransverseRealW1Inf) (i : Fin 3)
    (f : ProductScalarL2) : ProductScalarL2 :=
  scalarMulProduct
    (pullTransverseScalarLInf
      (transverseW1InfComplexValueCoordLInf i u)) f

/-- Multiplication by the pulled-back scalar velocity component `uᵢ` is additive in its `L²`
argument. -/
@[simp] theorem productVelocityMul_add
    (u : TransverseRealW1Inf) (i : Fin 3)
    (f g : ProductScalarL2) :
    productVelocityMul u i (f + g) =
      productVelocityMul u i f + productVelocityMul u i g := by
  exact (scalarMulProduct
    (pullTransverseScalarLInf
      (transverseW1InfComplexValueCoordLInf i u))).map_add f g

/-- One scalar product `(∂ⱼuᵢ) f`. -/
def productVelocityDerivMul (u : TransverseRealW1Inf)
    (j : Fin 2) (i : Fin 3) (f : ProductScalarL2) : ProductScalarL2 :=
  scalarMulProduct
    (pullTransverseScalarLInf
      (transverseW1InfComplexDerivCoordLInf j i u)) f

/-- The product `(∂_l uᵢ) f` for the three partial derivatives; `∂₃u = 0`. -/
def productVelocityPartialMul (u : TransverseRealW1Inf)
    (l i : Fin 3) (f : ProductScalarL2) : ProductScalarL2 :=
  ![productVelocityDerivMul u 0 i f, productVelocityDerivMul u 1 i f, 0] l

/-! ## Quotient-level coordinate bridges -/

/-- Extract one scalar coordinate from a complex vector-valued product
`L∞` field. -/
def productCoordLInf (i : Fin 3) :
    ProductC3LInf →L[ℂ] ProductScalarLInf :=
  (EuclideanSpace.proj (𝕜 := ℂ) i).compLpL ⊤ productMeasure

/-- Taking the `i`-th coordinate commutes with multiplication by a scalar `L∞` factor:
the `i`-th coordinate of `a • b` is `a` times the `i`-th coordinate of `b`. -/
@[simp] theorem productCoordL2_scalarVectorMulProduct
    (a : ProductScalarLInf) (b : ProductC3L2) (i : Fin 3) :
    productCoordL2 i (scalarVectorMulProduct a b) =
      scalarMulProduct a (productCoordL2 i b) := by
  apply Lp.ext
  have hmul := scalarVectorMulProduct_coe_ae a b
  have hcoordMul := (EuclideanSpace.proj (𝕜 := ℂ) i).coeFn_compLpL
    (scalarVectorMulProduct a b)
  have hcoord := (EuclideanSpace.proj (𝕜 := ℂ) i).coeFn_compLpL b
  have hscalar := scalarMulProduct_coe_ae a (productCoordL2 i b)
  filter_upwards [hmul, hcoordMul, hcoord, hscalar] with x hm hcm hc hs
  have hc' : (EuclideanSpace.proj (𝕜 := ℂ) i) (b x) =
      ((productCoordL2 i b : ProductScalarL2) : ProductTorus3 → ℂ) x := by
    change (EuclideanSpace.proj (𝕜 := ℂ) i) (b x) =
      ((((EuclideanSpace.proj (𝕜 := ℂ) i).compLpL 2 productMeasure) b :
        ProductScalarL2) : ProductTorus3 → ℂ) x
    exact hc.symm
  calc
    ((productCoordL2 i (scalarVectorMulProduct a b) : ProductScalarL2) :
        ProductTorus3 → ℂ) x
        = (EuclideanSpace.proj (𝕜 := ℂ) i)
            ((scalarVectorMulProduct a b) x) := hcm
    _ = (EuclideanSpace.proj (𝕜 := ℂ) i) (a x • b x) := by rw [hm]
    _ = a x * (EuclideanSpace.proj (𝕜 := ℂ) i) (b x) := by
      exact map_smul (EuclideanSpace.proj (𝕜 := ℂ) i) (a x) (b x)
    _ = a x *
        (((productCoordL2 i b : ProductScalarL2) : ProductTorus3 → ℂ) x) := by
      rw [hc']
    _ = ((scalarMulProduct a (productCoordL2 i b) : ProductScalarL2) :
        ProductTorus3 → ℂ) x := hs.symm

/-- The `i`-th coordinate of a `C³`-valued `L∞` coefficient `a` times a scalar `L²` function `b`
is the scalar product of `b` with the `i`-th coordinate of `a`. -/
@[simp] theorem productCoordL2_vectorScalarMulProduct
    (a : ProductC3LInf) (b : ProductScalarL2) (i : Fin 3) :
    productCoordL2 i (vectorScalarMulProduct a b) =
      scalarMulProduct (productCoordLInf i a) b := by
  apply Lp.ext
  have hmul := vectorScalarMulProduct_coe_ae a b
  have hcoordMul := (EuclideanSpace.proj (𝕜 := ℂ) i).coeFn_compLpL
    (vectorScalarMulProduct a b)
  have hcoord := (EuclideanSpace.proj (𝕜 := ℂ) i).coeFn_compLpL a
  have hscalar := scalarMulProduct_coe_ae (productCoordLInf i a) b
  filter_upwards [hmul, hcoordMul, hcoord, hscalar] with x hm hcm hc hs
  have hc' : (EuclideanSpace.proj (𝕜 := ℂ) i) (a x) =
      ((productCoordLInf i a : ProductScalarLInf) : ProductTorus3 → ℂ) x := by
    change (EuclideanSpace.proj (𝕜 := ℂ) i) (a x) =
      ((((EuclideanSpace.proj (𝕜 := ℂ) i).compLpL ⊤ productMeasure) a :
        ProductScalarLInf) : ProductTorus3 → ℂ) x
    exact hc.symm
  calc
    ((productCoordL2 i (vectorScalarMulProduct a b) : ProductScalarL2) :
        ProductTorus3 → ℂ) x
        = (EuclideanSpace.proj (𝕜 := ℂ) i)
            ((vectorScalarMulProduct a b) x) := hcm
    _ = (EuclideanSpace.proj (𝕜 := ℂ) i) (b x • a x) := by rw [hm]
    _ = b x * (EuclideanSpace.proj (𝕜 := ℂ) i) (a x) := by
      exact map_smul (EuclideanSpace.proj (𝕜 := ℂ) i) (b x) (a x)
    _ = b x *
        (((productCoordLInf i a : ProductScalarLInf) : ProductTorus3 → ℂ) x) := by
      rw [hc']
    _ = (((productCoordLInf i a : ProductScalarLInf) : ProductTorus3 → ℂ) x) *
        b x := by rw [mul_comm]
    _ = ((scalarMulProduct (productCoordLInf i a) b : ProductScalarL2) :
        ProductTorus3 → ℂ) x := hs.symm

/-- Extracting the `i`-th coordinate commutes with pulling a transverse `C³`-valued `L∞` field
back to the product torus along `(y, x₃) ↦ y`. -/
@[simp] theorem productCoordLInf_pullTransverseVectorLInf
    (a : TransverseC3LInf) (i : Fin 3) :
    productCoordLInf i (pullTransverseVectorLInf a) =
      pullTransverseScalarLInf (transverseCoordLInf i a) := by
  apply Lp.ext
  have hpull := pullTransverseVectorLInf_coe_ae a
  have hcoordPull := (EuclideanSpace.proj (𝕜 := ℂ) i).coeFn_compLpL
    (pullTransverseVectorLInf a)
  have hcoord := (EuclideanSpace.proj (𝕜 := ℂ) i).coeFn_compLpL a
  have hcoordProd :=
    (measurePreserving_fst (μ := transverseMeasure) (ν := axialMeasure)).quasiMeasurePreserving
      |>.ae_eq_comp hcoord
  have hscalarPull := pullTransverseScalarLInf_coe_ae (transverseCoordLInf i a)
  filter_upwards [hpull, hcoordPull, hcoordProd, hscalarPull] with x hp hcp hc hs
  have hc' : (EuclideanSpace.proj (𝕜 := ℂ) i) (a x.1) =
      ((transverseCoordLInf i a : TransverseScalarLInf) :
        TransverseTorus → ℂ) x.1 := by
    change (EuclideanSpace.proj (𝕜 := ℂ) i) (a x.1) =
      ((((EuclideanSpace.proj (𝕜 := ℂ) i).compLpL ⊤ transverseMeasure) a :
        TransverseScalarLInf) : TransverseTorus → ℂ) x.1
    exact hc.symm
  calc
    ((productCoordLInf i (pullTransverseVectorLInf a) : ProductScalarLInf) :
        ProductTorus3 → ℂ) x
        = (EuclideanSpace.proj (𝕜 := ℂ) i)
            ((pullTransverseVectorLInf a) x) := by
          simpa [productCoordLInf] using hcp
    _ = (EuclideanSpace.proj (𝕜 := ℂ) i) (a x.1) := by rw [hp]
    _ = ((transverseCoordLInf i a : TransverseScalarLInf) :
        TransverseTorus → ℂ) x.1 := by rw [hc']
    _ = ((pullTransverseScalarLInf (transverseCoordLInf i a) :
        ProductScalarLInf) : ProductTorus3 → ℂ) x := hs.symm

/-- Specialization of the previous coordinate/pullback exchange to the stored weak derivative
`∂ⱼu` of a `W^{1,∞}` transverse velocity: its `i`-th coordinate on the product torus is the
pullback of the scalar coefficient `∂ⱼuᵢ`. -/
theorem productCoordLInf_pullTransverseVectorLInf_deriv
    (u : TransverseRealW1Inf) (j : Fin 2) (i : Fin 3) :
    productCoordLInf i
        (pullTransverseVectorLInf (transverseW1InfComplexDerivLInf j u)) =
      pullTransverseScalarLInf
        (transverseW1InfComplexDerivCoordLInf j i u) := by
  rw [transverseW1InfComplexDerivCoordLInf_apply,
    productCoordLInf_pullTransverseVectorLInf]

/-- The `i`-th coordinate of the product of the pulled-back derivative field `∂ⱼu` with a scalar
field `f` on the three-torus is multiplication of `f` by the scalar coefficient `∂ⱼuᵢ`. -/
theorem productCoordL2_vectorScalarMulProduct_pullTransverseDeriv
    (u : TransverseRealW1Inf) (j : Fin 2) (i : Fin 3)
    (f : ProductScalarL2) :
    productCoordL2 i
        (vectorScalarMulProduct
          (pullTransverseVectorLInf
            (transverseW1InfComplexDerivLInf j u)) f) =
      scalarMulProduct
        (pullTransverseScalarLInf
          (transverseW1InfComplexDerivCoordLInf j i u)) f := by
  rw [productCoordL2_vectorScalarMulProduct,
    productCoordLInf_pullTransverseVectorLInf_deriv]

/-! ## The fields `(V·∇)u - (u·∇)V`, `u × V` and `curl (u × V)` for `V ∈ H¹` -/

/-- A vector field with prescribed scalar coordinates. -/
def productC3OfFun (f : Fin 3 → ProductScalarL2) : ProductC3L2 :=
  productC3OfCoordsL2 (WithLp.toLp 2 f)

/-- The coordinates of `productC3OfFun f` are the entries of `f`. -/
@[simp] theorem productCoordL2_productC3OfFun (f : Fin 3 → ProductScalarL2) (i : Fin 3) :
    productCoordL2 i (productC3OfFun f) = f i :=
  productCoordL2_productC3OfCoordsL2 i _

/-- A product `L²` vector field is determined by its scalar coordinates. -/
theorem productC3L2_ext_coord {V W : ProductC3L2}
    (h : ∀ i, productCoordL2 i V = productCoordL2 i W) : V = W :=
  productC3L2_ext_coeff fun n k i ↦ by
    rw [← productScalarFourierAnalysisNested_coord_eq_productCoeffCLM, h,
      productScalarFourierAnalysisNested_coord_eq_productCoeffCLM]

/-- Coordinate `i` of `(V·∇)u - (u·∇)V`. -/
def productTransportStretchingCoord (u : TransverseRealW1Inf) (V : ProductC3H1) (i : Fin 3) :
    ProductScalarL2 :=
  ∑ l, productVelocityPartialMul u l i (productScalarH1Embedding (V l)) -
    ∑ l, productVelocityMul u l (productScalarPartialFromH1 l (V i))

/-- The `L²` field `(V·∇)u - (u·∇)V` of `V ∈ H¹(T³; ℂ³)`. -/
def productTransportStretching (u : TransverseRealW1Inf) (V : ProductC3H1) : ProductC3L2 :=
  productC3OfFun (productTransportStretchingCoord u V)

/-- Coordinate `i` of `u × V`: `u_{i+1} V_{i+2} - u_{i+2} V_{i+1}`, indices modulo `3`. -/
def productVelocityCrossCoord (u : TransverseRealW1Inf) (V : ProductC3H1) (i : Fin 3) :
    ProductScalarL2 :=
  productVelocityMul u (i + 1) (productScalarH1Embedding (V (i + 2))) -
    productVelocityMul u (i + 2) (productScalarH1Embedding (V (i + 1)))

/-- The Leibniz expression `(∂_l u_i) f + u_i ∂_l f` for `f ∈ H¹`. -/
def productVelocityMulPartial (u : TransverseRealW1Inf) (l i : Fin 3) (d : ProductScalarH1) :
    ProductScalarL2 :=
  productVelocityPartialMul u l i (productScalarH1Embedding d) +
    productVelocityMul u i (productScalarPartialFromH1 l d)

/-- Weak Leibniz rule `∂_l (u_i f) = (∂_l u_i) f + u_i ∂_l f` for `f ∈ H¹`. -/
theorem hasProductScalarFlatDerivative_productVelocityMul (u : TransverseRealW1Inf) (l i : Fin 3)
    (d : ProductScalarH1) :
    HasProductScalarFlatDerivative l (productVelocityMul u i (productScalarH1Embedding d))
      (productVelocityMulPartial u l i d) := by
  have htransverse : ∀ j : Fin 2, HasProductScalarFlatDerivative j.castSucc
      (productVelocityMul u i (productScalarH1Embedding d))
      (productVelocityDerivMul u j i (productScalarH1Embedding d) +
        productVelocityMul u i (productScalarPartialFromH1 j.castSucc d)) := fun j ↦
    hasProductFlatDeriv_scalarMul (transverseW1InfCoord_hasScalarFourierDerivative u j i)
      (hasProductScalarFlatDerivative_fromH1 _ d)
  have haxial : HasProductScalarFlatDerivative 2
      (productVelocityMul u i (productScalarH1Embedding d))
      (0 + productVelocityMul u i (productScalarPartialFromH1 2 d)) := by
    rw [zero_add]
    exact hasProductFlatAxialDeriv_scalarMul _ (hasProductScalarFlatDerivative_fromH1 2 d)
  fin_cases l
  · exact htransverse 0
  · exact htransverse 1
  · exact haxial

/-- The weak derivative `∂_l (u × V)_i`. -/
def productVelocityCrossPartialCoord (u : TransverseRealW1Inf) (V : ProductC3H1) (l i : Fin 3) :
    ProductScalarL2 :=
  productVelocityMulPartial u l (i + 1) (V (i + 2)) -
    productVelocityMulPartial u l (i + 2) (V (i + 1))

/-- `u × V` has weak derivatives in `L²`, given by the Leibniz rule. -/
theorem hasProductScalarFlatDerivative_productVelocityCrossCoord (u : TransverseRealW1Inf)
    (V : ProductC3H1) (l i : Fin 3) :
    HasProductScalarFlatDerivative l (productVelocityCrossCoord u V i)
      (productVelocityCrossPartialCoord u V l i) :=
  (hasProductScalarFlatDerivative_productVelocityMul u l (i + 1) (V (i + 2))).sub
    (hasProductScalarFlatDerivative_productVelocityMul u l (i + 2) (V (i + 1)))

/-- Coordinate `i` of `curl (u × V)`: `∂_{i+1}(u × V)_{i+2} - ∂_{i+2}(u × V)_{i+1}`. -/
def productVelocityCrossCurlCoord (u : TransverseRealW1Inf) (V : ProductC3H1) (i : Fin 3) :
    ProductScalarL2 :=
  productVelocityCrossPartialCoord u V (i + 1) (i + 2) -
    productVelocityCrossPartialCoord u V (i + 2) (i + 1)

/-- The `L²` field `curl (u × V)` of `V ∈ H¹(T³; ℂ³)`. -/
def productVelocityCrossCurl (u : TransverseRealW1Inf) (V : ProductC3H1) : ProductC3L2 :=
  productC3OfFun (productVelocityCrossCurlCoord u V)

/-- The Fourier coefficients of `curl (u × V)` are those of the distributional curl. -/
theorem productCoeffCLM_productVelocityCrossCurl (u : TransverseRealW1Inf) (V : ProductC3H1)
    (n : TransverseFrequency) (k : ℤ) (i : Fin 3) :
    productCoeffCLM n k i (productVelocityCrossCurl u V) =
      productPartialSymbol (i + 1) n k *
          productScalarFourierAnalysisNested (productVelocityCrossCoord u V (i + 2)) k n -
        productPartialSymbol (i + 2) n k *
          productScalarFourierAnalysisNested (productVelocityCrossCoord u V (i + 1)) k n := by
  rw [← productScalarFourierAnalysisNested_coord_eq_productCoeffCLM, productVelocityCrossCurl,
    productCoordL2_productC3OfFun, productVelocityCrossCurlCoord,
    productScalarFourierAnalysisNested_sub_apply,
    hasProductScalarFlatDerivative_iff_nested.1
      (hasProductScalarFlatDerivative_productVelocityCrossCoord u V (i + 1) (i + 2)) k n,
    hasProductScalarFlatDerivative_iff_nested.1
      (hasProductScalarFlatDerivative_productVelocityCrossCoord u V (i + 2) (i + 1)) k n]

/-! ## The vector identity -/

/-- Multiplication by the transverse divergence of a divergence-free velocity vanishes. -/
theorem productVelocityDiagonalDerivMul_add_eq_zero
    (u : TransverseRealW1Inf) (hdiv : IsTransverseDivergenceFree u)
    (f : ProductScalarL2) :
    productVelocityDerivMul u (0 : Fin 2) (0 : Fin 3) f +
      productVelocityDerivMul u (1 : Fin 2) (1 : Fin 3) f = 0 := by
  unfold productVelocityDerivMul
  rw [← add_apply, ← map_add, ← map_add, hdiv]
  simp

/-- For `V ∈ H¹` and an `x₃`-independent divergence-free `u ∈ W^{1,∞}`,
`(V·∇)u - (u·∇)V + u Div V = curl (u × V)`. -/
theorem productTransportStretching_add_velocityDiv_eq_curl
    (u : TransverseRealW1Inf) (hdiv : IsTransverseDivergenceFree u) (V : ProductC3H1) :
    productTransportStretching u V + productVelocityTimesScalar u (productDivergenceFromH1 V) =
      productVelocityCrossCurl u V := by
  refine productC3L2_ext_coord fun i ↦ ?_
  have hd := eq_neg_of_add_eq_zero_left
    (productVelocityDiagonalDerivMul_add_eq_zero u hdiv (productScalarH1Embedding (V i)))
  have hu : productCoordL2 i (productVelocityTimesScalar u (productDivergenceFromH1 V)) =
      productVelocityMul u i (productDivergenceFromH1 V) :=
    productCoordL2_productVelocityTimesScalar u _ i
  rw [map_add, hu, productTransportStretching, productVelocityCrossCurl,
    productCoordL2_productC3OfFun, productCoordL2_productC3OfFun, productDivergenceFromH1_apply,
    productVelocityMul_add, productVelocityMul_add]
  fin_cases i <;>
  · simp only [productTransportStretchingCoord, productVelocityCrossCurlCoord,
      productVelocityCrossPartialCoord, productVelocityMulPartial, productVelocityPartialMul,
      Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hd ⊢
    rw [hd]
    module

/-- **The curl identity of the proof of `lem:axial-recovery`**: if `u` and `V ∈ H¹` are
divergence-free, then `curl (u × V) = (V·∇)u - (u·∇)V`. -/
theorem productVelocityCrossCurl_eq_of_divergenceFree
    (u : TransverseRealW1Inf) (hdiv : IsTransverseDivergenceFree u) (V : ProductC3H1)
    (hV : productDivergenceFromH1 V = 0) :
    productVelocityCrossCurl u V = productTransportStretching u V := by
  rw [← productTransportStretching_add_velocityDiv_eq_curl u hdiv, hV, map_zero, add_zero]

/-! ## Fields of class `H²` -/

/-- The lower-order induction field `(B·∇)u - (u·∇)B` of an `H²` field. -/
def productInductionLowerField (u : TransverseRealW1Inf)
    (B : ProductC3H2) : ProductC3L2 :=
  productTransportStretching u (productH2ToH1 B)

/-- The `L²` field `curl (u × B)` of an `H²` field. -/
def productVelocityCrossWeakCurl
    (u : TransverseRealW1Inf) (B : ProductC3H2) : ProductC3L2 :=
  productVelocityCrossCurl u (productH2ToH1 B)

/-- The field `curl (u × B)` is distributionally divergence-free. -/
theorem productVelocityCrossWeakCurl_solenoidal
    (u : TransverseRealW1Inf) (B : ProductC3H2) :
    IsProductSolenoidal (productVelocityCrossWeakCurl u B) := by
  intro n k
  have h0 : (2 * Real.pi * Complex.I * (n 0 : ℂ)) = productPartialSymbol 0 n k := rfl
  have h1 : (2 * Real.pi * Complex.I * (n 1 : ℂ)) = productPartialSymbol 1 n k := rfl
  have h2 : (2 * Real.pi * Complex.I * (k : ℂ)) = productPartialSymbol 2 n k := rfl
  rw [Fin.sum_univ_two, h0, h1, h2, productVelocityCrossWeakCurl,
    productCoeffCLM_productVelocityCrossCurl, productCoeffCLM_productVelocityCrossCurl,
    productCoeffCLM_productVelocityCrossCurl]
  simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceAdd, zero_add]
  ring

/-- The lower-order induction action plus `u Div B` is the weak curl of
`u × B`. -/
theorem productInductionLowerField_add_velocityDiv_eq_weakCurl
    (u : TransverseRealW1Inf) (hdiv : IsTransverseDivergenceFree u)
    (B : ProductC3H2) :
    productInductionLowerField u B +
        productVelocityTimesScalar u (productDivergenceFromH2 B) =
      productVelocityCrossWeakCurl u B := by
  rw [← productDivergenceFromH1_productH2ToH1]
  exact productTransportStretching_add_velocityDiv_eq_curl u hdiv (productH2ToH1 B)

/-! ## Identification with the operator action -/

/-- Coordinate `i` of the transverse transport term `(u⊥·∇⊥)B`. -/
theorem productCoordL2_productInductionTransverseTransport
    (u : TransverseRealW1Inf) (B : ProductC3H2) (i : Fin 3) :
    productCoordL2 i (productInductionTransverseTransport u B) =
      productVelocityMul u 0 (productCoordL2 i (productTransverseDerivFromH2 0 B)) +
        productVelocityMul u 1 (productCoordL2 i (productTransverseDerivFromH2 1 B)) := by
  rw [productInductionTransverseTransport_apply, Fin.sum_univ_two, map_add]
  exact congrArg₂ (· + ·) (productCoordL2_scalarVectorMulProduct _ _ i)
    (productCoordL2_scalarVectorMulProduct _ _ i)

/-- Coordinate `i` of the axial transport term `u₃ ∂₃B`. -/
theorem productCoordL2_productInductionAxialTransport
    (u : TransverseRealW1Inf) (B : ProductC3H2) (i : Fin 3) :
    productCoordL2 i (productInductionAxialTransport u B) =
      productVelocityMul u 2 (productCoordL2 i (productAxialDerivFromH2 B)) :=
  productCoordL2_scalarVectorMulProduct _ _ i

/-- Coordinate `i` of the stretching term `(B·∇)u`; there is no axial column because `u` does not
depend on `x₃`. -/
theorem productCoordL2_productInductionStretching
    (u : TransverseRealW1Inf) (B : ProductC3H2) (i : Fin 3) :
    productCoordL2 i (productInductionStretching u B) =
      productVelocityDerivMul u 0 i (productCoordL2 0 (productH2Embedding B)) +
        productVelocityDerivMul u 1 i (productCoordL2 1 (productH2Embedding B)) := by
  rw [productInductionStretching_apply, Fin.sum_univ_two, map_add]
  exact congrArg₂ (· + ·) (productCoordL2_vectorScalarMulProduct_pullTransverseDeriv u 0 i _)
    (productCoordL2_vectorScalarMulProduct_pullTransverseDeriv u 1 i _)

/-- Coordinate `i` of the lower-order field of an `H²` field. -/
theorem productTransportStretchingCoord_productH2ToH1
    (u : TransverseRealW1Inf) (B : ProductC3H2) (i : Fin 3) :
    productTransportStretchingCoord u (productH2ToH1 B) i =
      productVelocityDerivMul u 0 i (productCoordL2 0 (productH2Embedding B)) +
          productVelocityDerivMul u 1 i (productCoordL2 1 (productH2Embedding B)) + 0 -
        (productVelocityMul u 0 (productCoordL2 i (productTransverseDerivFromH2 0 B)) +
          productVelocityMul u 1 (productCoordL2 i (productTransverseDerivFromH2 1 B)) +
          productVelocityMul u 2 (productCoordL2 i (productAxialDerivFromH2 B))) := by
  have h0 := productScalarPartialFromH1_castSucc_productH2ToH1 B 0 i
  have h1 := productScalarPartialFromH1_castSucc_productH2ToH1 B 1 i
  rw [Fin.castSucc_zero] at h0
  rw [Fin.castSucc_one] at h1
  rw [productTransportStretchingCoord, Fin.sum_univ_three, Fin.sum_univ_three, h0, h1,
    productScalarPartialFromH1_two_productH2ToH1]
  simp only [productScalarH1Embedding_productH2ToH1]
  rfl

/-- The lower-order field of an `H²` field is the sum of the three lower-order terms used in
`productInductionAction`. -/
theorem productInductionLowerField_eq_operatorLower
    (u : TransverseRealW1Inf) (B : ProductC3H2) :
    productInductionLowerField u B =
      -productInductionTransverseTransport u B -
        productInductionAxialTransport u B +
          productInductionStretching u B := by
  refine productC3L2_ext_coord fun i ↦ ?_
  rw [map_add, map_sub, map_neg, productCoordL2_productInductionTransverseTransport,
    productCoordL2_productInductionAxialTransport, productCoordL2_productInductionStretching,
    productInductionLowerField, productTransportStretching, productCoordL2_productC3OfFun,
    productTransportStretchingCoord_productH2ToH1]
  module

/-- The full operator action is diffusion plus the lower-order field. -/
theorem productInductionAction_eq_diffusion_add_lower
    (u : TransverseRealW1Inf) (ε : ℝ) (B : ProductC3H2) :
    productInductionAction u ε B =
      (ε : ℂ) • productLaplacianFromH2 B +
        productInductionLowerField u B := by
  rw [productInductionAction_apply,
    productInductionLowerField_eq_operatorLower,
    productInductionTransverseTransport_apply,
    productInductionAxialTransport_apply,
    productInductionStretching_apply]
  module

/-- Every coefficientwise solenoidal product `L²` field has zero weak
divergence. -/
theorem productWeakDivergence_eq_zero_of_solenoidal
    {V : ProductC3L2} (hV : IsProductSolenoidal V) :
    productWeakDivergence V = 0 := by
  have hcoeff : productWeakDivergenceCoeffMap V = 0 := by
    apply lp.ext
    funext k
    apply lp.ext
    funext n
    rw [productWeakDivergenceCoeffMap_apply]
    change productFrequencyDivergenceCoeff n k V /
      (productH1Weight n k : ℂ) = 0
    rw [show productFrequencyDivergenceCoeff n k V = 0 by exact hV n k]
    simp
  change productScalarHMinus1OfCoeff
      (productWeakDivergenceCoeffMap V) = 0
  rw [hcoeff, map_zero]

/-- The weak divergence of the weak curl `curl (u × B)` vanishes. -/
theorem productWeakDivergence_velocityCrossWeakCurl
    (u : TransverseRealW1Inf) (B : ProductC3H2) :
    productWeakDivergence (productVelocityCrossWeakCurl u B) = 0 :=
  productWeakDivergence_eq_zero_of_solenoidal
    (productVelocityCrossWeakCurl_solenoidal u B)

/-- For divergence-free velocity, the divergence of the lower-order
induction action is `-div (u div B)`. -/
theorem productWeakDivergence_inductionLowerField
    (u : TransverseRealW1Inf) (hdiv : IsTransverseDivergenceFree u)
    (B : ProductC3H2) :
    productWeakDivergence (productInductionLowerField u B) =
      -productWeakDivergence
        (productVelocityTimesScalar u (productDivergenceFromH2 B)) := by
  have h := congrArg productWeakDivergence
    (productInductionLowerField_add_velocityDiv_eq_weakCurl u hdiv B)
  rw [map_add, productWeakDivergence_velocityCrossWeakCurl] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Distributional divergence equation for the actual all-frequency
induction action.  This is the non-circular PDE identity used by the auxiliary
solenoidality argument of `FastDynamo.Finish.RealSolution`. -/
theorem productWeakDivergence_productInductionAction
    (u : TransverseRealW1Inf) (hdiv : IsTransverseDivergenceFree u)
    (ε : ℝ) (B : ProductC3H2) :
    productWeakDivergence (productInductionAction u ε B) =
      (ε : ℂ) • productScalarWeakLaplacian (productDivergenceH1 B) -
        productWeakDivergence
          (productVelocityTimesScalar u
            (productScalarH1Embedding (productDivergenceH1 B))) := by
  rw [productInductionAction_eq_diffusion_add_lower,
    map_add, map_smul, productWeakDivergence_laplacian,
    productWeakDivergence_inductionLowerField u hdiv,
    productScalarH1Embedding_productDivergenceH1]
  rfl

end

end FastDynamo
