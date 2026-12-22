/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Analysis.ProductDivergenceEnergy
public import FastDynamo.Analysis.WeakLeibnizAxial
public import FastDynamo.Analysis.WeakLeibnizVelocity

/-!
# Vector fields of class `H¹` on the product torus

`ProductC3H1` is `H¹(T² × T¹; ℂ³)` in the Fourier model of
`FastDynamo/Analysis/ProductScalarEnergy.lean`: three coordinates, each stored as the array
`√(1 + |ξ|²) f̂(ξ)`, `ξ = 2π(n, k)`.  The module treats the three partial derivatives uniformly:

* `productPartialSymbol l`, the symbol `2πi ξ_l`, and `HasProductScalarFlatDerivative l f df`, the
  relation "`df` is the weak derivative `∂_l f`" between `L²` fields;
* `productScalarPartialFromH1 l : H¹ → L²`;
* `productScalarH1OfPartials f df`, the element of `H¹` given by an `L²` field with three weak
  derivatives in `L²`;
* `productH1Embedding : H¹(ℂ³) → L²(ℂ³)`, the divergence `productDivergenceFromH1`, and the
  inclusion `productH2ToH1 : H²(ℂ³) → H¹(ℂ³)`.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

/-! ## The three partial derivatives -/

/-- The Fourier symbol `2πi (n, k)_l` of the partial derivative `∂_l`, `l < 3`. -/
def productPartialSymbol (l : Fin 3) (n : TransverseFrequency) (k : ℤ) : ℂ :=
  2 * Real.pi * Complex.I * ((![n 0, n 1, k] l : ℤ) : ℂ)

/-- The squares of the three symbols sum to `-4π²(|n|² + k²)`, the symbol of the Laplacian. -/
theorem sum_productPartialSymbol_sq (n : TransverseFrequency) (k : ℤ) :
    ∑ l, productPartialSymbol l n k ^ 2 = -(productFrequencyEnergy n k : ℂ) := by
  simp only [Fin.sum_univ_three, productPartialSymbol, productFrequencyEnergy, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `df` is the weak partial derivative `∂_l f` on the product torus: at every frequency `m` its
Fourier coefficient is `2πi m_l` times that of `f`.  For `l = j.castSucc` and `l = 2` this is, by
definition, the transverse relation of `FastDynamo/Analysis/WeakLeibniz.lean` and the axial one of
`FastDynamo/Analysis/WeakLeibnizAxial.lean`. -/
def HasProductScalarFlatDerivative (l : Fin 3) (f df : ProductScalarL2) : Prop :=
  ∀ m : FlatTorus3Frequency,
    productScalarFourierAnalysisFlat df m =
      (2 * Real.pi * Complex.I * (m l : ℂ)) * productScalarFourierAnalysisFlat f m

/-- The relation read on the coefficients indexed by a transverse and an axial frequency. -/
theorem hasProductScalarFlatDerivative_iff_nested {l : Fin 3} {f df : ProductScalarL2} :
    HasProductScalarFlatDerivative l f df ↔
      ∀ k n, productScalarFourierAnalysisNested df k n =
        productPartialSymbol l n k * productScalarFourierAnalysisNested f k n := by
  have hsymbol : ∀ (n : TransverseFrequency) (k : ℤ),
      productPartialSymbol l n k =
        2 * Real.pi * Complex.I * (((Fin.snoc n k : FlatTorus3Frequency) l : ℤ) : ℂ) := by
    intro n k
    fin_cases l <;> rfl
  constructor
  · intro h k n
    rw [productScalarFourierAnalysisNested_apply, productScalarFourierAnalysisNested_apply, h,
      hsymbol]
  · intro h m
    have hm := h (m (Fin.last 2)) (Fin.init m)
    rwa [productScalarFourierAnalysisNested_apply, productScalarFourierAnalysisNested_apply,
      hsymbol, Fin.snoc_init_self] at hm

/-- The coefficient of a vector field at the transverse frequency `n` and the axial frequency `k` is
that of its coordinate at the frequency `(n, k)`. -/
theorem productCoeffCLM_eq_flatCoordAnalysis (V : ProductC3L2) (n : TransverseFrequency) (k : ℤ)
    (i : Fin 3) :
    productCoeffCLM n k i V =
      productScalarFourierAnalysisFlat (productCoordL2 i V) (Fin.snoc n k) := by
  rw [← productScalarFourierAnalysisNested_coord_eq_productCoeffCLM,
    productScalarFourierAnalysisNested_apply]

/-- The nested Fourier coefficients are additive. -/
theorem productScalarFourierAnalysisNested_sub_apply (f g : ProductScalarL2) (k : ℤ)
    (n : TransverseFrequency) :
    productScalarFourierAnalysisNested (f - g) k n =
      productScalarFourierAnalysisNested f k n - productScalarFourierAnalysisNested g k n :=
  congrArg (fun a : ProductScalarFourierL2 ↦ a k n)
    (map_sub productScalarFourierAnalysisNested f g)

/-- Weak partial derivatives subtract. -/
theorem HasProductScalarFlatDerivative.sub {l : Fin 3} {f g df dg : ProductScalarL2}
    (hf : HasProductScalarFlatDerivative l f df) (hg : HasProductScalarFlatDerivative l g dg) :
    HasProductScalarFlatDerivative l (f - g) (df - dg) := by
  rw [hasProductScalarFlatDerivative_iff_nested] at *
  intro k n
  rw [productScalarFourierAnalysisNested_sub_apply, productScalarFourierAnalysisNested_sub_apply,
    hf k n, hg k n, mul_sub]

/-- The weak partial derivative is unique. -/
theorem HasProductScalarFlatDerivative.unique {l : Fin 3} {f df dg : ProductScalarL2}
    (hf : HasProductScalarFlatDerivative l f df) (hg : HasProductScalarFlatDerivative l f dg) :
    df = dg := by
  rw [hasProductScalarFlatDerivative_iff_nested] at hf hg
  exact productScalarL2_ext_nested_coeff fun k n ↦ (hf k n).trans (hg k n).symm

/-! ## Partial derivatives of scalar `H¹` fields -/

/-- The multiplier `2πi ξ_l / √(1 + |ξ|²)` on coefficient arrays: `∂_l` as a map `H¹ → L²` and
as a map `L² → H⁻¹`. -/
def productScalarPartialCoeffMap (l : Fin 3) :
    ProductScalarFourierL2 →L[ℂ] ProductScalarFourierL2 :=
  ![productScalarH1TransverseDerivCoeffMap 0, productScalarH1TransverseDerivCoeffMap 1,
    productScalarH1AxialDerivCoeffMap] l

/-- Entrywise action of `productScalarPartialCoeffMap l`. -/
theorem productScalarPartialCoeffMap_apply (l : Fin 3) (a : ProductScalarFourierL2) (k : ℤ)
    (n : TransverseFrequency) :
    productScalarPartialCoeffMap l a k n =
      productPartialSymbol l n k / (productH1Weight n k : ℂ) * a k n := by
  fin_cases l <;> rfl

/-- The weak partial derivative `∂_l : H¹ → L²`. -/
def productScalarPartialFromH1 (l : Fin 3) : ProductScalarH1 →L[ℂ] ProductScalarL2 :=
  productScalarFourierSynthesisNested.comp (productScalarPartialCoeffMap l)

/-- The order-one weight is nonzero as a complex number. -/
theorem productH1Weight_ne_zero (n : TransverseFrequency) (k : ℤ) :
    (productH1Weight n k : ℂ) ≠ 0 := by
  exact_mod_cast (productH1Weight_pos n k).ne'

/-- `√(1 + |ξ|²)² = 1 + |ξ|²` as complex numbers. -/
theorem productH1Weight_mul_self (n : TransverseFrequency) (k : ℤ) :
    (productH1Weight n k : ℂ) * (productH1Weight n k : ℂ) =
      1 + (productFrequencyEnergy n k : ℂ) := by
  have h := productH1Weight_sq n k
  rw [productH2Weight_eq_one_add_energy, sq] at h
  exact_mod_cast h

/-- `productScalarPartialFromH1 l d` is the weak derivative `∂_l` of the field of `d`. -/
theorem hasProductScalarFlatDerivative_fromH1 (l : Fin 3) (d : ProductScalarH1) :
    HasProductScalarFlatDerivative l (productScalarH1Embedding d)
      (productScalarPartialFromH1 l d) := by
  rw [hasProductScalarFlatDerivative_iff_nested]
  intro k n
  have h : productScalarFourierAnalysisNested (productScalarPartialFromH1 l d) =
      productScalarPartialCoeffMap l d :=
    productScalarFourierAnalysisNested_synthesis _
  rw [h, productScalarPartialCoeffMap_apply,
    productScalarFourierAnalysisNested_productScalarH1Embedding, productH1ValueFourierMultiplier]
  ring

/-- The element of `H¹` determined by an `L²` field `f` with weak derivatives `df l ∈ L²`: its
stored array `√(1 + |ξ|²) f̂(ξ)` is `(f̂ - ∑_l 2πi ξ_l d̂f_l) / √(1 + |ξ|²)`. -/
def productScalarH1OfPartials (f : ProductScalarL2) (df : Fin 3 → ProductScalarL2) :
    ProductScalarH1 :=
  productScalarH1ValueCoeffMap (productScalarFourierAnalysisNested f) -
    ∑ l, productScalarPartialCoeffMap l (productScalarFourierAnalysisNested (df l))

/-- The field of `productScalarH1OfPartials f df` is `f`. -/
theorem productScalarH1Embedding_ofPartials {f : ProductScalarL2} {df : Fin 3 → ProductScalarL2}
    (h : ∀ l, HasProductScalarFlatDerivative l f (df l)) :
    productScalarH1Embedding (productScalarH1OfPartials f df) = f := by
  refine productScalarL2_ext_nested_coeff fun k n ↦ ?_
  rw [productScalarFourierAnalysisNested_productScalarH1Embedding]
  have hentry : productScalarH1OfPartials f df k n =
      productScalarH1ValueCoeffMap (productScalarFourierAnalysisNested f) k n -
        (productScalarPartialCoeffMap 0 (productScalarFourierAnalysisNested (df 0)) k n +
          productScalarPartialCoeffMap 1 (productScalarFourierAnalysisNested (df 1)) k n +
          productScalarPartialCoeffMap 2 (productScalarFourierAnalysisNested (df 2)) k n) := by
    rw [productScalarH1OfPartials, Fin.sum_univ_three]
    rfl
  have hE := sum_productPartialSymbol_sq n k
  rw [Fin.sum_univ_three] at hE
  have hw := productH1Weight_ne_zero n k
  have hsq := productH1Weight_mul_self n k
  have h' := fun l ↦ hasProductScalarFlatDerivative_iff_nested.1 (h l) k n
  rw [hentry, productScalarH1ValueCoeffMap_apply, productScalarPartialCoeffMap_apply,
    productScalarPartialCoeffMap_apply, productScalarPartialCoeffMap_apply, h' 0, h' 1,
    h' 2, productH1ValueFourierMultiplier]
  field_simp
  linear_combination (-productScalarFourierAnalysisNested f k n) * (hE + hsq)

/-- The `l`-th partial derivative of `productScalarH1OfPartials f df` is `df l`. -/
theorem productScalarPartialFromH1_ofPartials {f : ProductScalarL2} {df : Fin 3 → ProductScalarL2}
    (h : ∀ l, HasProductScalarFlatDerivative l f (df l)) (l : Fin 3) :
    productScalarPartialFromH1 l (productScalarH1OfPartials f df) = df l := by
  have hl := hasProductScalarFlatDerivative_fromH1 l (productScalarH1OfPartials f df)
  rw [productScalarH1Embedding_ofPartials h] at hl
  exact hl.unique (h l)

/-! ## Vector fields -/

/-- `H¹(T² × T¹; ℂ³)`: three scalar `H¹` coordinates with the Hilbert norm. -/
abbrev ProductC3H1 := PiLp 2 (fun _ : Fin 3 ↦ ProductScalarH1)

/-- The `L²` field of an `H¹` vector field. -/
def productH1Embedding : ProductC3H1 →L[ℂ] ProductC3L2 :=
  productC3OfCoordsL2.comp (mapWeightedProductCoords productScalarH1Embedding)

/-- The coordinates of the `L²` field of `V ∈ H¹(ℂ³)`. -/
@[simp] theorem productCoordL2_productH1Embedding (V : ProductC3H1) (i : Fin 3) :
    productCoordL2 i (productH1Embedding V) = productScalarH1Embedding (V i) := by
  rw [productH1Embedding, ContinuousLinearMap.comp_apply, productCoordL2_productC3OfCoordsL2,
    mapWeightedProductCoords_apply]

/-- The stored array of `V ∈ H¹(ℂ³)` divided by the weight is the Fourier coefficient of `V`. -/
theorem productCoeffCLM_productH1Embedding (V : ProductC3H1) (n : TransverseFrequency) (k : ℤ)
    (i : Fin 3) :
    productCoeffCLM n k i (productH1Embedding V) = V i k n / (productH1Weight n k : ℂ) := by
  rw [← productScalarFourierAnalysisNested_coord_eq_productCoeffCLM,
    productCoordL2_productH1Embedding, productScalarFourierAnalysisNested_productScalarH1Embedding,
    productH1ValueFourierMultiplier]
  ring

/-- An `H¹` vector field is determined by its `L²` field. -/
theorem productH1Embedding_injective : Function.Injective productH1Embedding := by
  intro V W h
  refine PiLp.ext fun i ↦ productScalarH1Embedding_injective ?_
  rw [← productCoordL2_productH1Embedding, h, productCoordL2_productH1Embedding]

/-- The divergence `H¹(ℂ³) → L²`. -/
def productDivergenceFromH1 : ProductC3H1 →L[ℂ] ProductScalarL2 :=
  ∑ l, (productScalarPartialFromH1 l).comp (PiLp.proj 2 (fun _ : Fin 3 ↦ ProductScalarH1) l)

/-- `Div V = ∂₁V₁ + ∂₂V₂ + ∂₃V₃`. -/
theorem productDivergenceFromH1_apply (V : ProductC3H1) :
    productDivergenceFromH1 V = productScalarPartialFromH1 0 (V 0) +
      productScalarPartialFromH1 1 (V 1) + productScalarPartialFromH1 2 (V 2) := by
  rw [productDivergenceFromH1, Fin.sum_univ_three]
  rfl

/-- The Fourier coefficients of the divergence are `∑_l 2πi ξ_l V̂_l(ξ)`. -/
theorem productScalarFourierAnalysisNested_productDivergenceFromH1 (V : ProductC3H1) (k : ℤ)
    (n : TransverseFrequency) :
    productScalarFourierAnalysisNested (productDivergenceFromH1 V) k n =
      ∑ l, productPartialSymbol l n k * productCoeffCLM n k l (productH1Embedding V) := by
  have hadd : ∀ f g : ProductScalarL2, productScalarFourierAnalysisNested (f + g) k n =
      productScalarFourierAnalysisNested f k n + productScalarFourierAnalysisNested g k n :=
    fun f g ↦ congrArg (fun a : ProductScalarFourierL2 ↦ a k n) (map_add _ f g)
  simp only [productDivergenceFromH1_apply, hadd, Fin.sum_univ_three,
    hasProductScalarFlatDerivative_iff_nested.1 (hasProductScalarFlatDerivative_fromH1 _ _) k n,
    ← productScalarFourierAnalysisNested_coord_eq_productCoeffCLM,
    productCoordL2_productH1Embedding]

/-! ## The inclusion `H² ⊂ H¹` -/

/-- The inclusion `H²(ℂ³) → H¹(ℂ³)`. -/
def productH2ToH1 : ProductC3H2 →L[ℂ] ProductC3H1 :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 ↦ ProductScalarH1)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ productScalarH1ValueCoeffMap.comp (productH2WeightedCoord i))

/-- The stored array of the inclusion is `√(1 + |ξ|²) B̂(ξ)`. -/
theorem productH2ToH1_apply (B : ProductC3H2) (i : Fin 3) (k : ℤ) (n : TransverseFrequency) :
    productH2ToH1 B i k n =
      (productH1Weight n k : ℂ) * productCoeffCLM n k i (productH2Embedding B) := by
  have h : productH2ToH1 B i k n =
      productH1ValueFourierMultiplier n k * productH2WeightedCoeffs B i k n := rfl
  have hw := productH1Weight_ne_zero n k
  have hsq : (productH2Weight n k : ℂ) = productH1Weight n k * productH1Weight n k := by
    rw [productH1Weight_mul_self, productH2Weight_eq_one_add_energy]
    push_cast
    rfl
  rw [h, productH2WeightedCoeffs_apply, productH1ValueFourierMultiplier, hsq]
  field_simp

/-- The inclusion does not change the `L²` field. -/
@[simp] theorem productH1Embedding_productH2ToH1 (B : ProductC3H2) :
    productH1Embedding (productH2ToH1 B) = productH2Embedding B := by
  refine productC3L2_ext_coeff fun n k i ↦ ?_
  rw [productCoeffCLM_productH1Embedding, productH2ToH1_apply,
    mul_div_cancel_left₀ _ (productH1Weight_ne_zero n k)]

/-- The coordinates of the inclusion are the coordinates of the `H²` field. -/
@[simp] theorem productScalarH1Embedding_productH2ToH1 (B : ProductC3H2) (i : Fin 3) :
    productScalarH1Embedding (productH2ToH1 B i) = productCoordL2 i (productH2Embedding B) := by
  rw [← productCoordL2_productH1Embedding, productH1Embedding_productH2ToH1]

/-- The transverse derivatives of the inclusion are those of the `H²` field. -/
theorem productScalarPartialFromH1_castSucc_productH2ToH1 (B : ProductC3H2) (j : Fin 2)
    (i : Fin 3) :
    productScalarPartialFromH1 j.castSucc (productH2ToH1 B i) =
      productCoordL2 i (productTransverseDerivFromH2 j B) := by
  have h := hasProductScalarFlatDerivative_fromH1 j.castSucc (productH2ToH1 B i)
  refine h.unique (hasProductScalarFlatDerivative_iff_nested.2 fun k n ↦ ?_)
  rw [productScalarH1Embedding_productH2ToH1,
    productScalarFourierAnalysisNested_coord_eq_productCoeffCLM,
    productScalarFourierAnalysisNested_coord_eq_productCoeffCLM,
    productCoeffCLM_productTransverseDerivFromH2]
  fin_cases j <;> rfl

/-- The axial derivative of the inclusion is that of the `H²` field. -/
theorem productScalarPartialFromH1_two_productH2ToH1 (B : ProductC3H2) (i : Fin 3) :
    productScalarPartialFromH1 2 (productH2ToH1 B i) =
      productCoordL2 i (productAxialDerivFromH2 B) := by
  have h := hasProductScalarFlatDerivative_fromH1 2 (productH2ToH1 B i)
  refine h.unique (hasProductScalarFlatDerivative_iff_nested.2 fun k n ↦ ?_)
  rw [productScalarH1Embedding_productH2ToH1,
    productScalarFourierAnalysisNested_coord_eq_productCoeffCLM,
    productScalarFourierAnalysisNested_coord_eq_productCoeffCLM,
    productCoeffCLM_productAxialDerivFromH2]
  rfl

/-- The divergence of an `H²` field is the divergence of its inclusion in `H¹`. -/
theorem productDivergenceFromH1_productH2ToH1 (B : ProductC3H2) :
    productDivergenceFromH1 (productH2ToH1 B) = productDivergenceFromH2 B := by
  have h0 := productScalarPartialFromH1_castSucc_productH2ToH1 B 0 0
  have h1 := productScalarPartialFromH1_castSucc_productH2ToH1 B 1 1
  rw [productDivergenceFromH1_apply, productDivergenceFromH2_apply, Fin.sum_univ_two,
    productScalarPartialFromH1_two_productH2ToH1]
  exact congrArg₂ (fun f g : ProductScalarL2 ↦ f + g + _) h0 h1

end

end FastDynamo
