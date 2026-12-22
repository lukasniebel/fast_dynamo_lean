module

public import FastDynamo.Analysis.ProductW1Inf
public import FastDynamo.Operator.Compatibility

/-!
# The operator `B ↦ curl (u × B)` from `H²` to `L²_σ`

For a velocity `u ∈ W^{1,∞}(T³; ℝ³)` and `B ∈ H²` the paper's Lemma A.1 uses that
`curl (u × B)` lies in `L²_σ` and that `‖curl (u × B)‖₂ ≤ C ‖B‖_{H¹}`.  In the product model:

* `productCrossL2 a`: the bounded operator `V ↦ a × V` on `L²`, for `a ∈ L^∞(T³; ℝ³)`.
* `productDerivFromH2 l`: the weak derivative `∂_l : H² → L²`, `l : Fin 3`.
* `productCrossDeriv u l`: the field `(∂_l u) × B + u × ∂_l B`, the weak derivative `∂_l (u × B)`
  (`hasProductFlatDerivative_productCrossL2`).
* `productVelocityCurl u`: the operator `B ↦ curl (u × B)` from `H²` to `L²`, assembled from these
  derivatives.  Its image in `H⁻²` is the distributional curl of `u × B`
  (`productL2ToHMinus2_productVelocityCurl`), and its values are divergence-free
  (`productVelocityCurl_solenoidal`).
* `exists_norm_productVelocityCurl_le`: `‖curl (u × B)‖₂ ≤ C (‖B‖₂ + ∑_l ‖∂_l B‖₂)`.
* `productCrossL2_ofTransverse`: for an axially independent velocity `u × ·` is
  `productCrossWithVelocity u`.

No step uses that `u` is divergence-free.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

/-! ## Assembling vector fields from coordinates -/

/-- Three operators with values in the scalar `L²` space, read as the coordinates of one operator
with values in the vector-valued `L²` space. -/
def productOfCoordCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : Fin 3 → E →L[ℂ] ProductScalarL2) : E →L[ℂ] ProductC3L2 :=
  productC3OfCoordsL2.comp ((PiLp.continuousLinearEquiv 2 ℂ
    (fun _ : Fin 3 ↦ ProductScalarL2)).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi T))

/-- The coordinates of the assembled operator. -/
@[simp] theorem productCoordL2_productOfCoordCLM {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (T : Fin 3 → E →L[ℂ] ProductScalarL2) (x : E) (i : Fin 3) :
    productCoordL2 i (productOfCoordCLM T x) = T i x := by
  rw [productOfCoordCLM, ContinuousLinearMap.comp_apply, productCoordL2_productC3OfCoordsL2]
  rfl

/-- Fields with equal coordinates are equal. -/
theorem productC3L2_ext_coord {V W : ProductC3L2}
    (h : ∀ i, productCoordL2 i V = productCoordL2 i W) : V = W := by
  refine productC3L2_ext_coeff fun n k i ↦ ?_
  rw [productCoeffCLM_eq_flatCoordAnalysis, productCoeffCLM_eq_flatCoordAnalysis, h i]

/-! ## Cross products and first derivatives -/

/-- The `k`-th coordinate `a_{k+1} V_{k+2} - a_{k+2} V_{k+1}` of `a × V`, indices modulo `3`. -/
def productCrossCoord (a : ProductR3LInf) (k : Fin 3) : ProductC3L2 →L[ℂ] ProductScalarL2 :=
  (scalarMulProduct (productRealCoordLInf (k + 1) a)).comp (productCoordL2 (k + 2)) -
    (scalarMulProduct (productRealCoordLInf (k + 2) a)).comp (productCoordL2 (k + 1))

/-- The cross product `V ↦ a × V` with an essentially bounded real field, on `L²`. -/
def productCrossL2 (a : ProductR3LInf) : ProductC3L2 →L[ℂ] ProductC3L2 :=
  productOfCoordCLM (productCrossCoord a)

/-- The coordinates of `a × V`. -/
theorem productCoordL2_productCrossL2 (a : ProductR3LInf) (V : ProductC3L2) (k : Fin 3) :
    productCoordL2 k (productCrossL2 a V) =
      scalarMulProduct (productRealCoordLInf (k + 1) a) (productCoordL2 (k + 2) V) -
        scalarMulProduct (productRealCoordLInf (k + 2) a) (productCoordL2 (k + 1) V) := by
  rw [productCrossL2, productCoordL2_productOfCoordCLM]
  rfl

/-- The weak derivative `∂_l : H² → L²`. -/
def productDerivFromH2 : Fin 3 → (ProductC3H2 →L[ℂ] ProductC3L2) :=
  Fin.lastCases (motive := fun _ ↦ ProductC3H2 →L[ℂ] ProductC3L2) productAxialDerivFromH2
    productTransverseDerivFromH2

/-- `productDerivFromH2 l B` is the weak derivative `∂_l B`, coordinate by coordinate. -/
theorem hasProductFlatDerivative_productDerivFromH2 (B : ProductC3H2) (l i : Fin 3) :
    HasProductScalarFlatDerivative l (productCoordL2 i (productH2Embedding B))
      (productCoordL2 i (productDerivFromH2 l B)) := by
  induction l using Fin.lastCases with
  | last =>
    rw [productDerivFromH2, Fin.lastCases_last]
    exact productH2Coord_hasFlatAxialDerivative B i
  | cast j =>
    rw [productDerivFromH2, Fin.lastCases_castSucc]
    exact productH2Coord_hasFlatTransverseDerivative B j i

variable (u : ProductRealW1Inf)

/-- The field `(∂_l u) × B + u × ∂_l B`, for `B ∈ H²`. -/
def productCrossDeriv (l : Fin 3) : ProductC3H2 →L[ℂ] ProductC3L2 :=
  (productCrossL2 (u.deriv l)).comp productH2Embedding +
    (productCrossL2 u.value).comp (productDerivFromH2 l)

/-- **Leibniz rule for the cross product**: `∂_l (u × B) = (∂_l u) × B + u × ∂_l B`. -/
theorem hasProductFlatDerivative_productCrossL2 (B : ProductC3H2) (l k : Fin 3) :
    HasProductScalarFlatDerivative l
      (productCoordL2 k (productCrossL2 u.value (productH2Embedding B)))
      (productCoordL2 k (productCrossDeriv u l B)) := by
  have h := (hasProductFlatDerivative_scalarMul (u.weakDeriv l (k + 1))
      (hasProductFlatDerivative_productDerivFromH2 B l (k + 2))).sub
    (hasProductFlatDerivative_scalarMul (u.weakDeriv l (k + 2))
      (hasProductFlatDerivative_productDerivFromH2 B l (k + 1)))
  rw [productCoordL2_productCrossL2]
  convert h using 1
  rw [productCrossDeriv, add_apply, map_add, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, productCoordL2_productCrossL2, productCoordL2_productCrossL2]
  abel

/-! ## The curl -/

/-- The curl of a field with weak gradient `G`: the `i`-th coordinate is
`(G_{i+1})_{i+2} - (G_{i+2})_{i+1}`, indices modulo `3`. -/
def productCurlOfGradient : (Fin 3 → ProductC3L2) →L[ℂ] ProductC3L2 :=
  productOfCoordCLM fun i ↦
    (productCoordL2 (i + 2)).comp (ContinuousLinearMap.proj (i + 1)) -
      (productCoordL2 (i + 1)).comp (ContinuousLinearMap.proj (i + 2))

/-- The coordinates of the curl of a field with weak gradient `G`. -/
theorem productCoordL2_productCurlOfGradient (G : Fin 3 → ProductC3L2) (i : Fin 3) :
    productCoordL2 i (productCurlOfGradient G) =
      productCoordL2 (i + 2) (G (i + 1)) - productCoordL2 (i + 1) (G (i + 2)) := by
  rw [productCurlOfGradient, productCoordL2_productOfCoordCLM, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.proj_apply]

/-- The operator `B ↦ curl (u × B)` from `H²` to `L²`. -/
def productVelocityCurl : ProductC3H2 →L[ℂ] ProductC3L2 :=
  productCurlOfGradient.comp (ContinuousLinearMap.pi (productCrossDeriv u))

/-- The coordinates of `curl (u × B)` are differences of weak derivatives of `u × B`. -/
theorem productCoordL2_productVelocityCurl (B : ProductC3H2) (i : Fin 3) :
    productCoordL2 i (productVelocityCurl u B) =
      productCoordL2 (i + 2) (productCrossDeriv u (i + 1) B) -
        productCoordL2 (i + 1) (productCrossDeriv u (i + 2) B) :=
  productCoordL2_productCurlOfGradient (fun l ↦ productCrossDeriv u l B) i

/-- The Fourier coefficients of `curl (u × B)`: at the frequency `m` the `i`-th coordinate is
`2πi m_{i+1} (u × B)^_{i+2} - 2πi m_{i+2} (u × B)^_{i+1}`. -/
theorem productScalarFourierAnalysisFlat_productVelocityCurl (B : ProductC3H2) (i : Fin 3)
    (m : FlatTorus3Frequency) :
    productScalarFourierAnalysisFlat (productCoordL2 i (productVelocityCurl u B)) m =
      (2 * Real.pi * Complex.I * (m (i + 1) : ℂ)) * productScalarFourierAnalysisFlat
          (productCoordL2 (i + 2) (productCrossL2 u.value (productH2Embedding B))) m -
        (2 * Real.pi * Complex.I * (m (i + 2) : ℂ)) * productScalarFourierAnalysisFlat
          (productCoordL2 (i + 1) (productCrossL2 u.value (productH2Embedding B))) m := by
  have h := map_sub (productFlatScalarCoeffCLM m)
    (productCoordL2 (i + 2) (productCrossDeriv u (i + 1) B))
    (productCoordL2 (i + 1) (productCrossDeriv u (i + 2) B))
  rw [← productCoordL2_productVelocityCurl] at h
  refine h.trans (congrArg₂ (· - ·) ?_ ?_)
  · exact hasProductFlatDerivative_productCrossL2 u B (i + 1) (i + 2) m
  · exact hasProductFlatDerivative_productCrossL2 u B (i + 2) (i + 1) m

/-- The values of `B ↦ curl (u × B)` are divergence-free. -/
theorem productVelocityCurl_solenoidal (B : ProductC3H2) :
    IsProductSolenoidal (productVelocityCurl u B) := by
  intro n k
  have h₀ := productScalarFourierAnalysisFlat_productVelocityCurl u B 0 (Fin.snoc n k)
  have h₁ := productScalarFourierAnalysisFlat_productVelocityCurl u B 1 (Fin.snoc n k)
  have h₂ := productScalarFourierAnalysisFlat_productVelocityCurl u B 2 (Fin.snoc n k)
  have e₀ : (Fin.snoc n k : FlatTorus3Frequency) 0 = n 0 :=
    Fin.snoc_castSucc (α := fun _ ↦ ℤ) k n 0
  have e₁ : (Fin.snoc n k : FlatTorus3Frequency) 1 = n 1 :=
    Fin.snoc_castSucc (α := fun _ ↦ ℤ) k n 1
  have e₂ : (Fin.snoc n k : FlatTorus3Frequency) 2 = k := Fin.snoc_last (α := fun _ ↦ ℤ) k n
  simp only [zero_add, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, e₀, e₁, e₂] at h₀ h₁ h₂
  rw [Fin.sum_univ_two, Fin.castSucc_zero, show Fin.castSucc (1 : Fin 2) = (1 : Fin 3) from rfl,
    productCoeffCLM_eq_flatCoordAnalysis, productCoeffCLM_eq_flatCoordAnalysis,
    productCoeffCLM_eq_flatCoordAnalysis, h₀, h₁, h₂]
  ring

/-- **In `H⁻²` the field `productVelocityCurl u B` is the distributional curl of `u × B`.** -/
theorem productL2ToHMinus2_productVelocityCurl (B : ProductC3H2) :
    productL2ToHMinus2 (productVelocityCurl u B) =
      productWeakCurl (productCrossL2 u.value (productH2Embedding B)) := by
  refine PiLp.ext fun i ↦ lp.ext (funext fun k ↦ lp.ext (funext fun n ↦ ?_))
  have h := productScalarFourierAnalysisFlat_productVelocityCurl u B i (Fin.snoc n k)
  have e₀ : (Fin.snoc n k : FlatTorus3Frequency) 0 = n 0 :=
    Fin.snoc_castSucc (α := fun _ ↦ ℤ) k n 0
  have e₁ : (Fin.snoc n k : FlatTorus3Frequency) 1 = n 1 :=
    Fin.snoc_castSucc (α := fun _ ↦ ℤ) k n 1
  have e₂ : (Fin.snoc n k : FlatTorus3Frequency) 2 = k := Fin.snoc_last (α := fun _ ↦ ℤ) k n
  rw [productL2ToHMinus2_apply, productCoeffCLM_eq_flatCoordAnalysis, h]
  fin_cases i
  · refine Eq.trans ?_ (productWeakCurl_apply_zero _ k n).symm
    simp only [Fin.zero_eta, zero_add, e₁, e₂, productCoeffCLM_eq_flatCoordAnalysis]
  · refine Eq.trans ?_ (productWeakCurl_apply_one _ k n).symm
    simp only [Fin.mk_one, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      e₀, e₂, productCoeffCLM_eq_flatCoordAnalysis]
  · refine Eq.trans ?_ (productWeakCurl_apply_two _ k n).symm
    simp only [Fin.reduceFinMk, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl, e₀, e₁, productCoeffCLM_eq_flatCoordAnalysis]

/-- **First-order bound for the curl term**: `‖curl (u × B)‖₂ ≤ C (‖B‖₂ + ∑_l ‖∂_l B‖₂)`, with a
constant that depends only on `u`. -/
theorem exists_norm_productVelocityCurl_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ProductC3H2, ‖productVelocityCurl u B‖ ≤
      C * (‖productH2Embedding B‖ + ∑ l, ‖productDerivFromH2 l B‖) := by
  set K : ℝ := ‖productCrossL2 u.value‖ + ∑ l, ‖productCrossL2 (u.deriv l)‖
  have hsum : 0 ≤ ∑ l, ‖productCrossL2 (u.deriv l)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hK : 0 ≤ K := add_nonneg (norm_nonneg _) hsum
  refine ⟨‖productCurlOfGradient‖ * K, mul_nonneg (norm_nonneg _) hK, fun B ↦ ?_⟩
  have hS : 0 ≤ ∑ l, ‖productDerivFromH2 l B‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rw [mul_assoc]
  refine (productCurlOfGradient.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ ?_)
      (norm_nonneg _))
  have h₁ : ‖productCrossL2 (u.deriv l)‖ ≤ K :=
    (Finset.single_le_sum (fun l _ ↦ norm_nonneg (productCrossL2 (u.deriv l)))
      (Finset.mem_univ l)).trans (le_add_of_nonneg_left (norm_nonneg _))
  have h₂ : ‖productCrossL2 u.value‖ ≤ K := le_add_of_nonneg_right hsum
  have h₃ : ‖productDerivFromH2 l B‖ ≤ ∑ l, ‖productDerivFromH2 l B‖ :=
    Finset.single_le_sum (fun l _ ↦ norm_nonneg (productDerivFromH2 l B)) (Finset.mem_univ l)
  calc ‖productCrossDeriv u l B‖
      ≤ ‖productCrossL2 (u.deriv l)‖ * ‖productH2Embedding B‖ +
          ‖productCrossL2 u.value‖ * ‖productDerivFromH2 l B‖ :=
        (norm_add_le _ _).trans (add_le_add ((productCrossL2 _).le_opNorm _)
          ((productCrossL2 _).le_opNorm _))
    _ ≤ K * ‖productH2Embedding B‖ + K * ∑ l, ‖productDerivFromH2 l B‖ := by gcongr
    _ = K * (‖productH2Embedding B‖ + ∑ l, ‖productDerivFromH2 l B‖) := by ring

/-! ## Axially independent velocities -/

/-- For an axially independent velocity the cross product is `productCrossWithVelocity`. -/
theorem productCrossL2_ofTransverse (u : TransverseRealW1Inf) :
    productCrossL2 (ProductRealW1Inf.ofTransverse u).value = productCrossWithVelocity u := by
  refine ContinuousLinearMap.ext fun V ↦ productC3L2_ext_coord fun i ↦ ?_
  rw [productCoordL2_productCrossL2, productRealCoordLInf_ofTransverse_value,
    productRealCoordLInf_ofTransverse_value]
  fin_cases i
  · exact (productCoordL2_productCrossWithVelocity_zero u V).symm
  · exact (productCoordL2_productCrossWithVelocity_one u V).symm
  · exact (productCoordL2_productCrossWithVelocity_two u V).symm

end

end FastDynamo
