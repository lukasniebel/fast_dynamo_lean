/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Analysis.ProductVectorH1
public import FastDynamo.Operator.HorizontalSector

/-!
# The field `V = e^{2πiKx₃}(h, b₃)` of `lem:axial-recovery`

For `h ∈ H²(T²; ℂ²)` and `K ≠ 0` this module constructs the objects of the statement of
`lem:axial-recovery` (Lemma 8.1), `b₃ = -Div⊥h/(2πiK)`, `b = (h, b₃)` and `V = e^{2πiKx₃} b`, and
proves the first line of its proof: `V ∈ H¹(T³; ℂ³)` and `Div V = 0`.

* `transverseVecSecondDerivFromH2 ι j m`: the second transverse derivative `∂_j∂_m : H² → L²`;
* `horizontalDivergenceFromH2`, `horizontalDivergenceDerivFromH2 j`: the transverse divergence
  `Div⊥h ∈ L²` and its weak derivatives `∂_j Div⊥h ∈ L²`;
* `axialRecoveredComponent K h`: the component `b₃`;
* `transverseSnocL2 h f`: the three-component field `(h, f)`;
* `axialRecoveredField K h : ProductC3H1`: the field `V`, with
  `productH1Embedding_axialRecoveredField` and
  `productDivergenceFromH1_axialRecoveredField`.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Bounded second transverse derivatives -/

/-- The Fourier multiplier of `∂_j∂_m` acting on the stored order-two certificate. -/
def transverseSecondDerivFourierMultiplier (j m : Fin 2) (n : TransverseFrequency) : ℂ :=
  (2 * Real.pi * Complex.I * (n j : ℂ)) * (2 * Real.pi * Complex.I * (n m : ℂ)) /
    (transverseH2Weight n : ℂ)

/--
The symbol `(2πi n_j)(2πi n_m)` divided by the order-two weight has modulus at most one, by
`4π²|n_j||n_m| ≤ 4π²|n|² ≤ transverseH2Weight n`.  This is why second derivatives are bounded
maps out of the periodic `H²` graph.
-/
lemma norm_transverseSecondDerivFourierMultiplier_le_one (j m : Fin 2)
    (n : TransverseFrequency) :
    ‖transverseSecondDerivFourierMultiplier j m n‖ ≤ 1 := by
  have hsq : ∀ i : Fin 2, (n i : ℝ) ^ 2 ≤ ∑ q, (n q : ℝ) ^ 2 := fun i =>
    Finset.single_le_sum (fun q _ => sq_nonneg (n q : ℝ)) (Finset.mem_univ i)
  have hprod : |(n j : ℝ)| * |(n m : ℝ)| ≤ ∑ q, (n q : ℝ) ^ 2 := by
    have h1 := hsq j
    have h2 := hsq m
    nlinarith [sq_nonneg (|(n j : ℝ)| - |(n m : ℝ)|), sq_abs (n j : ℝ), sq_abs (n m : ℝ)]
  have hpi : (0 : ℝ) ≤ (2 * Real.pi) ^ 2 := sq_nonneg _
  have hkey : (2 * Real.pi) ^ 2 * (|(n j : ℝ)| * |(n m : ℝ)|) ≤ transverseH2Weight n := by
    have hmul := mul_le_mul_of_nonneg_left hprod hpi
    unfold transverseH2Weight transverseFrequencyEnergy
    linarith
  have hq : ∀ q : Fin 2,
      ‖2 * (Real.pi : ℂ) * Complex.I * (n q : ℂ)‖ = 2 * Real.pi * |(n q : ℝ)| := by
    intro q
    rw [norm_mul, norm_mul, norm_mul]
    simp [abs_of_pos Real.pi_pos]
  rw [transverseSecondDerivFourierMultiplier, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (transverseH2Weight_pos n)]
  refine (div_le_one (transverseH2Weight_pos n)).2 ?_
  rw [norm_mul, hq j, hq m]
  calc (2 * Real.pi * |(n j : ℝ)|) * (2 * Real.pi * |(n m : ℝ)|)
      = (2 * Real.pi) ^ 2 * (|(n j : ℝ)| * |(n m : ℝ)|) := by ring
    _ ≤ transverseH2Weight n := hkey

/-- Bounded scalar coefficient map realizing the second transverse derivative `∂_j∂_m`. -/
def transverseSecondDerivCoeffMap (j m : Fin 2) :
    TransverseScalarFourierL2 →L[ℂ] TransverseScalarFourierL2 :=
  lp.mapCLM 2
    (fun n => (ContinuousLinearMap.lsmul ℂ ℂ)
      (transverseSecondDerivFourierMultiplier j m n))
    zero_le_one
    (fun n => (ContinuousLinearMap.opNorm_lsmul_apply_le
      (E := ℂ) (transverseSecondDerivFourierMultiplier j m n)).trans
        (norm_transverseSecondDerivFourierMultiplier_le_one j m n))

/-- The second-derivative coefficient map acts diagonally. -/
@[simp] theorem transverseSecondDerivCoeffMap_apply (j m : Fin 2)
    (a : TransverseScalarFourierL2) (n : TransverseFrequency) :
    transverseSecondDerivCoeffMap j m a n =
      transverseSecondDerivFourierMultiplier j m n * a n :=
  rfl

/-- The Fourier-characterized second transverse derivative `∂_j∂_m` as a bounded map
`H² → L²`, at an arbitrary finite fibre. -/
def transverseVecSecondDerivFromH2 (ι : Type*) [Fintype ι] [DecidableEq ι] (j m : Fin 2) :
    TransverseVecH2 ι →L[ℂ] TransverseVecL2 ι :=
  transverseVecOfCoordsL2.comp
    ((mapWeightedTransverseCoords
      (transverseScalarFourierSynthesis.comp (transverseSecondDerivCoeffMap j m))).comp
        transverseH2WeightedCoeffs)

/-- Fourier characterization of the second transverse derivative. -/
theorem transverseCoeffCLM_transverseVecSecondDerivFromH2 (j m : Fin 2)
    (b : TransverseVecH2 ι) (n : TransverseFrequency) (i : ι) :
    transverseCoeffCLM n i (transverseVecSecondDerivFromH2 ι j m b) =
      (2 * Real.pi * Complex.I * (n j : ℂ)) * (2 * Real.pi * Complex.I * (n m : ℂ)) *
        transverseCoeffCLM n i (transverseH2Embedding b) := by
  have hw : (transverseH2Weight n : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (transverseH2Weight_pos n))
  have hstep : transverseCoeffCLM n i (transverseVecSecondDerivFromH2 ι j m b) =
      transverseSecondDerivFourierMultiplier j m n *
        ((transverseH2Weight n : ℂ) *
          transverseCoeffCLM n i (transverseH2Embedding b)) := by
    change transverseScalarCoeffCLM n (transverseCoordL2 i
      (transverseVecOfCoordsL2
        (mapWeightedTransverseCoords
          (transverseScalarFourierSynthesis.comp (transverseSecondDerivCoeffMap j m))
          (transverseH2WeightedCoeffs b)))) = _
    rw [transverseCoordL2_transverseVecOfCoordsL2, mapWeightedTransverseCoords_apply,
      ContinuousLinearMap.comp_apply, transverseScalarCoeffCLM_synthesis,
      transverseSecondDerivCoeffMap_apply, transverseH2WeightedCoeffs_apply]
  rw [hstep, transverseSecondDerivFourierMultiplier, div_mul_eq_mul_div, mul_div_assoc,
    mul_comm (transverseH2Weight n : ℂ) (transverseCoeffCLM n i (transverseH2Embedding b)),
    mul_div_assoc, div_self hw, mul_one]

/-! ## The transverse divergence of a horizontal `H²` field -/

/-- The transverse divergence `Div⊥h = ∑_{j<2} ∂_j h_j` of a two-component `H²` field
(statement of `lem:axial-recovery`). -/
def horizontalDivergenceFromH2 : TransverseC2H2 →L[ℂ] TransverseScalarL2 :=
  ∑ j : Fin 2,
    (transverseCoordL2 (ι := Fin 2) j).comp (transverseVecDerivFromH2 (Fin 2) j)

/-- Fourier coefficients of the transverse divergence. -/
theorem transverseScalarCoeffCLM_horizontalDivergenceFromH2 (h : TransverseC2H2)
    (n : TransverseFrequency) :
    transverseScalarCoeffCLM n (horizontalDivergenceFromH2 h) =
      ∑ j : Fin 2, (2 * Real.pi * Complex.I * (n j : ℂ)) *
        transverseCoeffCLM n j (transverseH2Embedding h) := by
  rw [horizontalDivergenceFromH2, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact transverseCoeffCLM_transverseDerivFromH2 j h n j

/-- The `j`-th derivative `∂_j Div⊥h = ∑_{m<2} ∂_j∂_m h_m` of the transverse divergence. -/
def horizontalDivergenceDerivFromH2 (j : Fin 2) :
    TransverseC2H2 →L[ℂ] TransverseScalarL2 :=
  ∑ m : Fin 2,
    (transverseCoordL2 (ι := Fin 2) m).comp (transverseVecSecondDerivFromH2 (Fin 2) j m)

/-- Fourier coefficients of the derivative of the transverse divergence. -/
theorem transverseScalarCoeffCLM_horizontalDivergenceDerivFromH2 (j : Fin 2)
    (h : TransverseC2H2) (n : TransverseFrequency) :
    transverseScalarCoeffCLM n (horizontalDivergenceDerivFromH2 j h) =
      ∑ m : Fin 2, (2 * Real.pi * Complex.I * (n j : ℂ)) *
        ((2 * Real.pi * Complex.I * (n m : ℂ)) *
          transverseCoeffCLM n m (transverseH2Embedding h)) := by
  rw [horizontalDivergenceDerivFromH2, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm : transverseScalarCoeffCLM n
      (((transverseCoordL2 (ι := Fin 2) m).comp
        (transverseVecSecondDerivFromH2 (Fin 2) j m)) h) =
      (2 * Real.pi * Complex.I * (n j : ℂ)) * (2 * Real.pi * Complex.I * (n m : ℂ)) *
        transverseCoeffCLM n m (transverseH2Embedding h) :=
    transverseCoeffCLM_transverseVecSecondDerivFromH2 j m h n m
  rw [hm]
  ring

/--
`horizontalDivergenceDerivFromH2 j h` is the `j`-th periodic weak derivative of
`Div⊥h`, in the Fourier-coefficient formulation of
`FastDynamo/Analysis/WeakLeibniz.lean`.
-/
theorem horizontalDivergenceFromH2_hasScalarFourierDerivative (j : Fin 2)
    (h : TransverseC2H2) :
    HasTransverseScalarFourierDerivative j (horizontalDivergenceFromH2 h)
      (horizontalDivergenceDerivFromH2 j h) := by
  intro n
  rw [transverseScalarCoeffCLM_horizontalDivergenceDerivFromH2,
    transverseScalarCoeffCLM_horizontalDivergenceFromH2, transverseFourierDerivMultiplier,
    Finset.mul_sum]

/-! ## The recovered axial component -/

/-- The axial Fourier multiplier `2πiK` is nonzero for a nonzero axial index. -/
theorem axialMultiplier_ne_zero {K : ℤ} (hK : K ≠ 0) : axialMultiplier K ≠ 0 := by
  rw [axialMultiplier]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
  · exact_mod_cast Real.pi_ne_zero
  · exact_mod_cast hK

/--
**The recovered axial magnetic component** `b₃ = -Div⊥h/(2πiK)` of `lem:axial-recovery`, as an
`L²` field.
-/
def axialRecoveredComponent (K : ℤ) (h : TransverseC2H2) : TransverseScalarL2 :=
  -(axialMultiplier K)⁻¹ • horizontalDivergenceFromH2 h

/-- The `j`-th periodic weak derivative of the recovered axial component. -/
def axialRecoveredComponentDeriv (K : ℤ) (j : Fin 2) (h : TransverseC2H2) :
    TransverseScalarL2 :=
  -(axialMultiplier K)⁻¹ • horizontalDivergenceDerivFromH2 j h

/-- The recovered axial component has `L²` periodic weak derivatives of every transverse
direction. -/
theorem axialRecoveredComponent_hasScalarFourierDerivative (K : ℤ) (j : Fin 2)
    (h : TransverseC2H2) :
    HasTransverseScalarFourierDerivative j (axialRecoveredComponent K h)
      (axialRecoveredComponentDeriv K j h) := by
  intro n
  rw [axialRecoveredComponent, axialRecoveredComponentDeriv, map_smul, map_smul,
    horizontalDivergenceFromH2_hasScalarFourierDerivative j h n]
  simp only [smul_eq_mul]
  ring

/-- The defining relation `2πiK b₃ = -Div⊥h` of the recovered axial component. -/
theorem axialMultiplier_smul_axialRecoveredComponent {K : ℤ} (hK : K ≠ 0)
    (h : TransverseC2H2) :
    axialMultiplier K • axialRecoveredComponent K h = -horizontalDivergenceFromH2 h := by
  rw [axialRecoveredComponent, smul_smul, mul_neg, mul_inv_cancel₀ (axialMultiplier_ne_zero hK)]
  simp

/-! ## The three-component coordinate assembly -/

/-- Append a scalar coordinate to two scalar coordinates. -/
def transverseSnocCoords (a : Fin 2 → TransverseScalarL2) (f : TransverseScalarL2) :
    TransverseC3CoordinateL2 :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ : Fin 3 => TransverseScalarL2) a f)

/-- The appended coordinate array reads off as `Fin.snoc`. -/
@[simp] theorem transverseSnocCoords_apply (a : Fin 2 → TransverseScalarL2)
    (f : TransverseScalarL2) (i : Fin 3) :
    transverseSnocCoords a f i =
      Fin.snoc (α := fun _ : Fin 3 => TransverseScalarL2) a f i :=
  rfl

/-- The three-component `L²` field `(h, f)` built from a two-component field and a scalar. -/
def transverseSnocL2 (h : TransverseC2L2) (f : TransverseScalarL2) : TransverseC3L2 :=
  transverseVecOfCoordsL2
    (transverseSnocCoords (fun j : Fin 2 => transverseCoordL2 j h) f)

/-- The horizontal coordinates of `(h, f)` are those of `h`. -/
@[simp] theorem transverseCoordL2_transverseSnocL2_castSucc (h : TransverseC2L2)
    (f : TransverseScalarL2) (j : Fin 2) :
    transverseCoordL2 j.castSucc (transverseSnocL2 h f) = transverseCoordL2 j h := by
  rw [transverseSnocL2, transverseCoordL2_transverseVecOfCoordsL2, transverseSnocCoords_apply,
    Fin.snoc_castSucc]

/-- The axial coordinate of `(h, f)` is `f`. -/
@[simp] theorem transverseCoordL2_transverseSnocL2_last (h : TransverseC2L2)
    (f : TransverseScalarL2) :
    transverseCoordL2 (2 : Fin 3) (transverseSnocL2 h f) = f := by
  rw [transverseSnocL2, transverseCoordL2_transverseVecOfCoordsL2, transverseSnocCoords_apply]
  exact Fin.snoc_last _ _

/-- The horizontal Fourier coefficients of `(h, f)` are those of `h`. -/
theorem transverseCoeffCLM_transverseSnocL2_castSucc (h : TransverseC2L2)
    (f : TransverseScalarL2) (n : TransverseFrequency) (j : Fin 2) :
    transverseCoeffCLM n j.castSucc (transverseSnocL2 h f) = transverseCoeffCLM n j h := by
  change transverseScalarCoeffCLM n (transverseCoordL2 j.castSucc (transverseSnocL2 h f)) =
    transverseScalarCoeffCLM n (transverseCoordL2 j h)
  rw [transverseCoordL2_transverseSnocL2_castSucc]

/-- The horizontal projection of `(h, f)` is `h`. -/
theorem horizontalProjL2_transverseSnocL2 (h : TransverseC2L2) (f : TransverseScalarL2) :
    horizontalProjL2 (transverseSnocL2 h f) = h := by
  apply transverseVecL2_ext_coeff
  intro n j
  rw [transverseCoeffCLM_horizontalProjL2, transverseCoeffCLM_transverseSnocL2_castSucc]

/-! ## The field `V` -/

/-- The three partial derivatives of an axial lift `e^{2πiKx₃} f(y)`, given `∂₁f` and `∂₂f`. -/
def axialLiftPartials (K : ℤ) (f : TransverseScalarL2) (df : Fin 2 → TransverseScalarL2) :
    Fin 3 → ProductScalarL2 :=
  ![scalarAxialLiftL2 K (df 0), scalarAxialLiftL2 K (df 1),
    scalarAxialLiftL2 K (axialMultiplier K • f)]

/-- `axialLiftPartials K f df` are the weak partial derivatives of `e^{2πiKx₃} f`. -/
theorem hasProductScalarFlatDerivative_axialLift (K : ℤ) {f : TransverseScalarL2}
    {df : Fin 2 → TransverseScalarL2}
    (h : ∀ j, HasTransverseScalarFourierDerivative j f (df j)) (l : Fin 3) :
    HasProductScalarFlatDerivative l (scalarAxialLiftL2 K f) (axialLiftPartials K f df l) := by
  rw [hasProductScalarFlatDerivative_iff_nested]
  fin_cases l
  · exact (h 0).axialLift K
  · exact (h 1).axialLift K
  · intro k n
    change productScalarFourierAnalysisNested (scalarAxialLiftL2 K (axialMultiplier K • f)) k n =
      2 * Real.pi * Complex.I * (k : ℂ) *
        productScalarFourierAnalysisNested (scalarAxialLiftL2 K f) k n
    rw [productScalarFourierAnalysisNested_scalarAxialLift,
      productScalarFourierAnalysisNested_scalarAxialLift]
    by_cases hk : k = K
    · simp [hk, axialMultiplier]
    · simp [hk]

/-- The three-component amplitude `b = (h, b₃)` as an `L²` field. -/
def axialRecoveredAmplitude (K : ℤ) (h : TransverseC2H2) : TransverseC3L2 :=
  transverseSnocL2 (transverseH2Embedding h) (axialRecoveredComponent K h)

/-- The weak derivative `∂_j b = (∂_j h, ∂_j b₃)`. -/
def axialRecoveredAmplitudeDeriv (K : ℤ) (h : TransverseC2H2) (j : Fin 2) : TransverseC3L2 :=
  transverseSnocL2 (transverseVecDerivFromH2 (Fin 2) j h) (axialRecoveredComponentDeriv K j h)

/-- `b = (h, b₃)` has weak derivatives in `L²`. -/
theorem axialRecoveredAmplitude_hasScalarFourierDerivative (K : ℤ) (h : TransverseC2H2)
    (i : Fin 3) (j : Fin 2) :
    HasTransverseScalarFourierDerivative j
      (transverseCoordL2 i (axialRecoveredAmplitude K h))
      (transverseCoordL2 i (axialRecoveredAmplitudeDeriv K h j)) := by
  refine Fin.lastCases ?_ (fun m ↦ ?_) i
  · change HasTransverseScalarFourierDerivative j
      (transverseCoordL2 (2 : Fin 3) (axialRecoveredAmplitude K h))
      (transverseCoordL2 (2 : Fin 3) (axialRecoveredAmplitudeDeriv K h j))
    rw [axialRecoveredAmplitude, axialRecoveredAmplitudeDeriv,
      transverseCoordL2_transverseSnocL2_last, transverseCoordL2_transverseSnocL2_last]
    exact axialRecoveredComponent_hasScalarFourierDerivative K j h
  · rw [axialRecoveredAmplitude, axialRecoveredAmplitudeDeriv,
      transverseCoordL2_transverseSnocL2_castSucc, transverseCoordL2_transverseSnocL2_castSucc]
    intro n
    exact transverseCoeffCLM_transverseDerivFromH2 j h n m

/-- The field `V = e^{2πiKx₃}(h, b₃) ∈ H¹(T³; ℂ³)` of `lem:axial-recovery`. -/
def axialRecoveredField (K : ℤ) (h : TransverseC2H2) : ProductC3H1 :=
  WithLp.toLp 2 fun i ↦
    productScalarH1OfPartials
      (scalarAxialLiftL2 K (transverseCoordL2 i (axialRecoveredAmplitude K h)))
      (axialLiftPartials K (transverseCoordL2 i (axialRecoveredAmplitude K h))
        fun j ↦ transverseCoordL2 i (axialRecoveredAmplitudeDeriv K h j))

/-- The coordinates of `V` are the axial lifts of the coordinates of `b`. -/
theorem productScalarH1Embedding_axialRecoveredField (K : ℤ) (h : TransverseC2H2) (i : Fin 3) :
    productScalarH1Embedding (axialRecoveredField K h i) =
      scalarAxialLiftL2 K (transverseCoordL2 i (axialRecoveredAmplitude K h)) :=
  productScalarH1Embedding_ofPartials (hasProductScalarFlatDerivative_axialLift K
    (axialRecoveredAmplitude_hasScalarFourierDerivative K h i))

/-- The partial derivatives of the coordinates of `V`. -/
theorem productScalarPartialFromH1_axialRecoveredField (K : ℤ) (h : TransverseC2H2)
    (l i : Fin 3) :
    productScalarPartialFromH1 l (axialRecoveredField K h i) =
      axialLiftPartials K (transverseCoordL2 i (axialRecoveredAmplitude K h))
        (fun j ↦ transverseCoordL2 i (axialRecoveredAmplitudeDeriv K h j)) l :=
  productScalarPartialFromH1_ofPartials (hasProductScalarFlatDerivative_axialLift K
    (axialRecoveredAmplitude_hasScalarFourierDerivative K h i)) l

/-- The `L²` field of `V` is the axial lift of `b`. -/
theorem productH1Embedding_axialRecoveredField (K : ℤ) (h : TransverseC2H2) :
    productH1Embedding (axialRecoveredField K h) = axialLiftL2 K (axialRecoveredAmplitude K h) := by
  refine productC3L2_ext_coeff fun n k i ↦ ?_
  rw [← productScalarFourierAnalysisNested_coord_eq_productCoeffCLM,
    ← productScalarFourierAnalysisNested_coord_eq_productCoeffCLM,
    productCoordL2_productH1Embedding, productScalarH1Embedding_axialRecoveredField,
    productCoordL2_axialLiftL2]

/-- **`Div V = 0`** by the definition of `b₃`. -/
theorem productDivergenceFromH1_axialRecoveredField {K : ℤ} (hK : K ≠ 0) (h : TransverseC2H2) :
    productDivergenceFromH1 (axialRecoveredField K h) = 0 := by
  have hdiv : transverseCoordL2 (0 : Fin 3) (axialRecoveredAmplitudeDeriv K h 0) +
      transverseCoordL2 (1 : Fin 3) (axialRecoveredAmplitudeDeriv K h 1) =
        horizontalDivergenceFromH2 h := by
    rw [horizontalDivergenceFromH2, Fin.sum_univ_two]
    exact congrArg₂ (· + ·)
      (transverseCoordL2_transverseSnocL2_castSucc (transverseVecDerivFromH2 (Fin 2) 0 h)
        (axialRecoveredComponentDeriv K 0 h) 0)
      (transverseCoordL2_transverseSnocL2_castSucc (transverseVecDerivFromH2 (Fin 2) 1 h)
        (axialRecoveredComponentDeriv K 1 h) 1)
  rw [productDivergenceFromH1_apply, productScalarPartialFromH1_axialRecoveredField,
    productScalarPartialFromH1_axialRecoveredField, productScalarPartialFromH1_axialRecoveredField]
  change scalarAxialLiftL2 K (transverseCoordL2 (0 : Fin 3) (axialRecoveredAmplitudeDeriv K h 0)) +
      scalarAxialLiftL2 K (transverseCoordL2 (1 : Fin 3) (axialRecoveredAmplitudeDeriv K h 1)) +
    scalarAxialLiftL2 K
      (axialMultiplier K • transverseCoordL2 (2 : Fin 3) (axialRecoveredAmplitude K h)) = 0
  rw [← map_add, ← map_add, hdiv, axialRecoveredAmplitude, transverseCoordL2_transverseSnocL2_last,
    axialMultiplier_smul_axialRecoveredComponent hK, add_neg_cancel, map_zero]

end

end FastDynamo
