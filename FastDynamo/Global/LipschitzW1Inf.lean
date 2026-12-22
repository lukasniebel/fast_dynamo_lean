/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Analysis.TranslationByParts
public import FastDynamo.Global.TransverseFundamentalBox
public import Mathlib.Analysis.Calculus.Rademacher

/-!
# Lipschitz periodic fields belong to `W^{1,∞}`

The last step of the proof of `lem:global-velocity`: "Since the weak derivative of a Lipschitz
function agrees almost everywhere with its classical derivative, we conclude that
`u ∈ W^{1,∞}`."  In the library `W^{1,∞}` on the transverse two-torus is the space
`TransverseRealW1Inf` of pairs of an `L^∞` value and `L^∞` derivatives that satisfy the weak
derivative identities on Fourier coefficients (`FastDynamo/Analysis/TransverseW1Inf.lean`).

For a Lipschitz map `U : ℝ × ℝ → ℝ³` that is periodic under integer translations,
`lipschitzW1Inf` is the element of `TransverseRealW1Inf` whose value is the descent of `U` to the
torus (`transverseW1InfValue_lipschitzW1Inf_coe_ae`) and whose derivatives are the classical
partial derivatives of `U` (`transverseW1InfDeriv_lipschitzW1Inf_coe_ae`), which exist almost
everywhere by Rademacher's theorem.  The weak derivative identity is
`integral_mul_deriv_of_translation` for the characters of the torus: the difference quotients of
`U` are bounded by its Lipschitz constant and converge at every point of differentiability.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open Filter MeasureTheory WithLp
open scoped ENNReal NNReal Topology
open ScaleFamily.TorusCellPlacement (pairBasis)

/-! ## Fourier coefficients and translations of the transverse torus -/

/-- A Fourier coefficient of an `L²` field can be computed from any of its
raw almost-everywhere representatives. -/
theorem transverseCoeffCLM_eq_integral_of_coe_ae
    (u : TransverseC3L2) (v : TransverseTorus → C3)
    (hu : (u : TransverseTorus → C3) =ᵐ[transverseMeasure] v)
    (frequency : TransverseFrequency) (i : Fin 3) :
    transverseCoeffCLM frequency i u =
      ∫ q : TransverseTorus,
        UnitAddTorus.mFourier (-frequency) q * v q i
          ∂transverseMeasure := by
  rw [← transverseMonomialComponentPairing_eq_coeff,
    transverseMonomialComponentPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [transverseMonomialL2_coe_ae frequency,
    (EuclideanSpace.proj (𝕜 := ℂ) i).coeFn_compLpL u, hu]
      with q hmono hcoord hvalue
  change ((transverseCoordL2 i u : TransverseScalarL2) :
      TransverseTorus → ℂ) q = _ at hcoord
  rw [hmono, hcoord, hvalue]
  rw [← UnitAddTorus.mFourier_neg]
  rfl

/-- The quotient map of the plane is additive. -/
theorem transverseTorusPoint_add (x y : ℝ × ℝ) :
    transverseTorusPoint (x + y) = transverseTorusPoint x + transverseTorusPoint y := by
  funext j
  fin_cases j <;> simp [transverseTorusPoint]

/-- The translation of the transverse torus by `t` in the `j`-th coordinate direction. -/
def transverseAxisShift (j : Fin 2) (t : ℝ) : TransverseTorus :=
  transverseTorusPoint (t • pairBasis j)

/-- The zero translation is the identity. -/
@[simp] theorem transverseAxisShift_zero (j : Fin 2) : transverseAxisShift j 0 = 0 := by
  funext i
  fin_cases i <;> simp [transverseAxisShift, transverseTorusPoint]

/-- The translation law of the conjugate characters:
`e_{-k}(q) = e^{2πi k_j s} e_{-k}(q + s e_j)`. -/
theorem mFourier_neg_eq_exp_mul_transverseAxisShift (k : TransverseFrequency) (j : Fin 2)
    (s : ℝ) (q : TransverseTorus) :
    UnitAddTorus.mFourier (-k) q =
      Complex.exp (2 * Real.pi * Complex.I * (k j : ℂ) * (s : ℂ)) *
        UnitAddTorus.mFourier (-k) (q + transverseAxisShift j s) := by
  have hconj : ∀ m : ℤ, (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
      (s : ℂ))) = Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ))) := fun m ↦ by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
    ring
  have hshift : UnitAddTorus.mFourier (-k) (q + transverseAxisShift j s) =
      UnitAddTorus.mFourier (-k) q *
        Complex.exp (-(2 * Real.pi * Complex.I * (k j : ℂ) * (s : ℂ))) := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, Pi.add_apply,
      fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
    fin_cases j <;>
      · simp [transverseAxisShift, transverseTorusPoint, pairBasis, hconj]
        ring
  rw [hshift, mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

/-! ## The `W^{1,∞}` element of a periodic Lipschitz field -/

section Lipschitz

variable {U : ℝ × ℝ → R3} {K : ℝ≥0}

/-- The classical derivative of a periodic map is periodic. -/
theorem LatticePeriodic.IsPeriodic.fderiv_apply (hper : LatticePeriodic.IsPeriodic U)
    (v : ℝ × ℝ) : LatticePeriodic.IsPeriodic fun x ↦ fderiv ℝ U x v := by
  intro x m n
  have hshift : (fun y ↦ U (y + ((m : ℝ), (n : ℝ)))) = U := funext fun y ↦ hper y m n
  show fderiv ℝ U (x + ((m : ℝ), (n : ℝ))) v = fderiv ℝ U x v
  conv_rhs => rw [← hshift]
  rw [fderiv_comp_add_right]

/-- The descent of a periodic map, read at the representative in `(0,1]²`. -/
theorem transverseDescent_eq_transverseIocRepresentative {F : Type*} {f : ℝ × ℝ → F}
    (hf : LatticePeriodic.IsPeriodic f) (q : TransverseTorus) :
    transverseDescent f q = f (transverseIocRepresentative q) := by
  conv_lhs => rw [← transverseTorusPoint_transverseIocRepresentative q]
  exact transverseDescent_transverseTorusPoint hf _

/-- The descent of a measurable periodic map is measurable. -/
theorem measurable_transverseDescent {f : ℝ × ℝ → R3} (hf : LatticePeriodic.IsPeriodic f)
    (hm : Measurable f) : Measurable (transverseDescent f) := by
  rw [funext (transverseDescent_eq_transverseIocRepresentative hf)]
  exact hm.comp measurable_transverseIocRepresentative

/-- The descent of a periodic Lipschitz field is essentially bounded. -/
theorem memLp_top_transverseDescent (hper : LatticePeriodic.IsPeriodic U)
    (hL : LipschitzWith K U) : MemLp (transverseDescent U) ∞ transverseMeasure :=
  (continuous_transverseDescent hL.continuous hper).memLp_top_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) _

/-- The classical partial derivatives of a periodic Lipschitz field are essentially bounded, by
its Lipschitz constant. -/
theorem memLp_top_transverseDescent_fderiv (hper : LatticePeriodic.IsPeriodic U)
    (hL : LipschitzWith K U) (j : Fin 2) :
    MemLp (transverseDescent fun x ↦ fderiv ℝ U x (pairBasis j)) ∞ transverseMeasure := by
  refine memLp_top_of_bound (measurable_transverseDescent (hper.fderiv_apply _)
    (measurable_fderiv_apply_const ℝ U _)).aestronglyMeasurable (K * ‖pairBasis j‖)
    (Eventually.of_forall fun q ↦ ?_)
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hL) (norm_nonneg _))

/-- **Rademacher's theorem on the torus**: a periodic Lipschitz field is differentiable at almost
every point of the torus. -/
theorem ae_differentiableAt_transverseIocRepresentative (hL : LipschitzWith K U) :
    ∀ᵐ q ∂transverseMeasure, DifferentiableAt ℝ U (transverseIocRepresentative q) := by
  have hset : MeasurableSet {q | DifferentiableAt ℝ U (transverseIocRepresentative q)} :=
    (measurableSet_of_differentiableAt ℝ U).preimage measurable_transverseIocRepresentative
  rw [← measurePreserving_transverseTorusPoint.map_eq,
    ae_map_iff measurePreserving_transverseTorusPoint.measurable.aemeasurable hset,
    ae_restrict_iff' measurableSet_pairUnitIocBox]
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod volume))
  filter_upwards [hL.ae_differentiableAt] with x hx hbox
  rw [pairUnitIocBox, Set.mem_prod] at hbox
  rwa [transverseIocRepresentative_transverseTorusPoint_of_mem_Ioc (by simpa using hbox.1)
    (by simpa using hbox.2)]

/-- **The weak derivative of a Lipschitz field agrees almost everywhere with its classical
derivative**, tested against the characters of the torus. -/
theorem integral_mFourier_mul_transverseDescent_fderiv (hper : LatticePeriodic.IsPeriodic U)
    (hL : LipschitzWith K U) (k : TransverseFrequency) (j : Fin 2) (i : Fin 3) :
    (∫ q : TransverseTorus, UnitAddTorus.mFourier (-k) q *
        complexifyR3 (transverseDescent (fun x ↦ fderiv ℝ U x (pairBasis j)) q) i
          ∂transverseMeasure) =
      (2 * Real.pi * Complex.I * (k j : ℂ)) *
        ∫ q : TransverseTorus, UnitAddTorus.mFourier (-k) q *
          complexifyR3 (transverseDescent U q) i ∂transverseMeasure := by
  let ℓ : R3 →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i : R3 →L[ℝ] ℝ)
  have hℓ : ∀ v : R3, complexifyR3 v i = ℓ v := fun v ↦ rfl
  have hℓn : ∀ v : R3, ‖ℓ v‖ ≤ ‖v‖ := fun v ↦ by
    show ‖((v i : ℝ) : ℂ)‖ ≤ ‖v‖
    rw [Complex.norm_real]
    exact PiLp.norm_apply_le v i
  have hcont := continuous_transverseDescent hL.continuous hper
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  simp only [hℓ]
  refine integral_mul_deriv_of_translation (a := transverseAxisShift j)
    (F := fun q ↦ UnitAddTorus.mFourier (-k) q)
    (w := fun q ↦ ℓ (transverseDescent U q)) (C := K * ‖pairBasis j‖) (M := M)
    (transverseAxisShift_zero j) (UnitAddTorus.mFourier (-k)).continuous.measurable
    (fun q ↦ ((UnitAddTorus.mFourier (-k)).norm_coe_le_norm q).trans_eq
      UnitAddTorus.mFourier_norm)
    (ℓ.continuous.comp hcont).measurable
    (fun q ↦ (hℓn _).trans (hM q (Set.mem_univ q))) (fun q t _ ↦ ?_) ?_
    (mFourier_neg_eq_exp_mul_transverseAxisShift k j)
  · obtain ⟨x, rfl⟩ := transverseTorusPoint_surjective q
    rw [transverseAxisShift, ← transverseTorusPoint_add,
      transverseDescent_transverseTorusPoint hper, transverseDescent_transverseTorusPoint hper,
      ← map_sub]
    refine (hℓn _).trans ((hL.norm_sub_le _ _).trans_eq ?_)
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    ring
  · filter_upwards [ae_differentiableAt_transverseIocRepresentative hL] with q hq
    set x := transverseIocRepresentative q with hx
    have hqx : q = transverseTorusPoint x :=
      (transverseTorusPoint_transverseIocRepresentative q).symm
    rw [hqx, transverseDescent_transverseTorusPoint (hper.fderiv_apply _)]
    simp only [transverseAxisShift, ← transverseTorusPoint_add,
      transverseDescent_transverseTorusPoint hper]
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • pairBasis j) (pairBasis j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (pairBasis j)).const_add x
    have hU : HasFDerivAt U (fderiv ℝ U x) (x + (0 : ℝ) • pairBasis j) := by
      simpa using hq.hasFDerivAt
    exact ℓ.hasFDerivAt.comp_hasDerivAt 0 (hU.comp_hasDerivAt 0 hline)

/-- The `L^∞` class of the descent of a periodic Lipschitz field. -/
def lipschitzValueLInf (hper : LatticePeriodic.IsPeriodic U) (hL : LipschitzWith K U) :
    TransverseR3LInf :=
  (memLp_top_transverseDescent hper hL).toLp _

/-- The `L^∞` class of a classical partial derivative of a periodic Lipschitz field. -/
def lipschitzDerivLInf (hper : LatticePeriodic.IsPeriodic U) (hL : LipschitzWith K U)
    (j : Fin 2) : TransverseR3LInf :=
  (memLp_top_transverseDescent_fderiv hper hL j).toLp _

/-- The classical partial derivatives of a periodic Lipschitz field are its Fourier weak
derivatives. -/
theorem lipschitz_hasTransverseFourierDerivative (hper : LatticePeriodic.IsPeriodic U)
    (hL : LipschitzWith K U) (j : Fin 2) :
    HasTransverseFourierDerivative j (complexifyR3LTwo (lipschitzValueLInf hper hL))
      (complexifyR3LTwo (lipschitzDerivLInf hper hL j)) := by
  intro k i
  rw [transverseCoeffCLM_eq_integral_of_coe_ae _
      (fun q ↦ complexifyR3 (transverseDescent (fun x ↦ fderiv ℝ U x (pairBasis j)) q)),
    transverseCoeffCLM_eq_integral_of_coe_ae _ (fun q ↦ complexifyR3 (transverseDescent U q))]
  · exact integral_mFourier_mul_transverseDescent_fderiv hper hL k j i
  · filter_upwards [complexifyR3LTwo_coe_ae (lipschitzValueLInf hper hL),
      (memLp_top_transverseDescent hper hL).coeFn_toLp] with q h1 h2
    rw [h1, lipschitzValueLInf, h2]
    rfl
  · filter_upwards [complexifyR3LTwo_coe_ae (lipschitzDerivLInf hper hL j),
      (memLp_top_transverseDescent_fderiv hper hL j).coeFn_toLp] with q h1 h2
    rw [h1, lipschitzDerivLInf, h2]
    rfl

/-- **A periodic Lipschitz field belongs to `W^{1,∞}`**: the element of `TransverseRealW1Inf`
whose value is the descent of `U` to the torus and whose derivatives are the classical partial
derivatives of `U`. -/
def lipschitzW1Inf (hper : LatticePeriodic.IsPeriodic U) (hL : LipschitzWith K U) :
    TransverseRealW1Inf :=
  ⟨(lipschitzValueLInf hper hL, toLp ∞ fun j ↦ lipschitzDerivLInf hper hL j),
    (mem_transverseW1InfSubmodule_iff _ _).2 fun j k i ↦
      lipschitz_hasTransverseFourierDerivative hper hL j k i⟩

/-- The value of `lipschitzW1Inf` is represented by the descent of the field. -/
theorem transverseW1InfValue_lipschitzW1Inf_coe_ae (hper : LatticePeriodic.IsPeriodic U)
    (hL : LipschitzWith K U) :
    (transverseW1InfValue (lipschitzW1Inf hper hL) : TransverseTorus → R3)
      =ᵐ[transverseMeasure] transverseDescent U :=
  (memLp_top_transverseDescent hper hL).coeFn_toLp

/-- The derivatives of `lipschitzW1Inf` are represented by the classical partial derivatives of
the field. -/
theorem transverseW1InfDeriv_lipschitzW1Inf_coe_ae (hper : LatticePeriodic.IsPeriodic U)
    (hL : LipschitzWith K U) (j : Fin 2) :
    (transverseW1InfDeriv j (lipschitzW1Inf hper hL) : TransverseTorus → R3)
      =ᵐ[transverseMeasure] transverseDescent fun x ↦ fderiv ℝ U x (pairBasis j) :=
  (memLp_top_transverseDescent_fderiv hper hL j).coeFn_toLp

end Lipschitz

end

end FastDynamo
