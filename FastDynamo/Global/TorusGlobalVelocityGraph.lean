/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Global.TorusGlobalVelocityDerivativeBridge
public import FastDynamo.Global.LipschitzW1Inf

/-!
# The global velocity belongs to `W^{1,∞}`

The conclusion of the proof of `lem:global-velocity`.  The periodic lift of the global velocity
(`parameterizedFullGlobalPeriodizedRealSource`) is differentiable at every point with bounded
derivative, hence Lipschitz by the mean value theorem
(`FastDynamo/Global/TorusGlobalVelocityLipschitz.lean`); a Lipschitz periodic field belongs to
`W^{1,∞}`, and its weak derivative is its classical derivative
(`FastDynamo/Global/LipschitzW1Inf.lean`).  This gives `parameterizedFullGlobalW1Inf`, the element
of `TransverseRealW1Inf` whose value is the velocity `eq:global-u` and whose derivatives are its
classical derivatives.  It is divergence free
(`parameterizedFullGlobalW1Inf_isTransverseDivergenceFree`) and non-zero
(`parameterizedFullGlobalW1Inf_ne_zero`).  For `Ω = U = 0` it is the added axial velocity of
`eq:axial-offset` (`axialGlobalW1Inf`), from which `eq:background-multiplier` forms `s_n`.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open Filter MeasureTheory WithLp
open scoped ENNReal Topology

namespace ScaleFamily.TorusCellPlacement

variable {p : LocalSeedParameters} {r : ScaleRatios p}

namespace FullVelocityConcrete

variable (h : PonomarenkoSmoothingWidth)
variable (P : TorusCellPlacement (r := r) (1 + (h : ℝ)))
variable (angularSpeed axialSpeed tau : ℝ) (htau : 0 ≤ tau)

/-- **The global velocity `eq:global-u` as an element of `W^{1,∞}`** (`lem:global-velocity`): the
element `lipschitzW1Inf` of its periodic lift, which is Lipschitz. -/
def parameterizedFullGlobalW1Inf : TransverseRealW1Inf :=
  lipschitzW1Inf
    (isLatticePeriodic_parameterizedFullGlobalPeriodizedRealSource
      h P angularSpeed axialSpeed tau)
    (lipschitzWith_parameterizedFullGlobalPeriodizedRealSource
      h P angularSpeed axialSpeed tau htau)

/-- The value of the full global velocity is represented a.e. by the pointwise sum of the helical
series and the added axial series, matching the paper's global formula `eq:global-u`. -/
theorem transverseW1InfValue_parameterizedFullGlobalW1Inf_coe_ae :
    (transverseW1InfValue (parameterizedFullGlobalW1Inf
        h P angularSpeed axialSpeed tau htau) : TransverseTorus → R3)
      =ᵐ[transverseMeasure] fun q ↦
        parameterizedHelicalGlobalRealTorusSource
            h P angularSpeed axialSpeed q +
          P.axialOffsetGlobalTorus tau q := by
  refine (transverseW1InfValue_lipschitzW1Inf_coe_ae _ _).trans (Eventually.of_forall fun q ↦ ?_)
  exact (congrFun (parameterizedFullGlobalRealTorusSource_eq_transverseDescent
    h P angularSpeed axialSpeed tau) q).symm

/-- The value stored in the full global `W¹⁻∞` graph has the
representative `parameterizedFullGlobalRealTorusSource` almost everywhere. -/
theorem transverseW1InfValue_parameterizedFullGlobalW1Inf_eq_realSource_ae :
    (transverseW1InfValue (parameterizedFullGlobalW1Inf
        h P angularSpeed axialSpeed tau htau) : TransverseTorus → R3)
      =ᵐ[transverseMeasure]
        parameterizedFullGlobalRealTorusSource
          h P angularSpeed axialSpeed tau :=
  transverseW1InfValue_parameterizedFullGlobalW1Inf_coe_ae h P angularSpeed axialSpeed tau htau

/-- Each derivative of the full global velocity is represented a.e. by the pointwise sum of the
helical and axial cell derivatives, which is the classical derivative of the periodic lift
(`fderiv_parameterizedFullGlobalPeriodizedRealSource_apply_pairBasis`). -/
theorem transverseW1InfDeriv_parameterizedFullGlobalW1Inf_coe_ae
    (j : Fin 2) :
    (transverseW1InfDeriv j (parameterizedFullGlobalW1Inf
        h P angularSpeed axialSpeed tau htau) : TransverseTorus → R3)
      =ᵐ[transverseMeasure] fun q ↦
        parameterizedHelicalGlobalRealTorusFirstDerivative
            h P angularSpeed axialSpeed j q +
          P.axialOffsetGlobalTorusDerivative tau j q := by
  refine (transverseW1InfDeriv_lipschitzW1Inf_coe_ae _ _ j).trans
    (Eventually.of_forall fun q ↦ ?_)
  obtain ⟨x, rfl⟩ := transverseTorusPoint_surjective q
  rw [transverseDescent_transverseTorusPoint
    ((isLatticePeriodic_parameterizedFullGlobalPeriodizedRealSource
      h P angularSpeed axialSpeed tau).fderiv_apply _)]
  exact fderiv_parameterizedFullGlobalPeriodizedRealSource_apply_pairBasis
    h P angularSpeed axialSpeed tau htau j x

/-- **The stored `W^{1,∞}` derivatives of the global velocity are its classical derivatives.**
For almost every point `x` of the fundamental box `(0,1]²`, the `j`-th stored derivative class of
`parameterizedFullGlobalW1Inf`, read at the image of `x` on the transverse torus, is the classical
derivative of the periodised velocity at `x` in the direction `pairBasis j`. -/
theorem transverseW1InfDeriv_parameterizedFullGlobalW1Inf_ae_eq_fderiv (j : Fin 2) :
    ∀ᵐ x : ℝ × ℝ, x ∈ pairUnitIocBox →
      (transverseW1InfDeriv j (parameterizedFullGlobalW1Inf
          h P angularSpeed axialSpeed tau htau) : TransverseTorus → R3)
          (transverseTorusPoint x) =
        fderiv ℝ (parameterizedFullGlobalPeriodizedRealSource h P angularSpeed axialSpeed tau) x
          (pairBasis j) := by
  have hpull := measurePreserving_transverseTorusPoint.quasiMeasurePreserving.ae_eq_comp
    (transverseW1InfDeriv_parameterizedFullGlobalW1Inf_coe_ae
      h P angularSpeed axialSpeed tau htau j)
  rw [EventuallyEq, ae_restrict_iff' measurableSet_pairUnitIocBox] at hpull
  filter_upwards [hpull] with x hx hbox
  rw [fderiv_parameterizedFullGlobalPeriodizedRealSource_apply_pairBasis
      h P angularSpeed axialSpeed tau htau j x]
  exact hx hbox

/-- The complexified value of the full global velocity is represented a.e. by the pointwise
complex field `parameterizedFullGlobalTorusSource`. -/
theorem transverseW1InfComplexValue_parameterizedFullGlobalW1Inf_coe_ae :
    (transverseW1InfComplexValueLInf (parameterizedFullGlobalW1Inf
        h P angularSpeed axialSpeed tau htau) : TransverseTorus → C3)
      =ᵐ[transverseMeasure]
        parameterizedFullGlobalTorusSource
          h P angularSpeed axialSpeed tau := by
  filter_upwards [transverseW1InfComplexValueLInf_coe_ae
      (parameterizedFullGlobalW1Inf
        h P angularSpeed axialSpeed tau htau),
    transverseW1InfValue_parameterizedFullGlobalW1Inf_coe_ae
      h P angularSpeed axialSpeed tau htau] with q hcomplex hvalue
  rw [hcomplex, hvalue, map_add,
    complexify_parameterizedHelicalGlobalRealTorusSource]
  rfl

/-- The complexified `j`-th derivative of the full global velocity is represented a.e. by the
pointwise complex field `parameterizedFullGlobalTorusFirstDerivative`. -/
theorem transverseW1InfComplexDeriv_parameterizedFullGlobalW1Inf_coe_ae
    (j : Fin 2) :
    (transverseW1InfComplexDerivLInf j (parameterizedFullGlobalW1Inf
        h P angularSpeed axialSpeed tau htau) : TransverseTorus → C3)
      =ᵐ[transverseMeasure]
        parameterizedFullGlobalTorusFirstDerivative
          h P angularSpeed axialSpeed tau j := by
  filter_upwards [transverseW1InfComplexDerivLInf_coe_ae j
      (parameterizedFullGlobalW1Inf
        h P angularSpeed axialSpeed tau htau),
    transverseW1InfDeriv_parameterizedFullGlobalW1Inf_coe_ae
      h P angularSpeed axialSpeed tau htau j] with q hcomplex hderiv
  rw [hcomplex, hderiv, map_add,
    complexify_parameterizedHelicalGlobalRealTorusFirstDerivative]
  rfl

/-- The full global velocity is divergence-free in the quotient `W¹⁻∞`
graph sense. -/
theorem parameterizedFullGlobalW1Inf_isTransverseDivergenceFree :
    IsTransverseDivergenceFree (parameterizedFullGlobalW1Inf
      h P angularSpeed axialSpeed tau htau) := by
  unfold IsTransverseDivergenceFree
  apply Lp.ext
  let d0 : TransverseScalarLInf :=
    transverseW1InfComplexDerivCoordLInf 0 0
      (parameterizedFullGlobalW1Inf
        h P angularSpeed axialSpeed tau htau)
  let d1 : TransverseScalarLInf :=
    transverseW1InfComplexDerivCoordLInf 1 1
      (parameterizedFullGlobalW1Inf
        h P angularSpeed axialSpeed tau htau)
  have hfull0 :=
    transverseW1InfComplexDeriv_parameterizedFullGlobalW1Inf_coe_ae
      h P angularSpeed axialSpeed tau htau 0
  have hfull1 :=
    transverseW1InfComplexDeriv_parameterizedFullGlobalW1Inf_coe_ae
      h P angularSpeed axialSpeed tau htau 1
  have hproj0 := (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 3)).coeFn_compLpL
    (transverseW1InfComplexDerivLInf 0
      (parameterizedFullGlobalW1Inf
        h P angularSpeed axialSpeed tau htau))
  have hproj1 := (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 3)).coeFn_compLpL
    (transverseW1InfComplexDerivLInf 1
      (parameterizedFullGlobalW1Inf
        h P angularSpeed axialSpeed tau htau))
  have hadd := Lp.coeFn_add d0 d1
  have hzero := Lp.coeFn_zero ℂ ∞ transverseMeasure
  filter_upwards [hfull0, hfull1, hproj0, hproj1, hadd, hzero]
    with q hf0 hf1 hp0 hp1 haddq hzeroq
  change ((d0 + d1 : TransverseScalarLInf) q) =
    ((0 : TransverseScalarLInf) q)
  rw [haddq, hzeroq]
  change d0 q + d1 q = 0
  have hp0' : d0 q =
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 3))
        ((transverseW1InfComplexDerivLInf 0
          (parameterizedFullGlobalW1Inf
            h P angularSpeed axialSpeed tau htau) :
              TransverseTorus → C3) q) := by
    simpa only [d0, transverseW1InfComplexDerivCoordLInf_apply,
      transverseCoordLInf] using hp0
  have hp1' : d1 q =
      (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 3))
        ((transverseW1InfComplexDerivLInf 1
          (parameterizedFullGlobalW1Inf
            h P angularSpeed axialSpeed tau htau) :
              TransverseTorus → C3) q) := by
    simpa only [d1, transverseW1InfComplexDerivCoordLInf_apply,
      transverseCoordLInf] using hp1
  rw [hp0', hp1', hf0, hf1]
  exact parameterizedFullGlobalTorusFirstDerivative_transverseDivergence
    h P angularSpeed axialSpeed tau q

/-- The actual quotient `W¹⁻∞` global velocity is nonzero for every
positive axial-separation parameter.  Unlike point evaluation, this statement
about an `L∞` equivalence class needs a positive-measure region; the explicit
witness neighbourhood above supplies it. -/
theorem parameterizedFullGlobalW1Inf_ne_zero
    (h : PonomarenkoSmoothingWidth)
    (P : TorusCellPlacement (r := r) (1 + (h : ℝ)))
    (angularSpeed axialSpeed : ℝ) {tau : ℝ} (htau : 0 < tau) :
    parameterizedFullGlobalW1Inf
      h P angularSpeed axialSpeed tau htau.le ≠ 0 := by
  intro hzero
  have hrepresentative : (transverseW1InfValue (parameterizedFullGlobalW1Inf
      h P angularSpeed axialSpeed tau htau.le) : TransverseTorus → R3) =ᵐ[transverseMeasure]
        parameterizedFullGlobalRealTorusSource h P angularSpeed axialSpeed tau :=
    transverseW1InfValue_parameterizedFullGlobalW1Inf_eq_realSource_ae
      h P angularSpeed axialSpeed tau htau.le
  rw [hzero] at hrepresentative
  have hsourceZero : ∀ᵐ q ∂transverseMeasure,
      parameterizedFullGlobalRealTorusSource
        h P angularSpeed axialSpeed tau q = 0 := by
    filter_upwards [hrepresentative] with q hq
    simpa using hq.symm
  have hsetNe : transverseMeasure
      (torusAxialAnnulusWitnessNeighborhood P 0) ≠ 0 :=
    ne_of_gt (measure_torusAxialAnnulusWitnessNeighborhood_pos P 0)
  obtain ⟨q, hqmem, hqzero⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hsetNe
      (ae_restrict_of_ae hsourceZero)
  rw [parameterizedFullGlobalRealTorusSource_eq_axialShift_of_mem_witnessNeighborhood
    h P angularSpeed axialSpeed tau 0 hqmem] at hqzero
  exact axialAmplitude_smul_axialUnitR3_ne_zero P htau 0 hqzero

/-! ## The added axial velocity -/

/-- For `Ω = U = 0` the local velocity profile vanishes. -/
theorem parameterizedSmoothedVelocity_zero_zero : parameterizedSmoothedVelocity h 0 0 = 0 := by
  ext x i
  fin_cases i <;> simp [parameterizedSmoothedVelocity]

/-- For `Ω = U = 0` the sum of the helical cells vanishes. -/
theorem parameterizedHelicalGlobalRealTorusSource_zero_zero (q : TransverseTorus) :
    parameterizedHelicalGlobalRealTorusSource h P 0 0 q = 0 := by
  have hcell : ∀ n, parameterizedHelicalCellSource h P 0 0 n = 0 := fun n ↦ by
    funext x
    simp [parameterizedHelicalCellSource, parameterizedSmoothedVelocity_zero_zero]
  have hsum : parameterizedHelicalGlobalTorusSource h P 0 0 q = 0 := by
    refine (tsum_congr fun n ↦ ?_).trans tsum_zero
    change P.torusPeriodizedExtension n (parameterizedHelicalCellSource h P 0 0 n) q = 0
    simp [hcell, torusPeriodizedExtension]
  rw [parameterizedHelicalGlobalRealTorusSource, hsum]
  ext i
  simp [vecRe]

/-- For `Ω = U = 0` the derivatives of the sum of the helical cells vanish. -/
theorem parameterizedHelicalGlobalRealTorusFirstDerivative_zero_zero (j : Fin 2)
    (q : TransverseTorus) :
    parameterizedHelicalGlobalRealTorusFirstDerivative h P 0 0 j q = 0 := by
  have hcell : ∀ n, parameterizedHelicalCellSourceDeriv h P 0 0 n j = 0 := fun n ↦ by
    funext x
    simp [parameterizedHelicalCellSourceDeriv, parameterizedSmoothedVelocity_zero_zero]
  have hsum : parameterizedHelicalGlobalTorusFirstDerivative h P 0 0 j q = 0 := by
    refine (tsum_congr fun n ↦ ?_).trans tsum_zero
    change P.torusPeriodizedExtension n (parameterizedHelicalCellSourceDeriv h P 0 0 n j) q = 0
    simp [hcell, torusPeriodizedExtension]
  rw [parameterizedHelicalGlobalRealTorusFirstDerivative, hsum]
  ext i
  simp [vecRe]

variable {h tau}

/-- **The added axial velocity of `eq:axial-offset` as an element of `W^{1,∞}`**: it is the global
velocity for `Ω = U = 0`. -/
def axialGlobalW1Inf : TransverseRealW1Inf :=
  parameterizedFullGlobalW1Inf h P 0 0 tau htau

/-- The coordinates of the added axial velocity are represented a.e. by those of the pointwise
sum over the cells. -/
theorem axialGlobalW1Inf_valueCoord_coe_ae (i : Fin 3) :
    (transverseW1InfComplexValueCoordLInf i (axialGlobalW1Inf P htau) : TransverseTorus → ℂ)
      =ᵐ[transverseMeasure] fun q ↦ ((P.axialOffsetGlobalTorus tau q i : ℝ) : ℂ) := by
  filter_upwards [(EuclideanSpace.proj (𝕜 := ℂ) i).coeFn_compLpL
      (transverseW1InfComplexValueLInf (axialGlobalW1Inf P htau)),
    transverseW1InfComplexValueLInf_coe_ae (axialGlobalW1Inf P htau),
    transverseW1InfValue_parameterizedFullGlobalW1Inf_coe_ae h P 0 0 tau htau]
      with q hcoord hcomplex hvalue
  refine hcoord.trans ?_
  rw [hcomplex, axialGlobalW1Inf, hvalue, parameterizedHelicalGlobalRealTorusSource_zero_zero,
    zero_add]
  exact complexifyR3_apply _ i

/-- The coordinates of the derivatives of the added axial velocity are represented a.e. by those
of the pointwise sum over the cells. -/
theorem axialGlobalW1Inf_derivCoord_coe_ae (j : Fin 2) (i : Fin 3) :
    (transverseW1InfComplexDerivCoordLInf j i (axialGlobalW1Inf P htau) :
        TransverseTorus → ℂ)
      =ᵐ[transverseMeasure]
        fun q ↦ ((P.axialOffsetGlobalTorusDerivative tau j q i : ℝ) : ℂ) := by
  filter_upwards [(EuclideanSpace.proj (𝕜 := ℂ) i).coeFn_compLpL
      (transverseW1InfComplexDerivLInf j (axialGlobalW1Inf P htau)),
    transverseW1InfComplexDerivLInf_coe_ae j (axialGlobalW1Inf P htau),
    transverseW1InfDeriv_parameterizedFullGlobalW1Inf_coe_ae h P 0 0 tau htau j]
      with q hcoord hcomplex hderiv
  refine hcoord.trans ?_
  rw [hcomplex, axialGlobalW1Inf, hderiv,
    parameterizedHelicalGlobalRealTorusFirstDerivative_zero_zero, zero_add]
  exact complexifyR3_apply _ i

end FullVelocityConcrete

end ScaleFamily.TorusCellPlacement

end

end FastDynamo
