/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Challenge.InductionSymbol
public import FastDynamo.Challenge.H2Dictionary
public import FastDynamo.Challenge.Solenoidal
public import FastDynamo.Dynamics.Assembly.MainGrowthRateLimit

/-!
# The induction semigroup of the Challenge statement

The Challenge statement asks for a strongly continuous semigroup `S` of bounded operators on its
`L²_σ(𝕋³)`, the submodule `L2σ` of `L2`, whose generator agrees with the induction operator
`L_{ε,u} = curl (u × ·) + εΔ` on `H² ∩ L²_σ`, the operator being read on Fourier coefficients
through `inductionRHS` (`FastDynamoChallenge.IsInductionSemigroup`).

The library constructs the induction semigroup on its literal solenoidal subspace,
`literalInductionSemigroup`, as the transport of the semigroup `solenoidalInductionSemigroup` on
the product solenoidal subspace.  Since the literal solenoidal subspace is `L2σ`
(`L2σ_eq_literalSolenoidalSubspace`), the identity of `L2` carries it to `L2σ`; the result is
`challengeInductionSemigroup`.

## The generator clause

Let `B ∈ L2σ` satisfy `MemH2`.  By the `H²` dictionary, `B` is the transport of a field `Bₕ` of
the product `H²` graph, and `Bₕ` is divergence free since `B ∈ L2σ`.  Such a field lies in the
domain of the generator of `solenoidalInductionSemigroup`, and the Challenge coefficients of the
value `G Bₕ` of the generator, transported to `T3`, are `inductionRHS` of `B`
(`exists_mem_generator_solenoidalInductionSemigroup_domain`).  On the domain of the generator the
right difference quotient `h⁻¹ (S(h) Bₕ − Bₕ)` converges to `G Bₕ` as `h → 0⁺`; transported to
`L2`, this is the right derivative of `t ↦ S(t⁺) B` at `0` in the form the Challenge asks for.

## Contents

* `challengeInductionSemigroup` — the semigroup on `L2σ`, with `challengeInductionSemigroup_apply`
  and `norm_challengeInductionSemigroup`.
* `exists_hasDerivWithinAt_challengeInductionSemigroup` — the generator clause.
* `isInductionSemigroup_challengeInductionSemigroup` — **G** for a divergence-free velocity of the
  library's class, read on `T3` through a pointwise representative.
* `eq_challengeInductionSemigroup_of_isInductionSemigroup` — it is the only one.  The domain of
  the generator of `challengeInductionSemigroup` is `H² ∩ L²_σ`, so the generator of any other
  induction semigroup extends it, and a generator has no proper extension that is again a
  generator (`StronglyContinuousSemigroup.eq_of_generator_le`).
* `isInductionSemigroup_mainLiteralVelocity`, `isInductionSemigroup_mainLiteralVelocity_eq`,
  `exists_growthRate_mainLiteralVelocity` — existence, uniqueness and the growth rate at the main
  theorem's velocity.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open MeasureTheory FastDynamoChallenge UnitAddTorus Filter Topology
open scoped NNReal

section General

variable (u : TransverseRealW1Inf) (hu : IsTransverseDivergenceFree u) {ε : ℝ} (hε : 0 < ε)

/-- **The induction semigroup `e^{t L_{ε,u}}` on the Challenge's `L²_σ`**: the library's
`literalInductionSemigroup`, carried to `L2σ` by the identity of `L2`. -/
def challengeInductionSemigroup : StronglyContinuousSemigroup L2σ :=
  (literalInductionSemigroup u hu hε).congr literalSolenoidalEquivL2σ

/-- The semigroup on `L2σ` is the library's `solenoidalInductionSemigroup` on the product
solenoidal subspace, conjugated by `productSolenoidalEquivL2σ`. -/
theorem challengeInductionSemigroup_apply (t : ℝ≥0) (B : L2σ) :
    challengeInductionSemigroup u hu hε t B =
      productSolenoidalEquivL2σ
        (solenoidalInductionSemigroup u hu hε t (productSolenoidalEquivL2σ.symm B)) :=
  rfl

/-- The semigroup on `L2σ` has the operator norms of the library's `literalInductionSemigroup`. -/
theorem norm_challengeInductionSemigroup (t : ℝ≥0) :
    ‖challengeInductionSemigroup u hu hε t‖ = ‖literalInductionSemigroup u hu hε t‖ :=
  (literalInductionSemigroup u hu hε).norm_congr literalSolenoidalEquivL2σ t

/-- **The generator clause.**  For `B ∈ L2σ` with `MemH2`, the orbit `t ↦ S(t⁺) B`, read in `L2`,
has at `0` a right derivative `D ∈ L2σ` whose Challenge coefficients are
`inductionRHS (literalVelocity v) ε B`, for any pointwise representative `v` of the value field of
the velocity. -/
theorem exists_hasDerivWithinAt_challengeInductionSemigroup {v : TransverseTorus → R3}
    (hv : (transverseW1InfValue u : TransverseTorus → R3) =ᵐ[transverseMeasure] v)
    (B : L2σ) (hB : MemH2 ⇑(B : L2)) :
    ∃ D : L2σ, HasDerivWithinAt
        (fun t : ℝ ↦ (challengeInductionSemigroup u hu hε t.toNNReal B : L2)) (D : L2)
        (Set.Ici 0) 0 ∧
      ∀ m i, mFourierCoeff (fun x ↦ (D : L2) x i) m =
        inductionRHS (literalVelocity v) ε ⇑(B : L2) m i := by
  obtain ⟨Bh, hBh⟩ := (memH2_iff_exists_productH2 (B : L2)).1 hB
  have hdiv : productDivergenceFromH2 Bh = 0 := by
    rw [← productH2Embedding_mem_productSolenoidalSubspace_iff, ← toLiteralC3L2_mem_L2σ_iff,
      hBh]
    exact B.2
  obtain ⟨x, hx, hcoef⟩ :=
    exists_mem_generator_solenoidalInductionSemigroup_domain u hu hε hv Bh hdiv
  have hxB : productSolenoidalEquivL2σ (x : productSolenoidalSubspace) = B :=
    Subtype.ext (by rw [coe_productSolenoidalEquivL2σ, hx, hBh])
  refine ⟨productSolenoidalEquivL2σ ((solenoidalInductionSemigroup u hu hε).generator x), ?_,
    fun m i ↦ ?_⟩
  · let L : productSolenoidalSubspace →L[ℂ] L2 :=
      L2σ.subtypeL.comp (productSolenoidalEquivL2σ.toContinuousLinearEquiv :
        productSolenoidalSubspace →L[ℂ] L2σ)
    have hL : ∀ y, L y = (productSolenoidalEquivL2σ y : L2) := fun _ ↦ rfl
    have hlim := (L.continuous.tendsto _).comp
      ((solenoidalInductionSemigroup u hu hε).tendsto_diffQuotient_generator x)
    have hS : ∀ t : ℝ, (challengeInductionSemigroup u hu hε t.toNNReal B : L2) =
        L (solenoidalInductionSemigroup u hu hε t.toNNReal x) := by
      intro t
      rw [hL, challengeInductionSemigroup_apply, ← hxB, LinearIsometryEquiv.symm_apply_apply]
    rw [← hasDerivWithinAt_Ioi_iff_Ici,
      hasDerivWithinAt_iff_tendsto_slope' (by simp), ← hL]
    refine hlim.congr fun h ↦ ?_
    simp only [Function.comp_apply, slope_def_module, StronglyContinuousSemigroup.diffQuotient,
      map_smul, map_sub, hS, Real.toNNReal_zero, StronglyContinuousSemigroup.apply_zero,
      sub_zero, RCLike.real_smul_eq_coe_smul (K := ℂ), map_inv₀,
      Complex.coe_algebraMap]
  · rw [coe_productSolenoidalEquivL2σ, hcoef, hBh]

/-- **G for a velocity of the library's class.**  For a divergence-free velocity `u` of the
library's class and a pointwise representative `v` of its value field, the semigroup
`challengeInductionSemigroup u hu hε` is an induction semigroup of the Challenge statement for the
velocity `literalVelocity v` on `T3` and the diffusivity `ε > 0`. -/
theorem isInductionSemigroup_challengeInductionSemigroup {v : TransverseTorus → R3}
    (hv : (transverseW1InfValue u : TransverseTorus → R3) =ᵐ[transverseMeasure] v) :
    IsInductionSemigroup (literalVelocity v) ε (challengeInductionSemigroup u hu hε).operator where
  map_zero := (challengeInductionSemigroup u hu hε).operator_zero
  map_add := (challengeInductionSemigroup u hu hε).operator_add
  continuous B := (challengeInductionSemigroup u hu hε).strong_continuous' B
  generator B hB := exists_hasDerivWithinAt_challengeInductionSemigroup u hu hε hv B hB

/-- The domain of the generator of `challengeInductionSemigroup` consists of `H²` fields. -/
theorem memH2_of_mem_generator_challengeInductionSemigroup_domain {B : L2σ}
    (hB : B ∈ (challengeInductionSemigroup u hu hε).generator.domain) : MemH2 ⇑(B : L2) := by
  obtain ⟨D, hD⟩ := hB
  have hmem : productSolenoidalEquivL2σ.symm B ∈
      (solenoidalInductionSemigroup u hu hε).generator.domain := by
    refine ⟨productSolenoidalEquivL2σ.symm D,
      ((productSolenoidalEquivL2σ.symm.continuous.tendsto _).comp hD).congr fun h ↦ ?_⟩
    simp only [Function.comp_apply, StronglyContinuousSemigroup.diffQuotient, map_smul, map_sub,
      challengeInductionSemigroup_apply, LinearIsometryEquiv.symm_apply_apply]
  obtain ⟨Bh, hBh⟩ := (mem_generator_solenoidalInductionSemigroup_domain_iff u hu hε _).1 hmem
  refine (memH2_iff_exists_productH2 (B : L2)).2 ⟨Bh, ?_⟩
  rw [hBh, ← coe_productSolenoidalEquivL2σ, LinearIsometryEquiv.apply_symm_apply]

/-- **The induction semigroup is unique.**  Every induction semigroup of the Challenge statement
for `literalVelocity v` and `ε > 0` is `challengeInductionSemigroup u hu hε`: its generator
extends the generator of the latter, whose domain is `H² ∩ L²_σ`. -/
theorem eq_challengeInductionSemigroup_of_isInductionSemigroup {v : TransverseTorus → R3}
    (hv : (transverseW1InfValue u : TransverseTorus → R3) =ᵐ[transverseMeasure] v)
    {S : ℝ≥0 → L2σ →L[ℂ] L2σ} (hS : IsInductionSemigroup (literalVelocity v) ε S) :
    S = (challengeInductionSemigroup u hu hε).operator := by
  let T : StronglyContinuousSemigroup L2σ :=
    { operator := S
      operator_zero' := hS.map_zero
      operator_add' := hS.map_add
      strong_continuous' := hS.continuous }
  -- the right derivative at `0` of an orbit, read in `L2`, is the limit of the quotient in `L2σ`
  have hquot : ∀ (R : StronglyContinuousSemigroup L2σ) (B D : L2σ),
      HasDerivWithinAt (fun t : ℝ ↦ (R t.toNNReal B : L2)) (D : L2) (Set.Ici 0) 0 →
        Tendsto (R.diffQuotient B) (𝓝[>] (0 : ℝ)) (𝓝 D) := by
    intro R B D h
    rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h
    rw [tendsto_subtype_rng]
    refine h.congr fun r ↦ ?_
    simp only [slope_def_module, StronglyContinuousSemigroup.diffQuotient, Submodule.coe_smul,
      Submodule.coe_sub, Real.toNNReal_zero, StronglyContinuousSemigroup.apply_zero, sub_zero,
      RCLike.real_smul_eq_coe_smul (K := ℂ), map_inv₀, Complex.coe_algebraMap]
  have hle : (challengeInductionSemigroup u hu hε).generator ≤ T.generator := by
    have key : ∀ x : (challengeInductionSemigroup u hu hε).generator.domain,
        Tendsto (T.diffQuotient (x : L2σ)) (𝓝[>] (0 : ℝ))
          (𝓝 ((challengeInductionSemigroup u hu hε).generator x)) := by
      intro x
      have hH2 := memH2_of_mem_generator_challengeInductionSemigroup_domain u hu hε x.2
      obtain ⟨D, hD, hDc⟩ := hS.generator x hH2
      obtain ⟨D', hD', hDc'⟩ :=
        exists_hasDerivWithinAt_challengeInductionSemigroup u hu hε hv x hH2
      have hDD' : D = D' := Subtype.ext (l2_ext_mFourierCoeff fun m i ↦ by
        rw [hDc m i, hDc' m i])
      rw [((challengeInductionSemigroup u hu hε).generator_eq_iff x D').2 (hquot _ _ _ hD'),
        ← hDD']
      exact hquot T _ _ hD
    refine ⟨fun x hx ↦ ⟨_, key ⟨x, hx⟩⟩, fun x y hxy ↦ ?_⟩
    refine ((T.generator_eq_iff y _).2 ?_).symm
    rw [← hxy]
    exact key x
  rw [StronglyContinuousSemigroup.eq_of_generator_le hle]

end General

/-- **G at the main theorem's velocity.**  The library's induction semigroup at `mainVelocity`,
carried to `L2σ`, is an induction semigroup of the Challenge statement for `mainLiteralVelocity`
and every diffusivity `ε > 0`. -/
theorem isInductionSemigroup_mainLiteralVelocity {ε : ℝ} (hε : 0 < ε) :
    IsInductionSemigroup mainLiteralVelocity ε
      (challengeInductionSemigroup mainVelocity mainVelocity_isTransverseDivergenceFree
        hε).operator :=
  isInductionSemigroup_challengeInductionSemigroup mainVelocity
    mainVelocity_isTransverseDivergenceFree hε transverseW1InfValue_mainVelocity_ae

/-- **Uniqueness at the main theorem's velocity.**  For every `ε > 0` the semigroup of
`isInductionSemigroup_mainLiteralVelocity` is the only induction semigroup of the Challenge
statement for `mainLiteralVelocity`. -/
theorem isInductionSemigroup_mainLiteralVelocity_eq {ε : ℝ} (hε : 0 < ε)
    {S : ℝ≥0 → L2σ →L[ℂ] L2σ} (hS : IsInductionSemigroup mainLiteralVelocity ε S) :
    S = (challengeInductionSemigroup mainVelocity mainVelocity_isTransverseDivergenceFree
      hε).operator :=
  eq_challengeInductionSemigroup_of_isInductionSemigroup mainVelocity
    mainVelocity_isTransverseDivergenceFree hε transverseW1InfValue_mainVelocity_ae hS

/-- **The growth rate at the main theorem's velocity.**  For `0 < ε ≤ mainEps0` the limit
`lim_{t→∞} t⁻¹ log ‖e^{t L_{ε,u}}‖` on the Challenge's `L²_σ` exists as a real number and is at
least `mainGrowthFloor`: it is `mainGrowthFloor_le_gamma_lim`, the operator norms being those of
`literalInductionSemigroup`. -/
theorem exists_growthRate_mainLiteralVelocity {ε : ℝ} (hε : 0 < ε) (hε₀ : ε ≤ mainEps0) :
    ∃ γ : ℝ, mainGrowthFloor ≤ γ ∧
      Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ * Real.log ‖(challengeInductionSemigroup mainVelocity
        mainVelocity_isTransverseDivergenceFree hε).operator t‖) atTop (𝓝 γ) := by
  obtain ⟨γ, hγ, -, -, hlim⟩ := mainGrowthFloor_le_gamma_lim hε hε₀
  refine ⟨γ, hγ, (hlim.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)).congr fun t ↦ ?_⟩
  simp only [Function.comp_apply, id_eq, Real.toNNReal_coe]
  rw [norm_challengeInductionSemigroup]

end

end FastDynamo
