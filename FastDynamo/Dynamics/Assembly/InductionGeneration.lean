/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Dynamics.Assembly.SolenoidalLaplacian
public import FastDynamo.Dynamics.SemigroupSpectralMapping
public import FastDynamo.Operator.ProductH2Compact

/-!
# Generation of the induction semigroup for `u ∈ W^{1,∞}(T³; ℝ³)`

The generation part of the paper's Lemma A.1 (`lem:semigroup-spectral-growth`), for every
three-dimensional velocity `u ∈ W^{1,∞}(T³; ℝ³)`, by the paper's argument: `εΔ` generates an
analytic semigroup on `L²_σ` (`exists_sectorialResolvent_solenoidalLaplacian`), `curl (u × ·)` is
infinitesimally `εΔ`-bounded (`infinitesimallyBounded_solenoidalVelocityCurl`), and the
perturbation theorem Engel–Nagel III.2.10
(`SectorialResolvent.exists_analyticSemigroup_addOp`) applies.

* `velocityInductionOperator u ε`: the operator `L_{ε,u} B = εΔB + curl (u × B)` on `L²_σ` with
  domain `H² ∩ L²_σ`; `productL2ToHMinus2_velocityInductionOperator_op` is the comparison with
  the distributional curl.
* `velocityInductionSemigroup u hε`: the semigroup `e^{tL_{ε,u}}` on `L²_σ`, with
  `generator_velocityInductionSemigroup`, `eq_velocityInductionSemigroup_of_generator_eq` and
  `isAnalyticSemigroup_velocityInductionSemigroup` (every angle `δ < π/2`).
* `exists_isResolvent_generator_velocityInductionSemigroup`: the resolvent of `L_{ε,u}` is
  compact, because it maps `L²_σ` boundedly into `H² ∩ L²_σ` and `H² → L²` is compact.
* `zero_mem_spectrum_generator_velocityInductionSemigroup`: `0 ∈ σ(L_{ε,u})`, because
  `∫ L_{ε,u} B = 0` and `L²_σ` contains constant fields.

The proofs do not use that `u` is divergence-free.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

variable (u : ProductRealW1Inf)

/-! ## The operator -/

/-- **The induction operator** `L_{ε,u} B = εΔB + curl (u × B)` of `eq:physical-generator`, on
`L²_σ` with domain `H² ∩ L²_σ`, for a velocity `u ∈ W^{1,∞}(T³; ℝ³)`. -/
def velocityInductionOperator (ε : ℝ) : DomainOperator productSolenoidalSubspace solenoidalH2 :=
  (solenoidalLaplacianOperator ε).addOp (solenoidalVelocityCurl u)

/-- The value of `L_{ε,u}`. -/
theorem coe_velocityInductionOperator_op (ε : ℝ) (B : solenoidalH2) :
    ((velocityInductionOperator u ε).op B : ProductC3L2) =
      (ε : ℂ) • productLaplacianFromH2 (B : ProductC3H2) + productVelocityCurl u B :=
  rfl

/-- In `H⁻²` the value of `L_{ε,u}` is `εΔB` plus the distributional curl of `u × B`. -/
theorem productL2ToHMinus2_velocityInductionOperator_op (ε : ℝ) (B : solenoidalH2) :
    productL2ToHMinus2 ((velocityInductionOperator u ε).op B : ProductC3L2) =
      (ε : ℂ) • productL2ToHMinus2 (productLaplacianFromH2 (B : ProductC3H2)) +
        productWeakCurl (productCrossL2 u.value (productH2Embedding (B : ProductC3H2))) := by
  rw [coe_velocityInductionOperator_op, map_add, map_smul, productL2ToHMinus2_productVelocityCurl]

/-- The spatial mean of `L_{ε,u} B` vanishes. -/
theorem productCoeffCLM_zero_velocityInductionOperator_op (ε : ℝ) (B : solenoidalH2) (i : Fin 3) :
    productCoeffCLM 0 0 i ((velocityInductionOperator u ε).op B : ProductC3L2) = 0 := by
  have h := productScalarFourierAnalysisFlat_productVelocityCurl u (B : ProductC3H2) i
    (Fin.snoc (0 : TransverseFrequency) 0)
  have h0 : (Fin.snoc (0 : TransverseFrequency) 0 : FlatTorus3Frequency) = 0 := by
    funext l
    induction l using Fin.lastCases with
    | last => exact Fin.snoc_last (α := fun _ ↦ ℤ) _ _
    | cast j => exact Fin.snoc_castSucc (α := fun _ ↦ ℤ) _ _ j
  rw [coe_velocityInductionOperator_op, map_add, map_smul, productCoeffCLM_productLaplacianFromH2,
    productCoeffCLM_eq_flatCoordAnalysis (productVelocityCurl u B), h, h0]
  simp [productFrequencyEnergy]

/-! ## Generation -/

variable {ε : ℝ} (hε : 0 < ε)

include hε in
/-- `L_{ε,u}` is sectorial of every angle `δ < π/2`: it is an infinitesimally bounded perturbation
of `εΔ` (Engel–Nagel III.2.10). -/
theorem exists_sectorialResolvent_velocityInductionOperator {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < Real.pi / 2) :
    ∃ ω M : ℝ, Nonempty (SectorialResolvent (velocityInductionOperator u ε) ω δ M) :=
  (exists_sectorialResolvent_solenoidalLaplacian hε hδ0 hδ).elim fun h ↦
    (h.exists_addOp_of_infinitesimallyBounded hδ0 hδ
      (infinitesimallyBounded_solenoidalVelocityCurl u hε)).imp fun _ hω ↦ ⟨_, hω⟩

include hε in
/-- `L_{ε,u}` generates an analytic semigroup on `L²_σ` of every angle `δ < π/2`. -/
theorem exists_analyticSemigroup_velocityInductionOperator {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < Real.pi / 2) :
    ∃ S : StronglyContinuousSemigroup productSolenoidalSubspace,
      S.generator = (velocityInductionOperator u ε).toLinearPMap ∧ IsAnalyticSemigroup S δ :=
  (exists_sectorialResolvent_solenoidalLaplacian hε hδ0 hδ).elim fun h ↦
    h.exists_analyticSemigroup_addOp hδ0 hδ denseRange_solenoidalH2Embedding
      (infinitesimallyBounded_solenoidalVelocityCurl u hε)

/-- **The induction semigroup** `e^{tL_{ε,u}}` on `L²_σ`, for `u ∈ W^{1,∞}(T³; ℝ³)` and
`ε > 0`. -/
def velocityInductionSemigroup : StronglyContinuousSemigroup productSolenoidalSubspace :=
  (exists_analyticSemigroup_velocityInductionOperator u hε (δ := Real.pi / 4)
    (by positivity) (by linarith [Real.pi_pos])).choose

/-- The generator of `e^{tL_{ε,u}}` is `L_{ε,u}` with domain `H² ∩ L²_σ`. -/
theorem generator_velocityInductionSemigroup : (velocityInductionSemigroup u hε).generator =
    (velocityInductionOperator u ε).toLinearPMap :=
  (exists_analyticSemigroup_velocityInductionOperator u hε (δ := Real.pi / 4)
    (by positivity) (by linarith [Real.pi_pos])).choose_spec.1

/-- `e^{tL_{ε,u}}` is the only `C₀`-semigroup on `L²_σ` with the generator `L_{ε,u}`. -/
theorem eq_velocityInductionSemigroup_of_generator_eq
    {S : StronglyContinuousSemigroup productSolenoidalSubspace}
    (hS : S.generator = (velocityInductionOperator u ε).toLinearPMap) :
    S = velocityInductionSemigroup u hε :=
  StronglyContinuousSemigroup.ext_of_generator_eq
    (hS.trans (generator_velocityInductionSemigroup u hε).symm)

/-- **Analyticity**: `e^{tL_{ε,u}}` is analytic of every angle `δ < π/2`. -/
theorem isAnalyticSemigroup_velocityInductionSemigroup {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < Real.pi / 2) : IsAnalyticSemigroup (velocityInductionSemigroup u hε) δ :=
  (exists_analyticSemigroup_velocityInductionOperator u hε hδ0 hδ).elim fun _ hS ↦
    eq_velocityInductionSemigroup_of_generator_eq u hε hS.1 ▸ hS.2

/-! ## The compact resolvent -/

/-- The embedding `H² ∩ L²_σ → L²_σ` is compact. -/
theorem isCompactOperator_solenoidalH2Embedding : IsCompactOperator solenoidalH2Embedding :=
  (isCompactOperator_productH2Embedding.comp_clm solenoidalH2.subtypeL).codRestrict
    (fun B ↦ (solenoidalH2Embedding B).2) isClosed_productSolenoidalSubspace

/-- **Compact resolvent.**  At some real point `r` the generator `L_{ε,u}` has a bounded resolvent,
and it is compact: it is a bounded operator from `L²_σ` to `H² ∩ L²_σ`, followed by the compact
embedding into `L²_σ`. -/
theorem exists_isResolvent_generator_velocityInductionSemigroup :
    ∃ r : ℝ, ∃ R : productSolenoidalSubspace →L[ℂ] productSolenoidalSubspace,
      LinearPMap.IsResolvent (velocityInductionSemigroup u hε).generator r R ∧
        IsCompactOperator R := by
  have hδ0 : 0 < Real.pi / 4 := by positivity
  have hδ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  obtain ⟨ω, M, ⟨h⟩⟩ := exists_sectorialResolvent_velocityInductionOperator u hε hδ0 hδ
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (r : ℂ) ∈ {z : ℂ | z - ω ∈ obtuseSector (Real.pi / 4)} := by
    refine ⟨ω + 1, ?_⟩
    rw [Complex.ofReal_add]
    exact SectorialResolvent.add_ofReal_mem hδ0 hδ zero_lt_one
  refine ⟨r, h.resolvent.stateResolvent r, ?_,
    isCompactOperator_solenoidalH2Embedding.comp_clm (h.resolvent.inv r)⟩
  rw [generator_velocityInductionSemigroup]
  exact DomainOperator.isResolvent_stateResolvent h.resolvent hr

/-! ## Zero is in the spectrum -/

/-- **`0 ∈ σ(L_{ε,u})`.**  Every value `L_{ε,u} B` has mean zero and `L²_σ` contains a constant
field, so `L_{ε,u}` is not surjective. -/
theorem zero_mem_spectrum_generator_velocityInductionSemigroup :
    (0 : ℂ) ∈ LinearPMap.spectrum (velocityInductionSemigroup u hε).generator := by
  rw [generator_velocityInductionSemigroup]
  rintro ⟨R, hR⟩
  obtain ⟨c, hcdiv, hc1, -⟩ := exists_productSolenoidal_mean_eq_one
  have hx : productH2Embedding c ∈ productSolenoidalSubspace :=
    (productH2Embedding_mem_productSolenoidalSubspace_iff c).2 hcdiv
  obtain ⟨hdom, heq⟩ := hR.1 ⟨productH2Embedding c, hx⟩
  obtain ⟨B, hB⟩ := (DomainOperator.mem_toLinearPMap_domain_iff _ _).1 hdom
  rw [DomainOperator.toLinearPMap_apply_of_embedding_eq _ hdom hB, zero_smul, zero_sub] at heq
  have h := congrArg (fun y : productSolenoidalSubspace ↦ productCoeffCLM 0 0 0 (y : ProductC3L2))
    heq
  simp only [Submodule.coe_neg, map_neg, productCoeffCLM_zero_velocityInductionOperator_op,
    neg_zero, hc1] at h
  exact one_ne_zero h.symm

end

end FastDynamo
