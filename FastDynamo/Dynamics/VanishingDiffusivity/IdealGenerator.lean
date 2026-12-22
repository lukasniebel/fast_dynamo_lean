/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Dynamics.TrotterKato
public import FastDynamo.Dynamics.VanishingDiffusivity.ProductBridge
public import FastDynamo.Dynamics.Assembly.AxialSectorDomain
public import FastDynamo.Dynamics.Assembly.SolenoidalGenerator

/-!
# The generator of the ideal group and its core `H² ∩ L²_σ`

Remark 1.7 of the paper applies the Trotter–Kato approximation theorem (Engel–Nagel, Theorem
III.4.8) to the resistive semigroups `e^{tL_{ε,u}}` and the ideal solution group `𝒯₀(t)`.  The
theorem needs a core of the generator `A` of `𝒯₀(t)`, `t ≥ 0`, contained in the domains
`H² ∩ L²_σ` of the operators `L_{ε,u}`.  This module proves, by the Friedrichs commutator lemma,
that `H² ∩ L²_σ` is such a core, and that `A` acts on it as the ideal induction operator
`L_{0,u} B = (B·∇)u − (u·∇)B`.  The statements are made on the product torus `T² × T¹`.

* `mainIdealSemigroup`: the ideal group at nonnegative times, a `C₀`-semigroup on
  `L²_σ(T³; ℂ³)`; `productIdealSemigroup`: the same semigroup read on the product torus.
* `mollifiedIdealAction δ f = J_δ ((f·∇)u) − ∑ⱼ ∂ⱼJ_δ(uⱼ f)`: the mollification of the
  distribution `(f·∇)u − (u·∇)f`, for `f ∈ L²`.
* `tendsto_idealAction_productMollifyH2_sub`: `L_{0,u} J_δ f − mollifiedIdealAction δ f → 0` in
  `L²` for every `f ∈ L²`.  The difference is the Friedrichs commutator of `u·∇` with `J_δ` plus
  the commutator of `J_δ` with the stretching.
* `productMollifyL2_idealAction`, `productMollifyL2_generator_productIdealSemigroup`: both
  `L_{0,u}` on `H²` and `A` on its domain are restrictions of the distributional operator
  `f ↦ (f·∇)u − (u·∇)f`.
* `eq_zero_of_smul_productMollifyL2_eq`: for `λ > ‖∇u‖` the equation `λ w = (w·∇)u − (u·∇)w` has
  only the solution `w = 0` in `L²`.
* `exists_generator_productIdealSemigroup_eq`: `H² ∩ L²_σ ⊆ D(A)`, and `A = L_{0,u}` there.  For
  `B ∈ H² ∩ L²_σ` and `λ` large, `w = R(λ, A)(λ − L_{0,u})B − B` solves the equation of the
  previous item, so `B = R(λ, A)(λ − L_{0,u})B`.
* `isCore_range_solenoidalH2Embedding`: `H² ∩ L²_σ` is a core of `A`.  For `B ∈ D(A)` the
  mollified fields `J_δ B` lie in `H² ∩ L²_σ` and satisfy `J_δ B → B` and
  `A J_δ B = J_δ A B + o(1) → A B`.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open Filter Set
open scoped Topology NNReal

open HorizontalMode ScaleFamily.TorusCellPlacement FullVelocityConcrete

/-! ## The ideal group as a semigroup -/

/-- The ideal group of the paper's velocity at time zero is the identity. -/
theorem mainIdealGroup_zero_apply (B : literalSolenoidalSubspace) : mainIdealGroup 0 B = B := by
  change idealGroup _ _ _ _ _ 0 B = B
  rw [idealGroup_zero _ _ _ _ _ mainParameterChoice.tau_nonneg]
  rfl

/-- The orbit `t ↦ 𝒯₀(t)B` of the ideal group of the paper's velocity is continuous. -/
theorem continuous_mainIdealGroup_apply (B : literalSolenoidalSubspace) :
    Continuous fun t ↦ (mainIdealGroup t B : LiteralC3L2) := by
  have h : (fun t ↦ (mainIdealGroup t B : LiteralC3L2)) = fun t ↦
      idealTransport globalSeedInterface.smoothingWidth mainParameterChoice.placement
        globalSeedInterface.angularSpeed globalSeedInterface.axialSpeed mainParameterChoice.tau t
        (B : LiteralC3L2) :=
    funext fun t ↦ idealGroup_coe _ _ _ _ _ mainParameterChoice.tau_nonneg t B
  rw [h]
  exact strongly_continuous_idealTransport _ _ _ _ _ mainParameterChoice.tau_nonneg _

/-- The ideal group `𝒯₀(t)` of the paper's velocity at times `t ≥ 0`, as a `C₀`-semigroup on
`L²_σ(T³; ℂ³)`. -/
def mainIdealSemigroup : StronglyContinuousSemigroup literalSolenoidalSubspace where
  operator t := mainIdealGroup t
  operator_zero' := ContinuousLinearMap.ext fun B ↦ mainIdealGroup_zero_apply B
  operator_add' s t := by
    rw [NNReal.coe_add]
    exact idealGroup_add _ _ _ _ _ mainParameterChoice.tau_nonneg s t
  strong_continuous' B := (continuous_induced_rng.2 (continuous_mainIdealGroup_apply B)).comp
    NNReal.continuous_coe

/-- The semigroup `𝒯₀(t)`, `t ≥ 0`, read on the product torus. -/
def productIdealSemigroup : StronglyContinuousSemigroup productSolenoidalSubspace :=
  mainIdealSemigroup.congr solenoidalToLiteral.symm

/-- `𝒯₀(t)B` on the literal three-torus is the transport of the product semigroup. -/
theorem solenoidalToLiteral_productIdealSemigroup (t : ℝ≥0) (x : productSolenoidalSubspace) :
    solenoidalToLiteral (productIdealSemigroup t x) = mainIdealGroup t (solenoidalToLiteral x) :=
  solenoidalToLiteral.apply_symm_apply _

/-- The semigroup `𝒯₀(t)`, `t ≥ 0`, satisfies `‖𝒯₀(t)‖ ≤ C e^t`. -/
theorem exists_norm_productIdealSemigroup_le :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, ‖productIdealSemigroup t‖ ≤ C * Real.exp (1 * t) := by
  have hC := flowCL_pos globalSeedInterface.smoothingWidth mainParameterChoice.placement
    globalSeedInterface.angularSpeed globalSeedInterface.axialSpeed mainParameterChoice.tau
    mainParameterChoice.tau_nonneg
  refine ⟨_, hC, fun t ↦ ?_⟩
  rw [one_mul]
  refine (mainIdealSemigroup.norm_congr solenoidalToLiteral.symm t).trans_le ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun B ↦ ?_
  refine (norm_idealGroup_bounds _ _ _ _ _ mainParameterChoice.tau_nonneg t B).2.trans ?_
  have h : 1 + |(t : ℝ)| ≤ Real.exp t := by
    rw [NNReal.abs_eq, add_comm]
    exact Real.add_one_le_exp _
  gcongr

/-! ## The mollified ideal action -/

/-- `J_δ ((f·∇)u) − ∑ⱼ ∂ⱼJ_δ(uⱼ f)`: the mollification of the distribution `(f·∇)u − (u·∇)f`,
where `f` is a field in `L²` and `u` is the velocity of the paper. -/
def mollifiedIdealAction (δ : ℝ) : ProductC3L2 →L[ℂ] ProductC3L2 :=
  (toLiteralC3L2.symm.toContinuousLinearEquiv : LiteralC3L2 →L[ℂ] ProductC3L2).comp
    (((literalMollify δ).comp (literalStretchL2 mainLiteralVelocity) -
      ∑ j : Fin 3, (literalMollifyDeriv δ j).comp (literalComponentMul mainLiteralVelocity
        lipschitzWith_mainLiteralVelocity.continuous j)).comp
      (toLiteralC3L2.toContinuousLinearEquiv : ProductC3L2 →L[ℂ] LiteralC3L2))

/-- The mollified ideal action, transported to the literal three-torus. -/
theorem toLiteralC3L2_mollifiedIdealAction (δ : ℝ) (f : ProductC3L2) :
    toLiteralC3L2 (mollifiedIdealAction δ f) =
      literalMollify δ (literalStretchL2 mainLiteralVelocity (toLiteralC3L2 f)) -
        ∑ j : Fin 3, literalMollifyDeriv δ j (literalComponentMul mainLiteralVelocity
          lipschitzWith_mainLiteralVelocity.continuous j (toLiteralC3L2 f)) := by
  have h : ∀ g : LiteralC3L2, ((literalMollify δ).comp (literalStretchL2 mainLiteralVelocity) -
      ∑ j : Fin 3, (literalMollifyDeriv δ j).comp (literalComponentMul mainLiteralVelocity
        lipschitzWith_mainLiteralVelocity.continuous j)) g =
      literalMollify δ (literalStretchL2 mainLiteralVelocity g) -
        ∑ j : Fin 3, literalMollifyDeriv δ j (literalComponentMul mainLiteralVelocity
          lipschitzWith_mainLiteralVelocity.continuous j g) := fun g ↦ by
    rw [sub_apply, sum_apply]
    rfl
  exact (toLiteralC3L2.apply_symm_apply _).trans (h _)

/-- The mollifier converges strongly to the identity as `δ ↓ 0`. -/
theorem tendsto_productMollifyL2 (f : ProductC3L2) :
    Tendsto (fun δ ↦ productMollifyL2 δ f) (𝓝[>] 0) (𝓝 f) := by
  have h := (toLiteralC3L2.symm.continuous.tendsto _).comp
    (tendsto_literalMollify (toLiteralC3L2 f))
  rwa [LinearIsometryEquiv.symm_apply_apply] at h

/-- The mollifications of an `H²` field converge to it in `H²`. -/
theorem tendsto_productMollifyH2_productH2Embedding (B : ProductC3H2) :
    Tendsto (fun δ ↦ productMollifyH2 δ (productH2Embedding B)) (𝓝[>] 0) (𝓝 B) := by
  refine tendsto_subtype_rng.2 (Tendsto.prodMk_nhds (tendsto_productMollifyL2 _) ?_)
  -- the weighted coefficients of `B` are the Fourier coefficients of `F = B - ΔB`
  set F := productH2Embedding B - productLaplacianFromH2 B
  have hB : ∀ i k n, productCoeffCLM n k i F =
      (productH2Weight n k : ℂ) * productCoeffCLM n k i (productH2Embedding B) := by
    intro i k n
    rw [map_sub, productCoeffCLM_productLaplacianFromH2]
    simp only [productH2Weight, productFrequencyEnergy]
    push_cast
    ring
  have hF : productC3FourierAnalysis F = productH2WeightedCoeffs B := by
    ext i k n
    rw [productC3FourierAnalysis_apply, hB, productH2WeightedCoeffs_apply]
  have h : ∀ δ, productMollifyCoeffs δ (productH2Embedding B) =
      productC3FourierAnalysis (productMollifyL2 δ F) := by
    intro δ
    ext i k n
    rw [productMollifyCoeffs_apply, productC3FourierAnalysis_apply,
      productCoeffCLM_productMollifyL2, hB, productMollifySymbol]
    ring
  have hlim := (productC3FourierAnalysis.continuous.tendsto _).comp (tendsto_productMollifyL2 F)
  rw [hF] at hlim
  exact hlim.congr fun δ ↦ (h δ).symm

/-- **The commutator lemma for the ideal induction operator.**  For every `f ∈ L²`,
`L_{0,u} J_δ f − J_δ ((f·∇)u − (u·∇)f) → 0` in `L²` as `δ ↓ 0`: the difference is the Friedrichs
commutator of the transport term with `J_δ` (DiPerna–Lions, Lemma II.1), plus the commutator of
`J_δ` with the bounded stretching operator. -/
theorem tendsto_idealAction_productMollifyH2_sub (f : ProductC3L2) :
    Tendsto (fun δ ↦ productInductionAction mainVelocity 0 (productMollifyH2 δ f) -
      mollifiedIdealAction δ f) (𝓝[>] 0) (𝓝 0) := by
  set g := toLiteralC3L2 f
  have hF : Tendsto (fun δ ↦ friedrichsCommutator mainLiteralVelocity
      lipschitzWith_mainLiteralVelocity.continuous δ g) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_friedrichsCommutator lipschitzWith_mainLiteralVelocity
      (differentiable_literalVelocity_lift _ _ _ _ _ mainParameterChoice.tau_nonneg)
      (sum_literalFDeriv_literalVelocity_diag _ _ _ _ _ mainParameterChoice.tau_nonneg)
      isCompact_singleton).tendsto_at (mem_singleton g)
  have hS : Tendsto (fun δ ↦ literalStretchL2 mainLiteralVelocity (literalMollify δ g) -
      literalMollify δ (literalStretchL2 mainLiteralVelocity g)) (𝓝[>] 0) (𝓝 0) := by
    have h := (((literalStretchL2 mainLiteralVelocity).continuous.tendsto _).comp
      (tendsto_literalMollify g)).sub (tendsto_literalMollify
        (literalStretchL2 mainLiteralVelocity g))
    rwa [sub_self] at h
  have hsum := (toLiteralC3L2.symm.continuous.tendsto _).comp (hF.add hS)
  rw [add_zero, map_zero] at hsum
  refine hsum.congr fun δ ↦ ?_
  rw [Function.comp_apply, LinearIsometryEquiv.symm_apply_eq, map_sub,
    toLiteralC3L2_productInductionAction_productMollifyH2, toLiteralC3L2_mollifiedIdealAction,
    Complex.ofReal_zero, zero_smul, zero_sub]
  simp only [friedrichsCommutator, sum_apply, sub_apply, ContinuousLinearMap.comp_apply,
    Finset.sum_sub_distrib]
  abel

/-- For a field `B ∈ H²`, `J_δ ((B·∇)u − (u·∇)B) → L_{0,u} B` as `δ ↓ 0`. -/
theorem tendsto_mollifiedIdealAction_productH2Embedding (B : ProductC3H2) :
    Tendsto (fun δ ↦ mollifiedIdealAction δ (productH2Embedding B)) (𝓝[>] 0)
      (𝓝 (productInductionAction mainVelocity 0 B)) := by
  have h := (((productInductionAction mainVelocity 0).continuous.tendsto _).comp
    (tendsto_productMollifyH2_productH2Embedding B)).sub
      (tendsto_idealAction_productMollifyH2_sub (productH2Embedding B))
  rw [sub_zero] at h
  exact h.congr fun δ ↦ sub_sub_cancel _ _

/-- The mollifiers at two scales commute with the mollified ideal action:
`J_η (J_δ L f) = J_δ (J_η L f)`, all of them being Fourier multipliers. -/
theorem productMollifyL2_mollifiedIdealAction (δ η : ℝ) (f : ProductC3L2) :
    productMollifyL2 η (mollifiedIdealAction δ f) =
      productMollifyL2 δ (mollifiedIdealAction η f) := by
  have hL : ∀ (δ : ℝ) (h : ProductC3L2), toLiteralC3L2 (productMollifyL2 δ h) =
      literalMollify δ (toLiteralC3L2 h) := fun δ h ↦ toLiteralC3L2.apply_symm_apply _
  have h1 : ∀ h : LiteralC3L2, literalMollify η (literalMollify δ h) =
      literalMollify δ (literalMollify η h) := fun h ↦
    literalC3L2_ext_literalFourierCoeff fun m i ↦ by
      simp only [literalFourierCoeff, inner_flatTorus3FourierBasis_literalMollify]
      ring
  have h2 : ∀ (j : Fin 3) (h : LiteralC3L2), literalMollify η (literalMollifyDeriv δ j h) =
      literalMollify δ (literalMollifyDeriv η j h) := fun j h ↦
    literalC3L2_ext_literalFourierCoeff fun m i ↦ by
      simp only [literalFourierCoeff, inner_flatTorus3FourierBasis_literalMollify,
        inner_flatTorus3FourierBasis_literalMollifyDeriv]
      ring
  apply toLiteralC3L2.injective
  rw [hL, hL, toLiteralC3L2_mollifiedIdealAction, toLiteralC3L2_mollifiedIdealAction, map_sub,
    map_sub, map_sum, map_sum, h1]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ h2 j _)

/-- On `H²` the operator `L_{0,u}` is the distributional operator `B ↦ (B·∇)u − (u·∇)B`:
`J_η (L_{0,u} B)` is the mollified ideal action on `B`, for every `η > 0`. -/
theorem productMollifyL2_idealAction (η : ℝ) (B : ProductC3H2) :
    productMollifyL2 η (productInductionAction mainVelocity 0 B) =
      mollifiedIdealAction η (productH2Embedding B) := by
  refine tendsto_nhds_unique (((productMollifyL2 η).continuous.tendsto _).comp
    (tendsto_mollifiedIdealAction_productH2Embedding B)) ?_
  exact (tendsto_productMollifyL2 _).congr fun δ ↦
    productMollifyL2_mollifiedIdealAction η δ (productH2Embedding B)

/-! ## The generator of the ideal semigroup -/

/-- On its domain the generator `A` of the ideal semigroup is the distributional operator
`f ↦ (f·∇)u − (u·∇)f`: `J_η (A x)` is the mollified ideal action on `x`. -/
theorem productMollifyL2_generator_productIdealSemigroup (η : ℝ)
    (x : productIdealSemigroup.generator.domain) :
    productMollifyL2 η (productIdealSemigroup.generator x : ProductC3L2) =
      mollifiedIdealAction η ((x : productSolenoidalSubspace) : ProductC3L2) := by
  have h2 := (((toLiteralC3L2.symm.toContinuousLinearEquiv :
    LiteralC3L2 →L[ℂ] ProductC3L2).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_literalMollify_mainIdealGroup η
        (solenoidalToLiteral (x : productSolenoidalSubspace)) 0)).hasDerivWithinAt (s := Ici 0)
  rw [mainIdealGroup_zero_apply] at h2
  have h3 : ∀ s : ℝ, 0 ≤ s → ((productMollifyL2 η).comp productSolenoidalSubspace.subtypeL)
      (productIdealSemigroup (Real.toNNReal s) (x : productSolenoidalSubspace)) =
        toLiteralC3L2.symm (literalMollify η (mainIdealGroup s
          (solenoidalToLiteral (x : productSolenoidalSubspace)) : LiteralC3L2)) := by
    intro s hs
    have h := congrArg (fun B : literalSolenoidalSubspace ↦
      toLiteralC3L2.symm (literalMollify η (B : LiteralC3L2)))
        (solenoidalToLiteral_productIdealSemigroup (Real.toNNReal s)
          (x : productSolenoidalSubspace))
    simp only [Real.coe_toNNReal s hs] at h
    exact h
  exact productIdealSemigroup.clm_generator_eq
    ((productMollifyL2 η).comp productSolenoidalSubspace.subtypeL) x h2 h3

/-- **Uniqueness for the stationary equation.**  If `λ > ‖∇u‖` and `w ∈ L²` satisfies
`λ w = (w·∇)u − (u·∇)w` as distributions, then `w = 0`.  Pairing `L_{0,u} J_η w` with `J_η w`
gives at most `‖∇u‖ ‖J_η w‖²`, because `div u = 0`; by the commutator lemma
`L_{0,u} J_η w → λ w`. -/
theorem eq_zero_of_smul_productMollifyL2_eq {lam : ℝ}
    (hlam : ‖transverseStretchingCoefficient mainVelocity‖ < lam) {w : ProductC3L2}
    (hw : ∀ η, (lam : ℂ) • productMollifyL2 η w = mollifiedIdealAction η w) : w = 0 := by
  have h1 : Tendsto (fun η ↦ productInductionAction mainVelocity 0 (productMollifyH2 η w))
      (𝓝[>] 0) (𝓝 ((lam : ℂ) • w)) := by
    have h := (tendsto_idealAction_productMollifyH2_sub w).add
      ((tendsto_productMollifyL2 w).const_smul (lam : ℂ))
    rw [zero_add] at h
    exact h.congr fun η ↦ by rw [hw η, sub_add_cancel]
  have h2 := le_of_tendsto_of_tendsto'
    ((Complex.continuous_re.tendsto _).comp ((tendsto_productMollifyL2 w).inner h1))
    (((tendsto_productMollifyL2 w).norm.pow 2).const_mul
      ‖transverseStretchingCoefficient mainVelocity‖)
    fun η ↦ re_inner_productInductionAction_le mainVelocity
      mainVelocity_isTransverseDivergenceFree le_rfl (productMollifyH2 η w)
  rw [inner_smul_right, Complex.re_ofReal_mul,
    show (inner ℂ w w).re = ‖w‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) w] at h2
  by_contra hne
  nlinarith [pow_pos (norm_pos_iff.2 hne) 2]

/-- If `h ∈ D(A)` and `B ∈ H²` satisfy `A h - L_{0,u} B = λ (h - B)` with `λ > ‖∇u‖`, then
`h = B`. -/
theorem eq_of_generator_productIdealSemigroup_sub_eq {lam : ℝ}
    (hlam : ‖transverseStretchingCoefficient mainVelocity‖ < lam) (B : ProductC3H2)
    (h : productIdealSemigroup.generator.domain)
    (hh : (productIdealSemigroup.generator h : ProductC3L2) -
      productInductionAction mainVelocity 0 B =
        (lam : ℂ) • (((h : productSolenoidalSubspace) : ProductC3L2) - productH2Embedding B)) :
    ((h : productSolenoidalSubspace) : ProductC3L2) = productH2Embedding B := by
  refine sub_eq_zero.1 (eq_zero_of_smul_productMollifyL2_eq hlam fun η ↦ ?_)
  rw [← map_smul, ← hh, map_sub, map_sub, productMollifyL2_generator_productIdealSemigroup,
    productMollifyL2_idealAction]

/-- The generator of the ideal semigroup has a resolvent at a real point larger than `‖∇u‖`. -/
theorem exists_isResolvent_generator_productIdealSemigroup :
    ∃ lam : ℝ, ‖transverseStretchingCoefficient mainVelocity‖ < lam ∧
      ∃ R : productSolenoidalSubspace →L[ℂ] productSolenoidalSubspace,
        LinearPMap.IsResolvent productIdealSemigroup.generator lam R :=
  exists_norm_productIdealSemigroup_le.elim fun _ hC ↦
    StronglyContinuousSemigroup.exists_isResolvent_generator_gt hC.2 _

/-- **The generator of the ideal semigroup on `H² ∩ L²_σ`.**  A divergence-free `H²` field `B`
lies in the domain of the generator `A` of `𝒯₀(t)`, and `A B = L_{0,u} B = (B·∇)u − (u·∇)B`. -/
theorem exists_generator_productIdealSemigroup_eq (B : solenoidalH2) :
    ∃ h : solenoidalH2Embedding B ∈ productIdealSemigroup.generator.domain,
      productIdealSemigroup.generator ⟨_, h⟩ =
        (solenoidalInductionOperator mainVelocity mainVelocity_isTransverseDivergenceFree 0).op
          B :=
  exists_isResolvent_generator_productIdealSemigroup.elim fun _ hlam ↦ hlam.2.elim fun _ hR ↦
    hR.exists_apply_eq fun h hh ↦ Subtype.ext
      (eq_of_generator_productIdealSemigroup_sub_eq hlam.1 B h (congrArg Subtype.val hh))

/-- `H² ∩ L²_σ`, as a subspace of `L²_σ`, is contained in the domain of the generator of the ideal
semigroup. -/
theorem range_solenoidalH2Embedding_le_domain :
    LinearMap.range (solenoidalH2Embedding : solenoidalH2 →ₗ[ℂ] productSolenoidalSubspace) ≤
      productIdealSemigroup.generator.domain := by
  rintro _ ⟨B, rfl⟩
  exact (exists_generator_productIdealSemigroup_eq B).1

/-- The mollification of a divergence-free field, as an element of `H² ∩ L²_σ`. -/
def solenoidalMollify (δ : ℝ) (x : productSolenoidalSubspace) : solenoidalH2 :=
  ⟨productMollifyH2 δ (x : ProductC3L2), by
    rw [mem_solenoidalH2_iff, productDivergenceFromH2_eq_zero_iff]
    intro n k
    have h := (mem_productSolenoidalSubspace_iff _).1 x.2 n k
    have hc : ∀ i, productCoeffCLM n k i (productH2Embedding
        (productMollifyH2 δ (x : ProductC3L2))) =
          mollifierSymbol δ (Fin.snoc n k : Fin 3 → ℤ) * productCoeffCLM n k i (x : ProductC3L2) :=
      fun i ↦ productCoeffCLM_productMollifyL2 δ _ n k i
    simp only [Fin.sum_univ_two, hc] at h ⊢
    linear_combination mollifierSymbol δ (Fin.snoc n k : Fin 3 → ℤ) * h⟩

/-- **`H² ∩ L²_σ` is a core of the generator `A` of the ideal semigroup.**  For `x ∈ D(A)` the
mollified fields `J_δ x` lie in `H² ∩ L²_σ`, converge to `x`, and
`A J_δ x = L_{0,u} J_δ x = J_δ A x + o(1) → A x` by the Friedrichs commutator lemma. -/
theorem isCore_range_solenoidalH2Embedding :
    LinearPMap.IsCore productIdealSemigroup.generator
      (LinearMap.range (solenoidalH2Embedding : solenoidalH2 →ₗ[ℂ] productSolenoidalSubspace)) := by
  refine ⟨range_solenoidalH2Embedding_le_domain, fun x η hη ↦ ?_⟩
  have h1 := Metric.tendsto_nhds.1
    (tendsto_productMollifyL2 ((x : productSolenoidalSubspace) : ProductC3L2)) η hη
  have h2 := Metric.tendsto_nhds.1 ((tendsto_idealAction_productMollifyH2_sub
    ((x : productSolenoidalSubspace) : ProductC3L2)).add
      (tendsto_productMollifyL2 (productIdealSemigroup.generator x : ProductC3L2))) η hη
  obtain ⟨δ, hδ1, hδ2⟩ := (h1.and h2).exists
  obtain ⟨hmem, hG⟩ := exists_generator_productIdealSemigroup_eq
    (solenoidalMollify δ (x : productSolenoidalSubspace))
  refine ⟨⟨_, hmem⟩, ⟨_, rfl⟩, ?_, ?_⟩
  · rw [dist_eq_norm] at hδ1
    exact hδ1
  · rw [dist_eq_norm, zero_add, productMollifyL2_generator_productIdealSemigroup,
      sub_add_cancel] at hδ2
    rw [hG]
    exact hδ2

end

end FastDynamo
