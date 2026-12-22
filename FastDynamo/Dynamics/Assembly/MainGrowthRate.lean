/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Analysis.LiteralThreeTorus
public import FastDynamo.Dynamics.Assembly.SemigroupOrbit

/-!
# The paper's growth rate `γ(u, ε)` on `L²_σ(T³;ℂ³)`, and `γ ≥ γ₀`

`FastDynamo/Dynamics/Assembly/ProductSemigroup.lean` constructs the induction semigroup on the
solenoidal subspace of the *product* model
`ProductC3L2 = L²(T² × T¹; ℂ³)`; the paper's state space is `L²_σ(T³; ℂ³)` on the literal
three-torus.  The two are related by the surjective linear isometry
`toLiteralC3L2 : ProductC3L2 ≃ₗᵢ[ℂ] LiteralC3L2` of
`FastDynamo/Analysis/LiteralThreeTorus.lean`, which transports the solenoidal subspace, the
semigroup, and — because growth bounds are defined from operator norms alone — the growth rate
itself, exactly.

## Contents

* **The literal solenoidal subspace.**  `literalSolenoidalSubspace` is the image of
  `productSolenoidalSubspace` under the transport; it is closed, hence a Hilbert space
  (`isClosed_literalSolenoidalSubspace` and the `CompleteSpace` instance), which is what makes
  the operator norm `‖·‖_{L²_σ → L²_σ}` well typed.  `solenoidalToLiteral` is the induced
  surjective linear isometry between the two solenoidal subspaces.
* **The semigroup and the growth rate.**  `literalInductionSemigroup` is the transported
  semigroup, `gamma` its growth bound — the Lean value of the paper's `γ(u, ε)`.  Its
  ceiling is `gamma_le_stretching`.
* **The closing theorem.**  `gamma_ge_gamma0` is the growth-rate clause of `thm:main` (whose
  `liminf` form is `eq:main-growth-conclusion`): for every `0 < ε ≤ ε₀` the growth rate at the
  constructed velocity is at least `γ₀`, the interval on which the paper states the clause.  The
  proof is the paper's: the real datum `B_in^ε = Re V^ε` is non-zero, lies in `L²_σ` and obeys the
  exact growth law `eq:main-thm-growth` (`mainSemigroupOrbitClauses_of_mainReducedClauses`,
  `FastDynamo/Dynamics/Assembly/SemigroupOrbit.lean`), and dividing that law by `‖B_in^ε‖`
  gives `‖e^{t L_{ε,u}}‖ ≥ e^{t Re λ_ε}`
  (`le_growthBound_solenoidalInductionSemigroup_of_exact_growth`).
  `mainGrowthFloor_le_gamma_le_stretching` packages both bounds, and `gamma_ne_bot`, `gamma_ne_top`
  record that `γ` is a real quantity rather than an infinity.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

/-! ## The solenoidal subspace of the literal three-torus -/

/-- `L²_σ(T³;ℂ³)`: the solenoidal subspace of the literal three-torus model, the image of
`productSolenoidalSubspace` under the isometric transport `toLiteralC3L2`.

So `L²_σ(T³)` is *defined here by isometric transport* from the Fourier-defined product
solenoidal subspace of `FastDynamo/Dynamics/Assembly/SolenoidalSubspace.lean`.  The paper
defines `L²_σ(T³)` directly as the divergence-free fields in `L²(T³;ℂ³)` (§1.1).  On the
literal model the subspace is characterised by the distributional divergence tested against
the characters `e_m`: `B ∈ literalSolenoidalSubspace` if and only if
`∑_{i<3} 2πi mᵢ ⟪e_m, Bᵢ⟫ = 0` for every `m ∈ ℤ³`
(`sum_inner_flatTorus3FourierBasis_eq_zero` and its converse
`mem_literalSolenoidalSubspace_of_sum_inner_eq_zero`, in `FastDynamo/Dynamics/Ideal/`), and its
fields are orthogonal to the gradient of every periodic function with `C¹` lift
(`inner_gradient_eq_zero_of_mem_literalSolenoidalSubspace`).  No single statement
`literalSolenoidalSubspace = {B : Div B = 0}` with `Div` defined on `Torus 3` is made. -/
def literalSolenoidalSubspace : Submodule ℂ LiteralC3L2 :=
  productSolenoidalSubspace.map (toLiteralC3L2 : ProductC3L2 →ₗ[ℂ] LiteralC3L2)

/-- The literal solenoidal subspace is closed: it is the preimage of the closed subspace
`productSolenoidalSubspace` under the continuous inverse transport. -/
theorem isClosed_literalSolenoidalSubspace :
    IsClosed (literalSolenoidalSubspace : Set LiteralC3L2) := by
  have hset : (literalSolenoidalSubspace : Set LiteralC3L2) =
      toLiteralC3L2.symm ⁻¹' (productSolenoidalSubspace : Set ProductC3L2) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hy
      exact ⟨toLiteralC3L2.symm y, hy, by simp⟩
  rw [hset]
  exact isClosed_productSolenoidalSubspace.preimage toLiteralC3L2.symm.continuous

/-- The literal solenoidal subspace is a Hilbert space in its own right.  This is what makes
the operator norm `‖·‖_{L²_σ → L²_σ}` of the paper's growth rate well typed. -/
instance literalSolenoidalSubspaceCompleteSpace : CompleteSpace literalSolenoidalSubspace :=
  isClosed_literalSolenoidalSubspace.completeSpace_coe

/-- The isometric transport of the solenoidal subspace: `toLiteralC3L2` restricts to a
surjective linear isometry from `productSolenoidalSubspace` onto its image. -/
def solenoidalToLiteral : productSolenoidalSubspace ≃ₗᵢ[ℂ] literalSolenoidalSubspace :=
  LinearIsometryEquiv.submoduleMap productSolenoidalSubspace toLiteralC3L2

/-- The transport of the solenoidal subspace is the ambient transport, read through the two
inclusions.  This is definitional. -/
@[simp] theorem solenoidalToLiteral_apply (x : productSolenoidalSubspace) :
    (solenoidalToLiteral x : LiteralC3L2) = toLiteralC3L2 (x : ProductC3L2) :=
  rfl

/-! ## Non-vacuity of the state space -/

/--
**`L²_σ(T³;ℂ³)` is not the zero space.**  It contains a non-zero field.

This is what makes the ideal clauses of Theorem 1.2 non-vacuous.  Every clause of the dynamical
half — the Cauchy formula `IsIdealInductionGroup.cauchy`, the group laws, the strong continuity,
the two-sided per-datum bounds of `cor:ideal-growth` and the vanishing per-datum rate (its last
sentence) — is quantified over
`B : literalSolenoidalSubspace` and would hold verbatim on a trivial space, so the statement
below is the one that rules that reading out.

The witness is the spectral half's own: the real datum `B_in^ε = Re V^ε` of the growing mode, a
non-zero element of `productSolenoidalSubspace` by
`mainSemigroupOrbitClauses_of_mainReducedClauses`, carried over by the isometry
`solenoidalToLiteral`.  The diffusivity is immaterial; `mainEps0` is taken because
`mainEps0_pos` and `le_rfl` discharge the two hypotheses on the spot.
-/
theorem exists_ne_zero_literalSolenoidalSubspace : ∃ B : literalSolenoidalSubspace, B ≠ 0 := by
  obtain ⟨-, -, -, Bin, -, -, -, -, -, -, hBin, -⟩ :=
    mainSemigroupOrbitClauses_of_mainReducedClauses mainVelocity
      mainVelocity_isTransverseDivergenceFree mainGrowthFloor_pos mainReducedClauses_holds
      mainEps0 mainEps0_pos le_rfl
  exact ⟨solenoidalToLiteral Bin, (map_ne_zero_iff _ solenoidalToLiteral.injective).2 hBin⟩

/-- **The state space of the ideal clauses is non-trivial**, the instance form of
`exists_ne_zero_literalSolenoidalSubspace`.  With it, `B ≠ 0` in the clauses of
`MainLagrangianClauses` is a satisfiable hypothesis rather than an empty one. -/
instance literalSolenoidalSubspaceNontrivial : Nontrivial literalSolenoidalSubspace :=
  let ⟨B, hB⟩ := exists_ne_zero_literalSolenoidalSubspace
  ⟨B, 0, hB⟩

/-! ## The induction semigroup on `L²_σ(T³;ℂ³)` -/

section Transport

variable (u : TransverseRealW1Inf) (hu : IsTransverseDivergenceFree u) {ε : ℝ} (hε : 0 < ε)

/--
**The induction semigroup `e^{t L_{ε,u}}` on `L²_σ(T³;ℂ³)`.**  The solenoidal induction
semigroup of `FastDynamo/Dynamics/Assembly/ProductSemigroup.lean`, conjugated by the isometric
transport `solenoidalToLiteral` to the literal three-torus.

Conjugation by a surjective linear isometry changes no operator norm
(`StronglyContinuousSemigroup.norm_congr`), so this is a change of model and not a change of
quantity.
-/
def literalInductionSemigroup : StronglyContinuousSemigroup literalSolenoidalSubspace :=
  (solenoidalInductionSemigroup u hu hε).congr solenoidalToLiteral

/-- The transported semigroup obeys the same exponential bound
`‖S t‖ ≤ exp (‖∇⊥ u‖_∞ t)` as the untransported one. -/
theorem norm_literalInductionSemigroup_le (t : NNReal) :
    ‖(literalInductionSemigroup u hu hε).operator t‖ ≤
      Real.exp (‖transverseStretchingCoefficient u‖ * (t : ℝ)) :=
  ((solenoidalInductionSemigroup u hu hε).norm_congr solenoidalToLiteral t).trans_le
    (norm_solenoidalInductionSemigroup_le u hu hε t)

/-- The growth bound is an isometric invariant, so the transport to the literal three-torus
changes it by nothing at all.  This is `StronglyContinuousSemigroup.growthBound_congr`. -/
theorem growthBound_literalInductionSemigroup :
    (literalInductionSemigroup u hu hε).growthBound =
      (solenoidalInductionSemigroup u hu hε).growthBound :=
  (solenoidalInductionSemigroup u hu hε).growthBound_congr solenoidalToLiteral

/-! ## The growth rate -/

/--
**The paper's maximal growth rate** `γ(u, ε)` (`eq:semigroup-growth-rate`): the
exponential growth rate of `‖e^{t L_{ε,u}}‖_{L²_σ → L²_σ}`.

**Which semigroup.**  `literalInductionSemigroup u hu hε` is the isometric transport to the
literal three-torus of `solenoidalInductionSemigroup u hu hε`, and that semigroup is the
`C₀`-semigroup on `L²_σ` generated by the induction operator `L_{ε,u}` with domain `H² ∩ L²_σ`
(`FastDynamo/Dynamics/Assembly/SolenoidalGenerator.lean`): its generator is
`solenoidalInductionOperator u hu ε` (`generator_solenoidalInductionSemigroup`), whose value at
a divergence-free `H²` field `B`, embedded in `H⁻²`, is the curl form
`curl (u × B) + ε Δ B` of `eq:physical-generator`
(`productL2ToHMinus2_generator_solenoidalInductionSemigroup`), and every `C₀`-semigroup on
`L²_σ` with that generator is this one (`eq_solenoidalInductionSemigroup_of_generator_eq`,
`gamma_eq_growthBound_of_generator_eq`).  The semigroup is constructed as the restriction to
the invariant subspace `L²_σ` of the Hille–Yosida semigroup of the auxiliary operator
`productInductionOperator u ε` on the product `L²` space; the paper generates it directly on
`L²_σ` by perturbing `εΔ` (`lem:semigroup-spectral-growth`, Engel–Nagel III.2.10).

**A limit, and the spectral bound.**  `FastDynamo.StronglyContinuousSemigroup.growthBound` is
defined as the `limsup` in `EReal` of `t⁻¹ log ‖S t‖`; for `gamma` it is a limit and a real
number, as the paper asserts after `eq:semigroup-growth-rate`: `gamma_tendsto`
(`FastDynamo/Dynamics/Assembly/MainGrowthRateLimit.lean`) for the convergence in `[−∞, ∞)`,
and `gamma_eq_lim` (`FastDynamo/Dynamics/Assembly/InductionMeanConservation.lean`) for a real
limit `L` with `0 ≤ L ≤ ‖∇⊥ u‖_∞`.  It is the spectral bound,
`γ(u, ε) = sup {Re λ : λ ∈ σ(L_{ε,u})}` (`eq:growth-rate-spectral-bound`,
`gamma_eq_iSup_re_spectrum`), attained at an eigenvalue (`exists_eigenvalue_re_eq_gamma`); the
whole of `lem:semigroup-spectral-growth` is `SemigroupSpectralGrowth`
(`FastDynamo/Dynamics/Assembly/SemigroupSpectralGrowth.lean`).

**Model.**  The torus is the product model `T² × T`, transported isometrically to the literal
three-torus, and the velocity is axially independent (`TransverseRealW1Inf`); the literal
`L²_σ(T³)` is the transported product solenoidal subspace (`literalSolenoidalSubspace`).
Restricting to `L²_σ` matters: passing to an invariant subspace can strictly lower a growth
bound.
-/
def gamma : EReal := (literalInductionSemigroup u hu hε).growthBound

/--
**The ceiling.**  The growth rate never exceeds the `L^∞` norm of the transverse velocity
gradient, `γ(u, ε) ≤ ‖∇⊥ u‖_∞`, uniformly in the diffusivity.

The constant is the fixed-sector Hille–Yosida constant `M_u`, which the sector assembly carried
unchanged to the all-frequency operator; the two restrictions — to `L²_σ` and to the literal
model — can only decrease it, respectively leave it unchanged.
-/
theorem gamma_le_stretching :
    gamma u hu hε ≤ ((‖transverseStretchingCoefficient u‖ : ℝ) : EReal) :=
  (growthBound_literalInductionSemigroup u hu hε).trans_le
    (growthBound_solenoidalInductionSemigroup_le u hu hε)

/-- The growth rate is finite above: it is bounded by the real number `‖∇⊥ u‖_∞`. -/
theorem gamma_ne_top : gamma u hu hε ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top _) (gamma_le_stretching u hu hε)

end Transport

/-! ## The closing theorem -/

/--
**An exact exponential orbit bounds the growth rate from below.**  If some non-zero `B ∈ L²_σ`
satisfies `‖e^{t L_{ε,u}} B‖ = e^{α t} ‖B‖` for every `t ≥ 0`, then `α` is at most the growth
bound of the semigroup.  Dividing the law by `‖B‖` gives `‖e^{t L_{ε,u}}‖ ≥ e^{α t}`; this is
the last step of the paper's proof of `thm:main`.
-/
theorem le_growthBound_solenoidalInductionSemigroup_of_exact_growth
    (u : TransverseRealW1Inf) (hu : IsTransverseDivergenceFree u) {ε : ℝ} (hε : 0 < ε)
    {α : ℝ} {B : productSolenoidalSubspace} (hB : B ≠ 0)
    (hlaw : ∀ t : ℝ, 0 ≤ t →
      ‖solenoidalInductionSemigroup u hu hε (Real.toNNReal t) B‖ = Real.exp (t * α) * ‖B‖) :
    (α : EReal) ≤ (solenoidalInductionSemigroup u hu hε).growthBound := by
  refine StronglyContinuousSemigroup.le_growthBound_of_norm_ge _ ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  have hle := (solenoidalInductionSemigroup u hu hε (Real.toNNReal t)).le_opNorm B
  rw [hlaw t ht] at hle
  rw [mul_comm α t]
  exact le_of_mul_le_mul_right hle (norm_pos_iff.2 hB)

/--
**The growth-rate clause of `thm:main`** (whose `liminf` form is
`eq:main-growth-conclusion`).  At the explicitly constructed velocity
`mainVelocity`, for every diffusivity `0 < ε ≤ ε₀`, the paper's growth rate is at least
the `ε`-independent floor `γ₀`:

`γ(mainVelocity, ε) ≥ mainGrowthFloor`.

The paper states the clause for the same interval `0 < ε ≤ ε₀`, and it is what
`MainTheoremStrengthened.growthRate` and `ideal_resistive_gap_at_diffusivity` carry.

The proof is the paper's.  `mainReducedClauses_holds` supplies the eigenvalue `λ_ε` with
`Re λ_ε ≥ γ₀`; the real datum `B_in^ε = Re V^ε` of its mode is a non-zero element of `L²_σ`
whose orbit obeys `‖e^{t L_{ε,u}} B_in^ε‖ = e^{t Re λ_ε} ‖B_in^ε‖`
(`mainSemigroupOrbitClauses_of_mainReducedClauses`); and dividing by `‖B_in^ε‖` gives
`γ ≥ Re λ_ε ≥ γ₀` (`le_growthBound_solenoidalInductionSemigroup_of_exact_growth`), which
`growthBound_literalInductionSemigroup` reads on the literal three-torus.
-/
theorem gamma_ge_gamma0 {ε : ℝ} (hpos : 0 < ε) (hle : ε ≤ mainEps0) :
    ((mainGrowthFloor : ℝ) : EReal) ≤
      gamma mainVelocity mainVelocity_isTransverseDivergenceFree hpos := by
  obtain ⟨K, lam, b, Bin, -, hfloor, -, -, -, -, hBin, -, hlaw, -, -⟩ :=
    mainSemigroupOrbitClauses_of_mainReducedClauses mainVelocity
      mainVelocity_isTransverseDivergenceFree mainGrowthFloor_pos mainReducedClauses_holds
      ε hpos hle
  calc ((mainGrowthFloor : ℝ) : EReal)
      ≤ (lam.re : EReal) := EReal.coe_le_coe_iff.2 hfloor
    _ ≤ (solenoidalInductionSemigroup mainVelocity
          mainVelocity_isTransverseDivergenceFree hpos).growthBound :=
        le_growthBound_solenoidalInductionSemigroup_of_exact_growth mainVelocity
          mainVelocity_isTransverseDivergenceFree hpos hBin hlaw
    _ = gamma mainVelocity mainVelocity_isTransverseDivergenceFree hpos :=
        (growthBound_literalInductionSemigroup mainVelocity
          mainVelocity_isTransverseDivergenceFree hpos).symm

/--
**The sandwich.**  For every `0 < ε ≤ ε₀` the paper's growth rate at the constructed
velocity lies between the two explicit real constants of the main theorem,

`mainGrowthFloor ≤ γ(mainVelocity, ε) ≤ ‖∇⊥ mainVelocity‖_∞`.

The left inequality is `gamma_ge_gamma0`, the spectral half of Theorem 1.2 (`thm:main`) read
through the semigroup; the right one is `gamma_le_stretching`, the energy competition.
-/
theorem mainGrowthFloor_le_gamma_le_stretching {ε : ℝ} (hpos : 0 < ε) (hle : ε ≤ mainEps0) :
    ((mainGrowthFloor : ℝ) : EReal) ≤
        gamma mainVelocity mainVelocity_isTransverseDivergenceFree hpos ∧
      gamma mainVelocity mainVelocity_isTransverseDivergenceFree hpos ≤
        ((‖transverseStretchingCoefficient mainVelocity‖ : ℝ) : EReal) :=
  ⟨gamma_ge_gamma0 hpos hle,
    gamma_le_stretching mainVelocity mainVelocity_isTransverseDivergenceFree hpos⟩

/-! ## The growth rate as a total function of the diffusivity -/

/-- **The growth rate as a total function of `ε`.**  `gamma` carries the positivity proof
`0 < ε` as an argument, so it cannot be fed to a filter limit in `ε`.  This is the same
quantity, extended by `0` on `ε ≤ 0` so that it is a function `ℝ → EReal`; only its
values on `(0, ∞)` are ever read. -/
def gammaOf (u : TransverseRealW1Inf) (hu : IsTransverseDivergenceFree u) (ε : ℝ) : EReal :=
  if hε : 0 < ε then gamma u hu hε else 0

/-- On `(0, ∞)` the total extension is the paper's growth rate. -/
theorem gammaOf_eq_gamma (u : TransverseRealW1Inf) (hu : IsTransverseDivergenceFree u) {ε : ℝ}
    (hε : 0 < ε) : gammaOf u hu ε = gamma u hu hε :=
  dite_eq_left hε

/-- **`eq:main-growth-conclusion`**: "In particular, `liminf_{ε ↓ 0} γ(u, ε) ≥ γ₀`".  It is
the paper's own conclusion, weaker than the per-diffusivity bound `gamma_ge_gamma0` which holds
at every `0 < ε ≤ ε₀`, and is recorded because it is the form in which the paper defines a fast
dynamo (§1.1).  The `liminf` is taken along `𝓝[>] 0`, the filter of the paper's `ε ↓ 0`. -/
theorem mainGrowthFloor_le_liminf_gammaOf :
    ((mainGrowthFloor : ℝ) : EReal) ≤
      Filter.liminf (gammaOf mainVelocity mainVelocity_isTransverseDivergenceFree)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
  have hev : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ((mainGrowthFloor : ℝ) : EReal) ≤
        gammaOf mainVelocity mainVelocity_isTransverseDivergenceFree ε := by
    filter_upwards [Ioo_mem_nhdsGT mainEps0_pos] with ε hε
    rw [gammaOf_eq_gamma _ _ hε.1]
    exact gamma_ge_gamma0 hε.1 hε.2.le
  exact Filter.le_liminf_of_le (by isBoundedDefault) hev

/-- At the constructed velocity the growth rate is finite below as well: it is bounded from
below by the positive real number `mainGrowthFloor`.  With `gamma_ne_top` this pins `γ` to a
real value. -/
theorem gamma_ne_bot {ε : ℝ} (hpos : 0 < ε) (hle : ε ≤ mainEps0) :
    gamma mainVelocity mainVelocity_isTransverseDivergenceFree hpos ≠ ⊥ := by
  intro hbot
  have hfloor := gamma_ge_gamma0 hpos hle
  rw [hbot, le_bot_iff] at hfloor
  exact EReal.coe_ne_bot mainGrowthFloor hfloor

end

end FastDynamo
