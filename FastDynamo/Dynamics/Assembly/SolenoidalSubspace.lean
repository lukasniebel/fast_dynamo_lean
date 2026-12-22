/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Analysis.InductionDivergence
public import FastDynamo.Finish.RealSolution

/-!
# The solenoidal subspace of the product three-torus model

The paper's induction semigroup acts on

`L²_σ(T³) := {B ∈ L²(T³;ℂ³) : Div B = 0}`,

not on the full vector-valued `L²`.  This module builds that space inside the
working model `ProductC3L2` and proves the two facts that make it a legitimate
carrier for a semigroup: it is a *closed* (hence complete) subspace, and it is
*invariant* under every state resolvent of the all-frequency induction operator
at a spectral parameter with positive real part.

The subspace is cheap to construct because `IsProductSolenoidal`
(`FastDynamo/Analysis/ProductVectorCalculus.lean`) is a family of scalar linear
equations in the Fourier coefficients of the field: for each transverse
frequency `n` and each axial frequency `k`, the combination

`∑_{j<2} 2πi n_j V̂_j(n,k) + 2πi k V̂_3(n,k)`

is a continuous linear functional of `V`, so `L²_σ` is an intersection of
kernels.  This is the same pattern already used for the Fourier graph domain in
`isClosed_productH2Submodule`.

Resolvent invariance is *not* an extra analytic input either.  It is the resolvent form of the
auxiliary solenoidality argument of `FastDynamo/Finish/RealSolution.lean`: taking the weak
divergence of the resolvent equation turns it into a scalar advection–diffusion equation for
`d := div B`, whose forcing term is the weak divergence of the solenoidal datum and therefore
vanishes; the energy endpoint `productScalarWeakEigenfunction_eq_zero` then forces `d = 0`.  No
new estimate is used, and in particular nothing from the product resolvent construction: the
statement is quantified over an arbitrary `HasResolventOn` certificate.  That solenoidality
argument is a result of the formalisation, with no counterpart in the paper,
which recovers the axial component in `lem:axial-recovery` instead.

## Contents

* **The subspace.**  `productSolenoidalFunctional` and its evaluation lemma,
  `productSolenoidalSubspace` as the infimum of their kernels,
  `mem_productSolenoidalSubspace_iff`, `isClosed_productSolenoidalSubspace` and
  the resulting `CompleteSpace` instance.
* **The domain.**  `solenoidalH2`, the divergence-free `H²` fields `H² ∩ L²_σ`, its embedding
  `solenoidalH2Embedding` in `L²_σ`, and `productLaplacianFromH2_mem_productSolenoidalSubspace`.
* **The operator.**  `solenoidalInductionOperator`, the induction operator `L_{ε,u}` on `L²_σ` with
  domain `H² ∩ L²_σ`, written as the auxiliary (transport–stretching) action
  `productInductionAction u ε`, which takes values in `L²_σ` on that domain
  (`productInductionAction_mem_productSolenoidalSubspace`).
* **Constant fields.**  `exists_productSolenoidal_mean_eq_one`: a solenoidal `H²` field of unit
  norm and unit mean.
* **Resolvent invariance.**
  `stateResolvent_mem_productSolenoidalSubspace_of_re_pos`, for every spectral
  parameter with positive real part in the domain of any resolvent certificate,
  and its real-ray corollary `stateResolvent_mem_productSolenoidalSubspace`.
* **Eigenfunctions.**
  `productH2Embedding_mem_productSolenoidalSubspace_of_isEigenpair`, the
  membership form of `productInductionEigenpair_solenoidal`.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open MeasureTheory

/-! ## The solenoidal subspace as an intersection of kernels -/

/--
The scalar constraint functional whose vanishing at `(n, k)` is the
distributional solenoidality of a product `L²` field in that single Fourier
mode: `V ↦ ∑_{j<2} 2πi n_j V̂_j(n,k) + 2πi k V̂_3(n,k)`.
-/
def productSolenoidalFunctional (n : TransverseFrequency) (k : ℤ) :
    ProductC3L2 →L[ℂ] ℂ :=
  (∑ j : Fin 2,
    (2 * Real.pi * Complex.I * (n j : ℂ)) • productCoeffCLM n k j.castSucc) +
  (2 * Real.pi * Complex.I * (k : ℂ)) • productCoeffCLM n k (2 : Fin 3)

/-- Evaluation of the solenoidality constraint functional, written with the
scalar multiplications displayed. -/
theorem productSolenoidalFunctional_apply (n : TransverseFrequency) (k : ℤ)
    (V : ProductC3L2) :
    productSolenoidalFunctional n k V =
      (∑ j : Fin 2, (2 * Real.pi * Complex.I * (n j : ℂ)) *
          productCoeffCLM n k j.castSucc V) +
        (2 * Real.pi * Complex.I * (k : ℂ)) * productCoeffCLM n k (2 : Fin 3) V := by
  simp [productSolenoidalFunctional]

/--
`L²_σ` in the product model: the solenoidal subspace of `ProductC3L2`, realized
as the intersection of the kernels of all the constraint functionals.
-/
def productSolenoidalSubspace : Submodule ℂ ProductC3L2 :=
  ⨅ n, ⨅ k, (productSolenoidalFunctional n k).ker

/-- Membership in the solenoidal subspace is exactly coefficientwise
distributional solenoidality. -/
theorem mem_productSolenoidalSubspace_iff (V : ProductC3L2) :
    V ∈ productSolenoidalSubspace ↔ IsProductSolenoidal V := by
  constructor
  · intro h n k
    have hk : V ∈ (productSolenoidalFunctional n k).ker :=
      (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp h n) k
    rw [← productSolenoidalFunctional_apply]
    exact hk
  · intro h
    rw [productSolenoidalSubspace, Submodule.mem_iInf]
    intro n
    rw [Submodule.mem_iInf]
    intro k
    change productSolenoidalFunctional n k V = 0
    rw [productSolenoidalFunctional_apply]
    exact h n k

/-- The solenoidal subspace is closed, being an intersection of kernels of
continuous linear functionals. -/
theorem isClosed_productSolenoidalSubspace :
    IsClosed (productSolenoidalSubspace : Set ProductC3L2) := by
  simpa only [productSolenoidalSubspace, Submodule.coe_iInf] using
    (isClosed_iInter fun n => isClosed_iInter fun k =>
      (productSolenoidalFunctional n k).isClosed_ker)

/-- The solenoidal subspace is a Hilbert space in its own right, inherited from
closedness inside `ProductC3L2`.  This is what makes operator norms on `L²_σ`,
and hence the paper's growth rate, well typed. -/
instance : CompleteSpace productSolenoidalSubspace :=
  isClosed_productSolenoidalSubspace.completeSpace_coe

/-! ## The divergence-free `H²` fields -/

/-- The divergence-free `H²` fields, `H² ∩ L²_σ`: the kernel of the divergence on
`ProductC3H2`.  This is the domain of the paper's `L_{ε,u}` (§1.1). -/
def solenoidalH2 : Submodule ℂ ProductC3H2 := LinearMap.ker productDivergenceFromH2.toLinearMap

/-- Membership in `solenoidalH2` is the vanishing of the divergence. -/
theorem mem_solenoidalH2_iff (B : ProductC3H2) :
    B ∈ solenoidalH2 ↔ productDivergenceFromH2 B = 0 :=
  LinearMap.mem_ker

/-- An `H²` field lies in `L²_σ` exactly when its divergence vanishes. -/
theorem productH2Embedding_mem_productSolenoidalSubspace_iff (B : ProductC3H2) :
    productH2Embedding B ∈ productSolenoidalSubspace ↔ productDivergenceFromH2 B = 0 :=
  (mem_productSolenoidalSubspace_iff _).trans (productDivergenceFromH2_eq_zero_iff B).symm

/-- The embedding of the domain `H² ∩ L²_σ` in `L²_σ`. -/
def solenoidalH2Embedding : solenoidalH2 →L[ℂ] productSolenoidalSubspace :=
  (productH2Embedding.comp solenoidalH2.subtypeL).codRestrict _ fun B ↦
    (productH2Embedding_mem_productSolenoidalSubspace_iff _).2 ((mem_solenoidalH2_iff _).1 B.2)

/-- The embedding does not change the underlying field. -/
@[simp] theorem coe_solenoidalH2Embedding (B : solenoidalH2) :
    (solenoidalH2Embedding B : ProductC3L2) = productH2Embedding B :=
  rfl

/-- The embedding of `H² ∩ L²_σ` in `L²_σ` is injective. -/
theorem solenoidalH2Embedding_injective : Function.Injective solenoidalH2Embedding :=
  fun _ _ h ↦ Subtype.ext (productH2Embedding_injective (congrArg Subtype.val h))

/-- The Laplacian of a divergence-free `H²` field is divergence-free. -/
theorem productLaplacianFromH2_mem_productSolenoidalSubspace {B : ProductC3H2}
    (hB : productDivergenceFromH2 B = 0) :
    productLaplacianFromH2 B ∈ productSolenoidalSubspace := by
  rw [mem_productSolenoidalSubspace_iff]
  intro n k
  have h := (productDivergenceFromH2_eq_zero_iff B).1 hB n k
  simp only [Fin.sum_univ_two, productCoeffCLM_productLaplacianFromH2] at h ⊢
  linear_combination (-(productFrequencyEnergy n k : ℂ)) * h

/-- `H² ∩ L²_σ` is complete in the `H²` graph norm. -/
instance : CompleteSpace solenoidalH2 :=
  productDivergenceFromH2.isClosed_ker.completeSpace_coe

/-! ## Constant fields -/

/-- The constant field `e₀ = (1, 0, 0)` on the product torus. -/
private def constantField : ProductC3L2 :=
  Lp.const 2 productMeasure (EuclideanSpace.single (0 : Fin 3) (1 : ℂ))

/-- The zeroth Fourier monomial on the product torus is the constant function `1`. -/
private theorem productMonomialL2_zero_zero_ae :
    (productMonomialL2 0 0 : ProductTorus3 → ℂ) =ᵐ[productMeasure] fun _ ↦ 1 := by
  have hmono := scalarAxialLiftL2Fun_ae 0 (transverseMonomialL2 0)
  have htrans := (measurePreserving_fst
    (μ := transverseMeasure) (ν := axialMeasure)).quasiMeasurePreserving.ae_eq_comp
      (transverseMonomialL2_coe_ae 0)
  filter_upwards [hmono, htrans] with x hm ht
  change (scalarAxialLiftL2Fun 0 (transverseMonomialL2 0) : ProductTorus3 → ℂ) x = 1
  change (transverseMonomialL2 0 : TransverseTorus → ℂ) x.1 =
    UnitAddTorus.mFourier 0 x.1 at ht
  rw [hm, ht]
  simp [UnitAddTorus.mFourier_zero]

/-- The coordinates of the constant field `e₀` are the zeroth monomial and zero. -/
private theorem productCoordL2_constantField (i : Fin 3) :
    productCoordL2 i constantField = if i = 0 then productMonomialL2 0 0 else 0 := by
  apply Lp.ext
  have hcoord := (EuclideanSpace.proj (𝕜 := ℂ) i).coeFn_compLpL constantField
  have hconst := Lp.coeFn_const (E := EuclideanSpace ℂ (Fin 3)) 2 productMeasure
    (EuclideanSpace.single (0 : Fin 3) (1 : ℂ))
  have hm := productMonomialL2_zero_zero_ae
  by_cases hi : i = 0
  · subst hi
    rw [ite_eq_left rfl]
    filter_upwards [hcoord, hconst, hm] with x hc hk hmx
    change ((EuclideanSpace.proj (𝕜 := ℂ) 0).compLpL 2 productMeasure constantField :
      ProductScalarL2) x = _
    rw [hc, hmx]
    have hk' : (constantField : ProductTorus3 → EuclideanSpace ℂ (Fin 3)) x =
        EuclideanSpace.single 0 1 := hk
    rw [hk']
    simp
  · rw [ite_eq_right hi]
    filter_upwards [hcoord, hconst, Lp.coeFn_zero (E := ℂ) 2 productMeasure] with x hc hk hz
    change ((EuclideanSpace.proj (𝕜 := ℂ) i).compLpL 2 productMeasure constantField :
      ProductScalarL2) x = _
    rw [hc, hz]
    have hk' : (constantField : ProductTorus3 → EuclideanSpace ℂ (Fin 3)) x =
        EuclideanSpace.single 0 1 := hk
    rw [hk']
    simp [hi]

/-- The Fourier coefficients of `e₀` vanish except the zeroth coefficient of coordinate `0`. -/
private theorem productCoeffCLM_constantField (n : TransverseFrequency) (k : ℤ) (i : Fin 3) :
    productCoeffCLM n k i constantField = if n = 0 ∧ k = 0 ∧ i = 0 then 1 else 0 := by
  have h : productCoeffCLM n k i constantField =
      inner ℂ (productMonomialL2 n k) (productCoordL2 i constantField) := rfl
  rw [h, productCoordL2_constantField]
  by_cases hi : i = 0
  · rw [ite_eq_left hi]
    change inner ℂ (scalarAxialLiftL2 k (transverseMonomialL2 n))
      (scalarAxialLiftL2 0 (transverseMonomialL2 0)) = _
    rw [inner_scalarAxialLiftL2]
    have horth := (orthonormal_iff_ite.mp transverseScalarFourierBasis.orthonormal) n 0
    by_cases hk : k = 0 <;> by_cases hn : n = 0 <;> simp_all [transverseMonomialL2]
  · simp [hi]

/-- The constant field `e₀` has unit norm, the torus having unit volume. -/
private theorem norm_constantField : ‖constantField‖ = 1 := by
  have h := Lp.norm_const (p := 2) (μ := productMeasure)
    (EuclideanSpace.single (0 : Fin 3) (1 : ℂ)) (by norm_num)
  rw [constantField, h]
  simp

/-- The pair `(e₀, Fourier coefficients of e₀)` is an element of the product `H²` graph. -/
private theorem constantField_mem : (constantField, productC3FourierAnalysis constantField) ∈
    productH2Submodule := by
  rw [mem_productH2Submodule_iff]
  intro n k i
  rw [productC3FourierAnalysis_apply, productCoeffCLM_constantField]
  by_cases h : n = 0 ∧ k = 0 ∧ i = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp [productH2Weight]
  · simp [h]

/-- There is a solenoidal `H²` field of unit `L²` norm and unit mean: the constant field
`(1, 0, 0)` on the torus of unit volume, whose only non-zero Fourier coefficient is the zeroth
one. -/
theorem exists_productSolenoidal_mean_eq_one :
    ∃ c : ProductC3H2, productDivergenceFromH2 c = 0 ∧
      productCoeffCLM 0 0 0 (productH2Embedding c) = 1 ∧ ‖productH2Embedding c‖ = 1 := by
  refine ⟨⟨(constantField, productC3FourierAnalysis constantField), constantField_mem⟩, ?_,
    ?_, norm_constantField⟩
  · rw [productDivergenceFromH2_eq_zero_iff]
    intro n k
    simp only [productH2Embedding_apply, productCoeffCLM_constantField]
    by_cases h : n = 0 ∧ k = 0
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · have hz : ∀ i : Fin 3, ¬ (n = 0 ∧ k = 0 ∧ i = 0) := fun i hi ↦ h ⟨hi.1, hi.2.1⟩
      simp only [hz, ite_false, mul_zero, Finset.sum_const_zero, add_zero]
  · simp [productCoeffCLM_constantField]

/-! ## Invariance of the solenoidal subspace under the state resolvents

The argument is the resolvent form of the auxiliary solenoidality theorem of
`FastDynamo/Finish/RealSolution.lean`, with the eigen-equation `A B = λ ι B` replaced by the
resolvent equation `A B = z ι B - x`.  The extra term `x` is annihilated by the weak divergence
precisely because `x` is solenoidal, so the scalar equation satisfied by `div B` is unchanged and
the energy endpoint applies verbatim.  Both shapes are instances of the one lemma
`productInductionAction_divergence_eq_zero`, so nothing of that argument is restated here.  The
statement is quantified over an arbitrary resolvent certificate, so it does not depend on any
particular construction of the product resolvent. -/

/--
**Solenoidal invariance of the state resolvent.**  If `x` is solenoidal and `z`
is a spectral parameter with positive real part at which the all-frequency
induction operator has a two-sided domain-valued resolvent, then the resolvent
image of `x` is again solenoidal.

The hypothesis on the diffusivity is only `0 ≤ ε`, matching
`productInductionEigenpair_divergence_eq_zero`.
-/
theorem stateResolvent_mem_productSolenoidalSubspace_of_re_pos
    (u : TransverseRealW1Inf) (hu : IsTransverseDivergenceFree u)
    {ε : ℝ} (hε : 0 ≤ ε) {S : Set ℂ}
    (h : HasResolventOn (productInductionOperator u ε) S)
    {z : ℂ} (hzS : z ∈ S) (hz : 0 < z.re)
    (x : ProductC3L2) (hx : x ∈ productSolenoidalSubspace) :
    h.stateResolvent z x ∈ productSolenoidalSubspace := by
  set B : ProductC3H2 := h.inv z x with hB
  have hpencil : (productInductionOperator u ε).pencil z B = x := by
    have := congrArg (fun T : ProductC3L2 →L[ℂ] ProductC3L2 => T x)
      (h.right_inv z hzS)
    simpa [DomainOperator.pencil, hB] using this
  have haction : productInductionAction u ε B = z • productH2Embedding B - x := by
    rw [DomainOperator.pencil] at hpencil
    rw [sub_apply, smul_apply] at hpencil
    change z • productH2Embedding B - productInductionAction u ε B = x at hpencil
    rw [← hpencil]
    abel
  have hdivx : productWeakDivergence x = 0 :=
    productWeakDivergence_eq_zero_of_solenoidal
      ((mem_productSolenoidalSubspace_iff x).1 hx)
  have hdivB : productDivergenceFromH2 B = 0 :=
    productInductionAction_divergence_eq_zero u hu ε hε z hz B x hdivx haction
  rw [mem_productSolenoidalSubspace_iff]
  exact (productDivergenceFromH2_eq_zero_iff B).1 hdivB

/--
Real-ray form of solenoidal invariance: the state resolvent at a positive real
spectral parameter preserves `L²_σ`.  This is the shape consumed by the
Hille--Yosida ray, whose resolvent set is a ray of the positive real axis.
-/
theorem stateResolvent_mem_productSolenoidalSubspace
    (u : TransverseRealW1Inf) (hu : IsTransverseDivergenceFree u)
    {ε : ℝ} (hε : 0 ≤ ε) {S : Set ℂ}
    (h : HasResolventOn (productInductionOperator u ε) S)
    {r : ℝ} (hr : 0 < r) (hrS : (r : ℂ) ∈ S)
    (x : ProductC3L2) (hx : x ∈ productSolenoidalSubspace) :
    h.stateResolvent (r : ℂ) x ∈ productSolenoidalSubspace :=
  stateResolvent_mem_productSolenoidalSubspace_of_re_pos u hu hε h hrS
    (by simpa only [Complex.ofReal_re] using hr) x hx

/-! ## Unstable eigenfunctions lie in the solenoidal subspace -/

/--
Membership form of the auxiliary solenoidality theorem: the `L²` field underlying an
eigenfunction of the auxiliary induction operator with positive-real-part
eigenvalue belongs to `L²_σ`.
-/
theorem productH2Embedding_mem_productSolenoidalSubspace_of_isEigenpair
    (u : TransverseRealW1Inf) (hu : IsTransverseDivergenceFree u)
    {ε : ℝ} (hε : 0 ≤ ε) {lam : ℂ} (hlam : 0 < lam.re) {B : ProductC3H2}
    (h : (productInductionOperator u ε).IsEigenpair lam B) :
    productH2Embedding B ∈ productSolenoidalSubspace :=
  (mem_productSolenoidalSubspace_iff _).2
    (productInductionEigenpair_solenoidal u hu ε hε lam hlam B h)

/-! ## The induction operator on `L²_σ` -/

/-- The auxiliary induction action maps divergence-free `H²` fields into `L²_σ`.  It is
`ε ΔB` plus the lower-order field, which for `div B = 0` is the weak curl `curl (u × B)`; both
terms are divergence-free. -/
theorem productInductionAction_mem_productSolenoidalSubspace (u : TransverseRealW1Inf)
    (hu : IsTransverseDivergenceFree u) (ε : ℝ) (B : ProductC3H2)
    (hB : productDivergenceFromH2 B = 0) :
    productInductionAction u ε B ∈ productSolenoidalSubspace := by
  have hlower : productInductionLowerField u B = productVelocityCrossWeakCurl u B := by
    have h := productInductionLowerField_add_velocityDiv_eq_weakCurl u hu B
    rwa [hB, map_zero, add_zero] at h
  rw [productInductionAction_eq_diffusion_add_lower, hlower]
  exact productSolenoidalSubspace.add_mem (productSolenoidalSubspace.smul_mem _
    (productLaplacianFromH2_mem_productSolenoidalSubspace hB))
    ((mem_productSolenoidalSubspace_iff _).2 (productVelocityCrossWeakCurl_solenoidal u B))

/-- **The induction operator on `L²_σ` with domain `H² ∩ L²_σ`.**  The domain is
`solenoidalH2`, embedded into `L²_σ` by the `H² → L²` embedding, and the operator is the
auxiliary induction action `productInductionAction u ε`, which on `solenoidalH2` takes values in
`L²_σ` (`productInductionAction_mem_productSolenoidalSubspace`) and agrees there, in `H⁻²`, with
the paper's curl form `L_{ε,u} B = curl (u × B) + ε Δ B` (`eq:physical-generator`,
`productInductionAction_toHMinus2_eq_physical`). -/
def solenoidalInductionOperator (u : TransverseRealW1Inf) (hu : IsTransverseDivergenceFree u)
    (ε : ℝ) : DomainOperator productSolenoidalSubspace solenoidalH2 where
  embedding := solenoidalH2Embedding
  embedding_injective := solenoidalH2Embedding_injective
  op := ((productInductionAction u ε).comp solenoidalH2.subtypeL).codRestrict _
    (fun B ↦ productInductionAction_mem_productSolenoidalSubspace u hu ε B B.2)

end

end FastDynamo
