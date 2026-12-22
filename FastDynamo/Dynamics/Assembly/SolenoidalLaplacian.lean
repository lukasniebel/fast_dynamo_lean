module

public import FastDynamo.Analysis.ProductH2Multiplier
public import FastDynamo.Dynamics.Assembly.SolenoidalSubspace
public import FastDynamo.Dynamics.HilleYosida.SectorialPerturbation

/-!
# The Laplacian on `L²_σ` and the relative bound of `curl (u × ·)`

The first two steps of the paper's proof of Lemma A.1 (`lem:semigroup-spectral-growth`).

* `solenoidalLaplacianOperator ε`: the operator `εΔ` on `L²_σ` with domain `H² ∩ L²_σ`.
* `exists_sectorialResolvent_solenoidalLaplacian`: for `ε > 0` it is sectorial of every angle
  `δ < π/2`, with vertex `0`.  Its resolvent at `z` is the Fourier multiplier
  `(z + 4π²ε|ξ|²)⁻¹`, bounded by `(cos δ |z|)⁻¹`.
* `denseRange_solenoidalH2Embedding`: the domain `H² ∩ L²_σ` is dense in `L²_σ`.
* `solenoidalVelocityCurl u`: the operator `B ↦ curl (u × B)` from `H² ∩ L²_σ` to `L²_σ`.
* `infinitesimallyBounded_solenoidalVelocityCurl`: it is infinitesimally `εΔ`-bounded, from
  `‖curl (u × B)‖₂ ≤ C (‖B‖₂ + ‖∇B‖₂)` and `‖∇B‖₂ ≤ η ‖ΔB‖₂ + C_η ‖B‖₂`.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open Filter Topology

/-! ## The operator `εΔ` on `L²_σ` -/

/-- The operator `εΔ` on `L²_σ` with domain `H² ∩ L²_σ`. -/
def solenoidalLaplacianOperator (ε : ℝ) :
    DomainOperator productSolenoidalSubspace solenoidalH2 where
  embedding := solenoidalH2Embedding
  embedding_injective := solenoidalH2Embedding_injective
  op := (ε : ℂ) • (productLaplacianFromH2.comp solenoidalH2.subtypeL).codRestrict _
    fun B ↦ productLaplacianFromH2_mem_productSolenoidalSubspace ((mem_solenoidalH2_iff _).1 B.2)

/-- The value of `εΔ`. -/
theorem coe_solenoidalLaplacianOperator_op (ε : ℝ) (B : solenoidalH2) :
    ((solenoidalLaplacianOperator ε).op B : ProductC3L2) =
      (ε : ℂ) • productLaplacianFromH2 (B : ProductC3H2) :=
  rfl

/-- The Fourier symbol of `z - εΔ` is `z + 4π²ε|ξ|²`. -/
theorem productCoeffCLM_pencil_solenoidalLaplacianOperator (ε : ℝ) (z : ℂ) (B : solenoidalH2)
    (n : TransverseFrequency) (k : ℤ) (i : Fin 3) :
    productCoeffCLM n k i ((solenoidalLaplacianOperator ε).pencil z B : ProductC3L2) =
      (z + ((ε * productFrequencyEnergy n k : ℝ) : ℂ)) *
        productCoeffCLM n k i (productH2Embedding (B : ProductC3H2)) := by
  have h : ((solenoidalLaplacianOperator ε).pencil z B : ProductC3L2) =
      z • productH2Embedding (B : ProductC3H2) -
        (ε : ℂ) • productLaplacianFromH2 (B : ProductC3H2) := rfl
  rw [h, map_sub, map_smul, map_smul, productCoeffCLM_productLaplacianFromH2, smul_eq_mul,
    smul_eq_mul]
  push_cast
  ring

/-- The resolvent bound of `εΔ` on the sector `|arg z| < π/2 + δ`:
`|z| ‖B‖₂ ≤ (cos δ)⁻¹ ‖(z - εΔ) B‖₂`. -/
theorem norm_le_pencil_solenoidalLaplacianOperator {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ : δ < Real.pi / 2) {z : ℂ} (hz : z ∈ obtuseSector δ) (B : solenoidalH2) :
    ‖z‖ * ‖productH2Embedding (B : ProductC3H2)‖ ≤
      (Real.cos δ)⁻¹ * ‖((solenoidalLaplacianOperator ε).pencil z B : ProductC3L2)‖ := by
  have hcos := cos_pos_of_angle hδ0 hδ
  rw [← norm_smul]
  refine norm_productC3L2_le_of_coeff_le (inv_pos.2 hcos).le fun n k i ↦ ?_
  rw [productCoeffCLM_pencil_solenoidalLaplacianOperator, map_smul, smul_eq_mul, norm_mul,
    norm_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [inv_mul_eq_div, le_div_iff₀' hcos]
  exact (cos_mul_le_norm_add hδ0 hδ hz
    (mul_nonneg hε.le (productFrequencyEnergy_nonneg n k))).1

/-- **The resolvent of `εΔ` as a Fourier multiplier**: for `z` in the sector `|arg z| < π/2 + δ`
and `f ∈ L²_σ` the field with the Fourier coefficients `(z + 4π²ε|ξ|²)⁻¹ f̂(ξ)` lies in
`H² ∩ L²_σ` and solves `(z - εΔ) B = f`. -/
theorem exists_pencil_solenoidalLaplacianOperator_eq {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ : δ < Real.pi / 2) {z : ℂ} (hz : z ∈ obtuseSector δ) (f : productSolenoidalSubspace) :
    ∃ B : solenoidalH2, (solenoidalLaplacianOperator ε).pencil z B = f := by
  have hcos := cos_pos_of_angle hδ0 hδ
  have hE : ∀ n k, 0 ≤ ε * productFrequencyEnergy n k := fun n k ↦
    mul_nonneg hε.le (productFrequencyEnergy_nonneg n k)
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 ((mem_obtuseSector_iff_arg hδ0.le hδ _).1 hz).1
  have hsym : ∀ n k, 0 < ‖z + ((ε * productFrequencyEnergy n k : ℝ) : ℂ)‖ := fun n k ↦
    (mul_pos hcos hz0).trans_le (cos_mul_le_norm_add hδ0 hδ hz (hE n k)).1
  have hσ : ∀ n k, productH2Weight n k * ‖(z + ((ε * productFrequencyEnergy n k : ℝ) : ℂ))⁻¹‖ ≤
      (Real.cos δ * ‖z‖)⁻¹ + (Real.cos δ * ε)⁻¹ := fun n k ↦ by
    obtain ⟨h₁, h₂⟩ := cos_mul_le_norm_add hδ0 hδ hz (hE n k)
    rw [norm_inv, ← div_eq_mul_inv, div_le_iff₀ (hsym n k), productH2Weight_eq_one_add_energy,
      add_mul]
    refine add_le_add ?_ ?_
    · rw [inv_mul_eq_div, le_div_iff₀ (mul_pos hcos hz0), one_mul]
      exact h₁
    · rw [inv_mul_eq_div, le_div_iff₀ (mul_pos hcos hε)]
      linarith
  obtain ⟨B, hB⟩ := exists_productH2_coeff_eq_mul hσ (f : ProductC3L2)
  have hsol : B ∈ solenoidalH2 := by
    rw [mem_solenoidalH2_iff, productDivergenceFromH2_eq_zero_iff]
    intro n k
    have hf := (mem_productSolenoidalSubspace_iff _).1 f.2 n k
    simp only [Fin.sum_univ_two, hB] at hf ⊢
    linear_combination (z + ((ε * productFrequencyEnergy n k : ℝ) : ℂ))⁻¹ * hf
  refine ⟨⟨B, hsol⟩, Subtype.ext (productC3L2_ext_coeff fun n k i ↦ ?_)⟩
  rw [productCoeffCLM_pencil_solenoidalLaplacianOperator, hB, ← mul_assoc,
    mul_inv_cancel₀ (norm_pos_iff.1 (hsym n k)), one_mul]

/-- **`εΔ` is sectorial on `L²_σ`** of every angle `δ < π/2`, with vertex `0`: on the sector
`|arg z| < π/2 + δ` the symbol satisfies `|z + 4π²ε|ξ|²| ≥ cos δ |z|` and
`|z + 4π²ε|ξ|²| ≥ cos δ 4π²ε|ξ|²`, so its inverse is a multiplier from `L²_σ` to `H² ∩ L²_σ` with
`‖(z - εΔ)⁻¹‖ ≤ (cos δ |z|)⁻¹`. -/
theorem exists_sectorialResolvent_solenoidalLaplacian {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ : δ < Real.pi / 2) :
    Nonempty (SectorialResolvent (solenoidalLaplacianOperator ε) 0 δ (Real.cos δ)⁻¹) :=
  have h0 : ∀ z : ℂ, z - ((0 : ℝ) : ℂ) = z := fun z ↦ by rw [Complex.ofReal_zero, sub_zero]
  exists_sectorialResolvent_of_surjective _ hδ0 hδ (inv_pos.2 (cos_pos_of_angle hδ0 hδ)).le
    (fun z hz ↦ exists_pencil_solenoidalLaplacianOperator_eq hε hδ0 hδ (h0 z ▸ hz))
    (fun z hz B ↦ (congrArg (‖·‖ * ‖productH2Embedding (B : ProductC3H2)‖) (h0 z)).le.trans
      (norm_le_pencil_solenoidalLaplacianOperator hε hδ0 hδ (h0 z ▸ hz) B))

/-- **`H² ∩ L²_σ` is dense in `L²_σ`**: the Fourier partial sums of a divergence-free field are
divergence-free. -/
theorem denseRange_solenoidalH2Embedding : DenseRange solenoidalH2Embedding := by
  intro V
  have hmem : ∀ s, productH2FourierTruncation (V : ProductC3L2) s ∈ solenoidalH2 := fun s ↦ by
    rw [mem_solenoidalH2_iff, productDivergenceFromH2_eq_zero_iff]
    intro n k
    have hV := (mem_productSolenoidalSubspace_iff _).1 V.2 n k
    simp only [productH2Embedding_productH2FourierTruncation,
      productCoeffCLM_productC3L2FourierPartialSum]
    by_cases h : (k, n) ∈ s
    · simpa only [h, ite_true] using hV
    · simp only [h, ite_false, mul_zero, Finset.sum_const_zero, add_zero]
  refine mem_closure_of_tendsto (f := fun s ↦ solenoidalH2Embedding ⟨_, hmem s⟩) (b := atTop) ?_
    (Eventually.of_forall fun s ↦ ⟨_, rfl⟩)
  exact tendsto_subtype_rng.2 (tendsto_productH2Embedding_fourierTruncation (V : ProductC3L2))

/-! ## The operator `curl (u × ·)` on `L²_σ` -/

variable (u : ProductRealW1Inf)

/-- The operator `B ↦ curl (u × B)` from `H² ∩ L²_σ` to `L²_σ`. -/
def solenoidalVelocityCurl : solenoidalH2 →L[ℂ] productSolenoidalSubspace :=
  ((productVelocityCurl u).comp solenoidalH2.subtypeL).codRestrict _
    fun B ↦ (mem_productSolenoidalSubspace_iff _).2 (productVelocityCurl_solenoidal u B)

/-- The value of `B ↦ curl (u × B)`. -/
@[simp] theorem coe_solenoidalVelocityCurl (B : solenoidalH2) :
    (solenoidalVelocityCurl u B : ProductC3L2) = productVelocityCurl u B :=
  rfl

/-- The relative bound of `B ↦ curl (u × B)` on `H²`: for every `a > 0` there is `b ≥ 0` with
`‖curl (u × B)‖₂ ≤ a ‖εΔB‖₂ + b ‖B‖₂`. -/
theorem exists_norm_productVelocityCurl_le_smul_laplacian {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ B : ProductC3H2, ‖productVelocityCurl u B‖ ≤
      a * ‖(ε : ℂ) • productLaplacianFromH2 B‖ + b * ‖productH2Embedding B‖ := by
  obtain ⟨C, hC, hle⟩ := exists_norm_productVelocityCurl_le u
  have hη : 0 < a * ε / (3 * C + 1) := by positivity
  set η : ℝ := a * ε / (3 * C + 1)
  refine ⟨C * (1 + 3 * η⁻¹), by positivity, fun B ↦ (hle B).trans ?_⟩
  have hsum : ∑ l, ‖productDerivFromH2 l B‖ ≤
      3 * (η * ‖productLaplacianFromH2 B‖ + η⁻¹ * ‖productH2Embedding B‖) := by
    refine (Finset.sum_le_sum fun l _ ↦ norm_productDerivFromH2_le hη l B).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hCη : 3 * C * η ≤ a * ε := by
    have h : (3 * C + 1) * η = a * ε := mul_div_cancel₀ _ (by positivity)
    nlinarith
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]
  have hy := norm_nonneg (productLaplacianFromH2 B)
  generalize ∑ l, ‖productDerivFromH2 l B‖ = s at hsum ⊢
  generalize ‖productH2Embedding B‖ = x at hsum ⊢
  generalize ‖productLaplacianFromH2 B‖ = y at hsum hy ⊢
  calc C * (x + s) ≤ C * (x + 3 * (η * y + η⁻¹ * x)) := by gcongr
    _ = 3 * C * η * y + C * (1 + 3 * η⁻¹) * x := by ring
    _ ≤ a * ε * y + C * (1 + 3 * η⁻¹) * x := by gcongr
    _ = a * (ε * y) + C * (1 + 3 * η⁻¹) * x := by ring

/-- **`curl (u × ·)` is infinitesimally `εΔ`-bounded** on `L²_σ`, for every `u ∈ W^{1,∞}`:
`‖curl (u × B)‖₂ ≤ C (‖B‖₂ + ‖∇B‖₂)`, and `‖∇B‖₂ ≤ η ‖ΔB‖₂ + C_η ‖B‖₂` for every `η > 0`. -/
theorem infinitesimallyBounded_solenoidalVelocityCurl {ε : ℝ} (hε : 0 < ε) :
    (solenoidalLaplacianOperator ε).InfinitesimallyBounded (solenoidalVelocityCurl u) :=
  fun _ ha ↦ (exists_norm_productVelocityCurl_le_smul_laplacian u hε ha).imp
    fun _ hb ↦ ⟨hb.1, fun B ↦ hb.2 B⟩

end

end FastDynamo
