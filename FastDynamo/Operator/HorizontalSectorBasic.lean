/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Operator.CompactBaseFredholm
public import FastDynamo.Operator.FixedSectorBasic
public import FastDynamo.Operator.HorizontalSectorCoercivity

/-!
# `lem:torus-sector-basic` for the horizontal torus operator

This module proves Paper Lemma 5.1 (`lem:torus-sector-basic`) for the horizontal operator
`A_{ε,K}` of `FastDynamo/Operator/HorizontalSector.lean`:

> Let `ε > 0`, `K ∈ ℤ` and `w = (w⊥, w₃) ∈ W^{1,∞}(T²; ℝ³)` satisfy `Div⊥ w⊥ = 0`.  We denote
> by `A_{ε,K}[w]` the operator in equation `eq:torus-sector` with `u` replaced by `w`.  Then
> `A_{ε,K}[w]` is closed and has non-empty resolvent set.  Its graph norm is equivalent to the
> `H²`-norm, and its resolvent is compact.  Moreover, the map
> `z - A_{ε,K}[w] : H²(T²; ℂ²) → L²(T²; ℂ²)` is Fredholm of index zero for every `z ∈ ℂ`.

The proof is the one of the paper.

* **Index zero.**  The difference of `id - εΔ⊥` and `z - A_{ε,K}[w]` is a sum of bounded
  multipliers applied to `h` and to `∂_j h`, hence bounded `H¹ → L²`
  (`horizontalDiffusionIso_sub_horizontalInductionPencil`).  Since `H²(T²) ↪ H¹(T²)` is compact
  (`isCompactOperator_transverseVecH2Embedding`, `isCompactOperator_transverseVecDerivFromH2`),
  it is compact `H² → L²`.  The operator `id - εΔ⊥` is an isomorphism `H² → L²`, so
  `z - A_{ε,K}[w]` is Fredholm of index zero for every `z`.
* **A resolvent point.**  For real `z₀ > ‖∇⊥w⊥‖_∞` the coercivity estimate
  `re_inner_horizontalInductionPencil_ge` (`FastDynamo/Operator/HorizontalSectorCoercivity.lean`),
  which uses `Div⊥ w⊥ = 0`, makes `z₀ - A_{ε,K}[w]` injective.  Index zero gives surjectivity and
  the inverse mapping theorem a bounded inverse `L² → H²`.
* **Consequences.**  The bounded inverse gives the equivalence of the graph norm with the
  `H²`-norm and closedness, and the compact embedding `H²(T²) ↪ L²(T²)` gives compactness of the
  resolvent.

Index zero does not use `Div⊥ w⊥ = 0` and is stated without it.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

/-! ## Index zero -/

/-- The operator `id - εΔ⊥ : H²(T²; ℂ²) → L²(T²; ℂ²)`. -/
def horizontalDiffusionIso (ε : ℝ) : TransverseC2H2 →L[ℂ] TransverseC2L2 :=
  transverseH2Embedding - (ε : ℂ) • transverseVecLaplacianFromH2 (Fin 2)

/-- For `ε > 0` the operator `id - εΔ⊥` is an isomorphism of `H²(T²; ℂ²)` onto `L²(T²; ℂ²)`; its
inverse is the Fourier multiplier `(1 + ε4π²|n|²)⁻¹`. -/
theorem isInvertible_horizontalDiffusionIso {ε : ℝ} (hε : 0 < ε) :
    (horizontalDiffusionIso ε).IsInvertible := by
  have heq : horizontalDiffusionIso ε =
      transverseVecDiffusionPencil (Fin 2) ε 0 ((1 : ℝ) : ℂ) := by
    ext h
    simp [horizontalDiffusionIso, transverseVecDiffusionPencil, transverseVecDiffusion]
  rw [heq]
  exact ContinuousLinearMap.IsInvertible.of_inverse
    (transverseVecDiffusionPencil_comp_inverse ε 1 0 hε one_pos)
    (inverse_comp_transverseVecDiffusionPencil ε 1 0 hε one_pos)

/-- The first- and zeroth-order terms of the difference: `id - εΔ⊥` minus `z - A_{ε,K}[w]` is
`(1 - z - ε(2πK)²)h - w⊥·∇⊥h - 2πiK w₃h + (h·∇⊥)w⊥`, which is bounded `H¹ → L²`. -/
theorem horizontalDiffusionIso_sub_horizontalInductionPencil
    (w : TransverseRealW1Inf) (ε : ℝ) (K : ℤ) (z : ℂ) :
    horizontalDiffusionIso ε - (horizontalInductionOperator w ε K).pencil z =
      (1 - (z + ((ε * (2 * Real.pi * (K : ℝ)) ^ 2 : ℝ) : ℂ))) • transverseH2Embedding -
          horizontalInductionTransport w - horizontalInductionAxialTransport w K +
        horizontalInductionStretching w := by
  ext1 h
  have hax : axialMultiplier K = (((2 * Real.pi * (K : ℝ) : ℝ)) : ℂ) * Complex.I := by
    rw [axialMultiplier]
    push_cast
    ring
  rw [sub_apply, horizontalInductionPencil_apply_eq]
  simp only [horizontalDiffusionIso, sub_apply, add_apply, smul_apply,
    horizontalInductionAxialTransport_apply, hax]
  module

/-- The transport term `w⊥·∇⊥ : H² → L²` is compact, being a bounded multiplier of `∇⊥h`. -/
theorem isCompactOperator_horizontalInductionTransport (w : TransverseRealW1Inf) :
    IsCompactOperator (horizontalInductionTransport w) :=
  isCompactOperator_finsetSum _ _ fun j ↦
    (isCompactOperator_transverseVecDerivFromH2 (Fin 2) j).clm_comp
      (scalarVectorMulTransverseC2 (transverseW1InfComplexValueCoordLInf j.castSucc w))

/-- The axial transport term `2πiK w₃ : H² → L²` is compact, being a bounded multiplier of
`h`. -/
theorem isCompactOperator_horizontalInductionAxialTransport (w : TransverseRealW1Inf) (K : ℤ) :
    IsCompactOperator (horizontalInductionAxialTransport w K) :=
  ((isCompactOperator_transverseVecH2Embedding (Fin 2)).clm_comp
    (scalarVectorMulTransverseC2 (transverseW1InfComplexValueCoordLInf 2 w))).smul
      (axialMultiplier K)

/-- The stretching term `h ↦ (h·∇⊥)w⊥ : H² → L²` is compact, being a bounded multiplier of
`h`. -/
theorem isCompactOperator_horizontalInductionStretching (w : TransverseRealW1Inf) :
    IsCompactOperator (horizontalInductionStretching w) :=
  isCompactOperator_finsetSum _ _ fun j ↦
    ((isCompactOperator_transverseVecH2Embedding (Fin 2)).clm_comp
      (transverseCoordL2 (ι := Fin 2) j)).clm_comp
        (vectorScalarMulTransverseC2 (transverseW1InfHorizontalDerivLInf j w))

/-- `z - A_{ε,K}[w]` differs from `id - εΔ⊥` by a compact map `H²(T²; ℂ²) → L²(T²; ℂ²)`. -/
theorem isCompactOperator_horizontalDiffusionIso_sub_pencil
    (w : TransverseRealW1Inf) (ε : ℝ) (K : ℤ) (z : ℂ) :
    IsCompactOperator
      (horizontalDiffusionIso ε - (horizontalInductionOperator w ε K).pencil z) := by
  rw [horizontalDiffusionIso_sub_horizontalInductionPencil]
  have h₀ := (isCompactOperator_transverseVecH2Embedding (Fin 2)).smul
    (1 - (z + ((ε * (2 * Real.pi * (K : ℝ)) ^ 2 : ℝ) : ℂ)))
  exact ((h₀.sub (isCompactOperator_horizontalInductionTransport w)).sub
    (isCompactOperator_horizontalInductionAxialTransport w K)).add
      (isCompactOperator_horizontalInductionStretching w)

/-- **Index zero in Lemma 5.1**: `z - A_{ε,K} : H²(T²; ℂ²) → L²(T²; ℂ²)` is Fredholm of index
zero for every `z ∈ ℂ`, as a compact perturbation of the isomorphism `id - εΔ⊥`. -/
theorem pencilFredholmIndexZeroOn_horizontalInductionOperator
    (u : TransverseRealW1Inf) (ε : ℝ) (K : ℤ) (hε : 0 < ε) (S : Set ℂ) :
    CompactBaseFredholm.PencilFredholmIndexZeroOn
      (horizontalInductionOperator u ε K) S :=
  .of_isCompactOperator_sub _ S (isInvertible_horizontalDiffusionIso hε)
    fun z _ ↦ isCompactOperator_horizontalDiffusionIso_sub_pencil u ε K z

/-- Every value of the horizontal pencil is Fredholm. -/
theorem isFredholm_horizontalInductionPencil
    (u : TransverseRealW1Inf) (ε : ℝ) (K : ℤ) (hε : 0 < ε) (z : ℂ) :
    ContinuousLinearMap.IsFredholm ((horizontalInductionOperator u ε K).pencil z) :=
  (pencilFredholmIndexZeroOn_horizontalInductionOperator u ε K hε Set.univ).isFredholm
    z (Set.mem_univ z)

/-- Every value of the horizontal pencil has Fredholm index zero. -/
theorem index_horizontalInductionPencil_eq_zero
    (u : TransverseRealW1Inf) (ε : ℝ) (K : ℤ) (hε : 0 < ε) (z : ℂ) :
    ((horizontalInductionOperator u ε K).pencil z).toLinearMap.index = 0 :=
  (pencilFredholmIndexZeroOn_horizontalInductionOperator u ε K hε Set.univ).index_eq_zero
    z (Set.mem_univ z)

/-! ## A resolvent point -/

/-- **The resolvent set in Lemma 5.1**: if `Div⊥ w⊥ = 0`, every `z` with
`Re z > ‖∇⊥w⊥‖_∞` lies in the resolvent set of `A_{ε,K}[w]`.  Coercivity gives injectivity, index
zero surjectivity, and the inverse mapping theorem the bounded inverse. -/
theorem nonempty_hasResolventOn_horizontalInductionOperator
    (w : TransverseRealW1Inf) (hw : IsTransverseDivergenceFree w) {ε : ℝ} (hε : 0 < ε) (K : ℤ) :
    Nonempty (HasResolventOn (horizontalInductionOperator w ε K)
      {z : ℂ | ‖horizontalVelocityGradient w‖ < z.re}) :=
  (pencilFredholmIndexZeroOn_horizontalInductionOperator w ε K hε _).nonempty_hasResolventOn
    fun _z hz ↦ horizontalInductionPencil_injective_of_lt_re w hw hε.le K hz

/-- If `Div⊥ w⊥ = 0`, the resolvent set of `A_{ε,K}[w]` is non-empty. -/
theorem horizontalInductionOperator_hasNonemptyResolvent
    (w : TransverseRealW1Inf) (hw : IsTransverseDivergenceFree w)
    (ε : ℝ) (K : ℤ) (hε : 0 < ε) :
    (horizontalInductionOperator w ε K).HasNonemptyResolvent := by
  obtain ⟨h⟩ := nonempty_hasResolventOn_horizontalInductionOperator w hw hε K
  have hz : ((‖horizontalVelocityGradient w‖ + 1 : ℝ) : ℂ) ∈
      {z : ℂ | ‖horizontalVelocityGradient w‖ < z.re} := by
    simp
  exact ⟨_, h.inv _, h.left_inv _ hz, h.right_inv _ hz⟩

/-! ## Closed graph, graph norm, compact resolvent -/

/-- **Closedness in Lemma 5.1**: if `Div⊥ w⊥ = 0`, then `A_{ε,K}[w]` is closed. -/
theorem horizontalInductionOperator_isClosedGraph
    (w : TransverseRealW1Inf) (hw : IsTransverseDivergenceFree w)
    (ε : ℝ) (K : ℤ) (hε : 0 < ε) :
    (horizontalInductionOperator w ε K).IsClosedGraph := by
  obtain ⟨z, T, hleft, _⟩ := horizontalInductionOperator_hasNonemptyResolvent w hw ε K hε
  exact DomainOperator.isClosedGraph_of_leftInverse _ z T hleft

/-- **The graph norm in Lemma 5.1**: if `Div⊥ w⊥ = 0`, the graph norm of `A_{ε,K}[w]` is
equivalent to the `H²`-norm. -/
theorem exists_horizontalInduction_graphNorm_equivalence
    (w : TransverseRealW1Inf) (hw : IsTransverseDivergenceFree w)
    (ε : ℝ) (K : ℤ) (hε : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ h : TransverseC2H2,
      c * ‖h‖ ≤ ‖transverseH2Embedding h‖ + ‖horizontalInductionAction w ε K h‖ ∧
        ‖transverseH2Embedding h‖ + ‖horizontalInductionAction w ε K h‖ ≤ C * ‖h‖ := by
  obtain ⟨z, T, hleft, _⟩ := horizontalInductionOperator_hasNonemptyResolvent w hw ε K hε
  have hM : 0 < ‖T‖ * (‖z‖ + 1) + 1 := by positivity
  refine ⟨(‖T‖ * (‖z‖ + 1) + 1)⁻¹,
    ‖transverseH2Embedding (ι := Fin 2)‖ + ‖horizontalInductionAction w ε K‖ + 1,
    inv_pos.mpr hM, by positivity, fun h ↦ ⟨?_, ?_⟩⟩
  · rw [inv_mul_le_iff₀ hM]
    have hmain := DomainOperator.norm_domain_le_of_leftInverse
      (horizontalInductionOperator w ε K) z T hleft h
    change ‖h‖ ≤ ‖T‖ * (‖z‖ * ‖transverseH2Embedding h‖ + ‖horizontalInductionAction w ε K h‖)
      at hmain
    have h1 := norm_nonneg (transverseH2Embedding h)
    have h2 := norm_nonneg (horizontalInductionAction w ε K h)
    have h3 : ‖z‖ * ‖transverseH2Embedding h‖ + ‖horizontalInductionAction w ε K h‖ ≤
        (‖z‖ + 1) * (‖transverseH2Embedding h‖ + ‖horizontalInductionAction w ε K h‖) := by
      linarith [mul_nonneg (norm_nonneg z) h2]
    calc ‖h‖ ≤ ‖T‖ * ((‖z‖ + 1) *
          (‖transverseH2Embedding h‖ + ‖horizontalInductionAction w ε K h‖)) :=
          hmain.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg T))
      _ ≤ (‖T‖ * (‖z‖ + 1) + 1) *
          (‖transverseH2Embedding h‖ + ‖horizontalInductionAction w ε K h‖) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (add_nonneg h1 h2)
  · have h1 := (transverseH2Embedding (ι := Fin 2)).le_opNorm h
    have h2 := (horizontalInductionAction w ε K).le_opNorm h
    linarith [norm_nonneg h]

/-- **Compactness in Lemma 5.1**: the resolvent of `A_{ε,K}` is compact.  It maps `L²` boundedly
into `H²`, and the embedding `H²(T²; ℂ²) ↪ L²(T²; ℂ²)` is compact. -/
theorem isCompactOperator_horizontalInduction_stateResolvent
    (u : TransverseRealW1Inf) (ε : ℝ) (K : ℤ)
    {S : Set ℂ} (h : HasResolventOn (horizontalInductionOperator u ε K) S)
    (z : ℂ) (hz : z ∈ S) :
    IsCompactOperator (h.stateResolvent z) :=
  isCompactOperator_transverseGraphOperator_stateResolvent
    (horizontalInductionOperator u ε K) rfl h z hz

/-! ## The lemma -/

/-- The conclusions of Paper Lemma 5.1 (`lem:torus-sector-basic`) for the horizontal torus
operator `A_{ε,K}[w]`. -/
structure HorizontalTorusSectorBasic
    (w : TransverseRealW1Inf) (ε : ℝ) (K : ℤ) : Prop where
  /-- `A_{ε,K}[w]` is closed. -/
  isClosedGraph : (horizontalInductionOperator w ε K).IsClosedGraph
  /-- `A_{ε,K}[w]` has non-empty resolvent set. -/
  hasNonemptyResolvent : (horizontalInductionOperator w ε K).HasNonemptyResolvent
  /-- The graph norm of `A_{ε,K}[w]` is equivalent to the `H²`-norm. -/
  graphNorm_equivalence : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ h : TransverseC2H2,
    c * ‖h‖ ≤ ‖transverseH2Embedding h‖ + ‖horizontalInductionAction w ε K h‖ ∧
      ‖transverseH2Embedding h‖ + ‖horizontalInductionAction w ε K h‖ ≤ C * ‖h‖
  /-- The resolvent of `A_{ε,K}[w]` is compact at every point of the resolvent set. -/
  isCompactOperator_stateResolvent : ∀ (S : Set ℂ)
    (h : HasResolventOn (horizontalInductionOperator w ε K) S) (z : ℂ), z ∈ S →
      IsCompactOperator (h.stateResolvent z)
  /-- `z - A_{ε,K}[w]` is Fredholm of index zero for every `z ∈ ℂ`. -/
  pencilFredholmIndexZero : ∀ S : Set ℂ,
    CompactBaseFredholm.PencilFredholmIndexZeroOn (horizontalInductionOperator w ε K) S

/-- **Paper Lemma 5.1** (`lem:torus-sector-basic`): for `ε > 0`, `K ∈ ℤ` and
`w ∈ W^{1,∞}(T²; ℝ³)` with `Div⊥ w⊥ = 0`, the operator `A_{ε,K}[w]` is closed, has non-empty
resolvent set, graph norm equivalent to the `H²`-norm and compact resolvent, and
`z - A_{ε,K}[w] : H²(T²; ℂ²) → L²(T²; ℂ²)` is Fredholm of index zero for every `z ∈ ℂ`. -/
theorem horizontalInductionOperator_basic
    (w : TransverseRealW1Inf) (hw : IsTransverseDivergenceFree w)
    (ε : ℝ) (K : ℤ) (hε : 0 < ε) :
    HorizontalTorusSectorBasic w ε K where
  isClosedGraph := horizontalInductionOperator_isClosedGraph w hw ε K hε
  hasNonemptyResolvent := horizontalInductionOperator_hasNonemptyResolvent w hw ε K hε
  graphNorm_equivalence := exists_horizontalInduction_graphNorm_equivalence w hw ε K hε
  isCompactOperator_stateResolvent := fun _S h z hz ↦
    isCompactOperator_horizontalInduction_stateResolvent w ε K h z hz
  pencilFredholmIndexZero := fun S ↦
    pencilFredholmIndexZeroOn_horizontalInductionOperator w ε K hε S

end

end FastDynamo
