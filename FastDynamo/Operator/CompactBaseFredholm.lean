/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Operator.CompactAtkinsonIndexZero
public import FastDynamo.Operator.PointwiseResolvent

/-!
# Compact perturbations of an isomorphism onto a Hilbert space

The Fredholm step of the proof of Paper Lemma 5.1 (`lem:torus-sector-basic`): if `U : D → X` is an
isomorphism and `K : D → X` is compact, then `U - K` is Fredholm of index zero.  Since

`U - K = (id - K U⁻¹) ∘ U`,

the statement reduces to an identity-minus-compact endomorphism of `X`, for which
`CompactAtkinson` and `CompactAtkinsonIndexZero` apply.  Only the ambient space `X` has to be a
Hilbert space; the domain `D` is an arbitrary Banach space, as is needed for the Fourier-graph
realisation of `H²(T²)`.

The second half draws the consequence used in the proofs of Lemma 5.1 and
`prop:background-resolvent`: where a pencil `z - A` is Fredholm of index zero, injectivity gives
surjectivity, and the inverse mapping theorem gives a bounded inverse `X → D`.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open Complex Metric Set
open scoped LinearMap.FiniteRangeSetoid

namespace CompactBaseFredholm

universe u v w

/-! ## The setwise Fredholm/index-zero interface -/

section Interface

variable {X : Type u} {D : Type v}
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- The two non-quantitative facts that upgrade a small right inverse of the
affine pencil to an inverse.  Neither field asserts invertibility, surjectivity,
injectivity, or nonvanishing. -/
structure PencilFredholmIndexZeroOn (A : DomainOperator X D) (S : Set ℂ) :
    Prop where
  isFredholm : ∀ z ∈ S, ContinuousLinearMap.IsFredholm (A.pencil z)
  index_eq_zero : ∀ z ∈ S, (A.pencil z).toLinearMap.index = 0

end Interface

/-! ## Isomorphism minus compact -/

section AmbientHilbert

variable {X : Type u} {D : Type v}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup D] [NormedSpace ℂ D]

omit [CompleteSpace X] in
/-- The factorisation `U - K = (id - K U⁻¹) ∘ U` through the ambient space. -/
theorem id_sub_comp_inverse_comp {U K : D →L[ℂ] X} (hU : U.IsInvertible) :
    (ContinuousLinearMap.id ℂ X - K.comp U.inverse).comp U = U - K := by
  ext d
  simp [hU.inverse_apply_self]

omit [CompleteSpace X] in
/-- Right composition with an invertible map preserves Fredholmness.  The
quasi-inverse formulation avoids choosing complements. -/
theorem isFredholm_comp_of_isInvertible_right
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : D →L[ℂ] X} {T : X →L[ℂ] E}
    (hU : U.IsInvertible) (hT : ContinuousLinearMap.IsFredholm T) :
    ContinuousLinearMap.IsFredholm (T.comp U) := by
  obtain ⟨q, hq⟩ := hT.exists_isQuasiInverse
  apply ContinuousLinearMap.IsFredholm.of_isQuasiInverse
    (v := U.inverse.comp q)
  have hUq : U.inverse.IsQuasiInverse U := by
    constructor
    · change U.inverse.toLinearMap.comp U.toLinearMap ≈ LinearMap.id
      rw [← ContinuousLinearMap.toLinearMap_comp, hU.inverse_comp_self]
      exact Setoid.refl _
    · change U.toLinearMap.comp U.inverse.toLinearMap ≈ LinearMap.id
      rw [← ContinuousLinearMap.toLinearMap_comp, hU.self_comp_inverse]
      exact Setoid.refl _
  simpa only [ContinuousLinearMap.toLinearMap_comp] using hUq.comp hq

/-- An isomorphism `D → X` minus a compact map is Fredholm. -/
theorem isFredholm_sub_of_isInvertible_of_isCompact {U K : D →L[ℂ] X}
    (hU : U.IsInvertible) (hK : IsCompactOperator K) :
    ContinuousLinearMap.IsFredholm (U - K) := by
  rw [← id_sub_comp_inverse_comp hU]
  exact isFredholm_comp_of_isInvertible_right hU
    (CompactAtkinson.isFredholm_id_sub_of_isCompact (hK.comp_clm U.inverse))

set_option linter.style.haveILetI false in
/-- An isomorphism `D → X` minus a compact map has Fredholm index zero. -/
theorem index_sub_eq_zero_of_isInvertible_of_isCompact {U K : D →L[ℂ] X}
    (hU : U.IsInvertible) (hK : IsCompactOperator K) :
    (U - K).toLinearMap.index = 0 := by
  let C : X →L[ℂ] X := ContinuousLinearMap.id ℂ X - K.comp U.inverse
  have hKU : IsCompactOperator (K.comp U.inverse) := hK.comp_clm U.inverse
  have hCFred : ContinuousLinearMap.IsFredholm C :=
    CompactAtkinson.isFredholm_id_sub_of_isCompact hKU
  have hUFred : ContinuousLinearMap.IsFredholm U :=
    FredholmIsolation.IsInvertible.isFredholm hU
  letI : FiniteDimensional ℂ C.ker := hCFred.finite_ker
  letI : FiniteDimensional ℂ (X ⧸ C.range) := hCFred.finite_coker
  letI : FiniteDimensional ℂ U.ker := hUFred.finite_ker
  letI : FiniteDimensional ℂ (X ⧸ U.range) := hUFred.finite_coker
  rw [← id_sub_comp_inverse_comp hU]
  change (C.toLinearMap.comp U.toLinearMap).index = 0
  have hUindex : U.toLinearMap.index = 0 := by
    rcases hU with ⟨e, he⟩
    rw [← he]
    exact e.toLinearEquiv.index_eq_zero
  have hCindex : C.toLinearMap.index = 0 :=
    CompactAtkinsonIndexZero.index_id_sub_of_isCompact hKU
  rw [LinearMap.index_comp, hUindex, hCindex, add_zero]

/-- A pencil which at every point of `S` differs from an isomorphism `D → X` by a compact map is
Fredholm of index zero on `S`. -/
theorem PencilFredholmIndexZeroOn.of_isCompactOperator_sub
    (A : DomainOperator X D) (S : Set ℂ) {U : D →L[ℂ] X} (hU : U.IsInvertible)
    (hK : ∀ z ∈ S, IsCompactOperator (U - A.pencil z)) :
    PencilFredholmIndexZeroOn A S where
  isFredholm z hz := by
    simpa only [sub_sub_cancel] using isFredholm_sub_of_isInvertible_of_isCompact hU (hK z hz)
  index_eq_zero z hz := by
    simpa only [sub_sub_cancel] using
      index_sub_eq_zero_of_isInvertible_of_isCompact hU (hK z hz)

end AmbientHilbert

/-! ## Injectivity at index zero gives the resolvent -/

section Resolvent

variable {X : Type u} {D : Type v}
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- An injective Fredholm map of index zero is bijective. -/
theorem bijective_of_injective_of_index_eq_zero {T : D →L[ℂ] X}
    (hT : ContinuousLinearMap.IsFredholm T) (hindex : T.toLinearMap.index = 0)
    (hinj : Function.Injective T) : Function.Bijective T := by
  have hfin : FiniteDimensional ℂ (X ⧸ T.range) := hT.finite_coker
  have hcoker : Module.finrank ℂ (X ⧸ T.range) = 0 := by
    have h := LinearMap.index_of_injective (f := T.toLinearMap) hinj
    rw [hindex] at h
    exact_mod_cast (neg_eq_zero.mp h.symm)
  have hrange : T.range = ⊤ :=
    Submodule.Quotient.subsingleton_iff.mp (Module.finrank_zero_iff.mp hcoker)
  exact ⟨hinj, LinearMap.range_eq_top.mp hrange⟩

/-- **From injectivity to the resolvent.**  If the pencil `z - A` is Fredholm of index zero and
injective at every point of `S`, then `S` lies in the resolvent set: the pencil is surjective by
the index, its inverse `X → D` is bounded by the inverse mapping theorem, and the pointwise
inverses form one norm-continuous family. -/
theorem PencilFredholmIndexZeroOn.nonempty_hasResolventOn
    [CompleteSpace X] [CompleteSpace D] {A : DomainOperator X D} {S : Set ℂ}
    (hA : PencilFredholmIndexZeroOn A S)
    (hinj : ∀ z ∈ S, Function.Injective (A.pencil z)) :
    Nonempty (HasResolventOn A S) := by
  have hpoint : ∀ z ∈ S, ∃ T : X →L[ℂ] D,
      T.comp (A.pencil z) = ContinuousLinearMap.id ℂ D ∧
        (A.pencil z).comp T = ContinuousLinearMap.id ℂ X := by
    intro z hz
    have hbij := bijective_of_injective_of_index_eq_zero (hA.isFredholm z hz)
      (hA.index_eq_zero z hz) (hinj z hz)
    let e := ContinuousLinearEquiv.ofBijective (A.pencil z)
      (LinearMap.ker_eq_bot.mpr hbij.injective) (LinearMap.range_eq_top.mpr hbij.surjective)
    refine ⟨e.symm.toContinuousLinearMap, ?_, ?_⟩
    · ext d
      exact e.symm_apply_apply d
    · ext x
      exact e.apply_symm_apply x
  rcases S.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨⟨fun _ ↦ 0, by simp, by simp, continuousOn_const⟩⟩
  · obtain ⟨T₀, hleft₀, hright₀⟩ := hpoint z₀ hz₀
    exact ⟨DomainOperator.hasResolventOnOfPointwiseTwoSidedInverses A z₀ T₀ hleft₀ hright₀ S
      hpoint⟩

end Resolvent

end CompactBaseFredholm

end

end FastDynamo
