/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Local.HorizontalFreeForm
public import FastDynamo.Operator.ComplexFormAntiDual
public import FastDynamo.Operator.CompactOperatorSum

/-!
# The horizontal operator `A_w` associated with `𝔩_w`

Following §2.1 of the paper we denote by `-A_w` the operator on
`L²(ℝ²;ℂ²)` associated with the closed sectorial form `𝔩_w` of `eq:jump-sectorial-form`
(Kato, Theorem VI.2.1).  The generic construction is
`FastDynamo/Operator/AssociatedForm.lean`; the only inputs are that the form-domain
embedding `H¹(ℝ²;ℂ²) → L²(ℝ²;ℂ²)` is injective with dense range.

The paper's characterisation

`b ∈ D(A_w)` and `A_w b = f` iff `b ∈ H¹` and `𝔩_w(b,φ) = -⟨f,φ⟩` for every `φ ∈ H¹`

is `horizontalFormOperator_exists_iff` below.

The second half of the file sets up the shifted form operator of §2.3 of the paper,

`𝔸_w(z) = F_z + K_w : V → V*`,   `F_z = z - (Δ_⊥ - N²)`,   `V = H¹(ℝ²;ℂ²)`,

where `F_z` and its inverse, the Fourier multiplier `(z + |ξ|² + N²)⁻¹`, come from
`FastDynamo/Local/HorizontalFreeForm.lean`.

Finally the velocity part `K_w` is split into the two halves that carry no transverse
derivative on the input, and those are shown to be compact whenever `w` vanishes outside a
disc.  The remaining two halves require the adjoint of a compact operator; they are treated
in `FastDynamo/Local/HorizontalFormCompactness.lean`.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace HorizontalWeakForm

/-! ## The associated operator -/

/-- Maximal graph domain of the negative operator associated with `𝔩_w`. -/
abbrev HorizontalFormDomain (N : ℝ) (w : WholePlaneC3LInf) :=
  AssociatedFormProdDomain (wholePlaneH1Embedding C2) (horizontalWeakForm N w)

/-- The operator `A_w` of `eq:horizontal-induction`, realised as the domain-aware operator
whose negative is associated with `𝔩_w` (§2.1 of the paper). -/
def horizontalFormOperator (N : ℝ) (w : WholePlaneC3LInf) :
    DomainOperator WholePlaneC2L2 (HorizontalFormDomain N w) :=
  associatedFormProdOperator (wholePlaneH1Embedding C2)
    (wholePlaneC2H1Embedding_injective) denseRange_wholePlaneC2H1Embedding
    (horizontalWeakForm N w)

/-- The domain embedding of `A_w` is the physical `H¹ → L²` map of the first graph
coordinate. -/
@[simp] theorem horizontalFormOperator_embedding_apply (N : ℝ) (w : WholePlaneC3LInf)
    (u : HorizontalFormDomain N w) :
    (horizontalFormOperator N w).embedding u = wholePlaneH1Embedding C2 u.1.1 :=
  rfl

/-- The action of `A_w` is the negative of the stored pivot vector. -/
@[simp] theorem horizontalFormOperator_op_apply (N : ℝ) (w : WholePlaneC3LInf)
    (u : HorizontalFormDomain N w) :
    (horizontalFormOperator N w).op u = -u.1.2 :=
  rfl

/-- The weak identity stored by every element of the graph domain. -/
theorem horizontalFormDomain_relation (N : ℝ) (w : WholePlaneC3LInf)
    (u : HorizontalFormDomain N w) (phi : WholePlaneC2H1) :
    horizontalWeakForm N w u.1.1 phi =
      inner ℂ (wholePlaneH1Embedding C2 phi) u.1.2 :=
  associatedFormProdDomain_relation_apply (wholePlaneH1Embedding C2)
    (horizontalWeakForm N w) u phi

/-- The paper's domain characterisation (end of §2.1):
`b ∈ D(A_w)` with `A_w b = f` exactly when `b ∈ H¹` and `𝔩_w(b,φ) = -⟨f,φ⟩` for all
`φ ∈ H¹`.  The pairing `⟨f,φ⟩`, linear in `f`, is `inner ℂ (j φ) f` in Lean. -/
theorem horizontalFormOperator_exists_iff (N : ℝ) (w : WholePlaneC3LInf)
    (b : WholePlaneC2H1) (f : WholePlaneC2L2) :
    (∃ u : HorizontalFormDomain N w,
        u.1.1 = b ∧ (horizontalFormOperator N w).op u = f) ↔
      ∀ phi : WholePlaneC2H1,
        horizontalWeakForm N w b phi =
          -inner ℂ (wholePlaneH1Embedding C2 phi) f := by
  constructor
  · rintro ⟨u, rfl, hf⟩
    intro phi
    have hrel := horizontalFormDomain_relation N w u phi
    have hsnd : u.1.2 = -f := by
      have : -u.1.2 = f := hf
      linear_combination (norm := module) -this
    rw [hrel, hsnd, inner_neg_right]
  · intro h
    refine ⟨⟨(b, -f), ?_⟩, rfl, ?_⟩
    · rw [mem_associatedFormProdDomain_iff_forall]
      intro phi
      rw [h phi, inner_neg_right]
    · show -(-f) = f
      rw [neg_neg]

/-- An eigenpair of `A_w` in the sense of `DomainOperator.IsEigenpair`, written out through
the weak identity. -/
theorem horizontalFormOperator_isEigenpair_iff (N : ℝ) (w : WholePlaneC3LInf)
    (lambda : ℂ) (u : HorizontalFormDomain N w) :
    (horizontalFormOperator N w).IsEigenpair lambda u ↔
      wholePlaneH1Embedding C2 u.1.1 ≠ 0 ∧
        -u.1.2 = lambda • wholePlaneH1Embedding C2 u.1.1 :=
  Iff.rfl

/-! ## The shifted form operator `𝔸_w(z) = F_z + K_w` -/

/-- The velocity part `K_w` of the shifted form operator: the four terms of
`eq:jump-sectorial-form` that carry the velocity. -/
def horizontalVelocityForm (N : ℝ) (w : WholePlaneC3LInf) : ComplexForm WholePlaneC2H1 :=
  horizontalTransportForm w + horizontalAxialForm N w +
    horizontalStretchDivergenceForm w + horizontalStretchGradientForm w

/-- The shifted form operator `𝔸_w(z) = F_z + K_w : V → V*`. -/
def horizontalPencilForm (N : ℝ) (w : WholePlaneC3LInf) (z : ℂ) :
    ComplexForm WholePlaneC2H1 :=
  freeHorizontalForm N z + horizontalVelocityForm N w

/-- `𝔸_w(z)` is the weak form of the pencil `z - A_w`: on every pair it is `𝔩_w` plus the
`L²` mass term `z⟨b,φ⟩`. -/
theorem horizontalPencilForm_apply (N : ℝ) (w : WholePlaneC3LInf) (z : ℂ)
    (b phi : WholePlaneC2H1) :
    horizontalPencilForm N w z b phi =
      horizontalWeakForm N w b phi +
        z * inner ℂ (wholePlaneH1Embedding C2 phi) (wholePlaneH1Embedding C2 b) := by
  have hL : horizontalPencilForm N w z b phi =
      horizontalDirichletForm b phi +
          ((N : ℂ) ^ 2 + z) *
            inner ℂ (wholePlaneH1Embedding C2 phi) (wholePlaneH1Embedding C2 b) +
        (horizontalTransportForm w b phi + horizontalAxialForm N w b phi +
          horizontalStretchDivergenceForm w b phi +
          horizontalStretchGradientForm w b phi) := rfl
  have hR : horizontalWeakForm N w b phi =
      horizontalDirichletForm b phi +
            (N : ℂ) ^ 2 *
              inner ℂ (wholePlaneH1Embedding C2 phi) (wholePlaneH1Embedding C2 b) +
          horizontalTransportForm w b phi + horizontalAxialForm N w b phi +
          horizontalStretchDivergenceForm w b phi +
        horizontalStretchGradientForm w b phi := rfl
  linear_combination hL - hR

/-! ## Compactness of the zeroth-order half of `K_w`

The compactness paragraph of §2.3 splits `K_w` into the terms carrying a transverse
derivative on the test function, which factor through the compact restriction
`H¹(ℝ²) → L²(D)`, and the terms carrying a derivative on the input, which factor through the
adjoint compact map `L²(D) → H⁻¹(ℝ²)`, and treats the zeroth-order term separately.  Here the
first kind and the zeroth-order term are proved compact; the adjoint step is in
`FastDynamo/Local/HorizontalFormCompactness.lean`.
-/

/-- The axial term `iN⟨w₃b,φ⟩` is compact on `H¹` when `w₃` vanishes off a set of finite
measure: it factors through the local Rellich embedding. -/
theorem isCompactOperator_horizontalAxialForm_of_ae_zero_off
    (s : Set WholePlane) (hs : MeasurableSet s) (hsm : volume s ≠ (∞ : ℝ≥0∞))
    (N : ℝ) (w : WholePlaneC3LInf)
    (hw : ∀ᵐ x ∂volume, x ∉ s → wholePlaneCoordLInf 2 w x = 0) :
    IsCompactOperator (horizontalAxialForm N w) := by
  have hloc : IsCompactOperator (wholePlaneC2LocalizationH1 (wholePlaneCoordLInf 2 w)) :=
    isCompactOperator_wholePlaneC2LocalizationH1_of_ae_zero_off s hs hsm _ hw
  have h1 : IsCompactOperator
      ((associatedFormPivot (wholePlaneH1Embedding C2)).comp
        (wholePlaneC2LocalizationH1 (wholePlaneCoordLInf 2 w))) :=
    hloc.clm_comp (associatedFormPivot (wholePlaneH1Embedding C2))
  have heq : horizontalAxialForm N w =
      (Complex.I * (N : ℂ)) •
        ((associatedFormPivot (wholePlaneH1Embedding C2)).comp
          (wholePlaneC2LocalizationH1 (wholePlaneCoordLInf 2 w))) := rfl
  rw [heq]
  simpa using h1.smul (Complex.I * (N : ℂ))

/-- Each `(j,k)` term of the gradient half of the stretching form is compact for a supported
velocity coefficient. -/
private theorem isCompactOperator_stretchGradientTerm
    (s : Set WholePlane) (hs : MeasurableSet s) (hsm : volume s ≠ (∞ : ℝ≥0∞))
    (w : WholePlaneC3LInf) (j k : Fin 2)
    (hw : ∀ᵐ x ∂volume, x ∉ s → wholePlaneCoordLInf j.castSucc w x = 0) :
    IsCompactOperator
      ((associatedFormPivot
          ((wholePlaneC2CoordL2 j).comp (wholePlaneH1FirstDerivative C2 k))).comp
        ((scalarVectorMulL2 (E := ℂ) volume (wholePlaneCoordLInf j.castSucc w)).comp
          ((wholePlaneC2CoordL2 k).comp (wholePlaneH1Embedding C2)))) := by
  have hscalar : IsCompactOperator
      (wholePlaneScalarLocalizationH1 (wholePlaneCoordLInf j.castSucc w)) :=
    isCompactOperator_wholePlaneScalarLocalizationH1_of_ae_zero_off s hs hsm _ hw
  have hinner : IsCompactOperator
      ((wholePlaneScalarLocalizationH1 (wholePlaneCoordLInf j.castSucc w)).comp
        (wholePlaneC2CoordH1 k)) :=
    hscalar.comp_clm (wholePlaneC2CoordH1 k)
  have heq : (scalarVectorMulL2 (E := ℂ) volume (wholePlaneCoordLInf j.castSucc w)).comp
        ((wholePlaneC2CoordL2 k).comp (wholePlaneH1Embedding C2)) =
      (wholePlaneScalarLocalizationH1 (wholePlaneCoordLInf j.castSucc w)).comp
        (wholePlaneC2CoordH1 k) := rfl
  rw [heq]
  exact hinner.clm_comp
    (associatedFormPivot ((wholePlaneC2CoordL2 j).comp (wholePlaneH1FirstDerivative C2 k)))

/-- The gradient half `∫ w_⊥·(b·∇_⊥)φ̄` of the stretching term is compact on `H¹` when the
horizontal velocity coordinates vanish off a set of finite measure. -/
theorem isCompactOperator_horizontalStretchGradientForm_of_ae_zero_off
    (s : Set WholePlane) (hs : MeasurableSet s) (hsm : volume s ≠ (∞ : ℝ≥0∞))
    (w : WholePlaneC3LInf)
    (hw : ∀ j : Fin 2, ∀ᵐ x ∂volume, x ∉ s → wholePlaneCoordLInf j.castSucc w x = 0) :
    IsCompactOperator (horizontalStretchGradientForm w) := by
  have hsplit : horizontalStretchGradientForm w =
      ∑ j : Fin 2, ∑ k : Fin 2,
        (associatedFormPivot
            ((wholePlaneC2CoordL2 j).comp (wholePlaneH1FirstDerivative C2 k))).comp
          ((scalarVectorMulL2 (E := ℂ) volume (wholePlaneCoordLInf j.castSucc w)).comp
            ((wholePlaneC2CoordL2 k).comp (wholePlaneH1Embedding C2))) := rfl
  rw [hsplit]
  apply isCompactOperator_finsetSum
  intro j
  apply isCompactOperator_finsetSum
  intro k
  exact isCompactOperator_stretchGradientTerm s hs hsm w j k (hw j)

/-- The two halves of `K_w` that carry no transverse derivative on the input are compact for a
velocity supported in a set of finite measure. -/
theorem isCompactOperator_horizontalVelocityZeroOrder_of_ae_zero_off
    (s : Set WholePlane) (hs : MeasurableSet s) (hsm : volume s ≠ (∞ : ℝ≥0∞))
    (N : ℝ) (w : WholePlaneC3LInf)
    (hw3 : ∀ᵐ x ∂volume, x ∉ s → wholePlaneCoordLInf 2 w x = 0)
    (hw : ∀ j : Fin 2, ∀ᵐ x ∂volume, x ∉ s → wholePlaneCoordLInf j.castSucc w x = 0) :
    IsCompactOperator (horizontalAxialForm N w + horizontalStretchGradientForm w) := by
  have h1 := isCompactOperator_horizontalAxialForm_of_ae_zero_off s hs hsm N w hw3
  have h2 := isCompactOperator_horizontalStretchGradientForm_of_ae_zero_off s hs hsm w hw
  simpa using h1.add h2

end HorizontalWeakForm

end

end FastDynamo
