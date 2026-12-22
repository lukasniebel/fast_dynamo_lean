/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Analysis.Holder
public import FastDynamo.Analysis.WholePlaneFourier

/-!
# Restriction of `L²` fields to a measurable set

Multiplication by the indicator of a measurable set, as a bounded operator on the `Lp` quotient
(`l2MeasurableSetRestriction`).  The localised `L²` norms of
`FastDynamo/Analysis/TransverseLocalizedNorm.lean` are built on it.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open MeasureTheory
open scoped ENNReal

universe u v

section MeasurableCutoff

variable {X : Type u} [MeasurableSpace X]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The `L∞` class of the indicator of a measurable set.  Unlike
`indicatorConstLp`, this construction does not require the set to have finite
measure, which is essential for exterior regions. -/
def measurableSetIndicatorLInf (mu : Measure X) (s : Set X)
    (hs : MeasurableSet s) : Lp ℂ ∞ mu :=
  (memLp_top_of_bound
    (stronglyMeasurable_const.indicator hs).aestronglyMeasurable 1
    (ae_of_all mu fun x ↦ by
      by_cases hx : x ∈ s
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx])).toLp
    (s.indicator (fun _ ↦ (1 : ℂ)))

/-- Almost-everywhere representative of the measurable indicator class. -/
theorem measurableSetIndicatorLInf_coe_ae (mu : Measure X) (s : Set X)
    (hs : MeasurableSet s) :
    (measurableSetIndicatorLInf mu s hs : X → ℂ) =ᵐ[mu]
      s.indicator (fun _ ↦ 1) := by
  exact MemLp.coeFn_toLp _

/-- Quotient-level restriction of an `L²` field to a measurable set,
implemented as multiplication by its indicator. -/
def l2MeasurableSetRestriction (mu : Measure X) (s : Set X)
    (hs : MeasurableSet s) : Lp E 2 mu →L[ℂ] Lp E 2 mu :=
  scalarVectorMulL2 mu (measurableSetIndicatorLInf mu s hs)

/-- The quotient-level restriction has the expected pointwise representative. -/
theorem l2MeasurableSetRestriction_coe_ae (mu : Measure X) (s : Set X)
    (hs : MeasurableSet s) (f : Lp E 2 mu) :
    (l2MeasurableSetRestriction (E := E) mu s hs f : X → E) =ᵐ[mu]
      s.indicator (fun x ↦ f x) := by
  filter_upwards [scalarVectorMulL2_coe_ae mu
      (measurableSetIndicatorLInf mu s hs) f,
    measurableSetIndicatorLInf_coe_ae mu s hs] with x hmul hind
  change
    (scalarVectorMulL2 mu (measurableSetIndicatorLInf mu s hs) f : X → E) x =
      s.indicator (fun x ↦ f x) x
  rw [hmul, hind]
  by_cases hx : x ∈ s
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

end MeasurableCutoff

end

end FastDynamo
