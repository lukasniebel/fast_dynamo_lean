module

public import FastDynamo.Dynamics.Flow.PeriodizedFlowData
public import FastDynamo.Analysis.LpCompMeasurePreserving

/-!
# The symbol and the Cauchy transport of a periodised plane flow

`FastDynamo/Dynamics/Flow/PeriodizedFlowData.lean` builds, over a `PeriodizedPlaneFlow`, the
particle flow `Φ_t` of `Torus 3`, its periodic lift and the differential `DΦ_t`, and, over a
`PeriodizedPlaneFlowData`, its measure preservation.  This module completes the generic tower with
everything the ideal induction equation needs:

* `flowFDerivC` — the coordinatewise complexification `DΦ_t ⊗ ℂ`, the symbol of
  `eq:ideal-cauchy-formula`;
* `symbol`, `symbolLInf` — that complexification read at the pre-image `Φ_{-t}(x)` and its class
  in `L^∞(T³; ℂ³ →L[ℂ] ℂ³)`;
* `transport` — the Cauchy transport operator on `LiteralC3L2 = L²(T³; ℂ³)`, its almost
  everywhere representative, its per-datum bound, the group law `𝒯₀(s + t) = 𝒯₀(s) 𝒯₀(t)`
  (proof of `cor:ideal-growth`) and the Cauchy identity in the coordinatewise shape
  `IsIdealInductionGroup` (`FastDynamo/Dynamics/ParticleFlow.lean`) uses.

**No uniform bound is a field of the datum.**  The differentials are bounded under a hypothesis on
the parameters (`0 ≤ tau`), which the convention of `FastDynamo/Conventions.lean` forbids on a
`def`.  So every bound here is a *lemma* with the constant `C` as a variable and the pointwise bound
as a hypothesis, and the essential boundedness of the symbol enters as a `MemLp … ∞` hypothesis;
`symbolLInf` itself branches on that membership.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace PeriodizedPlaneFlow

variable (D : PeriodizedPlaneFlow)

/-! ## The complexified derivative flow -/

/-- **The complexified derivative flow** `DΦ_t ⊗ ℂ`, the symbol of the Cauchy transport operator
`eq:ideal-cauchy-formula`: the `ℂ`-linear endomorphism of `ℂ³` with the real
matrix entries of `flowFDeriv D t x`. -/
def flowFDerivC (t : ℝ) (x : Torus 3) : C3 →L[ℂ] C3 :=
  r3Complexify (D.flowFDeriv t x)

/-- The complexified derivative flow acts by the real matrix entries of `DΦ_t`, which is the
coordinatewise form the `cauchy` clause of `IsIdealInductionGroup` uses. -/
theorem flowFDerivC_apply (t : ℝ) (x : Torus 3) (v : C3) (i : Fin 3) :
    D.flowFDerivC t x v i =
      ∑ j : Fin 3, ((D.flowFDeriv t x (EuclideanSpace.single j (1 : ℝ)) i : ℝ) : ℂ) * v j :=
  r3Complexify_apply _ v i

/-- **The uniform bound on the complexified derivative flow**, the `L^∞` symbol bound.  The factor
`6` is the coordinate count of a matrix row times the Euclidean assembly factor `2`. -/
theorem norm_flowFDerivC_le {C t : ℝ}
    (hA : ∀ y : ℝ × ℝ, ‖fderiv ℝ (D.flow t) y‖ ≤ C)
    (hphi : ∀ y : ℝ × ℝ, ‖fderiv ℝ (D.shift t) y‖ + 1 ≤ C) (x : Torus 3) :
    ‖D.flowFDerivC t x‖ ≤ 6 * (2 * C) := by
  have hbase := D.norm_flowFDeriv_le hA hphi x
  have hc := norm_r3Complexify_le (D.flowFDeriv t x)
  rw [flowFDerivC]
  linarith

/-- The complexified derivative flow is measurable. -/
theorem measurable_flowFDerivC (t : ℝ) : Measurable (D.flowFDerivC t) :=
  continuous_r3Complexify.measurable.comp (D.measurable_flowFDeriv t)

/-- `DΦ_0 ⊗ ℂ = id`. -/
theorem flowFDerivC_zero : D.flowFDerivC 0 = fun _ ↦ ContinuousLinearMap.id ℂ C3 := by
  funext x
  rw [flowFDerivC, D.flowFDeriv_zero, r3Complexify_id]

/-- **The chain rule for the complexified derivative flow**, the identity behind the group law of
the Cauchy transport operator. -/
theorem flowFDerivC_add (s t : ℝ) (x : Torus 3) :
    D.flowFDerivC (s + t) x = (D.flowFDerivC s (D.literalFlow t x)).comp (D.flowFDerivC t x) := by
  rw [flowFDerivC, flowFDerivC, flowFDerivC, D.flowFDeriv_add s t x, r3Complexify_comp]

/-! ## The symbol of the Cauchy transport -/

/-- **The symbol of the Cauchy transport** (`eq:ideal-cauchy-formula`): the
complexified derivative flow `DΦ_t ⊗ ℂ` read at the pre-image `Φ_{-t}(x)`, so that the Cauchy
formula `(𝒯₀(t)B)(Φ_t a) = DΦ_t(a) B(a)` becomes the pointwise multiplier
`(𝒯₀(t)B)(x) = symbol D t x (B (Φ_{-t} x))`. -/
def symbol (t : ℝ) (x : Torus 3) : C3 →L[ℂ] C3 :=
  D.flowFDerivC t (D.literalFlow (-t) x)

/-- The symbol is measurable: the complexified derivative flow is measurable (it need not be
continuous) and the flow is measurable. -/
theorem measurable_symbol (t : ℝ) : Measurable (D.symbol t) :=
  (D.measurable_flowFDerivC t).comp (D.measurable_literalFlow (-t))

/-- The symbol is almost everywhere strongly measurable, the first half of `MemLp … ∞`. -/
theorem aestronglyMeasurable_symbol (t : ℝ) :
    AEStronglyMeasurable (D.symbol t) (volume : Measure (Torus 3)) :=
  (D.measurable_symbol t).aestronglyMeasurable

/-- At time `0` the symbol is the identity of `ℂ³`. -/
theorem symbol_zero : D.symbol 0 = fun _ ↦ ContinuousLinearMap.id ℂ C3 := by
  funext x
  rw [symbol, D.flowFDerivC_zero]

/-- **The cocycle identity of the symbol**, the chain rule `DΦ_{s+t} = DΦ_s(Φ_t ·) DΦ_t` read at
the pre-image (proof of `cor:ideal-growth`).  It is the identity behind the group law of the
transport. -/
theorem symbol_add (s t : ℝ) (x : Torus 3) :
    D.symbol (s + t) x =
      (D.symbol s x).comp (D.symbol t (D.literalFlow (-s) x)) := by
  have hforward : D.literalFlow t (D.literalFlow (-(s + t)) x) = D.literalFlow (-s) x := by
    rw [D.literalFlow_comp]
    have hts : t + -(s + t) = -s := by ring
    rw [hts]
  have hback : D.literalFlow (-t) (D.literalFlow (-s) x) = D.literalFlow (-(s + t)) x := by
    rw [D.literalFlow_comp]
    have hts : -t + -s = -(s + t) := by ring
    rw [hts]
  rw [symbol, symbol, symbol, hback, D.flowFDerivC_add s t (D.literalFlow (-(s + t)) x),
    hforward]

/-- A uniform bound makes the symbol essentially bounded, hence a class in
`L^∞(T³; ℂ³ →L[ℂ] ℂ³)`. -/
theorem memLp_symbol_of_bound {C t : ℝ} (h : ∀ x : Torus 3, ‖D.symbol t x‖ ≤ C) :
    MemLp (D.symbol t) ∞ (volume : Measure (Torus 3)) :=
  memLp_top_of_bound (D.aestronglyMeasurable_symbol t) C (ae_of_all _ h)

/-- At time `0` the symbol is essentially bounded with no hypothesis at all: it is the identity.
This is why `transport_zero` has no hypothesis. -/
theorem memLp_symbol_zero : MemLp (D.symbol 0) ∞ (volume : Measure (Torus 3)) := by
  rw [D.symbol_zero]
  refine memLp_top_of_bound aestronglyMeasurable_const 1 (ae_of_all _ fun _ ↦ ?_)
  exact ContinuousLinearMap.norm_id_le

/-! ## The symbol as an element of `L^∞` -/

/-- **The symbol as an `L^∞` class**.  The case distinction is on the essential boundedness of the
symbol, which each instance proves only under a hypothesis on its parameters; under that
hypothesis `symbolLInf_eq_toLp` identifies this with `MemLp.toLp` of the symbol.  This is the
positivity-hypothesis convention of `FastDynamo/Conventions.lean`. -/
def symbolLInf (t : ℝ) : Lp (C3 →L[ℂ] C3) ∞ (volume : Measure (Torus 3)) :=
  @dite _ (MemLp (D.symbol t) ∞ (volume : Measure (Torus 3))) (Classical.propDecidable _)
    (fun hmem ↦ hmem.toLp _) fun _ ↦ 0

/-- Whenever the symbol is essentially bounded, the `L^∞` class is its `MemLp.toLp`. -/
theorem symbolLInf_eq_toLp {t : ℝ}
    (hmem : MemLp (D.symbol t) ∞ (volume : Measure (Torus 3))) :
    D.symbolLInf t = hmem.toLp _ :=
  dite_eq_left _

/-- **The almost everywhere representative of the `L^∞` symbol** is the symbol. -/
theorem symbolLInf_coe_ae {t : ℝ}
    (hmem : MemLp (D.symbol t) ∞ (volume : Measure (Torus 3))) :
    (D.symbolLInf t : Torus 3 → (C3 →L[ℂ] C3)) =ᵐ[volume] D.symbol t := by
  rw [D.symbolLInf_eq_toLp hmem]
  exact MemLp.coeFn_toLp _

/-- At time `0` the `L^∞` symbol is the identity, with no hypothesis. -/
theorem symbolLInf_zero_coe_ae :
    (D.symbolLInf 0 : Torus 3 → (C3 →L[ℂ] C3)) =ᵐ[volume]
      fun _ ↦ ContinuousLinearMap.id ℂ C3 := by
  filter_upwards [D.symbolLInf_coe_ae D.memLp_symbol_zero] with x hx
  rw [hx, D.symbol_zero]

/-- **The `L^∞` norm of the symbol** is bounded by any pointwise bound on it. -/
theorem norm_symbolLInf_le {C t : ℝ} (hC : 0 ≤ C) (h : ∀ x : Torus 3, ‖D.symbol t x‖ ≤ C) :
    ‖D.symbolLInf t‖ ≤ C := by
  rw [D.symbolLInf_eq_toLp (D.memLp_symbol_of_bound h), Lp.norm_toLp]
  rw [eLpNorm_exponent_top (D.aestronglyMeasurable_symbol t)]
  have htop : eLpNormEssSup (D.symbol t) (volume : Measure (Torus 3)) ≤ ENNReal.ofReal C :=
    eLpNormEssSup_le_of_ae_bound (ae_of_all _ h)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htop).trans_eq (ENNReal.toReal_ofReal hC)

end PeriodizedPlaneFlow

namespace PeriodizedPlaneFlowData

variable (D : PeriodizedPlaneFlowData)

/-! ## The transport operator -/

/-- **The Cauchy transport operator `𝒯₀(t)` on `L²(T³; ℂ³)`** (`eq:ideal-cauchy-formula`):
pointwise multiplication by the `L^∞` symbol `DΦ_t(Φ_{-t} ·)`, composed with the
measure-preserving substitution `B ↦ B ∘ Φ_{-t}`. -/
def transport (t : ℝ) : LiteralC3L2 →L[ℂ] LiteralC3L2 :=
  (operatorMulL2 (volume : Measure (Torus 3)) (D.symbolLInf t)).comp
    ((Lp.compMeasurePreservingₗᵢ ℂ (D.literalFlow (-t))
        (D.measurePreserving_literalFlow (-t))).toContinuousLinearMap)

/-- The almost everywhere representative of the transport, for **any** almost everywhere
representative `M` of the `L^∞` symbol.  Both `transport_coe_ae` and `transport_zero` are
instances of this. -/
theorem transport_coe_ae_of_symbol (t : ℝ) (B : LiteralC3L2) {M : Torus 3 → (C3 →L[ℂ] C3)}
    (hM : (D.symbolLInf t : Torus 3 → (C3 →L[ℂ] C3)) =ᵐ[volume] M) :
    (D.transport t B : Torus 3 → C3) =ᵐ[volume]
      fun x ↦ M x ((B : Torus 3 → C3) (D.literalFlow (-t) x)) := by
  have hcomp := coeFn_compMeasurePreservingCLM (D.measurePreserving_literalFlow (-t)) B
  have hmul := operatorMulL2_coe_ae (volume : Measure (Torus 3)) (D.symbolLInf t)
    ((Lp.compMeasurePreservingₗᵢ ℂ (D.literalFlow (-t))
      (D.measurePreserving_literalFlow (-t))).toContinuousLinearMap B)
  filter_upwards [hmul, hcomp, hM] with x hx hcx hsx
  rw [transport, ContinuousLinearMap.comp_apply, hx, hcx, hsx]

/-- **The almost everywhere representative of the Cauchy transport**:
`(𝒯₀(t)B)(x) = DΦ_t(Φ_{-t} x) B(Φ_{-t} x)` for almost every `x`. -/
theorem transport_coe_ae {t : ℝ} (hmem : MemLp (D.symbol t) ∞ (volume : Measure (Torus 3)))
    (B : LiteralC3L2) :
    (D.transport t B : Torus 3 → C3) =ᵐ[volume]
      fun x ↦ D.symbol t x ((B : Torus 3 → C3) (D.literalFlow (-t) x)) :=
  D.transport_coe_ae_of_symbol t B (D.symbolLInf_coe_ae hmem)

/-- **The per-datum upper bound** `‖𝒯₀(t)B‖₂ ≤ C ‖B‖₂` (the bound after `eq:ideal-cauchy-formula`):
Hölder's estimate for the `L^∞` symbol, together with the isometry of the substitution. -/
theorem norm_transport_apply_le {C t : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : Torus 3, ‖D.symbol t x‖ ≤ C) (B : LiteralC3L2) :
    ‖D.transport t B‖ ≤ C * ‖B‖ := by
  have hholder := norm_operatorMulL2_apply_apply_le (volume : Measure (Torus 3))
    (D.symbolLInf t)
    ((Lp.compMeasurePreservingₗᵢ ℂ (D.literalFlow (-t))
      (D.measurePreserving_literalFlow (-t))).toContinuousLinearMap B)
  rw [norm_compMeasurePreservingCLM (D.measurePreserving_literalFlow (-t)) B] at hholder
  refine hholder.trans ?_
  gcongr
  exact D.norm_symbolLInf_le hC h

/-- **The identity at time zero**: `𝒯₀(0) = id`.  No hypothesis is needed. -/
theorem transport_zero : D.transport 0 = ContinuousLinearMap.id ℂ LiteralC3L2 := by
  refine ContinuousLinearMap.ext fun B ↦ ?_
  refine Lp.ext ?_
  have hrep := D.transport_coe_ae_of_symbol 0 B D.symbolLInf_zero_coe_ae
  filter_upwards [hrep] with x hx
  rw [hx]
  have hflow : D.literalFlow (-0) x = x := by
    rw [neg_zero]
    exact D.literalFlow_zero x
  rw [hflow]
  rfl

/-- The backward flow composes into the backward flow of the sum time. -/
theorem literalFlow_neg_add (s t : ℝ) (x : Torus 3) :
    D.literalFlow (-t) (D.literalFlow (-s) x) = D.literalFlow (-(s + t)) x := by
  rw [D.literalFlow_comp]
  have hts : -t + -s = -(s + t) := by ring
  rw [hts]

/-- **The group law** `𝒯₀(s + t) = 𝒯₀(s) 𝒯₀(t)` (proof of `cor:ideal-growth`), from the cocycle
identity `symbol_add` of the symbol and the flow law. -/
theorem transport_add {s t : ℝ} (hs : MemLp (D.symbol s) ∞ (volume : Measure (Torus 3)))
    (ht : MemLp (D.symbol t) ∞ (volume : Measure (Torus 3)))
    (hst : MemLp (D.symbol (s + t)) ∞ (volume : Measure (Torus 3))) :
    D.transport (s + t) = (D.transport s).comp (D.transport t) := by
  refine ContinuousLinearMap.ext fun B ↦ ?_
  refine Lp.ext ?_
  have hsum := D.transport_coe_ae hst B
  have houter := D.transport_coe_ae hs (D.transport t B)
  have hinner := (D.quasiMeasurePreserving_literalFlow (-s)).ae (D.transport_coe_ae ht B)
  filter_upwards [hsum, houter, hinner] with x hx hox hix
  rw [ContinuousLinearMap.comp_apply, hox, hix, hx, D.symbol_add s t x,
    D.literalFlow_neg_add s t x]
  rfl

/-- **The Cauchy formula in the shape of the `cauchy` clause of `IsIdealInductionGroup`**
(`FastDynamo/Dynamics/ParticleFlow.lean`, `eq:ideal-cauchy-formula`): for almost
every `a` and every coordinate `i`,

```
  (𝒯₀(t)B)(Φ_t a)ᵢ = ∑ⱼ (DΦ_t(a) e_j)ᵢ B(a)ⱼ .
```

The proof reads the almost everywhere representative at `Φ_t a`, which is legitimate because the
flow is quasi-measure-preserving. -/
theorem transport_cauchy {t : ℝ} (hmem : MemLp (D.symbol t) ∞ (volume : Measure (Torus 3)))
    (B : LiteralC3L2) :
    ∀ᵐ a : Torus 3, ∀ i : Fin 3,
      (D.transport t B : Torus 3 → C3) (D.literalFlow t a) i =
        ∑ j : Fin 3, ((D.flowFDeriv t a (EuclideanSpace.single j (1 : ℝ)) i : ℝ) : ℂ) *
          (B : Torus 3 → C3) a j := by
  have hae := (D.quasiMeasurePreserving_literalFlow t).ae (D.transport_coe_ae hmem B)
  filter_upwards [hae] with a ha
  intro i
  rw [ha, PeriodizedPlaneFlow.symbol, D.literalFlow_neg]
  exact D.flowFDerivC_apply t a _ i

/-- `𝒯₀(-t)` inverts `𝒯₀(t)` (proof of `cor:ideal-growth`), the per-datum form. -/
theorem transport_neg_transport {t : ℝ}
    (ht : MemLp (D.symbol t) ∞ (volume : Measure (Torus 3)))
    (hneg : MemLp (D.symbol (-t)) ∞ (volume : Measure (Torus 3))) (B : LiteralC3L2) :
    D.transport (-t) (D.transport t B) = B := by
  have hzero : -t + t = 0 := by ring
  have hgroup := D.transport_add hneg ht (by rw [hzero]; exact D.memLp_symbol_zero)
  rw [hzero, D.transport_zero] at hgroup
  have happ := congrArg (fun f : LiteralC3L2 →L[ℂ] LiteralC3L2 ↦ f B) hgroup
  exact happ.symm

/-- **The per-datum lower bound**: `‖B‖₂ = ‖𝒯₀(-t)𝒯₀(t)B‖₂ ≤ C ‖𝒯₀(t)B‖₂`. -/
theorem norm_le_mul_norm_transport {C t : ℝ} (hC : 0 ≤ C)
    (ht : MemLp (D.symbol t) ∞ (volume : Measure (Torus 3)))
    (hneg : MemLp (D.symbol (-t)) ∞ (volume : Measure (Torus 3)))
    (h : ∀ x : Torus 3, ‖D.symbol (-t) x‖ ≤ C) (B : LiteralC3L2) :
    ‖B‖ ≤ C * ‖D.transport t B‖ := by
  calc ‖B‖ = ‖D.transport (-t) (D.transport t B)‖ := by
        rw [D.transport_neg_transport ht hneg B]
    _ ≤ C * ‖D.transport t B‖ := D.norm_transport_apply_le hC h _

end PeriodizedPlaneFlowData

end

end FastDynamo
