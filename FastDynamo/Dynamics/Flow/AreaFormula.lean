/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Dynamics.ParticleFlow
public import FastDynamo.Analysis.LiteralTorusRepresentative
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The area formula for a self-map of the three-torus

The proof of `cor:ideal-growth` concludes from `det DΦ_t = 1` and the area formula that the
bi-Lipschitz map `Φ_t` preserves Lebesgue measure.  This module proves that step for a bijection `F`
of `T³` with an injective differentiable periodic lift `L : ℝ³ → ℝ³` whose Jacobian determinant has
absolute value `1` (`measurePreserving_of_isLiteralTorusLift`).

* `volume_image_of_abs_det_eq_one` — the area formula in `ℝ³`: `L` preserves the volume of
  measurable sets.
* `isAddFundamentalDomain_of_existsUnique` — a measurable set which contains exactly one lift of
  every point of `T³` is a fundamental domain of the lattice `literalLattice = ker (ℝ³ → T³)`.
* `volume_eq_volume_inter_unitIocBox` — the volume of a measurable set of `T³` is the volume of its
  preimage in the box `(0,1]³`, one such domain.

The image `L((0,1]³)` is a second fundamental domain, because `F` is a bijection, so the lattice
periodic set `π⁻¹(S)` has the same volume in both; the part of it in `L((0,1]³)` is the image under
`L` of the part of `π⁻¹(F⁻¹(S))` in `(0,1]³`.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open MeasureTheory Set

/-! ## The area formula in `ℝ³` -/

/-- **The area formula for a unit Jacobian**: an injective, everywhere differentiable self-map of
`ℝ³` whose Jacobian determinant has absolute value `1` preserves the volume of measurable sets. -/
theorem volume_image_of_abs_det_eq_one {L : R3 → R3} {L' : R3 → R3 →L[ℝ] R3}
    (hL : ∀ a : R3, HasFDerivAt L (L' a) a) (hinj : Function.Injective L)
    (hdet : ∀ a : R3, |(L' a).det| = 1) {s : Set R3} (hs : MeasurableSet s) :
    volume (L '' s) = volume s := by
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hs
    (fun a _ ↦ (hL a).hasFDerivWithinAt) hinj.injOn]
  simp only [hdet, ENNReal.ofReal_one]
  exact setLIntegral_one s

/-! ## Fundamental domains of the lattice -/

/-- The quotient map `ℝ³ → T³` as a homomorphism. -/
def literalTorusPointHom : R3 →+ Torus 3 where
  toFun := literalTorusPoint
  map_zero' := literalTorusPoint_zero
  map_add' := literalTorusPoint_add

/-- The lattice `ℤ³ ⊂ ℝ³`, as the kernel of the quotient map `ℝ³ → T³`. -/
def literalLattice : AddSubgroup R3 := literalTorusPointHom.ker

/-- A vector is in the lattice when the quotient map sends it to zero. -/
theorem mem_literalLattice {m : R3} : m ∈ literalLattice ↔ literalTorusPoint m = 0 := Iff.rfl

/-- The lattice is countable: its vectors have integer coordinates. -/
instance countable_literalLattice : Countable literalLattice := by
  have hint : ∀ (m : literalLattice) (j : Fin 3), ∃ k : ℤ, (m : R3) j = k := by
    intro m j
    have hj : (((m : R3) j : ℝ) : UnitAddCircle) = 0 := congrFun (mem_literalLattice.1 m.2) j
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 hj
    exact ⟨k, by simpa using hk.symm⟩
  choose k hk using hint
  refine Function.Injective.countable (f := k) fun m m' hmm' ↦ ?_
  refine Subtype.ext (PiLp.ext fun j ↦ ?_)
  rw [hk m j, hk m' j, hmm']

/-- **A measurable set containing exactly one lift of every point of `T³` is a fundamental domain of
the lattice.** -/
theorem isAddFundamentalDomain_of_existsUnique {s : Set R3} (hs : MeasurableSet s)
    (huniq : ∀ x : Torus 3, ∃! a : R3, a ∈ s ∧ literalTorusPoint a = x) :
    IsAddFundamentalDomain literalLattice s (volume : Measure R3) := by
  refine IsAddFundamentalDomain.mk' hs.nullMeasurableSet fun b ↦ ?_
  obtain ⟨a, ⟨has, hab⟩, ha⟩ := huniq (literalTorusPoint b)
  have hmem : a - b ∈ literalLattice := by
    rw [mem_literalLattice, sub_eq_add_neg, literalTorusPoint_add, literalTorusPoint_neg, hab,
      add_neg_cancel]
  refine ⟨⟨a - b, hmem⟩, ?_, fun m hm ↦ ?_⟩
  · show a - b + b ∈ s
    rwa [sub_add_cancel]
  · have hm' : (m : R3) + b ∈ s := hm
    have hproj : literalTorusPoint ((m : R3) + b) = literalTorusPoint b := by
      rw [literalTorusPoint_add, mem_literalLattice.1 m.2, zero_add]
    refine Subtype.ext ?_
    show (m : R3) = a - b
    rw [← ha _ ⟨hm', hproj⟩, add_sub_cancel_right]

/-- The box `(0,1]³`. -/
def unitIocBox : Set R3 := {a : R3 | ∀ j : Fin 3, a j ∈ Ioc (0 : ℝ) 1}

/-- The box `(0,1]³` is measurable. -/
theorem measurableSet_unitIocBox : MeasurableSet unitIocBox := by
  have : unitIocBox = ⋂ j : Fin 3, (fun a : R3 ↦ a j) ⁻¹' Ioc (0 : ℝ) 1 := by
    ext a
    simp [unitIocBox]
  rw [this]
  exact MeasurableSet.iInter fun j ↦
    (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous.measurable measurableSet_Ioc

/-- Every point of `T³` has exactly one lift in `(0,1]³`. -/
theorem existsUnique_mem_unitIocBox (x : Torus 3) :
    ∃! a : R3, a ∈ unitIocBox ∧ literalTorusPoint a = x := by
  refine ⟨literalIocRepresentative x, ⟨fun j ↦ ?_, literalTorusPoint_literalIocRepresentative x⟩,
    ?_⟩
  · simpa using literalIocRepresentative_mem_Ioc x j
  · rintro b ⟨hb, rfl⟩
    refine PiLp.ext fun j ↦ ?_
    have hbj : b j ∈ Ioc (0 : ℝ) (0 + 1) := by simpa using hb j
    have := (AddCircle.equivIoc (1 : ℝ) 0).apply_symm_apply ⟨b j, hbj⟩
    exact (congrArg Subtype.val this).symm

/-- The quotient map carries Lebesgue measure on `(0,1]³` to the volume of `T³`. -/
theorem measurePreserving_literalTorusPoint :
    MeasurePreserving literalTorusPoint ((volume : Measure R3).restrict unitIocBox)
      (volume : Measure (Torus 3)) := by
  have hcoord := measurePreserving_pi
    (fun _ : Fin 3 ↦ (volume : Measure ℝ).restrict (Ioc 0 (0 + 1)))
    (fun _ : Fin 3 ↦ (volume : Measure UnitAddCircle))
    fun _ ↦ AddCircle.measurePreserving_mk (1 : ℝ) 0
  rw [← Measure.restrict_pi_pi] at hcoord
  have hbox := (PiLp.volume_preserving_ofLp (Fin 3)).restrict_preimage
    (MeasurableSet.univ_pi fun _ : Fin 3 ↦
      (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) (0 + 1))))
  have hpre : (WithLp.ofLp : R3 → Fin 3 → ℝ) ⁻¹' (univ.pi fun _ : Fin 3 ↦ Ioc (0 : ℝ) (0 + 1)) =
      unitIocBox := by
    ext a
    simp [unitIocBox]
  rw [hpre] at hbox
  exact hcoord.comp hbox

/-- The volume of a measurable subset of `T³` is the volume of its preimage in `(0,1]³`. -/
theorem volume_eq_volume_inter_unitIocBox {S : Set (Torus 3)} (hS : MeasurableSet S) :
    volume S = volume (literalTorusPoint ⁻¹' S ∩ unitIocBox) := by
  have hmeas : Measurable literalTorusPoint := measurePreserving_literalTorusPoint.measurable
  rw [← measurePreserving_literalTorusPoint.measure_preimage hS.nullMeasurableSet,
    Measure.restrict_apply (hmeas hS)]

/-! ## Measure preservation on the torus -/

/-- **A bijection of `T³` whose periodic lift is injective and differentiable with Jacobian
determinant of absolute value `1` preserves the volume** (the last step of the proof of
`cor:ideal-growth` before the Cauchy formula: "Since `Φ_t` is bi-Lipschitz, the area formula shows
that it preserves Lebesgue measure"). -/
theorem measurePreserving_of_isLiteralTorusLift {F : Torus 3 → Torus 3} {L : R3 → R3}
    {L' : R3 → R3 →L[ℝ] R3} (hFmeas : Measurable F) (hF : Function.Bijective F)
    (hlift : IsLiteralTorusLift F L) (hinj : Function.Injective L)
    (hL : ∀ a : R3, HasFDerivAt L (L' a) a) (hdet : ∀ a : R3, |(L' a).det| = 1) :
    MeasurePreserving F (volume : Measure (Torus 3)) volume := by
  refine ⟨hFmeas, Measure.ext fun S hS ↦ ?_⟩
  have hπ : Measurable literalTorusPoint := measurePreserving_literalTorusPoint.measurable
  have hLmeas : Measurable L :=
    (continuous_iff_continuousAt.2 fun a ↦ (hL a).continuousAt).measurable
  have himage : MeasurableSet (L '' unitIocBox) :=
    measurable_image_of_fderivWithin measurableSet_unitIocBox
      (fun a _ ↦ (hL a).hasFDerivWithinAt) hinj.injOn
  -- the image of the box is a second fundamental domain
  have hdomain : IsAddFundamentalDomain literalLattice (L '' unitIocBox) (volume : Measure R3) := by
    refine isAddFundamentalDomain_of_existsUnique himage fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hF.surjective y
    obtain ⟨a, ⟨habox, hax⟩, ha⟩ := existsUnique_mem_unitIocBox x
    refine ⟨L a, ⟨mem_image_of_mem L habox, by rw [← hlift, hax]⟩, ?_⟩
    rintro _ ⟨⟨b, hb, rfl⟩, hbx⟩
    rw [ha b ⟨hb, hF.injective (by rw [hlift, hbx])⟩]
  have hperiodic : ∀ m : literalLattice, (fun a : R3 ↦ m +ᵥ a) ⁻¹' (literalTorusPoint ⁻¹' S) =
      literalTorusPoint ⁻¹' S := by
    intro m
    ext a
    show literalTorusPoint ((m : R3) + a) ∈ S ↔ literalTorusPoint a ∈ S
    rw [literalTorusPoint_add, mem_literalLattice.1 m.2, zero_add]
  have hset : L '' (literalTorusPoint ⁻¹' (F ⁻¹' S) ∩ unitIocBox) =
      literalTorusPoint ⁻¹' S ∩ L '' unitIocBox := by
    ext b
    constructor
    · rintro ⟨a, ⟨haS, habox⟩, rfl⟩
      refine ⟨?_, mem_image_of_mem L habox⟩
      show literalTorusPoint (L a) ∈ S
      rw [← hlift a]
      exact haS
    · rintro ⟨hbS, a, habox, rfl⟩
      refine ⟨a, ⟨?_, habox⟩, rfl⟩
      show F (literalTorusPoint a) ∈ S
      rw [hlift a]
      exact hbS
  rw [Measure.map_apply hFmeas hS, volume_eq_volume_inter_unitIocBox (hFmeas hS),
    volume_eq_volume_inter_unitIocBox hS,
    ← volume_image_of_abs_det_eq_one hL hinj hdet
      ((hπ (hFmeas hS)).inter measurableSet_unitIocBox), hset]
  exact hdomain.measure_set_eq (isAddFundamentalDomain_of_existsUnique measurableSet_unitIocBox
    existsUnique_mem_unitIocBox) (hπ hS) hperiodic

end

end FastDynamo
