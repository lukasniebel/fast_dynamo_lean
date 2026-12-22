/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Dynamics.HilleYosida.SectorialGeneration

/-!
# Relatively bounded perturbations of generators of analytic semigroups

Engel–Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Theorem III.2.10: if `A`
generates an analytic semigroup, there is `α > 0` such that `A + P`, with the domain of `A`,
generates an analytic semigroup for every `A`-bounded `P` with `A`-bound smaller than `α`; in
particular for every `P` that is infinitesimally `A`-bounded.

* `DomainOperator.addOp A P` is `A + P` on the domain of `A`.
* `DomainOperator.InfinitesimallyBounded A P`: for every `a > 0` there is `b` with
  `‖P d‖ ≤ a ‖A d‖ + b ‖ι d‖`.
* `SectorialResolvent.exists_addOp`: the resolvent estimate.  On the part `‖z - ω‖ ≥ r` of the
  sector `‖A R(z, A)‖` is bounded, so `‖P R(z, A)‖ ≤ 1/2` for `r` large and
  `R(z, A + P) = R(z, A) (1 - P R(z, A))⁻¹` by the Neumann series; moving the vertex to the right
  puts the translated sector into this region.
* `SectorialResolvent.exists_addOp_of_infinitesimallyBounded`: so `A + P` is sectorial, of the same
  angle, for every infinitesimally `A`-bounded `P`.
* `SectorialResolvent.exists_analyticSemigroup_addOp`: `A + P` generates an analytic semigroup of
  the same angle, for a densely defined sectorial `A` and an infinitesimally `A`-bounded `P`.
-/

@[expose] public section

namespace FastDynamo

open Filter Topology

universe u v

variable {X : Type u} {D : Type v}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup D] [NormedSpace ℂ D]

namespace DomainOperator

/-- The sum `A + P` on the domain of `A`. -/
def addOp (A : DomainOperator X D) (P : D →L[ℂ] X) : DomainOperator X D where
  embedding := A.embedding
  embedding_injective := A.embedding_injective
  op := A.op + P

/-- The operator `P`, defined on the domain of `A`, is **infinitesimally `A`-bounded**: for every
`a > 0` there is `b ≥ 0` with `‖P d‖ ≤ a ‖A d‖ + b ‖ι d‖` on the domain, that is, `P` is
`A`-bounded with `A`-bound `0` (Engel–Nagel, Definition III.2.1). -/
def InfinitesimallyBounded (A : DomainOperator X D) (P : D →L[ℂ] X) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ b : ℝ, 0 ≤ b ∧ ∀ d : D, ‖P d‖ ≤ a * ‖A.op d‖ + b * ‖A.embedding d‖

end DomainOperator

/-- The obtuse sector is stable under translation by nonnegative reals. -/
theorem add_ofReal_mem_obtuseSector {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2) {μ : ℂ}
    (hμ : μ ∈ obtuseSector δ) {s : ℝ} (hs : 0 ≤ s) : μ + s ∈ obtuseSector δ := by
  have hsin := sin_pos_of_angle hδ0 hδ
  have hsin1 : Real.sin δ ≤ 1 := Real.sin_le_one δ
  have hre : -(Real.sin δ * ‖μ‖) < μ.re := hμ
  have htri : ‖μ‖ ≤ ‖μ + s‖ + s := by
    have h := norm_sub_le (μ + s) s
    rwa [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs] at h
  show -(Real.sin δ * ‖μ + s‖) < (μ + s).re
  rw [Complex.add_re, Complex.ofReal_re]
  nlinarith [mul_le_mul_of_nonneg_left htri hsin.le]

namespace SectorialResolvent

variable {A : DomainOperator X D} {ω δ M : ℝ} (h : SectorialResolvent A ω δ M)
  (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2)

include h hδ0 hδ

/-- **Perturbation of sectorial operators** (the resolvent estimate of Engel–Nagel, Theorem
III.2.10).  Let `A` be sectorial and let `P` satisfy `‖P d‖ ≤ a ‖A d‖ + b ‖ι d‖` on the domain of
`A`, with `a ≤ (4 (M + |ω| M + 1))⁻¹`.  Then `A + P` is sectorial of the same angle, with a vertex
further to the right. -/
theorem exists_addOp [CompleteSpace X] {P : D →L[ℂ] X} {a b : ℝ} (ha0 : 0 ≤ a)
    (ha : a * (4 * (M + |ω| * M + 1)) ≤ 1) (hb : 0 ≤ b)
    (hP : ∀ d : D, ‖P d‖ ≤ a * ‖A.op d‖ + b * ‖A.embedding d‖) :
    ∃ ω' : ℝ, Nonempty (SectorialResolvent (A.addOp P) ω' δ (2 * M / Real.cos δ)) := by
  have hM := h.const_nonneg hδ0 hδ
  have hcos := cos_pos_of_angle hδ0 hδ
  set r : ℝ := 4 * b * M + 1 with hr
  have hr1 : 1 ≤ r := by
    have : 0 ≤ 4 * b * M := by positivity
    linarith
  have hr0 : 0 < r := by linarith
  set ω' : ℝ := ω + r / Real.cos δ with hω'
  -- the translated sector with vertex `ω'` lies in the far part of the sector with vertex `ω`
  have hgeo : ∀ z : ℂ, z - ω' ∈ obtuseSector δ → z - ω ∈ obtuseSector δ ∧ r ≤ ‖z - ω‖ ∧
      Real.cos δ * ‖z - ω'‖ ≤ ‖z - ω‖ := by
    intro z hz
    have hs : 0 ≤ r / Real.cos δ := by positivity
    have he : z - ω = (z - ω') + ((r / Real.cos δ : ℝ) : ℂ) := by
      rw [hω']
      push_cast
      ring
    obtain ⟨h1, h2⟩ := cos_mul_le_norm_add hδ0 hδ hz hs
    rw [he]
    refine ⟨add_ofReal_mem_obtuseSector hδ0 hδ hz hs, ?_, h1⟩
    rwa [mul_div_cancel₀ _ hcos.ne'] at h2
  -- `‖P R(z, A)‖ ≤ 1/2` there
  have hT : ∀ z : ℂ, z - ω' ∈ obtuseSector δ → ‖P.comp (h.resolvent.inv z)‖ ≤ 1 / 2 := by
    intro z hz
    obtain ⟨hmem, hzr, -⟩ := hgeo z hz
    set R := h.resolvent.stateResolvent z with hRdef
    have hRb : ‖z - ω‖ * ‖R‖ ≤ M := h.norm_le z hmem
    have hR1 : ‖R‖ ≤ M := by
      refine le_trans ?_ hRb
      exact le_mul_of_one_le_left (norm_nonneg _) (hr1.trans hzr)
    have hRr : r * ‖R‖ ≤ M := (mul_le_mul_of_nonneg_right hzr (norm_nonneg _)).trans hRb
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have hop : A.op (h.resolvent.inv z x) = z • R x - x := by
      have := DFunLike.congr_fun (op_comp_inv h.resolvent hmem) x
      simpa using this
    have hopn : ‖A.op (h.resolvent.inv z x)‖ ≤ (M + |ω| * M + 1) * ‖x‖ := by
      have he : A.op (h.resolvent.inv z x) = (z - ω) • R x + (ω : ℂ) • R x - x := by
        rw [hop]
        module
      rw [he]
      have e1 : ‖(z - ω) • R x‖ ≤ M * ‖x‖ := by
        rw [norm_smul]
        calc ‖z - ω‖ * ‖R x‖ ≤ ‖z - ω‖ * (‖R‖ * ‖x‖) :=
              mul_le_mul_of_nonneg_left (R.le_opNorm x) (norm_nonneg _)
          _ = ‖z - ω‖ * ‖R‖ * ‖x‖ := by ring
          _ ≤ M * ‖x‖ := mul_le_mul_of_nonneg_right hRb (norm_nonneg _)
      have e2 : ‖(ω : ℂ) • R x‖ ≤ |ω| * M * ‖x‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left (R.le_of_opNorm_le hR1 x) (abs_nonneg _)
      calc _ ≤ ‖(z - ω) • R x‖ + ‖(ω : ℂ) • R x‖ + ‖x‖ :=
            (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        _ ≤ (M + |ω| * M + 1) * ‖x‖ := by linarith
    have hemb : b * ‖A.embedding (h.resolvent.inv z x)‖ ≤ 1 / 4 * ‖x‖ := by
      have e1 : ‖A.embedding (h.resolvent.inv z x)‖ ≤ ‖R‖ * ‖x‖ := R.le_opNorm x
      have e2 : 4 * (b * ‖R‖) ≤ 1 := by
        have e3 : r * (4 * (b * ‖R‖)) ≤ r * 1 := by
          have : r * (4 * (b * ‖R‖)) = 4 * b * (r * ‖R‖) := by ring
          rw [this]
          have := mul_le_mul_of_nonneg_left hRr (show 0 ≤ 4 * b by positivity)
          linarith
        exact le_of_mul_le_mul_left e3 hr0
      calc b * ‖A.embedding (h.resolvent.inv z x)‖ ≤ b * (‖R‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left e1 hb
        _ = 1 / 4 * (4 * (b * ‖R‖)) * ‖x‖ := by ring
        _ ≤ 1 / 4 * 1 * ‖x‖ := by gcongr
        _ = 1 / 4 * ‖x‖ := by ring
    have hop' : a * ‖A.op (h.resolvent.inv z x)‖ ≤ 1 / 4 * ‖x‖ := by
      have e1 := mul_le_mul_of_nonneg_left hopn ha0
      have e2 := mul_le_mul_of_nonneg_right ha (norm_nonneg x)
      linarith
    calc ‖(P.comp (h.resolvent.inv z)) x‖
        ≤ a * ‖A.op (h.resolvent.inv z x)‖ + b * ‖A.embedding (h.resolvent.inv z x)‖ := hP _
      _ ≤ 1 / 2 * ‖x‖ := by linarith
  -- the Neumann series
  set T : ℂ → X →L[ℂ] X := fun z ↦ P.comp (h.resolvent.inv z) with hTdef
  have hunit : ∀ z : ℂ, z - ω' ∈ obtuseSector δ → IsUnit (1 - T z) := fun z hz ↦
    isUnit_one_sub_of_norm_lt_one ((hT z hz).trans_lt (by norm_num))
  set N : ℂ → X →L[ℂ] X := fun z ↦ Ring.inverse (1 - T z) with hN
  have hNl : ∀ z : ℂ, z - ω' ∈ obtuseSector δ → N z * (1 - T z) = 1 := fun z hz ↦
    Ring.inverse_mul_cancel _ (hunit z hz)
  have hNr : ∀ z : ℂ, z - ω' ∈ obtuseSector δ → (1 - T z) * N z = 1 := fun z hz ↦
    Ring.mul_inverse_cancel _ (hunit z hz)
  have hNn : ∀ z : ℂ, z - ω' ∈ obtuseSector δ → ‖N z‖ ≤ 2 := by
    intro z hz
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have e1 : N z x = x + T z (N z x) := by
      have := DFunLike.congr_fun (hNr z hz) x
      have h2 : N z x - T z (N z x) = x := this
      exact sub_eq_iff_eq_add.1 h2
    have e2 := (T z).le_of_opNorm_le (hT z hz) (N z x)
    have e3 := norm_add_le x (T z (N z x))
    rw [← e1] at e3
    linarith
  have hpencil : ∀ z, (A.addOp P).pencil z = A.pencil z - P := by
    intro z
    show z • A.embedding - (A.op + P) = z • A.embedding - A.op - P
    abel
  refine ⟨ω', ⟨⟨fun z ↦ (h.resolvent.inv z).comp (N z), fun z hz ↦ ?_, fun z hz ↦ ?_, ?_⟩,
    fun z hz ↦ ?_⟩⟩
  · -- left inverse
    have hmem := (hgeo z hz).1
    have e1 : (A.addOp P).pencil z = (1 - T z).comp (A.pencil z) := by
      have e2 := h.resolvent.left_inv z hmem
      ext d
      have e3 : h.resolvent.inv z (A.pencil z d) = d := DFunLike.congr_fun e2 d
      show ((A.addOp P).pencil z) d = A.pencil z d - P (h.resolvent.inv z (A.pencil z d))
      rw [e3, hpencil]
      rfl
    have e4 : (N z).comp (1 - T z) = ContinuousLinearMap.id ℂ X := hNl z hz
    rw [e1, ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (N z), e4,
      ContinuousLinearMap.id_comp]
    exact h.resolvent.left_inv z hmem
  · -- right inverse
    have hmem := (hgeo z hz).1
    have e1 : ((A.addOp P).pencil z).comp (h.resolvent.inv z) = 1 - T z := by
      rw [hpencil, ContinuousLinearMap.sub_comp, h.resolvent.right_inv z hmem]
      rfl
    rw [← ContinuousLinearMap.comp_assoc, e1]
    exact hNr z hz
  · -- continuity
    have hsub : {z : ℂ | z - ω' ∈ obtuseSector δ} ⊆ {z : ℂ | z - ω ∈ obtuseSector δ} :=
      fun z hz ↦ (hgeo z hz).1
    have hc := h.resolvent.continuousOn.mono hsub
    have hTc : ContinuousOn (fun z ↦ 1 - T z) {z : ℂ | z - ω' ∈ obtuseSector δ} :=
      continuousOn_const.sub (continuousOn_const.clm_comp hc)
    refine hc.clm_comp fun z hz ↦ ?_
    obtain ⟨y, hy⟩ := hunit z hz
    have hinv : ContinuousAt Ring.inverse (1 - T z) := by
      rw [← hy]
      exact NormedRing.inverse_continuousAt y
    exact ContinuousAt.comp_continuousWithinAt (f := fun z ↦ 1 - T z) hinv (hTc z hz)
  · -- the resolvent bound
    obtain ⟨hmem, -, hle⟩ := hgeo z hz
    have e1 : ‖A.embedding.comp ((h.resolvent.inv z).comp (N z))‖ ≤
        ‖h.resolvent.stateResolvent z‖ * 2 := by
      rw [← ContinuousLinearMap.comp_assoc]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (hNn z hz) (norm_nonneg _))
    have e2 := h.norm_le z hmem
    show ‖z - ω'‖ * ‖A.embedding.comp ((h.resolvent.inv z).comp (N z))‖ ≤ _
    rw [le_div_iff₀ hcos]
    calc ‖z - ω'‖ * ‖A.embedding.comp ((h.resolvent.inv z).comp (N z))‖ * Real.cos δ
        ≤ ‖z - ω'‖ * (‖h.resolvent.stateResolvent z‖ * 2) * Real.cos δ := by gcongr
      _ = Real.cos δ * ‖z - ω'‖ * ‖h.resolvent.stateResolvent z‖ * 2 := by ring
      _ ≤ ‖z - ω‖ * ‖h.resolvent.stateResolvent z‖ * 2 := by gcongr
      _ ≤ 2 * M := by linarith

/-- An infinitesimally `A`-bounded perturbation of a sectorial operator `A` is sectorial of the same
angle. -/
theorem exists_addOp_of_infinitesimallyBounded [CompleteSpace X] {P : D →L[ℂ] X}
    (hP : A.InfinitesimallyBounded P) :
    ∃ ω' : ℝ, Nonempty (SectorialResolvent (A.addOp P) ω' δ (2 * M / Real.cos δ)) := by
  have hM := h.const_nonneg hδ0 hδ
  have hpos : 0 < 4 * (M + |ω| * M + 1) := by positivity
  obtain ⟨b, hb, hPb⟩ := hP (4 * (M + |ω| * M + 1))⁻¹ (inv_pos.2 hpos)
  exact h.exists_addOp hδ0 hδ (inv_pos.2 hpos).le (inv_mul_cancel₀ hpos.ne').le hb hPb

/-- **Perturbation of generators of analytic semigroups** (Engel–Nagel, Theorem III.2.10, for
`A`-bound `0`).  If `A` is a densely defined sectorial operator of angle `δ` on a complex Banach
space and `P` is infinitesimally `A`-bounded, then `A + P`, with the domain of `A`, is sectorial of
angle `δ` and generates an analytic semigroup of angle `δ`. -/
theorem exists_analyticSemigroup_addOp [CompleteSpace X] (hdense : DenseRange A.embedding)
    {P : D →L[ℂ] X} (hP : A.InfinitesimallyBounded P) :
    ∃ S : StronglyContinuousSemigroup X,
      S.generator = (A.addOp P).toLinearPMap ∧ IsAnalyticSemigroup S δ := by
  obtain ⟨ω', ⟨h'⟩⟩ := h.exists_addOp_of_infinitesimallyBounded hδ0 hδ hP
  exact ⟨h'.semigroup hδ0 hδ hdense, h'.generator_semigroup hδ0 hδ hdense,
    h'.isAnalyticSemigroup_semigroup hδ0 hδ hdense⟩

end SectorialResolvent

end FastDynamo
