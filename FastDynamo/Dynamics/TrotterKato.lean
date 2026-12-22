/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Dynamics.SemigroupResolvent

/-!
# The first Trotter–Kato approximation theorem

Engel–Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Theorem III.4.8.  Let
`T_i` and `S` be `C₀`-semigroups on a Banach space with generators `A_i` and `A` and with the
common bound `‖T_i(t)‖, ‖S(t)‖ ≤ M e^{wt}`, and let `D` be a core of `A`.  Consider

* (a) `D ⊆ D(A_i)` for all `i`, and `A_i x → A x` for `x ∈ D`;
* (b) for every `x ∈ D` there are `x_i ∈ D(A_i)` with `x_i → x` and `A_i x_i → A x`;
* (c) `R(λ, A_i) x → R(λ, A) x` for all `x`, for a `λ > w`;
* (d) `T_i(t) x → S(t) x` for all `x`, uniformly for `t` in bounded intervals.

This module proves (a) ⇒ (b) ⇒ (c) ⇒ (d), for families indexed by an arbitrary filter.

* `LinearPMap.IsCore`: a core of a partially defined operator (Engel–Nagel, Definition II.1.6).
* `tendsto_resolvent_of_isCore`: (b) ⇒ (c).  The space `(λ - A) D` is dense because `D` is a core,
  on it the resolvents converge, and the resolvents are uniformly bounded.
* `tendstoUniformlyOn_of_tendsto_resolvent`: (c) ⇒ (d).  On the range of `R(λ, A)²` the difference
  of the semigroups is controlled by `(R(λ, A) - R(λ, A_i)) S(s) y`, uniformly small for `s` in a
  bounded interval because the orbit is compact; this range is dense and the semigroups are
  uniformly bounded.
* `tendstoUniformlyOn_of_isCore`: (b) ⇒ (d), and `tendstoUniformlyOn_of_tendsto_generator`:
  (a) ⇒ (d).
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open Filter Set Topology

universe u v

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A subspace `D` of the domain of `A` is a core of `A` when it is dense in the domain for the
graph norm (Engel–Nagel, Definition II.1.6). -/
structure LinearPMap.IsCore (A : X →ₗ.[ℂ] X) (D : Submodule ℂ X) : Prop where
  /-- A core is contained in the domain. -/
  le_domain : D ≤ A.domain
  /-- Every element of the domain is a graph-norm limit of elements of the core. -/
  exists_near : ∀ (x : A.domain) (η : ℝ), 0 < η →
    ∃ y : A.domain, (y : X) ∈ D ∧ ‖(y : X) - x‖ < η ∧ ‖A y - A x‖ < η

/-- A family of bounded operators which is uniformly bounded and converges pointwise on a dense
set to a bounded operator converges pointwise. -/
theorem tendsto_apply_of_dense {ι : Type v} {l : Filter ι} {B : ι → X →L[ℂ] X} {B₀ : X →L[ℂ] X}
    {K : ℝ} (hB : ∀ i, ‖B i‖ ≤ K) {s : Set X} (hs : Dense s)
    (h : ∀ x ∈ s, Tendsto (fun i ↦ B i x) l (𝓝 (B₀ x))) (x : X) :
    Tendsto (fun i ↦ B i x) l (𝓝 (B₀ x)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  set C := |K| + ‖B₀‖ + 1
  have hC : 0 < C := by positivity
  obtain ⟨y, hy, hxy⟩ := hs.exists_dist_lt x (show 0 < η / (2 * C) by positivity)
  rw [dist_eq_norm] at hxy
  filter_upwards [Metric.tendsto_nhds.1 (h y hy) (η / 2) (half_pos hη)] with i hi
  rw [dist_eq_norm] at hi ⊢
  have hsplit : B i x - B₀ x = B i (x - y) + (B i y - B₀ y) - B₀ (x - y) := by
    rw [map_sub, map_sub]
    abel
  have h1 := (B i).le_of_opNorm_le ((hB i).trans (le_abs_self K)) (x - y)
  have h2 := B₀.le_opNorm (x - y)
  have h3 : (|K| + ‖B₀‖) * ‖x - y‖ < η / 2 := by
    calc (|K| + ‖B₀‖) * ‖x - y‖ ≤ C * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (by simp [C]) (norm_nonneg _)
      _ < C * (η / (2 * C)) := mul_lt_mul_of_pos_left hxy hC
      _ = η / 2 := by field_simp
  rw [hsplit]
  calc ‖B i (x - y) + (B i y - B₀ y) - B₀ (x - y)‖
      ≤ ‖B i (x - y)‖ + ‖B i y - B₀ y‖ + ‖B₀ (x - y)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < η := by linarith

/-- A family of bounded operators which is uniformly bounded and converges pointwise to zero
converges to zero uniformly on compact sets. -/
theorem eventually_norm_apply_lt_of_isCompact {ι : Type v} {l : Filter ι} {B : ι → X →L[ℂ] X}
    {K : ℝ} (hB : ∀ i, ‖B i‖ ≤ K) (h : ∀ x, Tendsto (fun i ↦ B i x) l (𝓝 0)) {s : Set X}
    (hs : IsCompact s) {η : ℝ} (hη : 0 < η) : ∀ᶠ i in l, ∀ x ∈ s, ‖B i x‖ < η := by
  set r := η / (2 * (|K| + 1))
  have hr : 0 < r := by positivity
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact hs hr
  have hev : ∀ᶠ i in l, ∀ y ∈ t, ‖B i y‖ < η / 2 := by
    refine (eventually_all_finite ht).2 fun y _ ↦ ?_
    simpa using Metric.tendsto_nhds.1 (h y) (η / 2) (half_pos hη)
  filter_upwards [hev] with i hi x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
  rw [Metric.mem_ball, dist_eq_norm] at hxy
  have h1 := (B i).le_of_opNorm_le ((hB i).trans (le_abs_self K)) (x - y)
  have h2 : |K| * ‖x - y‖ ≤ η / 2 := by
    calc |K| * ‖x - y‖ ≤ (|K| + 1) * r :=
          mul_le_mul (by linarith) hxy.le (norm_nonneg _) (by positivity)
      _ = η / 2 := by simp only [r]; field_simp
  calc ‖B i x‖ = ‖B i (x - y) + B i y‖ := by rw [← map_add, sub_add_cancel]
    _ ≤ ‖B i (x - y)‖ + ‖B i y‖ := norm_add_le _ _
    _ < η := by linarith [hi y hy]

namespace StronglyContinuousSemigroup

variable {S : StronglyContinuousSemigroup X}

/-- If `D` is a core of the generator `A` of a semigroup and `A` has a resolvent at `z`, then
`(z - A) D` is dense. -/
theorem dense_sub_image_of_isCore {D : Submodule ℂ X} (hD : LinearPMap.IsCore S.generator D)
    {z : ℂ} {R : X →L[ℂ] X} (hR : LinearPMap.IsResolvent S.generator z R) :
    Dense {x : X | ∃ y : S.generator.domain, (y : X) ∈ D ∧ z • (y : X) - S.generator y = x} := by
  intro x
  rw [Metric.mem_closure_iff]
  intro η hη
  obtain ⟨hmem, hx⟩ := hR.1 x
  have hz : 0 < ‖z‖ + 1 := by positivity
  obtain ⟨y, hyD, h1, h2⟩ := hD.exists_near ⟨R x, hmem⟩ (η / (‖z‖ + 1)) (by positivity)
  refine ⟨_, ⟨y, hyD, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hsplit : z • (y : X) - S.generator y - x =
      z • ((y : X) - R x) - (S.generator y - S.generator ⟨R x, hmem⟩) := by
    nth_rewrite 1 [← hx]
    rw [smul_sub]
    abel
  rw [hsplit]
  calc ‖z • ((y : X) - R x) - (S.generator y - S.generator ⟨R x, hmem⟩)‖
      ≤ ‖z‖ * ‖(y : X) - R x‖ + ‖S.generator y - S.generator ⟨R x, hmem⟩‖ :=
        (norm_sub_le _ _).trans_eq (by rw [norm_smul])
    _ < ‖z‖ * (η / (‖z‖ + 1)) + η / (‖z‖ + 1) :=
        add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h1.le (norm_nonneg _)) h2
    _ = η := by field_simp

variable {ι : Type v} {l : Filter ι} {T : ι → StronglyContinuousSemigroup X}

/-- **Trotter–Kato, (b) ⇒ (c)** (Engel–Nagel, Theorem III.4.8).  If `D` is a core of the generator
`A` of `S`, every `x ∈ D` is the limit of `x_i ∈ D(A_i)` with `A_i x_i → A x`, and the resolvents
`R(z, A_i)` are uniformly bounded, then `R(z, A_i) → R(z, A)` strongly. -/
theorem tendsto_resolvent_of_isCore {D : Submodule ℂ X} (hD : LinearPMap.IsCore S.generator D)
    (happrox : ∀ x : S.generator.domain, (x : X) ∈ D → ∃ y : ∀ i, (T i).generator.domain,
      Tendsto (fun i ↦ (y i : X)) l (𝓝 x) ∧
        Tendsto (fun i ↦ (T i).generator (y i)) l (𝓝 (S.generator x)))
    {z : ℂ} {R : X →L[ℂ] X} (hR : LinearPMap.IsResolvent S.generator z R) {Q : ι → X →L[ℂ] X}
    (hQ : ∀ i, LinearPMap.IsResolvent (T i).generator z (Q i)) {K : ℝ} (hK : ∀ i, ‖Q i‖ ≤ K)
    (x : X) : Tendsto (fun i ↦ Q i x) l (𝓝 (R x)) := by
  refine tendsto_apply_of_dense hK (dense_sub_image_of_isCore hD hR) ?_ x
  rintro _ ⟨x, hxD, rfl⟩
  obtain ⟨y, hy, hAy⟩ := happrox x hxD
  rw [hR.2 x]
  -- `R(z, A_i) (z - A) x = R(z, A_i) ((z - A) x - (z - A_i) x_i) + x_i`
  have h1 : Tendsto (fun i ↦ (z • (x : X) - S.generator x) -
      (z • (y i : X) - (T i).generator (y i))) l (𝓝 0) := by
    have h := (tendsto_const_nhds (x := z • (x : X) - S.generator x)).sub
      ((hy.const_smul z).sub hAy)
    rwa [sub_self] at h
  have h2 := tendsto_apply_of_norm_le (Eventually.of_forall hK)
    (v₀ := 0) (y₀ := 0) (by simpa using tendsto_const_nhds) h1
  refine (by simpa using h2.add hy : Tendsto (fun i ↦ Q i ((z • (x : X) - S.generator x) -
      (z • (y i : X) - (T i).generator (y i))) + (y i : X)) l (𝓝 (x : X))).congr fun i ↦ ?_
  rw [map_sub, (hQ i).2 (y i), sub_add_cancel]

/-- The estimate behind (c) ⇒ (d).  Let `R` and `Q` be resolvents at `z` of the generators of `S`
and `T`.  If `‖T(r)‖ ≤ K` and `‖(R - Q) S(r) y‖ ≤ η` for `r ≤ t`, then
`‖Q S(t) R y - T(t) Q R y‖ ≤ K η t`, because `s ↦ T(t - s) Q S(s) R y` has right derivative
`T(t - s) (R - Q) S(s) y`. -/
theorem norm_resolvent_apply_sub_le [CompleteSpace X] {T : StronglyContinuousSemigroup X} {z : ℂ}
    {R Q : X →L[ℂ] X} (hR : LinearPMap.IsResolvent S.generator z R)
    (hQ : LinearPMap.IsResolvent T.generator z Q) {t : NNReal} {K η : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ r ≤ t, ‖T r‖ ≤ K) (y : X) (hη : ∀ r ≤ t, ‖(R - Q) (S r y)‖ ≤ η) :
    ‖Q (S t (R y)) - T t (Q (R y))‖ ≤ K * η * t := by
  obtain ⟨hmem, hy⟩ := hR.1 y
  set b : ℝ → X := fun s ↦ Q (S (Real.toNNReal s) (R y))
  have hb : Continuous b :=
    Q.continuous.comp ((S.orbit_continuous (R y)).comp continuous_real_toNNReal)
  have hderiv : ∀ r ∈ Ico (0 : ℝ) t, HasDerivWithinAt
      (fun q : ℝ ↦ T (Real.toNNReal (t - q)) (b q))
      (T (Real.toNNReal (t - r)) ((R - Q) (S (Real.toNNReal r) y))) (Ici r) r := by
    intro r hr
    obtain ⟨hbr, hG⟩ := hQ.1 (S (Real.toNNReal r) (R y))
    have hb' : HasDerivWithinAt b (Q (S (Real.toNNReal r) (S.generator ⟨R y, hmem⟩))) (Ici r) r :=
      (Q.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt r
        ((S.hasDerivWithinAt_apply ⟨R y, hmem⟩ hr.1).mono (Ici_subset_Ici.2 hr.1))
    have h := T.hasDerivWithinAt_apply_sub hr hbr hb'
    have e1 : S.generator ⟨R y, hmem⟩ = z • R y - y := by
      rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', hy]
    have e2 : T.generator ⟨b r, hbr⟩ = z • b r - S (Real.toNNReal r) (R y) := by
      rw [← hG]
      simp only [b]
      abel
    rw [e1, e2] at h
    convert h using 2
    rw [sub_apply, S.apply_resolvent hR, map_sub, map_smul, map_sub, map_smul]
    simp only [b]
    abel
  have hmv := norm_image_sub_le_of_norm_deriv_right_le_segment
    (T.continuousOn_apply_sub hb t) hderiv (C := K * η) (fun r hr ↦ ?_) t ⟨t.2, le_rfl⟩
  · simpa only [b, sub_self, sub_zero, Real.toNNReal_zero, Real.toNNReal_coe, T.apply_zero,
      S.apply_zero] using hmv
  · have hrt : Real.toNNReal r ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2.le
    have hrt' : Real.toNNReal (t - r) ≤ t :=
      Real.toNNReal_le_iff_le_coe.2 (by linarith [hr.1])
    exact ((T _).le_of_opNorm_le (hK _ hrt') _).trans
      (mul_le_mul_of_nonneg_left (hη _ hrt) hK0)

/-- **Trotter–Kato, (c) ⇒ (d)** (Engel–Nagel, Theorem III.4.8).  If the semigroups `T_i` and `S`
satisfy `‖T_i(t)‖, ‖S(t)‖ ≤ M e^{wt}` and the resolvents of the generators at a point `z` are
uniformly bounded and converge strongly, then `T_i(t) x → S(t) x` for every `x`, uniformly for `t`
in bounded intervals. -/
theorem tendstoUniformlyOn_of_tendsto_resolvent [CompleteSpace X] {M w : ℝ}
    (hT : ∀ i (t : NNReal), ‖T i t‖ ≤ M * Real.exp (w * t))
    (hS : ∀ t : NNReal, ‖S t‖ ≤ M * Real.exp (w * t)) {z : ℂ} {R : X →L[ℂ] X}
    (hR : LinearPMap.IsResolvent S.generator z R) {Q : ι → X →L[ℂ] X}
    (hQ : ∀ i, LinearPMap.IsResolvent (T i).generator z (Q i)) {K : ℝ} (hK : ∀ i, ‖Q i‖ ≤ K)
    (hlim : ∀ x, Tendsto (fun i ↦ Q i x) l (𝓝 (R x))) (x : X) (τ : NNReal) :
    TendstoUniformlyOn (fun i t ↦ T i t x) (fun t ↦ S t x) l (Iic τ) := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg _).trans (hS 0)
  set C := M * Real.exp (|w| * τ)
  have hC0 : 0 ≤ C := by positivity
  have hCb : ∀ t : NNReal, t ≤ τ → M * Real.exp (w * t) ≤ C := fun t ht ↦
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right (le_abs_self w)
      t.2).trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) (abs_nonneg w)))) hM
  -- the differences of the resolvents, uniformly small on orbits
  have hdiff : ∀ i, ‖R - Q i‖ ≤ ‖R‖ + K := fun i ↦
    (norm_sub_le _ _).trans (add_le_add_right (hK i) _)
  have hdiff0 : ∀ x, Tendsto (fun i ↦ (R - Q i) x) l (𝓝 0) := fun x ↦ by
    simpa using (tendsto_const_nhds (x := R x)).sub (hlim x)
  have horbit : ∀ (y : X) {η : ℝ}, 0 < η →
      ∀ᶠ i in l, ∀ t ≤ τ, ‖(R - Q i) (S t y)‖ < η := fun y η hη ↦ by
    filter_upwards [eventually_norm_apply_lt_of_isCompact hdiff hdiff0
      ((isCompact_Icc (a := (0 : NNReal)) (b := τ)).image (S.orbit_continuous y)) hη]
      with i hi t ht
    exact hi _ (mem_image_of_mem _ ⟨zero_le, ht⟩)
  -- convergence on the range of `R ∘ R`
  have hrange : ∀ y : X, ∀ η : ℝ, 0 < η →
      ∀ᶠ i in l, ∀ t ≤ τ, ‖S t (R (R y)) - T i t (R (R y))‖ < η := by
    intro y η hη
    set ρ := η / (2 + C + C * τ)
    have hden : 0 < 2 + C + C * τ := by positivity
    have hρ : 0 < ρ := by positivity
    filter_upwards [horbit (R y) hρ, horbit y hρ, (hdiff0 (R y)).eventually
      (Metric.ball_mem_nhds 0 hρ)] with i h1 h2 h3 t ht
    rw [dist_zero_right] at h3
    have hTC : ∀ r ≤ t, ‖T i r‖ ≤ C := fun r hr ↦ (hT i r).trans (hCb r (hr.trans ht))
    have h4 := norm_resolvent_apply_sub_le hR (hQ i) hC0 hTC y
      (fun r hr ↦ (h2 r (hr.trans ht)).le)
    have hsplit : S t (R (R y)) - T i t (R (R y)) = (R - Q i) (S t (R y)) +
        (Q i (S t (R y)) - T i t (Q i (R y))) - T i t ((R - Q i) (R y)) := by
      simp only [sub_apply, map_sub, S.apply_resolvent hR]
      abel
    have h5 := (T i t).le_of_opNorm_le (hTC t le_rfl) ((R - Q i) (R y))
    have ht' : (t : ℝ) ≤ τ := NNReal.coe_le_coe.2 ht
    rw [hsplit]
    calc _ ≤ ‖(R - Q i) (S t (R y))‖ + ‖Q i (S t (R y)) - T i t (Q i (R y))‖ +
          ‖T i t ((R - Q i) (R y))‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ < ρ + (ρ + C * ρ * τ) + C * ρ := by
          have h6 : C * ρ * t ≤ C * ρ * τ := mul_le_mul_of_nonneg_left ht' (by positivity)
          have h7 : C * ‖(R - Q i) (R y)‖ ≤ C * ρ := mul_le_mul_of_nonneg_left h3.le hC0
          linarith [h1 t ht]
      _ = η := by
          simp only [ρ]
          field_simp
          ring
  -- the range of `R ∘ R` is dense
  have hdR : DenseRange R := by
    refine S.dense_generator_domain.mono fun x hx ↦ ⟨z • x - S.generator ⟨x, hx⟩, hR.2 ⟨x, hx⟩⟩
  have hdRR : DenseRange fun y ↦ R (R y) := hdR.comp hdR R.continuous
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  obtain ⟨y, hy⟩ := hdRR.exists_dist_lt x (show 0 < η / (2 * (2 * C + 1)) by positivity)
  rw [dist_eq_norm] at hy
  filter_upwards [hrange y (η / 2) (half_pos hη)] with i hi t ht
  rw [dist_eq_norm]
  have hsplit : S t x - T i t x = S t (x - R (R y)) + (S t (R (R y)) - T i t (R (R y))) -
      T i t (x - R (R y)) := by
    simp only [map_sub]
    abel
  have h1 := (S t).le_of_opNorm_le ((hS t).trans (hCb t ht)) (x - R (R y))
  have h2 := (T i t).le_of_opNorm_le ((hT i t).trans (hCb t ht)) (x - R (R y))
  have h3 : 2 * C * ‖x - R (R y)‖ ≤ η / 2 := by
    calc 2 * C * ‖x - R (R y)‖ ≤ (2 * C + 1) * (η / (2 * (2 * C + 1))) :=
          mul_le_mul (by linarith) hy.le (norm_nonneg _) (by positivity)
      _ = η / 2 := by field_simp
  rw [hsplit]
  calc _ ≤ ‖S t (x - R (R y))‖ + ‖S t (R (R y)) - T i t (R (R y))‖ + ‖T i t (x - R (R y))‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < η := by linarith [hi t ht]

/-- **The first Trotter–Kato approximation theorem, (b) ⇒ (d)** (Engel–Nagel, Theorem III.4.8).
Let the `C₀`-semigroups `T_i` and `S` satisfy `‖T_i(t)‖, ‖S(t)‖ ≤ M e^{wt}`, and let `D` be a core
of the generator `A` of `S`.  If every `x ∈ D` is the limit of `x_i ∈ D(A_i)` with `A_i x_i → A x`,
then `T_i(t) x → S(t) x` for every `x`, uniformly for `t` in bounded intervals. -/
theorem tendstoUniformlyOn_of_isCore [CompleteSpace X] {M w : ℝ}
    (hT : ∀ i (t : NNReal), ‖T i t‖ ≤ M * Real.exp (w * t))
    (hS : ∀ t : NNReal, ‖S t‖ ≤ M * Real.exp (w * t)) {D : Submodule ℂ X}
    (hD : LinearPMap.IsCore S.generator D)
    (happrox : ∀ x : S.generator.domain, (x : X) ∈ D → ∃ y : ∀ i, (T i).generator.domain,
      Tendsto (fun i ↦ (y i : X)) l (𝓝 x) ∧
        Tendsto (fun i ↦ (T i).generator (y i)) l (𝓝 (S.generator x)))
    (x : X) (τ : NNReal) :
    TendstoUniformlyOn (fun i t ↦ T i t x) (fun t ↦ S t x) l (Iic τ) := by
  obtain ⟨R, hR, -⟩ := exists_isResolvent_generator hS (lt_add_one w)
  choose Q hQ hK using fun i ↦ exists_isResolvent_generator (hT i) (lt_add_one w)
  exact tendstoUniformlyOn_of_tendsto_resolvent hT hS hR hQ hK
    (tendsto_resolvent_of_isCore hD happrox hR hQ hK) x τ

/-- **The first Trotter–Kato approximation theorem, (a) ⇒ (d)** (Engel–Nagel, Theorem III.4.8).
Let the `C₀`-semigroups `T_i` and `S` satisfy `‖T_i(t)‖, ‖S(t)‖ ≤ M e^{wt}`, and let `D` be a core
of the generator `A` of `S`.  If `D` is contained in the domain of every generator `A_i` and
`A_i x → A x` for `x ∈ D`, then `T_i(t) x → S(t) x` for every `x`, uniformly for `t` in bounded
intervals. -/
theorem tendstoUniformlyOn_of_tendsto_generator [CompleteSpace X] {M w : ℝ}
    (hT : ∀ i (t : NNReal), ‖T i t‖ ≤ M * Real.exp (w * t))
    (hS : ∀ t : NNReal, ‖S t‖ ≤ M * Real.exp (w * t)) {D : Submodule ℂ X}
    (hD : LinearPMap.IsCore S.generator D) (hDT : ∀ i, D ≤ (T i).generator.domain)
    (hlim : ∀ (x : S.generator.domain) (hx : (x : X) ∈ D),
      Tendsto (fun i ↦ (T i).generator ⟨x, hDT i hx⟩) l (𝓝 (S.generator x)))
    (x : X) (τ : NNReal) :
    TendstoUniformlyOn (fun i t ↦ T i t x) (fun t ↦ S t x) l (Iic τ) :=
  tendstoUniformlyOn_of_isCore hT hS hD
    (fun x hx ↦ ⟨fun i ↦ ⟨x, hDT i hx⟩, tendsto_const_nhds, hlim x hx⟩) x τ

end StronglyContinuousSemigroup

end

end FastDynamo
