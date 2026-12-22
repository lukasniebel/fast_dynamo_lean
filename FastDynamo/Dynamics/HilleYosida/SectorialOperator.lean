module

public import FastDynamo.Dynamics.AnalyticSemigroup
public import FastDynamo.Dynamics.HilleYosida.ExponentialLimit
public import FastDynamo.Dynamics.HilleYosida.ResolventExponential
public import FastDynamo.Dynamics.HilleYosida.ResolventRay
public import FastDynamo.Operator.PointwiseResolvent

/-!
# Sectorial operators and their Yosida approximants

`SectorialResolvent A ω δ M` states that the domain operator `A` is sectorial of angle `δ` with
vertex `ω` (Engel–Nagel, Definition II.4.1, for `A - ω`): the translated sector
`ω + {μ ≠ 0 : |arg μ| < π/2 + δ}` lies in the resolvent set and
`‖z - ω‖ ‖R(z, A)‖ ≤ M` there.

* `obtuseSector δ` is the sector `{μ ≠ 0 : |arg μ| < π/2 + δ}`, written as
  `{μ : -sin δ ‖μ‖ < Re μ}` (`mem_obtuseSector_iff_arg`), and `closedSector δ` is the closed
  sector `{|arg z| ≤ δ} ∪ {0}` of complex times, written as `{cos δ |Im z| ≤ sin δ Re z}`
  (`openSector_subset_closedSector`).
* `exists_sectorialResolvent_of_surjective`: a criterion for sectoriality from the surjectivity of
  `z - A` and the bound `‖z - ω‖ ‖ι d‖ ≤ M ‖(z - A) d‖`.
* `SectorialResolvent.yosida s = s² R(ω + s, A) - s` are the Yosida approximants of `A - ω`.
  They commute (`commute_yosida`) and converge to `A - ω` on the domain
  (`tendsto_yosida_embedding`).
* `resolvent_yosida`: the resolvent of `yosida s` at `λ` in the obtuse sector is
  `(λ + s)⁻¹ + s² (λ + s)⁻² R(ω + s λ / (λ + s), A)`, and `‖λ‖ ‖R(λ, yosida s)‖ ≤ (1 + M) / cos δ`.
  So the approximants are sectorial uniformly in `s`.
* `norm_exp_smul_yosida_le`: hence `‖exp (w yosida s)‖` is bounded, uniformly in `s > 0` and in
  the complex time `w ∈ closedSector δ`, by the Cauchy integral estimate
  `HilleYosida.norm_exp_le_of_resolvent_bound` applied to `w yosida s`.
-/

@[expose] public section

namespace FastDynamo

open Filter Topology NormedSpace

universe u v

/-! ## Sectors -/

/-- The open sector `{μ ≠ 0 : |arg μ| < π/2 + δ}`, for `0 ≤ δ < π/2`, in the form
`-sin δ ‖μ‖ < Re μ` (`mem_obtuseSector_iff_arg`). -/
def obtuseSector (δ : ℝ) : Set ℂ := {μ : ℂ | -(Real.sin δ * ‖μ‖) < μ.re}

/-- The closed sector `{0} ∪ {|arg z| ≤ δ}`, for `0 < δ < π/2`, in the form
`cos δ |Im z| ≤ sin δ Re z`. -/
def closedSector (δ : ℝ) : Set ℂ := {z : ℂ | Real.cos δ * |z.im| ≤ Real.sin δ * z.re}

/-- `obtuseSector δ` is the sector of half-opening `π/2 + δ`. -/
theorem mem_obtuseSector_iff_arg {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < Real.pi / 2) (μ : ℂ) :
    μ ∈ obtuseSector δ ↔ μ ≠ 0 ∧ |Complex.arg μ| < Real.pi / 2 + δ := by
  by_cases h0 : μ = 0
  · simp [h0, obtuseSector]
  have hn : 0 < ‖μ‖ := norm_pos_iff.2 h0
  have hre : μ.re = ‖μ‖ * Real.cos |Complex.arg μ| := by
    rw [Real.cos_abs]
    exact (Complex.norm_mul_cos_arg μ).symm
  have hsin : -Real.sin δ = Real.cos (Real.pi / 2 + δ) := by
    rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  have hpi := Real.pi_pos
  have hanti := Real.strictAntiOn_cos.lt_iff_gt (a := Real.pi / 2 + δ) (b := |Complex.arg μ|)
    ⟨by linarith, by linarith⟩ ⟨abs_nonneg _, Complex.abs_arg_le_pi μ⟩
  have hkey : μ ∈ obtuseSector δ ↔ Real.cos (Real.pi / 2 + δ) < Real.cos |Complex.arg μ| := by
    show -(Real.sin δ * ‖μ‖) < μ.re ↔ _
    rw [hre, ← hsin]
    constructor
    · intro h
      by_contra hc
      have := mul_le_mul_of_nonneg_left (not_lt.1 hc) hn.le
      nlinarith
    · intro h
      nlinarith
  rw [hkey, hanti]
  exact ⟨fun h ↦ ⟨h0, h⟩, fun h ↦ h.2⟩

/-- The obtuse sector is open. -/
theorem isOpen_obtuseSector (δ : ℝ) : IsOpen (obtuseSector δ) :=
  isOpen_lt (by fun_prop) (by fun_prop)

/-- The open sector `{z ≠ 0 : |arg z| < δ}` lies in `closedSector δ`. -/
theorem openSector_subset_closedSector {δ : ℝ} (hδ : δ < Real.pi / 2) :
    openSector δ ⊆ closedSector δ := by
  rintro z ⟨hz0, hz⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hsub : 0 ≤ Real.sin (δ - |Complex.arg z|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [abs_nonneg (Complex.arg z), Real.pi_pos])
  rw [Real.sin_sub] at hsub
  show Real.cos δ * |z.im| ≤ Real.sin δ * z.re
  have him : |z.im| = ‖z‖ * Real.sin |Complex.arg z| := by
    rw [← Complex.norm_mul_sin_arg z, abs_mul, abs_of_pos hn]
    congr 1
    have h1 : |Complex.arg z| ≤ Real.pi := Complex.abs_arg_le_pi z
    rcases le_total 0 (Complex.arg z) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi h (by rwa [abs_of_nonneg h] at h1)
    · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos]
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -Complex.arg z) (by linarith)
        (by rwa [abs_of_nonpos h] at h1)
      rw [Real.sin_neg] at this
      linarith
  have hre : z.re = ‖z‖ * Real.cos |Complex.arg z| := by
    rw [Real.cos_abs]
    exact (Complex.norm_mul_cos_arg z).symm
  rw [him, hre]
  nlinarith

section Sectors

variable {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2)

include hδ0 hδ

theorem sin_pos_of_angle : 0 < Real.sin δ :=
  Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])

theorem cos_pos_of_angle : 0 < Real.cos δ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ⟩

/-- The obtuse sector contains the positive reals. -/
theorem ofReal_mem_obtuseSector {r : ℝ} (hr : 0 < r) : (r : ℂ) ∈ obtuseSector δ := by
  have := sin_pos_of_angle hδ0 hδ
  show -(Real.sin δ * ‖(r : ℂ)‖) < (r : ℂ).re
  rw [Complex.ofReal_re]
  have : 0 ≤ Real.sin δ * ‖(r : ℂ)‖ := by positivity
  linarith

omit hδ0 hδ in
/-- Points of the obtuse sector are nonzero. -/
theorem ne_zero_of_mem_obtuseSector {μ : ℂ} (hμ : μ ∈ obtuseSector δ) : μ ≠ 0 := by
  rintro rfl
  simp [obtuseSector] at hμ

/-- For `λ` in the obtuse sector and `s ≥ 0`, `cos δ ‖λ‖ ≤ ‖λ + s‖` and `cos δ s ≤ ‖λ + s‖`. -/
theorem cos_mul_le_norm_add {μ : ℂ} (hμ : μ ∈ obtuseSector δ) {s : ℝ} (hs : 0 ≤ s) :
    Real.cos δ * ‖μ‖ ≤ ‖μ + s‖ ∧ Real.cos δ * s ≤ ‖μ + s‖ := by
  have hsin := sin_pos_of_angle hδ0 hδ
  have hcos := cos_pos_of_angle hδ0 hδ
  have hsc := Real.sin_sq_add_cos_sq δ
  have hre : -(Real.sin δ * ‖μ‖) < μ.re := hμ
  have hsq : ‖μ + s‖ ^ 2 = ‖μ‖ ^ 2 + 2 * s * μ.re + s ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
    ring
  have hge : ‖μ‖ ^ 2 - 2 * s * (Real.sin δ * ‖μ‖) + s ^ 2 ≤ ‖μ + s‖ ^ 2 := by
    rw [hsq]
    nlinarith
  constructor
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    nlinarith [sq_nonneg (s - Real.sin δ * ‖μ‖)]
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    nlinarith [sq_nonneg (‖μ‖ - Real.sin δ * s)]

/-- For `λ` in the obtuse sector and `s > 0`, `λ + s ≠ 0`. -/
theorem add_ne_zero_of_mem_obtuseSector {μ : ℂ} (hμ : μ ∈ obtuseSector δ) {s : ℝ}
    (hs : 0 < s) : μ + s ≠ 0 := by
  have h := (cos_mul_le_norm_add hδ0 hδ hμ hs.le).2
  have hcos := cos_pos_of_angle hδ0 hδ
  exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h)

/-- The obtuse sector is stable under `λ ↦ s λ / (λ + s)`, `s > 0`. -/
theorem smul_div_add_mem_obtuseSector {μ : ℂ} (hμ : μ ∈ obtuseSector δ) {s : ℝ}
    (hs : 0 < s) : (s : ℂ) * μ / (μ + s) ∈ obtuseSector δ := by
  have hsin := sin_pos_of_angle hδ0 hδ
  have hre : -(Real.sin δ * ‖μ‖) < μ.re := hμ
  have hne := add_ne_zero_of_mem_obtuseSector hδ0 hδ hμ hs
  have hpos : 0 < ‖μ + s‖ := norm_pos_iff.2 hne
  have hsin1 : Real.sin δ ≤ 1 := Real.sin_le_one δ
  have htri : s ≤ ‖μ + s‖ + ‖μ‖ := by
    have h := norm_sub_le (μ + s) μ
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at h
    exact h
  have hreq : ((s : ℂ) * μ / (μ + s)).re = s * (‖μ‖ ^ 2 + s * μ.re) / ‖μ + s‖ ^ 2 := by
    rw [Complex.div_re, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply μ]
    simp
    ring
  have hn : ‖(s : ℂ) * μ / (μ + s)‖ = s * ‖μ‖ / ‖μ + s‖ := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  show -(Real.sin δ * _) < _
  rw [hreq, hn, lt_div_iff₀ (by positivity)]
  have hexp : -(Real.sin δ * (s * ‖μ‖ / ‖μ + s‖)) * ‖μ + s‖ ^ 2 =
      s * -(Real.sin δ * ‖μ‖ * ‖μ + s‖) := by
    field_simp
  rw [hexp]
  refine mul_lt_mul_of_pos_left ?_ hs
  have h1 : Real.sin δ * s ≤ Real.sin δ * ‖μ + s‖ + ‖μ‖ := by
    nlinarith [norm_nonneg μ, mul_le_mul_of_nonneg_left htri hsin.le]
  have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg μ)
  nlinarith

/-- If `Re z > 0` and `w ≠ 0` lies in the closed sector of angle `δ`, then `z / w` lies in the
obtuse sector of half-opening `π/2 + δ`. -/
theorem div_mem_obtuseSector {z w : ℂ} (hz : 0 < z.re) (hw : w ∈ closedSector δ) (hw0 : w ≠ 0) :
    z / w ∈ obtuseSector δ := by
  have hsin := sin_pos_of_angle hδ0 hδ
  have hcos := cos_pos_of_angle hδ0 hδ
  have hsc := Real.sin_sq_add_cos_sq δ
  have hw' : Real.cos δ * |w.im| ≤ Real.sin δ * w.re := hw
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hwre : 0 < w.re := by
    have h0 : 0 ≤ w.re := by
      by_contra hneg
      nlinarith [mul_nonneg hcos.le (abs_nonneg w.im)]
    refine lt_of_le_of_ne h0 fun he ↦ hw0 (Complex.ext he.symm ?_)
    rw [← he, mul_zero] at hw'
    have : |w.im| = 0 := le_antisymm (by nlinarith) (abs_nonneg _)
    simpa using this
  have hwsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have him : |w.im| ≤ Real.sin δ * ‖w‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h1 : (Real.cos δ * |w.im|) ^ 2 ≤ (Real.sin δ * w.re) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hw' 2
    rw [mul_pow, mul_pow, sq_abs] at h1
    rw [mul_pow, sq_abs, hwsq]
    nlinarith
  have hreq : (z / w).re = (z.re * w.re + z.im * w.im) / ‖w‖ ^ 2 := by
    rw [Complex.div_re, Complex.sq_norm]
    ring
  show -(Real.sin δ * ‖z / w‖) < (z / w).re
  rw [hreq, norm_div, lt_div_iff₀ (by positivity)]
  have hexp : -(Real.sin δ * (‖z‖ / ‖w‖)) * ‖w‖ ^ 2 = -(‖z‖ * (Real.sin δ * ‖w‖)) := by
    field_simp
  rw [hexp]
  have h1 : |z.im * w.im| ≤ ‖z‖ * (Real.sin δ * ‖w‖) := by
    rw [abs_mul]
    exact mul_le_mul (Complex.abs_im_le_norm z) him (abs_nonneg _) (norm_nonneg _)
  have h2 := neg_abs_le (z.im * w.im)
  have h3 := mul_pos hz hwre
  linarith

omit hδ0 hδ in
/-- The closed sector is stable under multiplication by nonnegative reals. -/
theorem smul_mem_closedSector {w : ℂ} (hw : w ∈ closedSector δ) {u : ℝ} (hu : 0 ≤ u) :
    (u : ℂ) * w ∈ closedSector δ := by
  have hw' : Real.cos δ * |w.im| ≤ Real.sin δ * w.re := hw
  show Real.cos δ * |((u : ℂ) * w).im| ≤ Real.sin δ * ((u : ℂ) * w).re
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_nonneg hu]
  nlinarith

/-- The closed sector is stable under addition. -/
theorem add_mem_closedSector {z w : ℂ} (hz : z ∈ closedSector δ) (hw : w ∈ closedSector δ) :
    z + w ∈ closedSector δ := by
  have hz' : Real.cos δ * |z.im| ≤ Real.sin δ * z.re := hz
  have hw' : Real.cos δ * |w.im| ≤ Real.sin δ * w.re := hw
  show Real.cos δ * |(z + w).im| ≤ Real.sin δ * (z + w).re
  rw [Complex.add_im, Complex.add_re]
  have h := mul_le_mul_of_nonneg_left (abs_add_le z.im w.im) (cos_pos_of_angle hδ0 hδ).le
  linarith

/-- The closed sector contains the nonnegative reals. -/
theorem ofReal_mem_closedSector {t : ℝ} (ht : 0 ≤ t) : (t : ℂ) ∈ closedSector δ := by
  show Real.cos δ * |(t : ℂ).im| ≤ Real.sin δ * (t : ℂ).re
  have := sin_pos_of_angle hδ0 hδ
  simp only [Complex.ofReal_im, abs_zero, mul_zero, Complex.ofReal_re]
  positivity

end Sectors

/-! ## Sectorial operators -/

variable {X : Type u} {D : Type v}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- **Sectorial operators** (Engel–Nagel, Definition II.4.1).  The domain operator `A` has a
resolvent on the translated sector `ω + {μ ≠ 0 : |arg μ| < π/2 + δ}`, and
`‖z - ω‖ ‖R(z, A)‖ ≤ M` there. -/
structure SectorialResolvent (A : DomainOperator X D) (ω δ M : ℝ) where
  /-- The resolvent on the translated sector. -/
  resolvent : HasResolventOn A {z : ℂ | z - ω ∈ obtuseSector δ}
  /-- The resolvent bound. -/
  norm_le : ∀ z : ℂ, z - ω ∈ obtuseSector δ →
    ‖z - ω‖ * ‖resolvent.stateResolvent z‖ ≤ M

/-- **A criterion for sectorial operators.**  If `z - A` maps the domain onto the space and
`‖z - ω‖ ‖ι d‖ ≤ M ‖(z - A) d‖` for every `z` in the translated sector, then `A` is sectorial with
the constant `M`.  The resolvents are bounded by the open mapping theorem and depend continuously on
`z` by the resolvent identity. -/
theorem exists_sectorialResolvent_of_surjective [CompleteSpace X] [CompleteSpace D]
    (A : DomainOperator X D) {ω δ M : ℝ} (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2) (hM : 0 ≤ M)
    (hsurj : ∀ z : ℂ, z - ω ∈ obtuseSector δ → Function.Surjective (A.pencil z))
    (hbound : ∀ z : ℂ, z - ω ∈ obtuseSector δ → ∀ d : D,
      ‖z - ω‖ * ‖A.embedding d‖ ≤ M * ‖A.pencil z d‖) :
    Nonempty (SectorialResolvent A ω δ M) := by
  have hinj : ∀ z : ℂ, z - ω ∈ obtuseSector δ → (A.pencil z).ker = ⊥ := by
    intro z hz
    have hz0 : 0 < ‖z - ω‖ :=
      norm_pos_iff.2 ((mem_obtuseSector_iff_arg hδ0.le hδ _).1 hz).1
    refine LinearMap.ker_eq_bot'.2 fun d hd ↦ A.embedding_injective ?_
    have h := hbound z hz d
    rw [show A.pencil z d = 0 from hd, norm_zero, mul_zero] at h
    rw [map_zero]
    exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right h hz0) (norm_nonneg _))
  have hpoint : ∀ z ∈ {z : ℂ | z - ω ∈ obtuseSector δ}, ∃ T : X →L[ℂ] D,
      T.comp (A.pencil z) = ContinuousLinearMap.id ℂ D ∧
        (A.pencil z).comp T = ContinuousLinearMap.id ℂ X := fun z hz ↦ by
    let e := ContinuousLinearEquiv.ofBijective (A.pencil z) (hinj z hz)
      (LinearMap.range_eq_top.2 (hsurj z hz))
    exact ⟨e.symm, ContinuousLinearMap.ext e.symm_apply_apply,
      ContinuousLinearMap.ext e.apply_symm_apply⟩
  have h₀ : ((ω : ℂ) + (1 : ℝ)) ∈ {z : ℂ | z - ω ∈ obtuseSector δ} := by
    show (ω : ℂ) + (1 : ℝ) - ω ∈ obtuseSector δ
    rw [add_sub_cancel_left]
    exact ofReal_mem_obtuseSector hδ0 hδ zero_lt_one
  obtain ⟨T₀, hl, hr⟩ := hpoint _ h₀
  let hres := A.hasResolventOnOfPointwiseTwoSidedInverses _ T₀ hl hr _ hpoint
  refine ⟨⟨hres, fun z hz ↦ ?_⟩⟩
  have hz0 : 0 < ‖z - ω‖ := norm_pos_iff.2 ((mem_obtuseSector_iff_arg hδ0.le hδ _).1 hz).1
  have hright : ∀ x, A.pencil z (hres.inv z x) = x := fun x ↦
    DFunLike.congr_fun (hres.right_inv z hz) x
  have hle : ∀ x, ‖z - ω‖ * ‖hres.stateResolvent z x‖ ≤ M * ‖x‖ := fun x ↦ by
    have h := hbound z hz (hres.inv z x)
    rwa [hright] at h
  rw [← le_div_iff₀' hz0]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' hz0]
  exact hle x

namespace SectorialResolvent

variable {A : DomainOperator X D} {ω δ M : ℝ} (h : SectorialResolvent A ω δ M)

/-- The Yosida approximants `s² R(ω + s, A) - s` of `A - ω`. -/
noncomputable def yosida (s : ℝ) : X →L[ℂ] X :=
  ((s : ℂ) ^ 2) • h.resolvent.stateResolvent ((ω : ℂ) + s) - (s : ℂ) • (1 : X →L[ℂ] X)

variable (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2)

include hδ0 hδ

omit h in
/-- The points `ω + s`, `s > 0`, lie in the translated sector. -/
theorem add_ofReal_mem {s : ℝ} (hs : 0 < s) :
    (ω : ℂ) + s ∈ {z : ℂ | z - ω ∈ obtuseSector δ} := by
  show (ω : ℂ) + s - ω ∈ obtuseSector δ
  rw [add_sub_cancel_left]
  exact ofReal_mem_obtuseSector hδ0 hδ hs

include h in
/-- The constant of a sectorial operator is nonnegative. -/
theorem const_nonneg : 0 ≤ M :=
  (by positivity : 0 ≤ ‖((ω : ℂ) + (1 : ℝ)) - ω‖ * ‖h.resolvent.stateResolvent (ω + (1 : ℝ))‖).trans
    (h.norm_le _ (add_ofReal_mem hδ0 hδ one_pos))

/-- `s ‖R(ω + s, A)‖ ≤ M` for `s > 0`. -/
theorem mul_norm_stateResolvent_le {s : ℝ} (hs : 0 < s) :
    s * ‖h.resolvent.stateResolvent ((ω : ℂ) + s)‖ ≤ M := by
  have := h.norm_le _ (add_ofReal_mem hδ0 hδ hs)
  rwa [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at this

/-- The Yosida approximants commute. -/
theorem commute_yosida {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : Commute (h.yosida r) (h.yosida s) := by
  have hc : Commute (h.resolvent.stateResolvent ((ω : ℂ) + r))
      (h.resolvent.stateResolvent ((ω : ℂ) + s)) :=
    h.resolvent.commute_stateResolvent (add_ofReal_mem hδ0 hδ hr) (add_ofReal_mem hδ0 hδ hs)
  have h1 : ∀ (c : ℂ) (T : X →L[ℂ] X), Commute T (c • (1 : X →L[ℂ] X)) := fun c T ↦
    (Commute.one_right T).smul_right c
  exact (((hc.smul_left _).smul_right _).sub_right (h1 _ _)).sub_left (h1 _ _).symm

/-- On the domain, `(s R(ω + s, A)) ι d = ι d + R(ω + s, A) (A d - ω ι d)`. -/
theorem smul_stateResolvent_embedding {s : ℝ} (hs : 0 < s) (d : D) :
    (s : ℂ) • h.resolvent.stateResolvent ((ω : ℂ) + s) (A.embedding d) =
      A.embedding d + h.resolvent.stateResolvent ((ω : ℂ) + s)
        (A.op d - (ω : ℂ) • A.embedding d) := by
  have hl := congrArg A.embedding
    (DFunLike.congr_fun (h.resolvent.left_inv _ (add_ofReal_mem hδ0 hδ hs)) d)
  have hp : A.pencil ((ω : ℂ) + s) d = (s : ℂ) • A.embedding d -
      (A.op d - (ω : ℂ) • A.embedding d) := by
    show ((ω : ℂ) + s) • A.embedding d - A.op d = _
    rw [add_smul]
    abel
  rw [ContinuousLinearMap.comp_apply, hp, map_sub, map_smul, map_sub, map_smul] at hl
  exact sub_eq_iff_eq_add.1 hl

/-- `s R(ω + s, A) x → x` as `s → ∞`, for every vector `x`, when the domain is dense. -/
theorem tendsto_smul_stateResolvent (hdense : DenseRange A.embedding) (x : X) :
    Tendsto (fun s : ℝ ↦ (s : ℂ) • h.resolvent.stateResolvent ((ω : ℂ) + s) x) atTop (𝓝 x) := by
  have hM := h.const_nonneg hδ0 hδ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨d, hd⟩ := hdense.exists_dist_lt x (show 0 < ε / (2 * (M + 1)) by positivity)
  set c := ‖A.op d - (ω : ℂ) • A.embedding d‖
  have hc : 0 ≤ c := norm_nonneg _
  refine ⟨2 * M * c / ε + 1, fun s hs ↦ ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hR := h.mul_norm_stateResolvent_le hδ0 hδ hs0
  set R := h.resolvent.stateResolvent ((ω : ℂ) + s)
  have hsplit : (s : ℂ) • R x - x = (s : ℂ) • R (x - A.embedding d) +
      R (A.op d - (ω : ℂ) • A.embedding d) - (x - A.embedding d) := by
    have := h.smul_stateResolvent_embedding hδ0 hδ hs0 d
    rw [map_sub, smul_sub, this]
    abel
  rw [dist_eq_norm] at hd ⊢
  have h1 : ‖(s : ℂ) • R (x - A.embedding d)‖ ≤ M * ‖x - A.embedding d‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    calc s * ‖R (x - A.embedding d)‖ ≤ s * (‖R‖ * ‖x - A.embedding d‖) :=
          mul_le_mul_of_nonneg_left (R.le_opNorm _) hs0.le
      _ = s * ‖R‖ * ‖x - A.embedding d‖ := by ring
      _ ≤ M * ‖x - A.embedding d‖ := mul_le_mul_of_nonneg_right hR (norm_nonneg _)
  have h2 : ‖R (A.op d - (ω : ℂ) • A.embedding d)‖ < ε / 2 := by
    have h3 : ‖R (A.op d - (ω : ℂ) • A.embedding d)‖ * s ≤ M * c := by
      calc ‖R (A.op d - (ω : ℂ) • A.embedding d)‖ * s ≤ ‖R‖ * c * s :=
            mul_le_mul_of_nonneg_right (R.le_opNorm _) hs0.le
        _ = s * ‖R‖ * c := by ring
        _ ≤ M * c := mul_le_mul_of_nonneg_right hR hc
    have h4 : M * c < ε / 2 * s := by
      have h5 : ε / 2 * (2 * M * c / ε + 1) ≤ ε / 2 * s :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      have h6 : ε / 2 * (2 * M * c / ε + 1) = M * c + ε / 2 := by field_simp
      linarith
    exact lt_of_mul_lt_mul_right (h3.trans_lt h4) hs0.le
  have h7 : (M + 1) * ‖x - A.embedding d‖ < ε / 2 := by
    have h8 := mul_lt_mul_of_pos_left hd (show 0 < M + 1 by linarith)
    have h9 : (M + 1) * (ε / (2 * (M + 1))) = ε / 2 := by field_simp
    linarith
  rw [hsplit]
  calc _ ≤ ‖(s : ℂ) • R (x - A.embedding d)‖ + ‖R (A.op d - (ω : ℂ) • A.embedding d)‖ +
        ‖x - A.embedding d‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε := by linarith

/-- **The Yosida approximants converge to `A - ω` on the domain.** -/
theorem tendsto_yosida_embedding (hdense : DenseRange A.embedding) (d : D) :
    Tendsto (fun s : ℝ ↦ h.yosida s (A.embedding d)) atTop
      (𝓝 (A.op d - (ω : ℂ) • A.embedding d)) := by
  refine (h.tendsto_smul_stateResolvent hδ0 hδ hdense _).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  have := h.smul_stateResolvent_embedding hδ0 hδ hs d
  simp only [yosida, sub_apply, smul_apply, one_apply_eq_self]
  rw [sq, mul_smul, this, smul_add, add_sub_cancel_left]

/-- **The Yosida approximants are uniformly sectorial.**  Every `λ` of the obtuse sector lies in
the resolvent set of `yosida s`, with resolvent
`(λ + s)⁻¹ + s² (λ + s)⁻² R(ω + s λ / (λ + s), A)`, and `‖λ‖ ‖R(λ, yosida s)‖ ≤ (1 + M) / cos δ`. -/
theorem resolvent_yosida {s : ℝ} (hs : 0 < s) {l : ℂ} (hl : l ∈ obtuseSector δ) :
    l ∈ resolventSet ℂ (h.yosida s) ∧
      _root_.resolvent (h.yosida s) l = (l + s)⁻¹ • (1 : X →L[ℂ] X) +
        ((s : ℂ) ^ 2 * ((l + s) ^ 2)⁻¹) •
          h.resolvent.stateResolvent ((ω : ℂ) + s * l / (l + s)) ∧
      ‖l‖ * ‖_root_.resolvent (h.yosida s) l‖ ≤ (1 + M) / Real.cos δ := by
  have hM := h.const_nonneg hδ0 hδ
  have hcos := cos_pos_of_angle hδ0 hδ
  have hne := add_ne_zero_of_mem_obtuseSector hδ0 hδ hl hs
  have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hpos : 0 < ‖l + s‖ := norm_pos_iff.2 hne
  set m : ℂ := s * l / (l + s) with hm
  have hmem : (ω : ℂ) + m ∈ {z : ℂ | z - ω ∈ obtuseSector δ} := by
    show (ω : ℂ) + m - ω ∈ obtuseSector δ
    rw [add_sub_cancel_left]
    exact smul_div_add_mem_obtuseSector hδ0 hδ hl hs
  have hmems := add_ofReal_mem (ω := ω) hδ0 hδ hs
  set a : X →L[ℂ] X := h.resolvent.stateResolvent ((ω : ℂ) + s) with ha
  set b : X →L[ℂ] X := h.resolvent.stateResolvent ((ω : ℂ) + m) with hb
  have hsm : (s : ℂ) - m = s ^ 2 / (l + s) := by
    rw [hm]
    field_simp
    ring
  have hba : b * a = ((l + s) / (s : ℂ) ^ 2) • (b - a) := by
    have h1 := stateResolvent_identity h.resolvent hmem hmems
    have h2 : b - a = ((s : ℂ) - m) • (b * a) := by
      rw [add_sub_add_left_eq_sub] at h1
      exact h1
    rw [h2, hsm, smul_smul, div_mul_div_cancel₀ (pow_ne_zero 2 hsne), div_self hne, one_smul]
  have hab : a * b = ((l + s) / (s : ℂ) ^ 2) • (b - a) :=
    (h.resolvent.commute_stateResolvent hmems hmem).eq.trans hba
  set R : X →L[ℂ] X := (l + s)⁻¹ • (1 : X →L[ℂ] X) + ((s : ℂ) ^ 2 * ((l + s) ^ 2)⁻¹) • b with hR
  have hE : algebraMap ℂ (X →L[ℂ] X) l - h.yosida s =
      (l + s) • (1 : X →L[ℂ] X) - ((s : ℂ) ^ 2) • a := by
    rw [Algebra.algebraMap_eq_smul_one, yosida]
    module
  have hright : (algebraMap ℂ (X →L[ℂ] X) l - h.yosida s) * R = 1 := by
    rw [hE, hR]
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hab]
    match_scalars <;> field_simp <;> ring
  have hleft : R * (algebraMap ℂ (X →L[ℂ] X) l - h.yosida s) = 1 := by
    rw [hE, hR]
    simp only [mul_sub, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hba]
    match_scalars <;> field_simp <;> ring
  have hres : _root_.resolvent (h.yosida s) l = R := by
    have := Ring.inverse_unit (⟨_, R, hright, hleft⟩ : (X →L[ℂ] X)ˣ)
    exact this
  refine ⟨(⟨_, R, hright, hleft⟩ : (X →L[ℂ] X)ˣ).isUnit, hres, ?_⟩
  rw [hres]
  have hbn : ‖m‖ * ‖b‖ ≤ M := by
    have := h.norm_le _ hmem
    rwa [add_sub_cancel_left] at this
  have hmn : ‖m‖ = s * ‖l‖ / ‖l + s‖ := by
    rw [hm, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  obtain ⟨hc1, hc2⟩ := cos_mul_le_norm_add hδ0 hδ hl hs.le
  have hone : ‖(1 : X →L[ℂ] X)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hq1 : ‖l‖ / ‖l + s‖ ≤ 1 / Real.cos δ := by
    rw [div_le_div_iff₀ hpos hcos]
    linarith
  have hq2 : s / ‖l + s‖ ≤ 1 / Real.cos δ := by
    rw [div_le_div_iff₀ hpos hcos]
    linarith
  calc ‖l‖ * ‖R‖ ≤ ‖l‖ * (‖l + s‖⁻¹ * 1 + s ^ 2 * (‖l + s‖ ^ 2)⁻¹ * ‖b‖) := by
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_))
          (norm_nonneg _)
        · rw [norm_smul, norm_inv]
          exact mul_le_mul_of_nonneg_left hone (by positivity)
        · rw [norm_smul, norm_mul, norm_inv, norm_pow, norm_pow, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hs]
    _ = ‖l‖ / ‖l + s‖ + s / ‖l + s‖ * (‖m‖ * ‖b‖) := by
        rw [hmn]
        field_simp
    _ ≤ 1 / Real.cos δ + 1 / Real.cos δ * M := by
        gcongr
    _ = (1 + M) / Real.cos δ := by ring

variable [CompleteSpace X]

/-- **Uniform exponential bound on the sector.**  For `s > 0` and every complex time
`w ∈ closedSector δ`, the exponential of the Yosida approximant is bounded by a constant that
depends only on `M` and `δ`. -/
theorem norm_exp_smul_yosida_le {s : ℝ} (hs : 0 < s) {w : ℂ} (hw : w ∈ closedSector δ) :
    ‖exp (w • h.yosida s)‖ ≤ max 1 (Real.exp 1 / 2 * ((1 + M) / Real.cos δ) ^ 2) := by
  by_cases hw0 : w = 0
  · rw [hw0, zero_smul, exp_zero]
    exact le_max_of_le_left ContinuousLinearMap.norm_id_le
  refine le_max_of_le_right (HilleYosida.norm_exp_le_of_resolvent_bound fun z hz ↦ ?_)
  have hzw := div_mem_obtuseSector hδ0 hδ hz hw hw0
  obtain ⟨hmem, -, hbd⟩ := h.resolvent_yosida hδ0 hδ hs hzw
  set c : ℂˣ := (Units.mk0 w hw0)⁻¹
  have hsm : c • _root_.resolvent (h.yosida s) (z / w) = _root_.resolvent (w • h.yosida s) z := by
    rw [spectrum.units_smul_resolvent]
    congr 1
    show w * (z / w) = z
    field_simp
  have hunit : z ∈ resolventSet ℂ (w • h.yosida s) := by
    rw [spectrum.isUnit_resolvent, ← hsm]
    exact (spectrum.isUnit_resolvent.1 hmem).smul c
  refine ⟨hunit, ?_⟩
  rw [← hsm]
  have hcn : ‖c • _root_.resolvent (h.yosida s) (z / w)‖ =
      ‖w‖⁻¹ * ‖_root_.resolvent (h.yosida s) (z / w)‖ := by
    show ‖(w⁻¹ : ℂ) • _root_.resolvent (h.yosida s) (z / w)‖ = _
    rw [norm_smul, norm_inv]
  rw [hcn, ← mul_assoc, ← div_eq_mul_inv, ← norm_div]
  exact hbd

/-- The Yosida approximants of a sectorial operator form an exponential scheme on the closed
sector of complex times. -/
theorem exponentialScheme (hdense : DenseRange A.embedding) :
    ExponentialScheme h.yosida (closedSector δ)
      (max 1 (Real.exp 1 / 2 * ((1 + M) / Real.cos δ) ^ 2)) 1 A.embedding
      (fun d ↦ A.op d - (ω : ℂ) • A.embedding d) where
  commute r s hr hs := h.commute_yosida hδ0 hδ (by linarith) (by linarith)
  norm_exp_le s hs w hw := h.norm_exp_smul_yosida_le hδ0 hδ (by linarith) hw
  tendsto := h.tendsto_yosida_embedding hδ0 hδ hdense
  dense := hdense
  smul_mem w hw u hu := smul_mem_closedSector hw hu
  add_mem z hz w hw := add_mem_closedSector hδ0 hδ hz hw

end SectorialResolvent

end FastDynamo
