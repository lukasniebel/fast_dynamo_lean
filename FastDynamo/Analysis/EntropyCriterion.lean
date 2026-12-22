/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Analysis.TorusNet
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy

/-!
# The power rule and the Lipschitz bound for topological entropy

The proof of `prop:particle-flow` of the paper shows that the particle flow has zero topological
entropy from two properties of `h_top` which it quotes from
[HasselblattKatok02, Section 2.5f(3) and Proposition 2.5.5]:

* the *power rule* `h_top(F^m) = m h_top(F)`;
* the *Lipschitz bound* `h_top(F) ≤ d log⁺ Lip(F)` on a `d`-dimensional torus, here with `d = 3`.

Neither is in Mathlib.  Both are proved here for Mathlib's `Dynamics.coverEntropy`, and the
deduction of the paper,

```
  m h_top(Φ_s) = h_top(Φ_{m s}) ≤ 3 log (C_L (1 + m |s|)),
```

divided by `m` with `m → ∞`, is `coverEntropy_eq_zero_of_mul_le_log`; it is applied to the
particle flow in `FastDynamo/Dynamics/Flow/Entropy.lean`.

The paper refers to [HasselblattKatok02, Section 2.5e] for the definition of `h_top` (§1.2).
`Dynamics.coverEntropy` is the Bowen–Dinaburg entropy computed from dynamical covers; on a
compact metric space it is the entropy computed from separated sets
(`Dynamics.coverEntropy_eq_iSup_netEntropyEntourage`).

## Main declarations

* `dynEntourage_iterate`, `coverMincard_iterate` — a dynamical cover of `F` at time `m n` is a
  dynamical cover of `F^m` at time `n`;
* `coverEntropy_iterate` — the power rule, for a uniformly continuous self-map;
* `lipschitzNetSize`, `isDynCoverOf_torusGrid`, `coverMincard_le_mul_pow` — the grid of
  `FastDynamo/Analysis/TorusNet.lean` as a dynamical cover of a Lipschitz map of `Torus 3`;
* `coverEntropy_le_three_mul_log` — the Lipschitz bound on `Torus 3`;
* `coverEntropy_eq_zero_of_mul_le_log` — the final division by `m`.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open Filter Set
open scoped ENNReal NNReal Uniformity

/-! ## The power rule -/

section PowerRule

variable {X : Type*}

/-- Being `U`-close along the orbit of `T` up to time `m`, along the orbit of `T^m` up to time
`n`, is being `U`-close along the orbit of `T` up to time `m n`. -/
theorem dynEntourage_iterate (T : X → X) (U : SetRel X X) (m n : ℕ) :
    Dynamics.dynEntourage (T^[m]) (Dynamics.dynEntourage T U m) n =
      Dynamics.dynEntourage T U (m * n) := by
  ext ⟨x, y⟩
  simp only [Dynamics.mem_dynEntourage, ← Function.iterate_mul, ← Function.iterate_add_apply]
  constructor
  · intro h k hk
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
    have hkk : k % m + m * (k / m) = k := Nat.mod_add_div k m
    have := h (k / m) (Nat.div_lt_of_lt_mul hk) (k % m) (Nat.mod_lt k hm)
    rwa [hkk] at this
  · intro h j hj i hi
    refine h (i + m * j) ?_
    calc i + m * j < m + m * j := by omega
      _ = m * (j + 1) := by ring
      _ ≤ m * n := Nat.mul_le_mul_left m hj

/-- The minimal cardinality of a dynamical cover for `T^m`, at time `n` and for the dynamical
entourage of `T` at time `m`, is the one for `T` at time `m n`. -/
theorem coverMincard_iterate (T : X → X) (F : Set X) (U : SetRel X X) (m n : ℕ) :
    Dynamics.coverMincard (T^[m]) F (Dynamics.dynEntourage T U m) n =
      Dynamics.coverMincard T F U (m * n) := by
  simp only [Dynamics.coverMincard, Dynamics.IsDynCoverOf, dynEntourage_iterate]

/-- The power rule at the level of a single entourage. -/
theorem coverEntropyEntourage_iterate (T : X → X) (F : Set X) (U : SetRel X X) {m : ℕ}
    (hm : m ≠ 0) :
    Dynamics.coverEntropyEntourage (T^[m]) F (Dynamics.dynEntourage T U m) =
      m * Dynamics.coverEntropyEntourage T F U := by
  simp only [Dynamics.coverEntropyEntourage, coverMincard_iterate]
  have hmono : Monotone fun n : ℕ ↦ ((Dynamics.coverMincard T F U n : ℕ∞) : ℝ≥0∞) :=
    fun _ _ h ↦ ENat.toENNReal_mono (Dynamics.coverMincard_monotone_time T F U h)
  exact hmono.expGrowthSup_comp_mul hm

/-- **The power rule** `h_top(T^m) = m h_top(T)` for a uniformly continuous self-map and
`m ≥ 1`, [HasselblattKatok02, Section 2.5f(3)], quoted in the proof of `prop:particle-flow`. -/
theorem coverEntropy_iterate [UniformSpace X] {T : X → X} (hT : UniformContinuous T)
    (F : Set X) {m : ℕ} (hm : m ≠ 0) :
    Dynamics.coverEntropy (T^[m]) F = m * Dynamics.coverEntropy T F := by
  have hmpos : (0 : EReal) < (m : EReal) := by exact_mod_cast Nat.pos_of_ne_zero hm
  refine le_antisymm (iSup₂_le fun U hU ↦ ?_) ?_
  · have hsub : Dynamics.dynEntourage T U m ⊆ U := by
      simpa using Dynamics.dynEntourage_antitone T U (Nat.one_le_iff_ne_zero.2 hm)
    calc Dynamics.coverEntropyEntourage (T^[m]) F U
        ≤ Dynamics.coverEntropyEntourage (T^[m]) F (Dynamics.dynEntourage T U m) :=
          Dynamics.coverEntropyEntourage_antitone _ _ hsub
      _ = m * Dynamics.coverEntropyEntourage T F U := coverEntropyEntourage_iterate T F U hm
      _ ≤ m * Dynamics.coverEntropy T F :=
          mul_le_mul_of_nonneg_left (Dynamics.coverEntropyEntourage_le_coverEntropy T F hU)
            hmpos.le
  · rw [mul_comm, ← EReal.le_div_iff_mul_le hmpos (EReal.natCast_ne_top m)]
    refine iSup₂_le fun U hU ↦ ?_
    rw [EReal.le_div_iff_mul_le hmpos (EReal.natCast_ne_top m), mul_comm,
      ← coverEntropyEntourage_iterate T F U hm]
    exact Dynamics.coverEntropyEntourage_le_coverEntropy _ _
      (Dynamics.dynEntourage_mem_uniformity hT hU m)

end PowerRule

/-! ## The grid as a dynamical cover of a Lipschitz map -/

/-- The resolution of the grid used at time `n` for the entourage of radius `ρ`: the least
integer above `L ^ n / ρ`, plus one. -/
def lipschitzNetSize (L ρ : ℝ) (n : ℕ) : ℕ := ⌈L ^ n / ρ⌉₊ + 1

/-- The resolution grows at most like `L ^ n`. -/
theorem lipschitzNetSize_le {L ρ : ℝ} (hL : 1 ≤ L) (hρ : 0 < ρ) (n : ℕ) :
    ((lipschitzNetSize L ρ n : ℕ) : ℝ) ≤ (1 / ρ + 2) * L ^ n := by
  have hpow : (1 : ℝ) ≤ L ^ n := one_le_pow₀ hL
  have hceil : (⌈L ^ n / ρ⌉₊ : ℝ) ≤ L ^ n / ρ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  rw [lipschitzNetSize]
  push_cast
  have hdiv : L ^ n / ρ = 1 / ρ * L ^ n := by ring
  rw [hdiv] at hceil ⊢
  nlinarith [hceil, hpow]

/-- **The dynamical cover.**  If `F` is Lipschitz with constant `L ≥ 1`, the grid of resolution
`lipschitzNetSize L ρ n` is an `(n, ρ)`-dynamical cover of `Torus 3`: two points at distance `δ`
are at distance at most `L ^ n δ` after `k < n` steps. -/
theorem isDynCoverOf_torusGrid {F : Torus 3 → Torus 3} {L : ℝ≥0} (hL : 1 ≤ L)
    (hF : LipschitzWith L F) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    Dynamics.IsDynCoverOf F Set.univ { p : Torus 3 × Torus 3 | dist p.1 p.2 < ρ } n
      (torusGrid (lipschitzNetSize (L : ℝ) ρ n)) := by
  have hLR : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  set N : ℕ := lipschitzNetSize (L : ℝ) ρ n with hN
  have hNpos : 0 < N := Nat.succ_pos _
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hNlarge : (L : ℝ) ^ n < ρ * (N : ℝ) := by
    have hceil : (L : ℝ) ^ n / ρ ≤ (⌈(L : ℝ) ^ n / ρ⌉₊ : ℝ) := Nat.le_ceil _
    have hNval : (N : ℝ) = (⌈(L : ℝ) ^ n / ρ⌉₊ : ℝ) + 1 := by
      rw [hN, lipschitzNetSize]
      push_cast
      ring
    rw [hNval]
    rw [div_le_iff₀ hρ] at hceil
    nlinarith [hρ]
  intro x _
  obtain ⟨g, hg, hd⟩ := exists_mem_torusGrid_dist_le hNpos x
  refine ⟨g, Finset.mem_coe.2 hg, ?_⟩
  rw [Dynamics.mem_dynEntourage]
  intro k hk
  show dist (F^[k] x) (F^[k] g) < ρ
  have hlip : dist (F^[k] x) (F^[k] g) ≤ (L : ℝ) ^ k * dist x g := by
    simpa using (hF.iterate k).dist_le_mul x g
  have hpow : (L : ℝ) ^ k ≤ (L : ℝ) ^ n := pow_le_pow_right₀ hLR hk.le
  calc dist (F^[k] x) (F^[k] g) ≤ (L : ℝ) ^ k * dist x g := hlip
    _ ≤ (L : ℝ) ^ n * (1 / (2 * (N : ℝ))) := by gcongr
    _ < ρ := by
        rw [mul_one_div, div_lt_iff₀ (by positivity)]
        nlinarith [hNlarge, hNR, hρ]

/-- The minimal cardinality of an `(n, ρ)`-dynamical cover of an `L`-Lipschitz self-map of
`Torus 3` is at most `(1/ρ + 2)³ (L³)ⁿ`. -/
theorem coverMincard_le_mul_pow {F : Torus 3 → Torus 3} {L : ℝ≥0} (hL : 1 ≤ L)
    (hF : LipschitzWith L F) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    ((Dynamics.coverMincard F Set.univ { p : Torus 3 × Torus 3 | dist p.1 p.2 < ρ } n : ℕ∞)
        : ℝ≥0∞) ≤ ENNReal.ofReal ((1 / ρ + 2) ^ 3) * ((L : ℝ≥0∞) ^ 3) ^ n := by
  have hLR : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hcov : ((Dynamics.coverMincard F Set.univ
      { p : Torus 3 × Torus 3 | dist p.1 p.2 < ρ } n : ℕ∞) : ℝ≥0∞) ≤
        (((lipschitzNetSize (L : ℝ) ρ n) ^ 3 : ℕ) : ℝ≥0∞) := by
    have hmono := ENat.toENNReal_mono
      ((isDynCoverOf_torusGrid hL hF hρ n).coverMincard_le_card)
    rw [ENat.toENNReal_coe] at hmono
    exact hmono.trans (Nat.cast_le.2 (card_torusGrid_le _))
  refine hcov.trans ?_
  have hL3 : ((L : ℝ≥0∞) ^ 3) ^ n = ENNReal.ofReal (((L : ℝ) ^ n) ^ 3) := by
    rw [← pow_mul, mul_comm 3 n, pow_mul, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_coe_nnreal]
  rw [hL3, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity) (lipschitzNetSize_le hLR hρ n) 3

/-! ## The Lipschitz bound -/

/-- **The Lipschitz bound** `h_top(F) ≤ 3 log L` for a self-map of the three-torus with Lipschitz
constant `L ≥ 1`, [HasselblattKatok02, Proposition 2.5.5], quoted in the proof of
`prop:particle-flow`. -/
theorem coverEntropy_le_three_mul_log {F : Torus 3 → Torus 3} {L : ℝ≥0} (hL : 1 ≤ L)
    (hF : LipschitzWith L F) :
    Dynamics.coverEntropy F Set.univ ≤ ((3 * Real.log L : ℝ) : EReal) := by
  have hLpos : 0 < L := lt_of_lt_of_le one_pos hL
  rw [Dynamics.coverEntropy_eq_iSup_basis Metric.uniformity_basis_dist F Set.univ]
  refine iSup₂_le fun ρ hρ ↦ ?_
  calc Dynamics.coverEntropyEntourage F Set.univ { p : Torus 3 × Torus 3 | dist p.1 p.2 < ρ }
      ≤ ExpGrowth.expGrowthSup (fun n ↦ ((L : ℝ≥0∞) ^ 3) ^ n) :=
        ExpGrowth.expGrowthSup_le_of_eventually_le ENNReal.ofReal_ne_top
          (Eventually.of_forall fun n ↦ coverMincard_le_mul_pow hL hF hρ n)
    _ = ((3 * Real.log L : ℝ) : EReal) := by
        rw [ExpGrowth.expGrowthSup_pow, ENNReal.log_pow, ENNReal.log_of_nnreal hLpos.ne',
          EReal.coe_mul]
        norm_cast

/-! ## Division by `m` -/

/-- **The end of the paper's entropy argument.**  If `m h ≤ 3 log (C (1 + m a))` for every
`m ≥ 1` and `h ≥ 0`, then `h = 0`: divide by `m` and let `m → ∞`. -/
theorem coverEntropy_eq_zero_of_mul_le_log {h : EReal} (h0 : 0 ≤ h) {C a : ℝ} (hC : 0 < C)
    (ha : 0 ≤ a)
    (hle : ∀ m : ℕ, m ≠ 0 → m * h ≤ ((3 * Real.log (C * (1 + m * a)) : ℝ) : EReal)) :
    h = 0 := by
  have htop : h ≠ ⊤ := by
    intro htop
    have h1 := hle 1 one_ne_zero
    rw [htop, Nat.cast_one, one_mul, top_le_iff] at h1
    exact EReal.coe_ne_top _ h1
  have hbot : h ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot h0
  lift h to ℝ using ⟨htop, hbot⟩
  have h0' : 0 ≤ h := by exact_mod_cast h0
  have hle' : ∀ m : ℕ, m ≠ 0 → h ≤ 3 * (Real.log (C * (1 + m * a)) / m) := by
    intro m hm
    have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hm' : (m : ℝ) * h ≤ 3 * Real.log (C * (1 + m * a)) := by exact_mod_cast hle m hm
    rw [← mul_div_assoc, le_div_iff₀ hmpos]
    linarith
  -- `log (C (1 + m a)) / m → 0`
  have hlim : Tendsto (fun m : ℕ ↦ 3 * (Real.log (C * (1 + m * a)) / m)) atTop (nhds 0) := by
    have hupper : Tendsto (fun m : ℕ ↦ 3 * ((Real.log C + Real.log (1 + a) + Real.log m) / m))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ (Real.log C + Real.log (1 + a)) / x) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h3 := ((h1.add h2).const_mul 3).comp tendsto_natCast_atTop_atTop
      simp only [add_zero, mul_zero] at h3
      refine h3.congr fun m ↦ ?_
      simp only [Function.comp_apply]
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ne_atTop 0] with m hm using h0'.trans (hle' m hm)
    · filter_upwards [eventually_ne_atTop 0] with m hm
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
      have hlog : Real.log (C * (1 + m * a)) ≤ Real.log C + Real.log (1 + a) + Real.log m := by
        have hm0 : (m : ℝ) ≠ 0 := by positivity
        have ha0 : (1 + a : ℝ) ≠ 0 := by positivity
        rw [Real.log_mul hC.ne' (by positivity), add_assoc, ← Real.log_mul ha0 hm0]
        gcongr
        nlinarith
      gcongr
  have hh : h ≤ 0 := ge_of_tendsto hlim ((eventually_ne_atTop 0).mono hle')
  exact_mod_cast le_antisymm hh h0'

end

end FastDynamo
