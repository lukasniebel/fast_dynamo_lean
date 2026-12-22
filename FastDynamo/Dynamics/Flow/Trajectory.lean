/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Dynamics.Flow.CauchyLipschitz
public import FastDynamo.Dynamics.Flow.TorusFlow
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The trajectories of the constructed velocity

The proof of `prop:particle-flow` follows a trajectory `(y, x₃)` of the velocity.  In the `n`-th
cell `u = (ω_n(r) (y - p_n)^⊥, g_n(r))` with `r = |y - p_n|`, so along the trajectory

```
  d/dt |y - p_n|² = 2 ω_n(r) (y - p_n) · (y - p_n)^⊥ = 0 .
```

Hence `r` is invariant, the trajectory does not cross the boundary of the cell, the polar angle and
the axial coordinate move at the constant speeds `ω_n(r)` and `g_n(r)`, and this is
`eq:explicit-particle-flow`.  Outside the cells the velocity vanishes and the flow is the identity.

This module carries out that argument for an arbitrary solution of the flow equation on the
universal cover, and concludes that the solution is given by the explicit formula
(`eq_literalFlowLift_of_hasDerivAt`).

## Contents

* `literalVelocity_literalTorusPoint` and its companions — the velocity at a lifted point is the
  chart-side velocity at the recentred point.
* `exists_lipschitzWith_literalVelocity` — the velocity is Lipschitz for every real `tau`
  (`lem:global-velocity`; the explicit constant of
  `lipschitzWith_literalVelocity_parameterizedFullGlobalRealTorusSource` is stated for
  `0 ≤ tau`, and the velocity is affine in `tau`).
* `hasDerivAt_sq_norm_sub_cellCenter` — `d/dt |y - p_n|² = 0` in the cell.
* `mem_bufferDisk_and_norm_eq_of_hasDerivAt` — the trajectory stays in the cell and `r` is
  invariant.  `bufferDisk` is a disc of the sup metric of the chart `ℝ × ℝ`, so the invariance of
  the Euclidean radius keeps the trajectory in it only where the angular profile does not vanish;
  where it vanishes, the point does not move.
* `eq_cellTransverseFlow_of_hasDerivAt`, `eq_add_cellAxialDisplacement_of_hasDerivAt` — constant
  angular and axial speed, and the explicit formula in the cell.
* `eq_literalFlowLift_of_hasDerivAt` — every solution of the flow equation on `ℝ³` is
  `t ↦ literalFlowLift … t a`, `a` its value at time `0`.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open Filter Metric Set
open scoped NNReal Topology

namespace ScaleFamily.TorusCellPlacement

open FullVelocityConcrete
open UnitBoxPeriodization

variable {p : LocalSeedParameters} {r : ScaleRatios p}
variable (h : PonomarenkoSmoothingWidth)
variable (P : TorusCellPlacement (r := r) (1 + (h : ℝ)))
variable (angularSpeed axialSpeed tau : ℝ)

/-! ## The velocity read on the universal cover -/

/-- Where the active integer translate is the trivial one, the periodised velocity is the
chart-side velocity itself. -/
theorem parameterizedFullGlobalPeriodizedRealSource_eq_of_localTranslationIndex_eq_zero
    {x : ℝ × ℝ} (hx : localTranslationIndex x = 0) :
    parameterizedFullGlobalPeriodizedRealSource h P angularSpeed axialSpeed tau x =
      parameterizedFullGlobalEuclideanRealSource h P angularSpeed axialSpeed tau x :=
  (eventuallyEq_self_of_localTranslationIndex_eq_zero
    (supportedInPlacementChart_parameterizedFullGlobalEuclideanRealSource
      h P angularSpeed axialSpeed tau) hx).eq_of_nhds

/-- The periodised velocity is unchanged by the integer vector `chartTranslation z`. -/
theorem parameterizedFullGlobalPeriodizedRealSource_add_chartTranslation (y z : ℝ × ℝ) :
    parameterizedFullGlobalPeriodizedRealSource h P angularSpeed axialSpeed tau
        (y + chartTranslation z) =
      parameterizedFullGlobalPeriodizedRealSource h P angularSpeed axialSpeed tau y :=
  isLatticePeriodic_parameterizedFullGlobalPeriodizedRealSource h P angularSpeed axialSpeed tau
    y (localTranslationIndex z).1 (localTranslationIndex z).2

/-- The periodised velocity is the chart-side velocity at the recentred point. -/
theorem parameterizedFullGlobalPeriodizedRealSource_eq_sub_chartTranslation (x : ℝ × ℝ) :
    parameterizedFullGlobalPeriodizedRealSource h P angularSpeed axialSpeed tau x =
      parameterizedFullGlobalEuclideanRealSource h P angularSpeed axialSpeed tau
        (x - chartTranslation x) := by
  rw [← parameterizedFullGlobalPeriodizedRealSource_eq_of_localTranslationIndex_eq_zero h P
      angularSpeed axialSpeed tau (localTranslationIndex_sub_chartTranslation x),
    ← parameterizedFullGlobalPeriodizedRealSource_add_chartTranslation h P angularSpeed axialSpeed
      tau (x - chartTranslation x) x, sub_add_cancel]

/-- **The velocity of the main theorem, read at a lifted point.**  The axially independent
extension of the torus-side velocity, evaluated at `literalTorusPoint a`, is the periodised
chart-side velocity evaluated at the transverse coordinates `(a 0, a 1)` of the lift. -/
theorem literalVelocity_literalTorusPoint (a : R3) :
    literalVelocity (parameterizedFullGlobalRealTorusSource h P angularSpeed axialSpeed tau)
        (literalTorusPoint a) =
      parameterizedFullGlobalPeriodizedRealSource h P angularSpeed axialSpeed tau (a 0, a 1) := by
  show parameterizedFullGlobalRealTorusSource h P angularSpeed axialSpeed tau
      (fun j : Fin 2 ↦ literalTorusPoint a j.castSucc) = _
  rw [literalTorusPoint_castSucc a, parameterizedFullGlobalRealTorusSource_transverseTorusPoint]

/-! ## The velocity is Lipschitz for every real `tau` -/

/-- The chart-side velocity is affine in `tau`, the axial amplitudes `a_n` being linear in it. -/
theorem parameterizedFullGlobalEuclideanRealSource_eq_two_smul_sub (x : ℝ × ℝ) :
    parameterizedFullGlobalEuclideanRealSource h P angularSpeed axialSpeed tau x =
      (2 : ℝ) • parameterizedFullGlobalEuclideanRealSource h P angularSpeed axialSpeed 0 x -
        parameterizedFullGlobalEuclideanRealSource h P angularSpeed axialSpeed (-tau) x := by
  by_cases hbuf : ∃ n : ℕ, x ∈ P.scaleFamily.bufferDisk n
  · obtain ⟨n, hn⟩ := hbuf
    simp only [parameterizedFullGlobalEuclideanRealSource_eq_cell_of_mem_bufferDisk _ _ _ _ _ hn]
    refine r3_ext ?_ ?_ ?_
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        parameterizedFullEuclideanCellRealSource_apply_zero]
      ring
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        parameterizedFullEuclideanCellRealSource_apply_one]
      ring
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        parameterizedFullEuclideanCellRealSource_apply_two, cellAxialSpeed,
        ScaleFamily.axialAmplitude]
      ring
  · push Not at hbuf
    simp only [parameterizedFullGlobalEuclideanRealSource_eq_zero_of_outside_buffers _ _ _ _ _ hbuf,
      smul_zero, sub_zero]

/-- **The constructed velocity is Lipschitz on the literal three-torus**, for every real `tau`
(`lem:global-velocity`). -/
theorem exists_lipschitzWith_literalVelocity :
    ∃ K : ℝ≥0, LipschitzWith K
      (literalVelocity
        (parameterizedFullGlobalRealTorusSource h P angularSpeed axialSpeed tau)) := by
  rcases le_total 0 tau with htau | htau
  · exact ⟨_, lipschitzWith_literalVelocity_parameterizedFullGlobalRealTorusSource h P angularSpeed
      axialSpeed tau htau⟩
  · have h0 := lipschitzWith_literalVelocity_parameterizedFullGlobalRealTorusSource h P angularSpeed
      axialSpeed 0 le_rfl
    have hneg := lipschitzWith_literalVelocity_parameterizedFullGlobalRealTorusSource h P
      angularSpeed axialSpeed (-tau) (neg_nonneg.2 htau)
    have hfun : literalVelocity
        (parameterizedFullGlobalRealTorusSource h P angularSpeed axialSpeed tau) =
        fun x : Torus 3 ↦
          (2 : ℝ) • literalVelocity
              (parameterizedFullGlobalRealTorusSource h P angularSpeed axialSpeed 0) x -
            literalVelocity
              (parameterizedFullGlobalRealTorusSource h P angularSpeed axialSpeed (-tau)) x := by
      funext x
      obtain ⟨a, rfl⟩ := literalTorusPoint_surjective x
      simp only [literalVelocity_literalTorusPoint,
        parameterizedFullGlobalPeriodizedRealSource_eq_sub_chartTranslation]
      exact parameterizedFullGlobalEuclideanRealSource_eq_two_smul_sub h P angularSpeed axialSpeed
        tau _
    rw [hfun]
    exact ⟨_, ((lipschitzWith_smul (2 : ℝ)).comp h0).sub hneg⟩

/-! ## A trajectory in a cell -/

/-- **`d/dt |y - p_n|² = 2 ω (y - p_n) · (y - p_n)^⊥ = 0`** (proof of `prop:particle-flow`): the
squared Euclidean distance to the cell centre has derivative zero at every time at which the
trajectory moves in the angular direction. -/
theorem hasDerivAt_sq_norm_sub_cellCenter (n : ℕ) {y : ℝ → ℝ × ℝ} {ω s : ℝ}
    (hy : HasDerivAt y (ω • perp (y s - P.scaleFamily.cellCenter n)) s) :
    HasDerivAt (fun t : ℝ ↦ ‖pairToWholePlane (y t - P.scaleFamily.cellCenter n)‖ ^ 2) 0 s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (y t - P.scaleFamily.cellCenter n).1)
      (ω * -(y s - P.scaleFamily.cellCenter n).2) s :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hy.sub_const _)
  have h2 : HasDerivAt (fun t : ℝ ↦ (y t - P.scaleFamily.cellCenter n).2)
      (ω * (y s - P.scaleFamily.cellCenter n).1) s :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hy.sub_const _)
  simp only [norm_pairToWholePlane_sq]
  refine ((h1.pow 2).add (h2.pow 2)).congr_deriv ?_
  ring

/-- A curve with derivative zero in a neighbourhood of a time is constant near that time. -/
theorem eventually_eq_of_eventually_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {s : ℝ} (hf : ∀ᶠ t in 𝓝 s, HasDerivAt f 0 t) :
    ∀ᶠ t in 𝓝 s, f t = f s := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hf
  filter_upwards [ball_mem_nhds s hε] with t ht
  refine isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s ε).isPreconnected
    (fun u hu ↦ (hball u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hball u hu).deriv) ht (mem_ball_self hε)

/-- **The radius is invariant and the trajectory does not leave the cell** (proof of
`prop:particle-flow`): a curve which solves the transverse equation of motion of the `n`-th cell as
long as it is in the cell, and starts in it, stays in the cell for all times, at the same Euclidean
distance from the centre.

The set of times at which the radius is the initial one is closed, and open by
`hasDerivAt_sq_norm_sub_cellCenter`: if the initial radius is below the support radius
`(1 + h) ℓ_n` of `ω_n`, the curve is in the cell at such a time.  If the initial radius is at least
`(1 + h) ℓ_n`, the angular speed vanishes along the curve and the same argument applies to the set
of times at which the curve is at its initial point. -/
theorem mem_bufferDisk_and_norm_eq_of_hasDerivAt (n : ℕ) {y : ℝ → ℝ × ℝ} (hyc : Continuous y)
    (hy : ∀ s : ℝ, y s ∈ P.scaleFamily.bufferDisk n → HasDerivAt y
      (cellAngularSpeed h P angularSpeed n (y s) • perp (y s - P.scaleFamily.cellCenter n)) s)
    (h0 : y 0 ∈ P.scaleFamily.bufferDisk n) (t : ℝ) :
    y t ∈ P.scaleFamily.bufferDisk n ∧
      ‖pairToWholePlane (y t - P.scaleFamily.cellCenter n)‖ =
        ‖pairToWholePlane (y 0 - P.scaleFamily.cellCenter n)‖ := by
  have hopen : IsOpen (P.scaleFamily.bufferDisk n) := isOpen_ball
  have hcell : ∀ s : ℝ, y s ∈ P.scaleFamily.bufferDisk n →
      ∀ᶠ u in 𝓝 s, y u ∈ P.scaleFamily.bufferDisk n := fun s hs ↦
    hyc.continuousAt.eventually_mem (hopen.mem_nhds hs)
  have hradius : ∀ s : ℝ, y s ∈ P.scaleFamily.bufferDisk n → ∀ᶠ u in 𝓝 s,
      ‖pairToWholePlane (y u - P.scaleFamily.cellCenter n)‖ =
        ‖pairToWholePlane (y s - P.scaleFamily.cellCenter n)‖ := by
    intro s hs
    have hsq := eventually_eq_of_eventually_hasDerivAt_zero
      ((hcell s hs).mono fun u hu ↦ hasDerivAt_sq_norm_sub_cellCenter h P n (hy u hu))
    filter_upwards [hsq] with u hu
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hu
  have hrc : Continuous fun s : ℝ ↦ ‖pairToWholePlane (y s - P.scaleFamily.cellCenter n)‖ :=
    (pairToWholePlane.continuous.comp (hyc.sub continuous_const)).norm
  by_cases hcore : (1 + (h : ℝ)) * P.scaleFamily.ell n ≤
      ‖pairToWholePlane (y 0 - P.scaleFamily.cellCenter n)‖
  · have hclopen : IsClopen {s : ℝ | y s = y 0} := by
      refine ⟨isClosed_eq hyc continuous_const, isOpen_iff_mem_nhds.2 fun s hs ↦ ?_⟩
      have hs' : y s = y 0 := hs
      have hsb : y s ∈ P.scaleFamily.bufferDisk n := hs' ▸ h0
      have hzero : ∀ᶠ u in 𝓝 s, HasDerivAt y 0 u := by
        filter_upwards [hcell s hsb, hradius s hsb] with u hu hru
        have hω := cellAngularSpeed_eq_zero_of_mul_ell_le_norm h P angularSpeed n
          (x := y u) (by rw [hru, hs']; exact hcore)
        simpa [hω] using hy u hu
      filter_upwards [eventually_eq_of_eventually_hasDerivAt_zero hzero] with u hu
      exact hu.trans hs'
    have ht : y t = y 0 := by
      have : t ∈ {s : ℝ | y s = y 0} := by
        rw [hclopen.eq_univ ⟨0, rfl⟩]
        exact mem_univ t
      exact this
    exact ⟨ht ▸ h0, by rw [ht]⟩
  · have hin : ∀ s : ℝ, ‖pairToWholePlane (y s - P.scaleFamily.cellCenter n)‖ =
        ‖pairToWholePlane (y 0 - P.scaleFamily.cellCenter n)‖ →
        y s ∈ P.scaleFamily.bufferDisk n := fun s hs ↦ by
      by_contra hout
      exact hcore (hs ▸ mul_ell_le_norm_pairToWholePlane_of_not_mem_bufferDisk h P n hout)
    have hclopen : IsClopen {s : ℝ | ‖pairToWholePlane (y s - P.scaleFamily.cellCenter n)‖ =
        ‖pairToWholePlane (y 0 - P.scaleFamily.cellCenter n)‖} := by
      refine ⟨isClosed_eq hrc continuous_const, isOpen_iff_mem_nhds.2 fun s hs ↦ ?_⟩
      filter_upwards [hradius s (hin s hs)] with u hu
      exact hu.trans hs
    have ht : ‖pairToWholePlane (y t - P.scaleFamily.cellCenter n)‖ =
        ‖pairToWholePlane (y 0 - P.scaleFamily.cellCenter n)‖ := by
      have : t ∈ {s : ℝ | ‖pairToWholePlane (y s - P.scaleFamily.cellCenter n)‖ =
          ‖pairToWholePlane (y 0 - P.scaleFamily.cellCenter n)‖} := by
        rw [hclopen.eq_univ ⟨0, rfl⟩]
        exact mem_univ t
      exact this
    exact ⟨hin t ht, ht⟩

/-- **The polar angle moves at constant speed**: a solution of `q' = ω q^⊥` is the rotation
`q(t) = R_{tω} q(0)`.  In the frame rotating with speed `ω` the point is at rest. -/
theorem eq_planeRotate_of_hasDerivAt {q : ℝ → ℝ × ℝ} {ω : ℝ}
    (hq : ∀ s : ℝ, HasDerivAt q (ω • perp (q s)) s) (t : ℝ) : q t = planeRotate (t * ω) (q 0) := by
  have h1 : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ (q u).1) (ω * -(q s).2) s := fun s ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hq s)
  have h2 : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ (q u).2) (ω * (q s).1) s := fun s ↦
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hq s)
  have hrest : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ planeRotate (-(u * ω)) (q u)) 0 s := by
    intro s
    have hangle : HasDerivAt (fun u : ℝ ↦ -(u * ω)) (-ω) s := by
      simpa using (hasDerivAt_mul_const ω).fun_neg
    have hfst := (hangle.cos.mul (h1 s)).sub (hangle.sin.mul (h2 s))
    have hsnd := (hangle.sin.mul (h1 s)).add (hangle.cos.mul (h2 s))
    refine (hfst.prodMk hsnd).congr_deriv ?_
    refine Prod.ext ?_ ?_
    · show _ = (0 : ℝ)
      ring
    · show _ = (0 : ℝ)
      ring
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hrest s).differentiableAt)
    (fun s ↦ (hrest s).deriv) t 0
  have hzero : planeRotate (-(0 * ω)) (q 0) = q 0 := by simp
  have hrot : planeRotate (-(t * ω)) (q t) = q 0 := by simpa only [hzero] using hconst
  rw [← hrot, planeRotate_planeRotate_neg]

/-- **`eq:explicit-particle-flow`, transverse component, for a trajectory in a cell.**  The radius
being invariant, the angular speed is constant along the trajectory, which is therefore
`y(t) = p_n + R_{t ω_n(r)} (y(0) - p_n)`. -/
theorem eq_cellTransverseFlow_of_hasDerivAt (n : ℕ) {y : ℝ → ℝ × ℝ} (hyc : Continuous y)
    (hy : ∀ s : ℝ, y s ∈ P.scaleFamily.bufferDisk n → HasDerivAt y
      (cellAngularSpeed h P angularSpeed n (y s) • perp (y s - P.scaleFamily.cellCenter n)) s)
    (h0 : y 0 ∈ P.scaleFamily.bufferDisk n) (t : ℝ) :
    y t = cellTransverseFlow h P angularSpeed n t (y 0) := by
  have hinv := mem_bufferDisk_and_norm_eq_of_hasDerivAt h P angularSpeed n hyc hy h0
  have hq : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ y u - P.scaleFamily.cellCenter n)
      (cellAngularSpeed h P angularSpeed n (y 0) • perp (y s - P.scaleFamily.cellCenter n)) s := by
    intro s
    rw [← cellAngularSpeed_congr_of_norm_eq h P angularSpeed n (hinv s).2]
    exact (hy s (hinv s).1).sub_const _
  rw [cellTransverseFlow_eq, ← eq_planeRotate_of_hasDerivAt hq t]
  abel

/-- **`eq:explicit-particle-flow`, axial component, for a trajectory in a cell.**  The radius being
invariant, the axial speed is constant along the trajectory, so `x₃(t) = x₃(0) + t g_n(r)`. -/
theorem eq_add_cellAxialDisplacement_of_hasDerivAt (n : ℕ) {y : ℝ → ℝ × ℝ} (hyc : Continuous y)
    (hy : ∀ s : ℝ, y s ∈ P.scaleFamily.bufferDisk n → HasDerivAt y
      (cellAngularSpeed h P angularSpeed n (y s) • perp (y s - P.scaleFamily.cellCenter n)) s)
    (h0 : y 0 ∈ P.scaleFamily.bufferDisk n) {z : ℝ → ℝ}
    (hz : ∀ s : ℝ, y s ∈ P.scaleFamily.bufferDisk n →
      HasDerivAt z (cellAxialSpeed h P axialSpeed tau n (y s)) s) (t : ℝ) :
    z t = z 0 + cellAxialDisplacement h P axialSpeed tau n t (y 0) := by
  have hinv := mem_bufferDisk_and_norm_eq_of_hasDerivAt h P angularSpeed n hyc hy h0
  have hrest : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ ↦ z u - u * cellAxialSpeed h P axialSpeed tau n (y 0)) 0 s := by
    intro s
    have hzs := hz s (hinv s).1
    rw [cellAxialSpeed_congr_of_norm_eq h P axialSpeed tau n (hinv s).2] at hzs
    simpa using hzs.fun_sub (hasDerivAt_mul_const (cellAxialSpeed h P axialSpeed tau n (y 0)))
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hrest s).differentiableAt)
    (fun s ↦ (hrest s).deriv) t 0
  rw [cellAxialDisplacement]
  linarith

/-! ## The solutions of the flow equation -/

/-- **Every trajectory is given by `eq:explicit-particle-flow`** (proof of `prop:particle-flow`): a
solution `γ` of `γ' = u(γ)` on the universal cover is `γ(t) = literalFlowLift … t (γ 0)`.

If the starting point lies in a cell, the trajectory stays in it and its transverse and axial
components are those of `eq_cellTransverseFlow_of_hasDerivAt` and
`eq_add_cellAxialDisplacement_of_hasDerivAt`.  If it lies outside the cells, the velocity vanishes
at it, so the constant curve is the solution through it. -/
theorem eq_literalFlowLift_of_hasDerivAt {γ : ℝ → R3}
    (hγ : ∀ s : ℝ, HasDerivAt γ
      (literalVelocity (parameterizedFullGlobalRealTorusSource h P angularSpeed axialSpeed tau)
        (literalTorusPoint (γ s))) s) (t : ℝ) :
    γ t = literalFlowLift h P angularSpeed axialSpeed tau t (γ 0) := by
  set x : ℝ × ℝ := (γ 0 0, γ 0 1) with hx
  set c : ℝ × ℝ := chartTranslation x with hc
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun s ↦ (hγ s).continuousAt
  by_cases hbuf : ∃ n : ℕ, x - c ∈ P.scaleFamily.bufferDisk n
  · obtain ⟨n, hn⟩ := hbuf
    set y : ℝ → ℝ × ℝ := fun s ↦ flowPairProjection (γ s) - c with hydef
    have hyc : Continuous y := (flowPairProjection.continuous.comp hγc).sub continuous_const
    have hvel : ∀ s : ℝ, y s ∈ P.scaleFamily.bufferDisk n →
        literalVelocity (parameterizedFullGlobalRealTorusSource h P angularSpeed axialSpeed tau)
            (literalTorusPoint (γ s)) =
          parameterizedFullEuclideanCellRealSource h P angularSpeed axialSpeed tau n (y s) := by
      intro s hs
      have hpair : ((γ s 0, γ s 1) : ℝ × ℝ) = y s + chartTranslation x := by
        rw [hydef, ← hc]
        simp
      rw [literalVelocity_literalTorusPoint, hpair,
        parameterizedFullGlobalPeriodizedRealSource_add_chartTranslation,
        parameterizedFullGlobalPeriodizedRealSource_eq_of_localTranslationIndex_eq_zero _ _ _ _ _
          (localTranslationIndex_eq_zero_of_mem_placementChart (P.bufferDisk_subset_chart n hs)),
        parameterizedFullGlobalEuclideanRealSource_eq_cell_of_mem_bufferDisk _ _ _ _ _ hs]
    have hy : ∀ s : ℝ, y s ∈ P.scaleFamily.bufferDisk n → HasDerivAt y
        (cellAngularSpeed h P angularSpeed n (y s) •
          perp (y s - P.scaleFamily.cellCenter n)) s := by
      intro s hs
      have hd := (flowPairProjection.hasFDerivAt.comp_hasDerivAt s (hγ s)).sub_const c
      refine hd.congr_deriv ?_
      rw [hvel s hs, flowPairProjection_apply, parameterizedFullEuclideanCellRealSource_apply_zero,
        parameterizedFullEuclideanCellRealSource_apply_one]
      refine Prod.ext ?_ ?_
      · simp [perp]
        ring
      · simp [perp]
    have hz : ∀ s : ℝ, y s ∈ P.scaleFamily.bufferDisk n →
        HasDerivAt (fun u : ℝ ↦ γ u 2) (cellAxialSpeed h P axialSpeed tau n (y s)) s := by
      intro s hs
      have hd := (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s (hγ s)
      refine hd.congr_deriv ?_
      rw [hvel s hs]
      exact parameterizedFullEuclideanCellRealSource_apply_two h P angularSpeed axialSpeed tau n _
    have h0 : y 0 = x - c := rfl
    have htrans := eq_cellTransverseFlow_of_hasDerivAt h P angularSpeed n hyc hy (h0 ▸ hn) t
    have haxial := eq_add_cellAxialDisplacement_of_hasDerivAt h P angularSpeed axialSpeed tau n hyc
      hy (h0 ▸ hn) hz t
    have hflow : planePeriodizedTransverseFlow h P angularSpeed t x = (γ t 0, γ t 1) := by
      rw [planePeriodizedTransverseFlow_eq, ← hc,
        planeTransverseFlow_eq_cell_of_mem_bufferDisk h P angularSpeed t hn, ← h0, ← htrans, hydef]
      simp
    have hshift : γ 0 2 + planePeriodizedAxialShift h P axialSpeed tau t x = γ t 2 := by
      rw [planePeriodizedAxialShift_eq, ← hc,
        planeAxialShift_eq_cell_of_mem_bufferDisk h P axialSpeed tau t hn, ← h0]
      exact haxial.symm
    refine r3_ext ?_ ?_ ?_
    · exact (congrArg Prod.fst hflow).symm
    · exact (congrArg Prod.snd hflow).symm
    · exact hshift.symm
  · push Not at hbuf
    have hzero : literalVelocity
        (parameterizedFullGlobalRealTorusSource h P angularSpeed axialSpeed tau)
        (literalTorusPoint (γ 0)) = 0 := by
      rw [literalVelocity_literalTorusPoint,
        parameterizedFullGlobalPeriodizedRealSource_eq_sub_chartTranslation]
      exact parameterizedFullGlobalEuclideanRealSource_eq_zero_of_outside_buffers h P angularSpeed
        axialSpeed tau hbuf
    obtain ⟨K, hK⟩ := exists_lipschitzWith_literalVelocity h P angularSpeed axialSpeed tau
    have hconst : γ = fun _ ↦ γ 0 := by
      refine eq_of_hasDerivAt_of_lipschitzWith (hK.comp lipschitzWith_literalTorusPoint) hγ
        (fun s ↦ ?_) rfl
      rw [Function.comp_apply, hzero]
      exact hasDerivAt_const s _
    have hflow : planePeriodizedTransverseFlow h P angularSpeed t x = x := by
      rw [planePeriodizedTransverseFlow_eq, ← hc,
        planeTransverseFlow_eq_self_of_outside_buffers h P angularSpeed t hbuf, sub_add_cancel]
    have hshift : planePeriodizedAxialShift h P axialSpeed tau t x = 0 := by
      rw [planePeriodizedAxialShift_eq, ← hc,
        planeAxialShift_eq_zero_of_outside_buffers h P axialSpeed tau t hbuf]
    rw [congrFun hconst t]
    refine r3_ext ?_ ?_ ?_
    · exact (congrArg Prod.fst hflow).symm
    · exact (congrArg Prod.snd hflow).symm
    · show γ 0 2 = γ 0 2 + planePeriodizedAxialShift h P axialSpeed tau t x
      rw [hshift, add_zero]

end ScaleFamily.TorusCellPlacement

end

end FastDynamo
