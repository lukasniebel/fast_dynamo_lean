/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Global.TorusGlobalRieszNonzero

/-!
# `prop:global-spectral-transfer` on a selected cell

The statement and the proof of `prop:global-spectral-transfer` in the paper.  Combining

* `lem:global-contour-resolvent` — `Γ_τ ⊂ ρ(A_{ε,K_n})`
  (`TorusGlobalRieszNonzero.cellContourResolvent`), and
* `lem:global-riesz-nonzero` — `Q_{ε,n} ≠ 0` for every `n ≥ 0`, with no enlargement of `K_0`
  (`TorusGlobalRieszNonzero.rieszProjection_ne_zero_cell`),

with `lem:torus-sector-basic` (the resolvent is compact, so the spectrum inside `Γ_τ` consists of
isolated eigenvalues of finite algebraic multiplicity) gives an eigenvalue of `A_{ε,K_n}` inside
`Γ_τ`.  Translation by `-iτ` preserves real parts, so every eigenvalue in this region has real
part at least `g_*`.  `globalSpectralTransfer_cell` states the three conclusions together.

The finish bridge `lem:axial-recovery` turns the two-component eigenpair into a three-component
eigenpair of `reducedInductionOperator` with `fixedSectorDivergence K b = 0`, i.e. into the
divergence-free field the main theorem consumes.

Everything is stated for one selected cell, i.e. for one value of the bundled data
`TorusSelectedContourIdentity.SelectedCellData`.  The paper's quantification over every `ε` and
every `n` with `ε/ℓ_n² ∈ I` is in `Global/GlobalSpectralTransferConcrete.lean`.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open Complex MeasureTheory Metric Set

namespace TorusGlobalSpectralTransfer

open HorizontalSpectralExtraction
open ParametrixNeumannCorrection
open TorusChartC2Transfer
open TorusGlobalRieszNonzero
open TorusParametrixError
open TorusSelectedContourIdentity
open TorusSelectedWitness
open TorusTwoSummandParametrix

variable {v : WholePlaneVelocityCoefficients} {s : WholePlaneExactScalingParameters}
  {u ubg : TransverseRealW1Inf} {p : WholePlane} {R deltaUpper bound Lstar : ℝ}
  {Gamma : SpectralCircle}

/-- **`prop:global-spectral-transfer`** at a selected cell: `Γ_τ ⊂ ρ(A_{ε,K_n})`,
`Q_{ε,n} ≠ 0`, and `A_{ε,K_n}` has an eigenvalue inside `Γ_τ`, with real part at least `g_*`.

The hypotheses are the bundled cell datum `C`, the two numerical thresholds `hmaj`
(error majorant `< 1`, cf. `eq:error-small`) and `hquarter` (the `< 1/4` of
`eq:global-projection-error`), and the seed witness `f_*` of `prop:local-seed` with its three
properties: unit norm, support in `D̄(0, L_*)` transported by `eq:scaled-witness-support`, and
`eq:local-spectral-witness`.  The choice of `K_0` that discharges them is made in
`Global/GlobalSpectralTransferConcrete.lean`. -/
theorem globalSpectralTransfer_cell
    (C : SelectedCellData v s u ubg p R deltaUpper bound Gamma) (heps : 0 < s.epsilon)
    (hmaj : cellErrorMajorant C < 1) (fstar : WholePlaneC2L2) (hnorm : ‖fstar‖ = 1)
    (hsupp : ∀ᵐ y ∂volume, Lstar < ‖y‖ → (fstar : WholePlane → C2) y = 0)
    (hfit : Lstar * s.ell ≤ R / 5)
    (hproj : 1 / 2 < (inner ℂ (C.localBound.resolvent.rieszProjection fstar) fstar : ℂ).re)
    (hquarter : Gamma.radius * (cellParametrixBound C *
      (cellErrorMajorant C / (1 - cellErrorMajorant C))) < 1 / 4) :
    ∃ h : HasResolventOn (horizontalInductionOperator u s.epsilon s.K)
        (backgroundShiftedContour Gamma s.tau).boundary,
      h.rieszProjection ≠ 0 ∧
        ∃ (lam : ℂ) (hfun : TransverseC2H2),
          lam ∈ ball (backgroundShiftedContour Gamma s.tau).center
              (backgroundShiftedContour Gamma s.tau).radius ∧
            Gamma.growthFloor ≤ lam.re ∧
              (horizontalInductionOperator u s.epsilon s.K).IsEigenpair lam hfun := by
  have hne := rieszProjection_ne_zero_cell C heps hmaj fstar hnorm hsupp hfit hproj hquarter
  obtain ⟨lam, hfun, hball, heigen⟩ :=
    exists_horizontalInduction_eigenpair_mem_ball_of_rieszProjection_ne_zero
      u s.epsilon s.K (backgroundShiftedContour Gamma s.tau) (cellContourResolvent C heps hmaj)
      hne
  have hfloor := SpectralCircle.growthFloor_le_re_of_mem_ball hball
  rw [backgroundShiftedContour_growthFloor] at hfloor
  exact ⟨cellContourResolvent C heps hmaj, hne, lam, hfun, hball, hfloor, heigen⟩

/-- The eigenpair of `prop:global-spectral-transfer` alone: an eigenvalue of real part at least
the growth floor `g_*` of the seed contour, with an `H²(T²; ℂ²)` eigenfunction. -/
theorem exists_growing_horizontalInduction_eigenpair_cell
    (C : SelectedCellData v s u ubg p R deltaUpper bound Gamma) (heps : 0 < s.epsilon)
    (hmaj : cellErrorMajorant C < 1) (fstar : WholePlaneC2L2) (hnorm : ‖fstar‖ = 1)
    (hsupp : ∀ᵐ y ∂volume, Lstar < ‖y‖ → (fstar : WholePlane → C2) y = 0)
    (hfit : Lstar * s.ell ≤ R / 5)
    (hproj : 1 / 2 < (inner ℂ (C.localBound.resolvent.rieszProjection fstar) fstar : ℂ).re)
    (hquarter : Gamma.radius * (cellParametrixBound C *
      (cellErrorMajorant C / (1 - cellErrorMajorant C))) < 1 / 4) :
    ∃ (lam : ℂ) (hfun : TransverseC2H2),
      Gamma.growthFloor ≤ lam.re ∧
        (horizontalInductionOperator u s.epsilon s.K).IsEigenpair lam hfun := by
  obtain ⟨-, -, lam, hfun, -, hfloor, heigen⟩ :=
    globalSpectralTransfer_cell C heps hmaj fstar hnorm hsupp hfit hproj hquarter
  exact ⟨lam, hfun, hfloor, heigen⟩

/-- **`prop:global-spectral-transfer`, three-component form**: the same eigenvalue carries an
eigenfunction of the reduced induction operator with vanishing fixed-sector divergence, through
the finish bridge `lem:axial-recovery` of `FastDynamo/Finish/AxialRecovery.lean`. -/
theorem exists_growing_reducedInduction_eigenpair_cell
    (C : SelectedCellData v s u ubg p R deltaUpper bound Gamma)
    (hdiv : IsTransverseDivergenceFree u) (heps : 0 < s.epsilon) (hK : s.K ≠ 0)
    (hmaj : cellErrorMajorant C < 1) (fstar : WholePlaneC2L2) (hnorm : ‖fstar‖ = 1)
    (hsupp : ∀ᵐ y ∂volume, Lstar < ‖y‖ → (fstar : WholePlane → C2) y = 0)
    (hfit : Lstar * s.ell ≤ R / 5)
    (hproj : 1 / 2 < (inner ℂ (C.localBound.resolvent.rieszProjection fstar) fstar : ℂ).re)
    (hquarter : Gamma.radius * (cellParametrixBound C *
      (cellErrorMajorant C / (1 - cellErrorMajorant C))) < 1 / 4) :
    ∃ (lam : ℂ) (b : TransverseC3H2),
      Gamma.growthFloor ≤ lam.re ∧
        (reducedInductionOperator u s.epsilon s.K).IsEigenpair lam b ∧
          (productInductionOperator u s.epsilon).IsEigenpair lam (axialLiftH2 s.K b) ∧
            fixedSectorDivergence s.K b = 0 ∧
              productDivergenceFromH2 (axialLiftH2 s.K b) = 0 := by
  obtain ⟨lam, b, hfloor, hred, hprod, hsector, hlift⟩ :=
    exists_growing_reducedInduction_eigenpair_of_horizontal_rieszProjection_ne_zero_full
      u hdiv heps hK (backgroundShiftedContour Gamma s.tau) (cellContourResolvent C heps hmaj)
      (rieszProjection_ne_zero_cell C heps hmaj fstar hnorm hsupp hfit hproj hquarter)
  refine ⟨lam, b, ?_, hred, hprod, hsector, hlift⟩
  rwa [backgroundShiftedContour_growthFloor] at hfloor

end TorusGlobalSpectralTransfer

end

end FastDynamo
