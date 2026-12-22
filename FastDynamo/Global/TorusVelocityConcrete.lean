/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Global.TorusChartFourierWeakTransfer

/-!
# The concrete transverse global velocity

This module assembles the rescaled parameterized helical cells on the transverse torus: the
pointwise sum of the cell values and the pointwise sums of the cell derivatives
(`parameterizedHelicalGlobalTorusSource`, `parameterizedHelicalGlobalTorusFirstDerivative`).
Since the buffer discs are pairwise disjoint, at every point at most one summand is non-zero.
The paper's added axial velocities `u_n^ax` (`eq:axial-offset`) are added in
`Global/TorusFullVelocityConcrete.lean`.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open Filter MeasureTheory Set WithLp
open scoped BigOperators ENNReal Topology

namespace ScaleFamily.TorusCellPlacement

variable {p : LocalSeedParameters} {r : ScaleRatios p}

section ConcreteFamily

variable (h : PonomarenkoSmoothingWidth)
variable (P : TorusCellPlacement (r := r) (1 + (h : ℝ)))
variable (angularSpeed axialSpeed : ℝ)

/-- The Euclidean certificate underlying the `n`th concrete torus cell. -/
def parameterizedHelicalEuclideanCellCertificate (n : ℕ) :
    EuclideanCellSourceCertificate P n :=
  parameterizedHelicalCellSourceCertificate
    h P angularSpeed axialSpeed n

/-- The torus source of cell `m` vanishes at every point of a different cell's buffer disc `n`,
because distinct placed buffer discs are pairwise disjoint and the source lives in its own local
core.
-/
private theorem torusSource_eq_zero_on_distinct_buffer
    {m n : ℕ} (hmn : m ≠ n) {q : TransverseTorus}
    (hq : q ∈ P.torusBufferDisk n) :
    (parameterizedHelicalEuclideanCellCertificate
      h P angularSpeed axialSpeed m).torusSource q = 0 := by
  let C := parameterizedHelicalEuclideanCellCertificate
    h P angularSpeed axialSpeed m
  apply C.torusSource_eq_zero_of_not_mem_torusLocalCoreDisk
  intro hcore
  have hbuffer : q ∈ P.torusBufferDisk m :=
    P.torusLocalCoreDisk_subset_torusBufferDisk m hcore
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact (Set.disjoint_left.mp (P.disjoint_torusBufferDisk hlt))
      hbuffer hq
  · exact (Set.disjoint_left.mp (P.disjoint_torusBufferDisk hgt))
      hq hbuffer

/-- Each stored torus first derivative of cell `m` vanishes at every point of a different cell's
buffer disc `n`, by the same disjointness of placed buffers.
-/
private theorem torusFirstDerivative_eq_zero_on_distinct_buffer
    {m n : ℕ} (hmn : m ≠ n) {q : TransverseTorus}
    (hq : q ∈ P.torusBufferDisk n) (j : Fin 2) :
    (parameterizedHelicalEuclideanCellCertificate
      h P angularSpeed axialSpeed m).torusFirstDerivative j q = 0 := by
  let C := parameterizedHelicalEuclideanCellCertificate
    h P angularSpeed axialSpeed m
  apply C.torusFirstDerivative_eq_zero_of_not_mem_torusLocalCoreDisk
  intro hcore
  have hbuffer : q ∈ P.torusBufferDisk m :=
    P.torusLocalCoreDisk_subset_torusBufferDisk m hcore
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact (Set.disjoint_left.mp (P.disjoint_torusBufferDisk hlt))
      hbuffer hq
  · exact (Set.disjoint_left.mp (P.disjoint_torusBufferDisk hgt))
      hq hbuffer

/-- The pointwise complex sum of all concrete transverse cell values. -/
def parameterizedHelicalGlobalTorusSource (q : TransverseTorus) : C3 :=
  ∑' n : ℕ,
    (parameterizedHelicalEuclideanCellCertificate
      h P angularSpeed axialSpeed n).torusSource q

/-- The pointwise complex sum of one coordinate derivative from every cell. -/
def parameterizedHelicalGlobalTorusFirstDerivative
    (j : Fin 2) (q : TransverseTorus) : C3 :=
  ∑' n : ℕ,
    (parameterizedHelicalEuclideanCellCertificate
      h P angularSpeed axialSpeed n).torusFirstDerivative j q

/-- Inside the `n`-th buffer disc the assembled global torus velocity is exactly the single cell
`n`; every other term of the sum vanishes there.
-/
theorem parameterizedHelicalGlobalTorusSource_eq_cell_of_mem_buffer
    {n : ℕ} {q : TransverseTorus} (hq : q ∈ P.torusBufferDisk n) :
    parameterizedHelicalGlobalTorusSource h P angularSpeed axialSpeed q =
      (parameterizedHelicalEuclideanCellCertificate
        h P angularSpeed axialSpeed n).torusSource q := by
  unfold parameterizedHelicalGlobalTorusSource
  exact tsum_eq_single n fun m hmn ↦
    torusSource_eq_zero_on_distinct_buffer
      h P angularSpeed axialSpeed hmn hq

/-- Inside the `n`-th buffer disc each stored first derivative of the assembled global velocity is
exactly that of the single cell `n`.
-/
theorem parameterizedHelicalGlobalTorusFirstDerivative_eq_cell_of_mem_buffer
    {n : ℕ} {q : TransverseTorus} (hq : q ∈ P.torusBufferDisk n)
    (j : Fin 2) :
    parameterizedHelicalGlobalTorusFirstDerivative
        h P angularSpeed axialSpeed j q =
      (parameterizedHelicalEuclideanCellCertificate
        h P angularSpeed axialSpeed n).torusFirstDerivative j q := by
  unfold parameterizedHelicalGlobalTorusFirstDerivative
  exact tsum_eq_single n fun m hmn ↦
    torusFirstDerivative_eq_zero_on_distinct_buffer
      h P angularSpeed axialSpeed hmn hq j

/-- Outside every buffer disc the assembled global torus velocity vanishes. -/
theorem parameterizedHelicalGlobalTorusSource_eq_zero_of_outside_buffers
    {q : TransverseTorus} (hq : ∀ n : ℕ, q ∉ P.torusBufferDisk n) :
    parameterizedHelicalGlobalTorusSource h P angularSpeed axialSpeed q = 0 := by
  unfold parameterizedHelicalGlobalTorusSource
  have hz : ∀ n : ℕ,
      (parameterizedHelicalEuclideanCellCertificate
        h P angularSpeed axialSpeed n).torusSource q = 0 := by
    intro n
    exact (parameterizedHelicalEuclideanCellCertificate
      h P angularSpeed axialSpeed n).torusSource_eq_zero_of_not_mem_torusLocalCoreDisk
        (fun hcore ↦ hq n
          (P.torusLocalCoreDisk_subset_torusBufferDisk n hcore))
  simp_rw [hz]
  exact tsum_zero

/-- Outside every buffer disc each stored first derivative of the assembled global velocity
vanishes.
-/
theorem parameterizedHelicalGlobalTorusFirstDerivative_eq_zero_of_outside_buffers
    {q : TransverseTorus} (hq : ∀ n : ℕ, q ∉ P.torusBufferDisk n)
    (j : Fin 2) :
    parameterizedHelicalGlobalTorusFirstDerivative
        h P angularSpeed axialSpeed j q = 0 := by
  unfold parameterizedHelicalGlobalTorusFirstDerivative
  have hz : ∀ n : ℕ,
      (parameterizedHelicalEuclideanCellCertificate
        h P angularSpeed axialSpeed n).torusFirstDerivative j q = 0 := by
    intro n
    exact (parameterizedHelicalEuclideanCellCertificate
      h P angularSpeed axialSpeed n).torusFirstDerivative_eq_zero_of_not_mem_torusLocalCoreDisk
        j (fun hcore ↦ hq n
          (P.torusLocalCoreDisk_subset_torusBufferDisk n hcore))
  simp_rw [hz]
  exact tsum_zero

/-- Every component of the assembled global torus velocity is pointwise real, as each cell value is.
-/
theorem parameterizedHelicalGlobalTorusSource_pointwiseReal
    (q : TransverseTorus) (i : Fin 3) :
    (parameterizedHelicalGlobalTorusSource
      h P angularSpeed axialSpeed q i).im = 0 := by
  by_cases hbuffer : ∃ n : ℕ, q ∈ P.torusBufferDisk n
  · obtain ⟨n, hn⟩ := hbuffer
    rw [parameterizedHelicalGlobalTorusSource_eq_cell_of_mem_buffer
      h P angularSpeed axialSpeed hn]
    exact (parameterizedHelicalEuclideanCellCertificate
      h P angularSpeed axialSpeed n).torusSource_pointwiseReal q i
  · push Not at hbuffer
    rw [parameterizedHelicalGlobalTorusSource_eq_zero_of_outside_buffers
      h P angularSpeed axialSpeed hbuffer]
    simp

/-- Every component of each stored first derivative of the assembled global torus velocity is
pointwise real.
-/
theorem parameterizedHelicalGlobalTorusFirstDerivative_pointwiseReal
    (j : Fin 2) (q : TransverseTorus) (i : Fin 3) :
    (parameterizedHelicalGlobalTorusFirstDerivative
      h P angularSpeed axialSpeed j q i).im = 0 := by
  by_cases hbuffer : ∃ n : ℕ, q ∈ P.torusBufferDisk n
  · obtain ⟨n, hn⟩ := hbuffer
    rw [parameterizedHelicalGlobalTorusFirstDerivative_eq_cell_of_mem_buffer
      h P angularSpeed axialSpeed hn j]
    exact (parameterizedHelicalEuclideanCellCertificate
      h P angularSpeed axialSpeed n).torusFirstDerivative_pointwiseReal j q i
  · push Not at hbuffer
    rw [parameterizedHelicalGlobalTorusFirstDerivative_eq_zero_of_outside_buffers
      h P angularSpeed axialSpeed hbuffer j]
    simp

/-- The assembled global torus velocity is pointwise transversely divergence free: the stored
derivatives satisfy `∂₀v₀ + ∂₁v₁ = 0` at every torus point, inherited from each individual cell.
-/
theorem parameterizedHelicalGlobalTorusFirstDerivative_transverseDivergence
    (q : TransverseTorus) :
    parameterizedHelicalGlobalTorusFirstDerivative
          h P angularSpeed axialSpeed 0 q 0 +
      parameterizedHelicalGlobalTorusFirstDerivative
          h P angularSpeed axialSpeed 1 q 1 = 0 := by
  by_cases hbuffer : ∃ n : ℕ, q ∈ P.torusBufferDisk n
  · obtain ⟨n, hn⟩ := hbuffer
    rw [parameterizedHelicalGlobalTorusFirstDerivative_eq_cell_of_mem_buffer
        h P angularSpeed axialSpeed hn 0,
      parameterizedHelicalGlobalTorusFirstDerivative_eq_cell_of_mem_buffer
        h P angularSpeed axialSpeed hn 1]
    exact (parameterizedHelicalEuclideanCellCertificate
      h P angularSpeed axialSpeed n).torusFirstDerivative_transverseDivergence q
  · push Not at hbuffer
    rw [parameterizedHelicalGlobalTorusFirstDerivative_eq_zero_of_outside_buffers
        h P angularSpeed axialSpeed hbuffer 0,
      parameterizedHelicalGlobalTorusFirstDerivative_eq_zero_of_outside_buffers
        h P angularSpeed axialSpeed hbuffer 1]
    simp

end ConcreteFamily

end ScaleFamily.TorusCellPlacement

end

end FastDynamo
