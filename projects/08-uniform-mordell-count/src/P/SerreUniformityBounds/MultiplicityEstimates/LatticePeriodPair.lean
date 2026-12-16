module
public import P.SerreUniformityBounds.MultiplicityEstimates.CorollariesCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.ToAffinePointTheory

namespace PeriodPairLatticeCondition_20

theorem linearIndependentInProof_20 (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) :
    LinearIndependent ℝ ![u * L.ω₁, u * L.ω₂] := by
  have hinj : Function.Injective ((LinearMap.mulLeft ℂ u).restrictScalars ℝ) := by
    intro a b h
    simpa [hu] using h
  have h := L.indep.map' ((LinearMap.mulLeft ℂ u).restrictScalars ℝ) (LinearMap.ker_eq_bot.mpr hinj)
  convert h using 1
  ext i
  fin_cases i <;> simp

noncomputable def periodPair_19 (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) : PeriodPair :=
  ⟨u * L.ω₁, u * L.ω₂, linearIndependentInProof_20 L hu⟩

theorem periodPairIffLattice_7 (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) (z : ℂ) :
    z ∈ (periodPair_19 L hu).lattice ↔ u⁻¹ * z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, periodPair_19]
  constructor
  · rintro ⟨m, n, h⟩
    exact ⟨m, n, by rw [← h]; field_simp⟩
  · rintro ⟨m, n, h⟩
    refine ⟨m, n, ?_⟩
    have : z = u * (u⁻¹ * z) := by field_simp
    rw [this, ← h]; ring

noncomputable def latticePeriodPair_2 (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) :
    L.lattice ≃ (periodPair_19 L hu).lattice where
  toFun l := ⟨u * l, (periodPairIffLattice_7 L hu _).mpr (by simp [hu])⟩
  invFun l := ⟨u⁻¹ * l, (periodPairIffLattice_7 L hu _).mp l.2⟩
  left_inv l := by ext; simp [hu]
  right_inv l := by ext; simp [hu]

theorem periodPairEqLattice_2 (L : PeriodPair) {u : ℂ} (hu : u ≠ 0) (f : ℂ → ℂ) :
    ∑' l : (periodPair_19 L hu).lattice, f l = ∑' l : L.lattice, f (u * l) :=
  ((latticePeriodPair_2 L hu).tsum_eq (fun l => f l)).symm

end PeriodPairLatticeCondition_20

open PeriodPairLatticeCondition_20 in
theorem periodPairPeriodPair_2 : PeriodPairLatticeCondition_20 := by
  intro L u hu
  refine ⟨periodPair_19 L hu, rfl, rfl, periodPairIffLattice_7 L hu, ?_, ?_, ?_, ?_⟩
  · intro z
    rw [PeriodPair.weierstrassP, periodPairEqLattice_2 L hu (fun l => 1 / (z - l) ^ 2 - 1 / l ^ 2),
      PeriodPair.weierstrassP, ← tsum_mul_left]
    congr 1; ext l
    have : z - u * l = u * (u⁻¹ * z - l) := by field_simp
    rw [this]; simp only [one_div, mul_pow, mul_inv, inv_pow]; ring
  · intro z
    rw [PeriodPair.derivWeierstrassP, periodPairEqLattice_2 L hu (fun l => 2 / (z - l) ^ 3),
      PeriodPair.derivWeierstrassP, mul_neg, ← tsum_mul_left]
    congr 2; ext l
    have : z - u * l = u * (u⁻¹ * z - l) := by field_simp
    rw [this]; simp only [div_eq_mul_inv, mul_pow, mul_inv, inv_pow]; ring
  · rw [PeriodPair.g₂, PeriodPair.g₂, PeriodPair.G, PeriodPair.G,
      periodPairEqLattice_2 L hu (fun l => (l ^ 4)⁻¹), ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    congr 1; ext l
    simp only [mul_pow, mul_inv, inv_pow]; ring
  · rw [PeriodPair.g₃, PeriodPair.g₃, PeriodPair.G, PeriodPair.G,
      periodPairEqLattice_2 L hu (fun l => (l ^ 6)⁻¹), ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    congr 1; ext l
    simp only [mul_pow, mul_inv, inv_pow]; ring

end Corollaries.EllipticTranscendence.ToAffinePointTheory
