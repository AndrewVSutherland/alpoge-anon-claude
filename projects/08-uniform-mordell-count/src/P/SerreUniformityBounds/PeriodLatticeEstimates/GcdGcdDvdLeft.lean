module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.EvalIffLogCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairLatticeTheory

open AbcStatement Matrix

namespace PrimeZModCondition_30

theorem memOfPredEqMatrixEq {p : ℕ} [Fact p.Prime] (c : ZMod p) (hc : c ≠ 0) (w : Fin 2 → ZMod p) :
    matrixZMod_6 (c • w) = matrixZMod_6 w := by
  ext a
  simp only [matrixZMod_6, Set.mem_ofPred_eq, Matrix.smul_vecMul]
  refine exists_congr fun t => ?_
  rw [smul_comm t c w, smul_right_inj hc]

end PrimeZModCondition_30

open PrimeZModCondition_30 in
theorem gcdGcdDvdLeft_2 : PrimeZModCondition_30 := by
  intro p _ ν hν
  set g : ℕ := Int.gcd (ν 0) (ν 1) with hg
  have hGcdDvdLeftIdentity_2 : (g : ℤ) ∣ ν 0 := Int.gcd_dvd_left ..
  have hGcdDvdRightIdentity_4 : (g : ℤ) ∣ ν 1 := Int.gcd_dvd_right ..
  obtain ⟨a, ha⟩ := hGcdDvdLeftIdentity_2
  obtain ⟨b, hb⟩ := hGcdDvdRightIdentity_4
  have hg0 : g ≠ 0 := by
    intro h0
    apply hν
    funext i
    fin_cases i <;> simp [ha, hb, h0]
  have hrootsInProof_8 : (g : ℤ) = ν 0 * Int.gcdA (ν 0) (ν 1) + ν 1 * Int.gcdB (ν 0) (ν 1) :=
    Int.gcd_eq_gcd_ab _ _
  have honeImpl : a * Int.gcdA (ν 0) (ν 1) + b * Int.gcdB (ν 0) (ν 1) = 1 := by
    have hgzImpl : (g : ℤ) ≠ 0 := by exact_mod_cast hg0
    apply mul_left_cancel₀ hgzImpl
    generalize Int.gcdA (ν 0) (ν 1) = A at hrootsInProof_8 ⊢
    generalize Int.gcdB (ν 0) (ν 1) = B at hrootsInProof_8 ⊢
    rw [ha, hb] at hrootsInProof_8
    linear_combination -hrootsInProof_8
  have periodPair : (fun i => (ν i : ZMod p)) = (g : ZMod p) • ![(a : ZMod p), b] := by
    funext i
    fin_cases i <;> simp [ha, hb]
  have hgp : (g : ZMod p) ≠ 0 := by
    intro h0
    apply hν
    rw [periodPair, h0, zero_smul]
  refine ⟨a, b, -Int.gcdB (ν 0) (ν 1), Int.gcdA (ν 0) (ν 1), by linarith, ?_, ?_, ?_⟩
  · have h0 : a.natAbs ≤ (ν 0).natAbs := by
      rw [ha, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hg0)
    have h1 : b.natAbs ≤ (ν 1).natAbs := by
      rw [hb, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hg0)
    omega
  · intro h0
    apply hν
    rw [periodPair, h0, smul_zero]
  · rw [periodPair, memOfPredEqMatrixEq _ hgp]

end Corollaries.EllipticTranscendence.PeriodPairLatticeTheory
