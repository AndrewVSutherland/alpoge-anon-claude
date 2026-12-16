import P.SerreUniformityBounds.WeilRepresentationForms.ModularForm4
import P.SzpiroConjecture.MinimalDiscriminants.OneBound
import P.SerreUniformityBounds.PeriodLatticeEstimates.NormBound
import P.SerreUniformityBounds.PeriodLatticeEstimates.SubgroupCenter
import P.EllipticGaloisImages.AuxiliaryFunctionBounds.PosPole2

namespace Arithmetic.SubTranscendentalCondition.ToBlocksCondition

open AbcStatement Corollaries Corollaries.LargeModPImage Corollaries.WeierstrassCurveBaseChangeTheory Corollaries.EllipticTranscendence Module NumberField

theorem posPoleCardCondition_2 : PrimeZModCondition_29 :=
  posPole_2 cardCondition_40 corollariesInProof_39 cardCondition_2.1 cardCondition_2.2.1 cardCondition_2.2.2.2.2.2
    redHequiv countIdentity corollariesSumCongr arithmeticFunction_2
    cardCondition_2.2.2.1

theorem subgroupCenter_3 : NumberFieldWeierstrassCurveCondition_33 (10 ^ 700) 120 :=
  (normBoundInProof_46 cRelationLinearCombination corollariesInProof_67 hevenLatticeHsurjLattice
    WeierstrassCurveBaseChangeTheory.corollariesInProof_34 existsPrimeOrderOfDvdCardOut subgroupCenter).2

def arithmeticInProof_256 (d : ℕ) : ℕ := 2 ^ 2 ^ (17500 * 2 ^ d)

def degreeBoundImpl (B : ℕ → ℕ) (d : ℕ) : ℕ := 1000 * B (60 * d ^ 2) + arithmeticInProof_256 d ^ 600

theorem monotoneInProof_80 : Monotone arithmeticInProof_256 := fun _ _ h =>
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos h)))

theorem powBoundInProof_1238 (d : ℕ) : 10 ^ 30 * d ^ 7 ≤ arithmeticInProof_256 d := by
  have hd : d < 2 ^ d := Nat.lt_two_pow_self
  calc 10 ^ 30 * d ^ 7 = 10 ^ 30 * d ^ 6 * d := by ring
    _ ≤ 10 ^ 54 * d ^ 6 * 2 ^ d := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) hd.le
    _ ≤ arithmeticInProof_256 d := sizeLeTower (by omega)

theorem degreeBoundInProof_7 (h0 : CorollariesCondition_117) (h1 : NumberFieldLogCondition_16) (h2 : NumberFieldWeierstrassCurveCondition_61)
    (h3 : CorollariesCondition_134) (h4 : PrimeMatrixCondition_12) (h5 : FrameCondition_3) (h6Impl : NumberFieldWeierstrassCurveCondition_39)
    (h7 : NumberFieldIsGaloisCondition_30) (h8Impl : FrameConditionCondition_4) (B : ℕ → ℕ) (hB : NumberFieldWeierstrassCurveCondition_2 B) :
    NumberFieldWeierstrassCurveCondition_47 (degreeBoundImpl B) :=
  h2 (h0 hevenLatticeHsurjLattice addEquivOfBijective existsPrimeOrderOfDvdCardOut subgroupCenter)
    h1 (h8Impl h5 h7 h6Impl h4 (h3 posPoleCardCondition_2)) primeHdiagPosHA
    (logDivNonneg logBound_180) subgroupCenter_3
    (fun F _ _ W p hΔ hp h5 hN =>
      have hs := corollariesInProof_153 F W p hp h5 hN
      ⟨hs, by simpa [corollariesInProof_10] using corollariesInProof_83 F W p hΔ hp (by omega) hs⟩)
    arithmeticInProof_256 B monotoneInProof_80 (fun d => ⟨powBoundInProof_1238 d, relativeInequalityAt_8 d⟩) hB

theorem addGt_73 {B : ℕ → ℕ} (h : NumberFieldWeierstrassCurveCondition_47 B) :
    NumberFieldWeierstrassCurveCondition_4 fun d _ => B d + 20 := fun F _ _ W p hΔ hValueNonneg_31 hp hB hD =>
  evenZModArithmeticVariants F W p hΔ hp (le_trans (Nat.le_add_left _ _) hB.le) hD
    (h F W p hΔ hValueNonneg_31 hp (lt_of_le_of_lt (Nat.le_add_right _ _) hB))

end Arithmetic.SubTranscendentalCondition.ToBlocksCondition
