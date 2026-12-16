import P.SerreUniformityBounds.PeriodLatticeEstimates.DegreeBound
import P.EllipticTranscendence.AuxiliaryFunctionBounds.Arithmetic2
import P.EllipticTranscendence.AuxiliaryFunctionBounds.StrongUniformity

namespace Arithmetic.SubTranscendentalCondition.ToBlocksCondition

open Corollaries Corollaries.LargeModPImage Arithmetic.SubTranscendentalCondition.AddSubmonoidTendstoCondition Module NumberField

theorem powBoundInProof_1588 {a b c : ℕ} (ha : a + 1 ≤ c) (hb : b + 10 ≤ a) (h4 : 4 ≤ a) :
    1000 * 2 ^ 2 ^ a + (2 ^ 2 ^ b) ^ 600 + 20 ≤ 2 ^ 2 ^ c := by
  have h1 : (2 ^ 2 ^ b) ^ 600 ≤ 2 ^ 2 ^ a := by
    rw [← pow_mul]
    refine Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.pow_le_pow_right two_pos hb))
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (by norm_num)
  have h2 : 2 ^ 2 ^ 4 ≤ 2 ^ 2 ^ a := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h4)
  have h3 : 2 ^ 2 ^ a * 2 ^ 2 ^ a ≤ 2 ^ 2 ^ c := by
    rw [← pow_add, ← mul_two, ← pow_succ]
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ha)
  have h5 := Nat.mul_le_mul_right (2 ^ 2 ^ a) h2
  omega

theorem logBound_168 {d : ℕ} (hd : 1 ≤ d) :
    degreeBoundImpl arithmeticInProof_145 d + 20 ≤ 2 ^ 2 ^ 2 ^ (360 * d ^ 2 + 13) := by
  have h1 : 6 * (60 * d ^ 2) = 360 * d ^ 2 := by ring
  have h2 : 2 ^ (d + 2) ≤ 2 ^ (360 * d ^ 2) := Nat.pow_le_pow_right two_pos (by nlinarith)
  have h3 : 0 < 2 ^ d := Nat.two_pow_pos d
  unfold degreeBoundImpl arithmeticInProof_145 arithmeticInProof_256
  rw [h1]
  rw [pow_add] at h2
  refine powBoundInProof_1588 ?_ (by omega) (by omega)
  rw [pow_add]
  omega

theorem strongUniformity (h : NumberFieldWeierstrassCurveCondition_47 (degreeBoundImpl arithmeticInProof_145)) : StrongUniformity := by
  intro F _ _ W p hΔ hValueNonneg_31 hp hB
  have hlt := (logBound_168 finrank_pos).trans_lt hB
  by_cases hD : (p : ℤ) ∣ discr F
  · obtain ⟨e, he, hg⟩ := h F W p hΔ hValueNonneg_31 hp (lt_of_le_of_lt (Nat.le_add_right _ _) hlt)
    exact ⟨e, he, fun g hdetImpl => hg ⟨g, hdetImpl.resolve_right (not_not.2 hD)⟩⟩
  · obtain ⟨e, he, hg⟩ := addGt_73 h F W p hΔ hValueNonneg_31 hp hlt hD
    exact ⟨e, he, fun g _ => hg g⟩

theorem isEllipticIsUnit
    (h : ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N m : ℕ),
      finrank ℚ K ≤ m → PeriodPairLatticeCondition_2 W → IsogenyEstimates.AddOrderOfAlgebraicClosureCondition W N → (N : ℝ) ≤ 6 * (10 ^ 1800) ^ 2 *
        (2 * 180 * (IsogenyEstimates.CutOutInWeightContainsSpecial (arithmeticInProof_91 (6 * m)) 1 (finrank ℚ K) : ℝ) ^ (IsogenyEstimates.k1Impl + 2)) ^ (2 * 180 : ℝ)) :
    NumberFieldWeierstrassCurveCondition_2 arithmeticInProof_145 := by
  intro F _ _ W T m hΔ hValueNonneg_31 hm hT
  have : W.IsElliptic := ⟨hΔ.isUnit⟩
  have h1 := h F W (addOrderOf T) m hm hValueNonneg_31 ⟨T, rfl, hT⟩
  rw [show (2 * 180 : ℝ) = (360 : ℕ) by norm_num, Real.rpow_natCast] at h1
  refine le_trans ?_ (powBoundInProof_365 hm)
  generalize IsogenyEstimates.k1Impl + 2 = k at h1 ⊢
  exact_mod_cast h1

end Arithmetic.SubTranscendentalCondition.ToBlocksCondition
