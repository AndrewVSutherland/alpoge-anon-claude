import P.NumberFieldHouses.IdealNormBounds.ComputableArithmeticCondition
import P.NumberFieldHouses.IdealNormBounds.AbcStatementRelativeInequalityAt
import P.AbcPolynomialMethod.AllDegreesAbc.DerivativeConstant

namespace Arithmetic.E.PosMatrixSubData
open Arithmetic.modularFormCard

theorem arithmeticInProof_232 (hP : PrimrecCondition) (hC : PrimcodableComputableCondition) (hK : ComputableLamIdentityCondition) (hA : ComputableMatrixCondition_7) : Arithmetic.E.BlockSizeComputableCondition := by
  intro blockSizeImpl cF blockSizeInProof_15 hcF hO hF extraInProof hG mvPolynomialInProof_1030 placeCarrier_2
  obtain ⟨s, memSupportIffCoeffSum, kf, hmf, hkf, hc⟩ := mvPolynomialInProof_1030
  obtain ⟨F, hFc, hF'⟩ := placeCarrier_2
  have hk : Computable₂ fun d t => powEqMul d (lamIdentityMatrix d t) s (lamIdentity s d t) (memSupportIffCoeffSum (lamIdentity s d t)) (kf (lamIdentity s d t)) :=
    hK hP hC s memSupportIffCoeffSum kf hmf hkf
  have hS : Computable₂ fun d t => blockSizeImpl (powEqMul d (lamIdentityMatrix d t) s (lamIdentity s d t) (memSupportIffCoeffSum (lamIdentity s d t)) (kf (lamIdentity s d t))) :=
    blockSizeInProof_15.comp₂ hk
  have hJImpl : Computable₂ fun d t => F (blockSizeImpl (powEqMul d (lamIdentityMatrix d t) s (lamIdentity s d t) (memSupportIffCoeffSum (lamIdentity s d t)) (kf (lamIdentity s d t)))) :=
    hFc.comp₂ hS
  have hJ1 := (hC (ℕ × ℕ) _ _ hJImpl (Computable.const 1)).1
  have hQ : Computable₂ fun d t => (F (blockSizeImpl (powEqMul d (lamIdentityMatrix d t) s (lamIdentity s d t) (memSupportIffCoeffSum (lamIdentity s d t)) (kf (lamIdentity s d t)))) + 1) *
      blockSizeImpl (powEqMul d (lamIdentityMatrix d t) s (lamIdentity s d t) (memSupportIffCoeffSum (lamIdentity s d t)) (kf (lamIdentity s d t))) := (hC (ℕ × ℕ) _ _ hJ1 hS).2.1
  refine ⟨_, hA hP hC cF _ _ hcF hJImpl hQ, fun d t => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact mvPolynomialEqZero_2 _ _
  obtain ⟨h1, h2, h3, h4⟩ := cardLeAdd_4 s (lamIdentity s d t) (memSupportIffCoeffSum (lamIdentity s d t)) (kf (lamIdentity s d t)) hd (unfoldLe d t)
  obtain ⟨k, hk⟩ : ∃ k, k = powEqMul d (lamIdentityMatrix d t) s (lamIdentity s d t) (memSupportIffCoeffSum (lamIdentity s d t)) (kf (lamIdentity s d t)) := ⟨_, rfl⟩
  rw [← hk] at h1 h2 h3 h4
  have hs := hO.1 k
  have hkkImpl : k ≤ blockSizeImpl k := le_trans (by nlinarith) hs
  have hcalc := hF' (LtImpl (lamIdentityMatrix d t) × Fin d) (Fin 7 × Fin d) Unit (memSupportIffCoeffSum (lamIdentity s d t) + 1) (d + 1) (blockSizeImpl k)
    (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
    (by rw [Fintype.card_unit]; omega) (Nat.succ_pos _) (h4.trans hkkImpl) (h3.trans hkkImpl)
  have hOneBound_27 := hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3 hcalc
  rw [hk] at hOneBound_27
  exact hG cF hF extraInProof s (memSupportIffCoeffSum (lamIdentity s d t)) (kf (lamIdentity s d t)) d t _ _ hd (hc _) hOneBound_27

theorem arithmeticInProof_221 (hP : PrimrecCondition) (hH : CoprimeAbcStatementCondition) (hV : HeightOneSpectrumIdealCondition) (hI : InjectiveHeightOneSpectrumCondition) (hN : ArithmeticCondition_185) (hQ : AbcStatementRelativeInequalityAt_6) :
    Arithmetic.E.AbcStatementComputableRelativeAbc := by
  rintro ⟨A, hA, h⟩
  refine ⟨fun n => 3 ^ A 1 n, hP.to_comp.comp (Computable.const 3) (hA.comp (Computable.const 1) Computable.id),
    fun n => ?_⟩
  exact hQ hH (hN hV hI) _ (A 1 n) (by positivity) (h 1 n)

end Arithmetic.E.PosMatrixSubData
