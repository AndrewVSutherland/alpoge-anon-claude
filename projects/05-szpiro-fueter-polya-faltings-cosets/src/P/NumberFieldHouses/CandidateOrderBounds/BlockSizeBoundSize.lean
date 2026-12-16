module
public import P.NumberFieldHouses.CandidateOrderBounds.MaxCandidateOrder
public import P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableHT

@[expose] public section

noncomputable section
namespace Arithmetic.BinaryForms
open Arithmetic.modularFormCard

def boundSize (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) (d q t : ℕ) : ℕ :=
  arithmeticAbelianHeights_8 s (memSupportIffCoeffSum (cardMaxCandidateOrder s q t)) (kf (cardMaxCandidateOrder s q t)) d q t

def blockSizeBoundSize (cF : ℕ → ℕ → ℕ → ℕ) (B blockSizeImpl : ℕ → ℕ) (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) (d q t : ℕ) : ℕ :=
  sizeMvPolynomial cF s (memSupportIffCoeffSum (cardMaxCandidateOrder s q t)) d q t (B (blockSizeImpl (boundSize s memSupportIffCoeffSum kf d q t)))
    ((B (blockSizeImpl (boundSize s memSupportIffCoeffSum kf d q t)) + 1) * blockSizeImpl (boundSize s memSupportIffCoeffSum kf d q t))

theorem absurdFinrankPos (q : ℕ) (δ A : ℝ) : NumberFieldFinrankCondition_23 0 q δ A :=
  fun _ _ _ h => absurd h Module.finrank_pos.ne'

theorem blockSizeInProof_5 {cF : ℕ → ℕ → ℕ → ℕ} {B blockSizeImpl memSupportIffCoeffSum kf : ℕ → ℕ} {s q : ℕ} (hG : MaxCandidateOrderCondition) (hF : NumberFieldLmulCharpolyCondition cF)
    (hA : CardPrimeCondition) (hR : PrimeMvPolynomialCondition_16) (hS : CardMaxCandidateOrderCondition) (hB : CardCondition_5 B) (hO : BlockSizeCardCondition blockSizeImpl) (hc : IhCasesCondition q s memSupportIffCoeffSum kf)
    (hq : 3 ≤ q) (d t : ℕ) : NumberFieldFinrankCondition_23 d q (1 / (t + 1)) (blockSizeBoundSize cF B blockSizeImpl s memSupportIffCoeffSum kf d q t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact absurdFinrankPos _ _ _
  obtain ⟨h1, h2, h3, h4, h5, -, -, -, -⟩ := hS s (memSupportIffCoeffSum (cardMaxCandidateOrder s q t)) (kf (cardMaxCandidateOrder s q t)) d q t hd hq
  refine hG cF hF hA hR s _ _ d q t _ _ hd hq (hc _) ?_
  unfold boundSize
  generalize arithmeticAbelianHeights_8 s (memSupportIffCoeffSum (cardMaxCandidateOrder s q t)) (kf (cardMaxCandidateOrder s q t)) d q t = k at h1 h2 h3 h4 h5 ⊢
  have hs := hO.1 k
  have hkkImpl : k ≤ blockSizeImpl k := le_trans (by nlinarith) hs
  exact hO.2 d _ _ _ _ k _ _ h2 (by rw [Fintype.card_fin]; omega) (by omega) (Nat.succ_pos _) h5 h4
    (hB _ _ _ _ _ _
      (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith [show d ≤ k by omega])
      (by rw [Fintype.card_unit]; omega) (Nat.succ_pos _) (h5.trans hkkImpl) (h4.trans hkkImpl))

end Arithmetic.BinaryForms
