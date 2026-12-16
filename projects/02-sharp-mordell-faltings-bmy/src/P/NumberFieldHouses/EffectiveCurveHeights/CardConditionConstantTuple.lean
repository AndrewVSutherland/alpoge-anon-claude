import P.NumberFieldHouses.EffectiveCurveHeights.Shift
import P.AbcPolynomialMethod.TowerConstants.ConstantH

noncomputable section
namespace Arithmetic.EffectiveCurveHeights
open D E E.ConstantHAbcStatementCondition MvPolynomial

theorem cardConditionConstantTuple : CardMaxCondition := by
  intro ι κ φ _ _ _ n s k J₀ Q hι hκ hφ hn hnk hs hC
  obtain ⟨-, -, -, -, -, hkkImpl, hk1Impl⟩ := cardCondition ι κ φ n s k hι hκ hφ hn hnk hs
  intro J z ρ u g τ γ M hJImpl hz hρ hu hM hMJ
  have hH : ConstantTuple.EvalPairwiseCondition s k (Q + 1) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hX : 0 < (10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2 :=
    pow_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hk1Impl 8)) (Nat.succ_pos Q)) 2
  have hJ' : (((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2 : ℕ) : ℝ) ≤ J := (Nat.cast_le.mpr (le_max_right J₀ _)).trans hJImpl
  have hIdealEqBy : (0 : ℝ) < J := (Nat.cast_pos.mpr hX).trans_le hJ'
  have hJ0Impl : ((J₀ : ℕ) : ℝ) ≤ mvPolynomialSupport_2 k * J := by
    have h1 : ((J₀ : ℕ) : ℝ) ≤ J := (Nat.cast_le.mpr (le_max_left J₀ _)).trans hJImpl
    have h2 : (1 : ℝ) ≤ mvPolynomialSupport_2 k := by exact_mod_cast (show 1 ≤ mvPolynomialSupport_2 k by unfold mvPolynomialSupport_2; omega)
    exact h1.trans (le_mul_of_one_le_left hIdealEqBy.le h2)
  obtain ⟨hτ', hplImpl, hM0Impl, lamInProof_80⟩ := logNonneg_4 ι κ φ n s k hι hκ hφ hn hnk hs (Q + 1) J z ρ u g τ γ M hIdealEqBy hH hM hMJ
  obtain ⟨q, hq, hMStrictBound, hq2Impl, hallImpl⟩ := hC (mvPolynomialSupport_2 k * J) (inrAevalIff s) (fun j f => eval z (u j f)) g (inlSubgroup n k τ u) (inrAevalIff_2 k γ)
    (M' s z u M) hJ0Impl hτ' hplImpl hM0Impl lamInProof_80
  obtain ⟨hrel, hConstantHHJ⟩ := leMulOfPosLeftLeSucc ι κ φ n s k hι hκ hφ hn hnk hs (Q + 1) Q J z ρ u g τ γ q hJ'
    le_rfl hH hq hq2Impl
  obtain ⟨p, hp, hHkillMvPolynomial, hkp, hkill⟩ := hallImpl (y' n k q J z u) (e' n k q J τ z u) (mvPolynomialInProof_53 n k τ ρ u)
    (hVa ι κ φ n s k hι hκ hφ hn hnk hs (Q + 1) Q J z ρ u g τ γ q hJ' le_rfl hH hq hq2Impl) hrel hConstantHHJ
  refine ⟨p, hp, fun hd => hHkillMvPolynomial (Dvd.dvd.mul_left (by unfold M'; exact Dvd.dvd.mul_right hd _) _),
    lt_trans hkkImpl hkp, ?_⟩
  exact TowerConstantsImpl.hzeroZMODHkillKeyDep ι κ φ n s k hι hκ hφ hn hnk hs (Q + 1) J z ρ u g τ γ q hIdealEqBy hH p
    (fun h => hHkillMvPolynomial (Dvd.dvd.mul_right h _)) hkill

end Arithmetic.EffectiveCurveHeights
