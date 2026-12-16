import P.AbcPolynomialMethod.TowerConstants.AbcStatementTowerCondition2
import P.AbcPolynomialMethod.AllDegreesAbc.EvalDistinct

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.TowerConstantsImpl
open E ArithmeticProofFramework MvPolynomial
open E.ConstantHAbcStatementCondition

theorem cardBound_51 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (hn : 0 < n) (hna : n ≤ a)
    (hs : s ≤ a) (hak : a ≤ k) :
    Fintype.card (ArithmeticCarrier ι φ s) ≤ 6 * a ^ 2 ∧ Fintype.card (ArithmeticCarrier_3 κ φ s) ≤ 6 * a ^ 2 ∧
      Fintype.card φ ≤ 6 * a ^ 2 ∧ n ≤ 6 * a ^ 2 ∧ s ≤ 6 * a ^ 2 ∧ 6 * a ^ 2 ≤ traceEqMul k := by
  have ha : 1 ≤ a := by omega
  have hk : 1 ≤ k := by omega
  have pointsInProof_14 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have haaImpl : a ≤ a ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left a ha
  have hPowEqPowLePowLeft_31 : a ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hak 2
  have hCardEqMulLeMulLeft : s * Fintype.card φ ≤ a ^ 2 := by rw [sq]; exact Nat.mul_le_mul hs hφ
  have hKBound_2 : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  simp only [traceEqMul, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem hzeroZMODHkillKeyDep : CardMvPolynomialCondition_4 :=
  hzeroZMODHkill (powNeZeroCastNeZero_2 exa castPosOut (phiInProof_3 exa castPosOut leRflSupportIff hsuppWittVector_2 wittVectorSubfield_8 keyDep)
    (transLeCeilLe exa castPosOut haveICharP_2) haveICharP_3 haveICharP_2 valueNonnegMulNonneg) hzeroZMOD

theorem constantHInProof : CardConditionCondition_2 := by
  intro F hF ι κ φ _ _ _ n s a k hι hκ hφ hn hna hs hak
  show IntegerPrimeVanishingCriterion ι κ φ n s k (constantH (F (6 * a ^ 2)) k) (constantH (F (6 * a ^ 2)) k)
  set naturalInProof_48 : ℕ → ℕ := F (6 * a ^ 2)
  have hKeyIdentity_6 := hι.trans hak
  have hHkIdentity_3 := hκ.trans hak
  have hCommRingCatIdentity := hφ.trans hak
  have hnk := hna.trans hak
  have hsk := hs.trans hak
  obtain ⟨hι', hκ', hφ', hn', hs', hRels⟩ := cardBound_51 (κ := κ) hι hκ hφ hn hna hs hak
  obtain ⟨-, -, -, -, -, hkkImpl, hk1Impl⟩ := cardCondition ι κ φ n s k hKeyIdentity_6 hHkIdentity_3 hCommRingCatIdentity hn hnk hsk
  intro J z ρ u g τ γ M hJImpl hz hρ hu hM hMJ
  have hH : ConstantTuple.EvalPairwiseCondition s k (constantH naturalInProof_48 k) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hA : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by have := Nat.one_le_pow 8 k hk1Impl; omega)
  have hQc : naturalInProof_48 (traceEqMul k) + 1 ≤ constantH naturalInProof_48 k := by
    unfold constantH traceEqMul
    calc naturalInProof_48 (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (naturalInProof_48 (1000 * k ^ 8) + 1) := Nat.le_mul_of_pos_left _ hA
      _ ≤ (10 ^ 4 * k ^ 8 * (naturalInProof_48 (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hJ' : (((10 ^ 4 * k ^ 8 * (naturalInProof_48 (traceEqMul k) + 1)) ^ 2 : ℕ) : ℝ) ≤ J := hJImpl
  have hIdealEqBy : (0 : ℝ) < J := lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le hQc) hJImpl
  have hJ0Impl : ((naturalInProof_48 (traceEqMul k) : ℕ) : ℝ) ≤ mvPolynomialSupport_2 k * J := by
    have h1 : ((naturalInProof_48 (traceEqMul k) : ℕ) : ℝ) ≤ (constantH naturalInProof_48 k : ℝ) := by exact_mod_cast (Nat.le_succ _).trans hQc
    have h2 : (1 : ℝ) ≤ mvPolynomialSupport_2 k := by exact_mod_cast (show 1 ≤ mvPolynomialSupport_2 k by unfold mvPolynomialSupport_2; omega)
    exact h1.trans (hJImpl.trans (le_mul_of_one_le_left hIdealEqBy.le h2))
  obtain ⟨hτ', hplImpl, hM0Impl, lamInProof_80⟩ :=
    logNonneg_4 ι κ φ n s k hKeyIdentity_6 hHkIdentity_3 hCommRingCatIdentity hn hnk hsk (constantH naturalInProof_48 k) J z ρ u g τ γ M hIdealEqBy hH hM hMJ
  obtain ⟨q, hq, hMStrictBound, hq2Impl, hallImpl⟩ := hF (ArithmeticCarrier ι φ s) (ArithmeticCarrier_3 κ φ s) φ n s (6 * a ^ 2) (traceEqMul k) hι' hκ' hφ' hn hn' hs'
    hRels (mvPolynomialSupport_2 k * J) (inrAevalIff s) (fun j f => eval z (u j f)) g (inlSubgroup n k τ u) (inrAevalIff_2 k γ) (M' s z u M) hJ0Impl hτ' hplImpl hM0Impl lamInProof_80
  obtain ⟨hrel, hConstantHHJ⟩ := leMulOfPosLeftLeSucc ι κ φ n s k hKeyIdentity_6 hHkIdentity_3 hCommRingCatIdentity hn hnk hsk (constantH naturalInProof_48 k) (naturalInProof_48 (traceEqMul k)) J z ρ
    u g τ γ q hJ' hQc hH hq hq2Impl
  obtain ⟨p, hp, hHkillMvPolynomial, hkp, hkill⟩ := hallImpl (y' n k q J z u) (e' n k q J τ z u) (mvPolynomialInProof_53 n k τ ρ u)
    (hVa ι κ φ n s k hKeyIdentity_6 hHkIdentity_3 hCommRingCatIdentity hn hnk hsk (constantH naturalInProof_48 k) (naturalInProof_48 (traceEqMul k)) J z ρ u g τ γ q hJ' hQc hH hq hq2Impl) hrel hConstantHHJ
  refine ⟨p, hp, fun hd => hHkillMvPolynomial (Dvd.dvd.mul_left (by unfold M'; exact Dvd.dvd.mul_right hd _) _),
    lt_trans hkkImpl hkp, ?_⟩
  exact hzeroZMODHkillKeyDep ι κ φ n s k hKeyIdentity_6 hHkIdentity_3 hCommRingCatIdentity hn hnk hsk (constantH naturalInProof_48 k) J z ρ u g τ γ q hIdealEqBy hH p
    (fun h => hHkillMvPolynomial (Dvd.dvd.mul_right h _)) hkill

end Arithmetic.TowerConstantsImpl
