import P.AbcPolynomialMethod.AbcOverRationals.TripleLogb
import P.AbcPolynomialMethod.TowerConstants.ConstantH

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.RationalAbc
open E ArithmeticProofFramework MvPolynomial
open E.ConstantHAbcStatementCondition

theorem cardBound_51 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s a k : ℕ} (hι : Fintype.card ι ≤ a)
    (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a) (hak : a ≤ k) (hs : s ≤ k) :
    Fintype.card (ArithmeticCarrier ι φ s) ≤ (4 * s + 2) * a ∧ Fintype.card (ArithmeticCarrier_3 κ φ s) ≤ (4 * s + 2) * a ∧
      Fintype.card φ ≤ (4 * s + 2) * a ∧ (4 * s + 2) * a ≤ traceEqMul k := by
  have hk : 1 ≤ k := ha.trans_le hak
  have pointsInProof_14 : k * k ≤ k ^ 8 := (sq k).symm.trans_le (Nat.pow_le_pow_right hk (by norm_num))
  have hkkImpl : k ≤ k * k := Nat.le_mul_self k
  have hCardEqMulLeMulLeft : s * Fintype.card φ ≤ s * a := Nat.mul_le_mul_left s hφ
  have hsa : s * a ≤ k * k := Nat.mul_le_mul hs hak
  have e : (4 * s + 2) * a = 4 * (s * a) + 2 * a := by ring
  simp only [traceEqMul, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, e]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem constantHInProof : CardConditionCondition_2 := by
  intro F hF ι κ φ _ _ _ n s a k hι hκ hφ ha hak hn hnk hsk
  show IntegerPrimeVanishingCriterion ι κ φ n s k (constantH (F ((4 * s + 2) * a) s n) k) (constantH (F ((4 * s + 2) * a) s n) k)
  set naturalInProof_48 : ℕ → ℕ := F ((4 * s + 2) * a) s n
  have hKeyIdentity_6 := hι.trans hak
  have hHkIdentity_3 := hκ.trans hak
  have hCommRingCatIdentity := hφ.trans hak
  obtain ⟨hι', hκ', hφ', hRels⟩ := cardBound_51 (κ := κ) hι hκ hφ ha hak hsk
  obtain ⟨-, -, -, hn', hs', hkkImpl, hk1Impl⟩ := cardCondition ι κ φ n s k hKeyIdentity_6 hHkIdentity_3 hCommRingCatIdentity hn hnk hsk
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
  obtain ⟨q, hq, hMStrictBound, hq2Impl, hallImpl⟩ := hF (ArithmeticCarrier ι φ s) (ArithmeticCarrier_3 κ φ s) φ n s ((4 * s + 2) * a) (traceEqMul k) hι' hκ' hφ'
    (Nat.mul_pos (by omega) ha) hRels hn hn' hs' (mvPolynomialSupport_2 k * J) (inrAevalIff s) (fun j f => eval z (u j f)) g (inlSubgroup n k τ u) (inrAevalIff_2 k γ) (M' s z u M) hJ0Impl hτ' hplImpl hM0Impl lamInProof_80
  obtain ⟨hrel, hConstantHHJ⟩ := leMulOfPosLeftLeSucc ι κ φ n s k hKeyIdentity_6 hHkIdentity_3 hCommRingCatIdentity hn hnk hsk (constantH naturalInProof_48 k) (naturalInProof_48 (traceEqMul k)) J z ρ
    u g τ γ q hJ' hQc hH hq hq2Impl
  obtain ⟨p, hp, hHkillMvPolynomial, hkp, hkill⟩ := hallImpl (y' n k q J z u) (e' n k q J τ z u) (mvPolynomialInProof_53 n k τ ρ u)
    (hVa ι κ φ n s k hKeyIdentity_6 hHkIdentity_3 hCommRingCatIdentity hn hnk hsk (constantH naturalInProof_48 k) (naturalInProof_48 (traceEqMul k)) J z ρ u g τ γ q hJ' hQc hH hq hq2Impl) hrel hConstantHHJ
  refine ⟨p, hp, fun hd => hHkillMvPolynomial (Dvd.dvd.mul_left (by unfold M'; exact Dvd.dvd.mul_right hd _) _),
    lt_trans hkkImpl hkp, ?_⟩
  exact TowerConstantsImpl.hzeroZMODHkillKeyDep ι κ φ n s k hKeyIdentity_6 hHkIdentity_3 hCommRingCatIdentity hn hnk hsk (constantH naturalInProof_48 k) J z ρ u g τ γ q hIdealEqBy hH p
    (fun h => hHkillMvPolynomial (Dvd.dvd.mul_right h _)) hkill

end Arithmetic.RationalAbc
