import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework MvPolynomial

theorem mvPolynomialInProof_464 (hS : CardCondition_43) (hP : CardMvPolynomialCondition_3) (hVa : CardMvPolynomialCondition_17) (hVbImpl : CardMvPolynomialCondition_16) (hK : CardMvPolynomialCondition_4) (naturalInProof_48 : ℕ → ℕ)
    (hQ : CardComputableCondition naturalInProof_48) : CardCondition_5 (constantH naturalInProof_48) := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs J z ρ u g τ γ M hJImpl hz hρ hu hM hMJ
  obtain ⟨hι', hκ', hφ', hn', hs', hkkImpl, hk1Impl⟩ := hS ι κ φ n s k hι hκ hφ hn hnk hs
  have hH : ConstantTuple.EvalPairwiseCondition s k (constantH naturalInProof_48 k) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hA : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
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
  obtain ⟨hτ', hplImpl, hM0Impl, lamInProof_80⟩ := hP ι κ φ n s k hι hκ hφ hn hnk hs (constantH naturalInProof_48 k) J z ρ u g τ γ M hIdealEqBy hH hM hMJ
  obtain ⟨q, hq, hMStrictBound, hq2Impl, hallImpl⟩ := hQ (ArithmeticCarrier ι φ s) (ArithmeticCarrier_3 κ φ s) φ n s (traceEqMul k) hι' hκ' hφ' hn hn' hs'
    (mvPolynomialSupport_2 k * J) (inrAevalIff s) (fun j f => eval z (u j f)) g (inlSubgroup n k τ u) (inrAevalIff_2 k γ) (M' s z u M) hJ0Impl hτ' hplImpl hM0Impl lamInProof_80
  obtain ⟨hrel, hConstantHHJ⟩ := hVbImpl ι κ φ n s k hι hκ hφ hn hnk hs (constantH naturalInProof_48 k) (naturalInProof_48 (traceEqMul k)) J z ρ u g τ γ q hJ' hQc hH hq hq2Impl
  obtain ⟨p, hp, hHkillMvPolynomial, hkp, hkill⟩ := hallImpl (y' n k q J z u) (e' n k q J τ z u) (mvPolynomialInProof_53 n k τ ρ u)
    (hVa ι κ φ n s k hι hκ hφ hn hnk hs (constantH naturalInProof_48 k) (naturalInProof_48 (traceEqMul k)) J z ρ u g τ γ q hJ' hQc hH hq hq2Impl) hrel hConstantHHJ
  refine ⟨p, hp, fun hd => hHkillMvPolynomial (Dvd.dvd.mul_left (by unfold M'; exact Dvd.dvd.mul_right hd _) _), lt_trans hkkImpl hkp, ?_⟩
  exact hK ι κ φ n s k hι hκ hφ hn hnk hs (constantH naturalInProof_48 k) J z ρ u g τ γ q hIdealEqBy hH p
    (fun h => hHkillMvPolynomial (Dvd.dvd.mul_right h _)) hkill

theorem arithmeticInProof_369 (hS : CardCondition_43) (hP : CardMvPolynomialCondition_3) (hVa : CardMvPolynomialCondition_17) (hVbImpl : CardMvPolynomialCondition_16) (hK : CardMvPolynomialCondition_4) : Arithmetic.E.ConstantHAbcStatementCondition :=
  fun naturalInProof_48 hQ => mvPolynomialInProof_464 hS hP hVa hVbImpl hK naturalInProof_48 hQ

theorem arithmeticInProof_341 (hS : CardCondition_43) (hP : CardMvPolynomialCondition_3) (hVa : CardMvPolynomialCondition_17) (hVbImpl : CardMvPolynomialCondition_16) (hKc : CardMvPolynomialCondition_10) (hzeroZMOD : MvPolynomialPrimeCondition_12) (hKs : ArithmeticCondition_329) :
    Arithmetic.E.ConstantHAbcStatementCondition :=
  arithmeticInProof_369 hS hP hVa hVbImpl (hKs hKc hzeroZMOD)

theorem arithmeticInProof_355 (hS : CardCondition_43) (hP : CardMvPolynomialCondition_3) (hVa : CardMvPolynomialCondition_17) (hVbImpl : CardMvPolynomialCondition_16) (h1 : PrimeSubmoduleCondition) (h2 : PrimeRestrictSupportCondition)
    (h3 : MvPolynomialPrimeCondition_11) (h4 : NumberFieldGermCondition) (h5 : MvPolynomialPrimeCondition_4) (hBC : MvPolynomialPrimeCondition_5) (hCNImpl : CardMvPolynomialCondition_19) (hC : ArithmeticCondition_330)
    (hzeroZMOD : MvPolynomialPrimeCondition_12) (hKs : ArithmeticCondition_329) : Arithmetic.E.ConstantHAbcStatementCondition :=
  arithmeticInProof_341 hS hP hVa hVbImpl (hC h1 h2 h3 h4 h5 hBC hCNImpl) hzeroZMOD hKs

theorem arithmeticInProof_218 (hS : CardCondition_43) (hP : CardMvPolynomialCondition_3) (hVa : CardMvPolynomialCondition_17) (hVbImpl : CardMvPolynomialCondition_16) (h1 : PrimeSubmoduleCondition) (h2 : PrimeRestrictSupportCondition) (hB : PrimeWittVectorCondition_5)
    (hW : PrimeWittVectorCondition_7) (hRP : MvPolynomialPrimeCondition_6) (nhdsInProof : MvPolynomialPrimeCondition_8) (hRT : ArithmeticCondition_230) (hBC : MvPolynomialPrimeCondition_5) (hPdimT : LangCondition_2)
    (h5 : MvPolynomialPrimeCondition_4) (hCNImpl : CardMvPolynomialCondition_19) (hC : ArithmeticCondition_330) (hzeroZMOD : MvPolynomialPrimeCondition_12) (hKs : ArithmeticCondition_329) : Arithmetic.E.ConstantHAbcStatementCondition :=
  arithmeticInProof_341 hS hP hVa hVbImpl
    (hC h1 h2 (hRT h1 h2 hB hW hRP nhdsInProof) (hPdimT h1 h2 hBC) h5 hBC hCNImpl) hzeroZMOD hKs

end Arithmetic.E.ConstantHAbcStatementCondition
