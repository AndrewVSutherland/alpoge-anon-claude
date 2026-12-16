import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition

theorem expLePow_18 {J t k x : ℝ} (hJImpl : 1 ≤ J) (ht : 3 ≤ t) (hk : k ≤ t)
    (hexpImpl : Real.exp (-t) ≤ J⁻¹) (hx : x ≤ -t ^ 2) : k * Real.exp x ≤ J ^ (-1 / 2 : ℝ) := by
  have hJ0Impl : 0 < J := by linarith
  have h1 : Real.exp x ≤ Real.exp (-t) * Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h2 : t * Real.exp (-t) ≤ 1 := by
    have := Real.add_one_le_exp t
    calc t * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hi : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJImpl
  have hi0Impl : 0 ≤ J⁻¹ := inv_nonneg.2 hJ0Impl.le
  have h3 : J⁻¹ ≤ J ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hJImpl (by norm_num)
  have e0 := (Real.exp_pos (-t)).le
  calc k * Real.exp x ≤ t * Real.exp x := mul_le_mul_of_nonneg_right hk (Real.exp_pos x).le
    _ ≤ t * (Real.exp (-t) * Real.exp (-t) * Real.exp (-t)) := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = (t * Real.exp (-t)) * (Real.exp (-t) * Real.exp (-t)) := by ring
    _ ≤ 1 * (J⁻¹ * J⁻¹) := mul_le_mul h2 (mul_le_mul hexpImpl hexpImpl e0 hi0Impl) (by positivity) zero_le_one
    _ ≤ J⁻¹ := by nlinarith
    _ ≤ _ := h3

theorem powBoundInProof_870 {J : ℝ} (hJImpl : 9 ≤ J) (s : ℕ) (hs : (s : ℝ) ≤ Real.exp (3 * J)) :
    ht (-(s : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := by
  have hJ0Impl : 0 < J := by linarith
  have e : ht (-(s : ℤ), 1) = Real.log ((max s 1 : ℕ) : ℝ) := by simp [ht]
  rw [e]
  have h3 : Real.log ((max s 1 : ℕ) : ℝ) ≤ 3 * J := by
    have hm : (1 : ℝ) ≤ ((max s 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right s 1
    rw [Real.log_le_iff_le_exp (by linarith), Nat.cast_max, Nat.cast_one]
    exact max_le hs (Real.one_le_exp (by linarith))
  have h32 : J ^ (3 / 2 : ℝ) = J * √J := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hJ0Impl, Real.rpow_one, Real.sqrt_eq_rpow]
  have hsq : (3 : ℝ) ≤ √J := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  rw [h32]
  nlinarith

theorem logLeJ {J t : ℝ} {k X : ℕ} (ht : 186 ≤ t) (hk1Impl : 1 ≤ k) (hk : (k : ℝ) ≤ t)
    (hX : (X : ℝ) ≤ J ^ (1 / 10 : ℝ)) (hPowBound_74 : t ^ 30 ≤ J ^ (1 / 10 : ℝ)) (hexpImpl : Real.exp (-t) ≤ J⁻¹)
    (hJImpl : 1 ≤ J) : 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ J := by
  have hJ0Impl : 0 < J := by linarith
  set w := J ^ (1 / 10 : ℝ) with hw
  have hValuePos_35 : J = w ^ 10 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Impl.le]
    norm_num
  have ht1Impl : 1 ≤ t := by linarith
  have ht2Impl : t ^ 2 ≤ w := (pow_le_pow_right₀ ht1Impl (by norm_num)).trans hPowBound_74
  have hw1 : 1 ≤ w := (one_le_pow₀ ht1Impl).trans ht2Impl
  have hLogIdentity_9 : Real.log J ≤ t := by
    rw [Real.log_le_iff_le_exp hJ0Impl]
    rw [Real.exp_neg] at hexpImpl
    exact (inv_le_inv₀ (Real.exp_pos t) hJ0Impl).1 hexpImpl
  rcases Nat.eq_zero_or_pos X with hClosedBallMembership | hXPos
  · subst hClosedBallMembership
    have e : (186 : ℝ) * ((0 : ℕ) : ℝ) ^ 2 * Real.log (2 * k * ((0 : ℕ) : ℝ)) = 0 := by simp
    linarith
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1Impl
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hXPos
  have hMulIdentity_96 : (1 : ℝ) ≤ 2 * k * X := by nlinarith
  have a1 : 2 * (k : ℝ) ≤ t * t := by nlinarith
  have a2 : 2 * (k : ℝ) * X ≤ t * t * w := mul_le_mul a1 hX (Nat.cast_nonneg _) (by positivity)
  have a3 : t * t * w ≤ w * w := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have a4Impl : w * w ≤ w ^ 10 := by
    rw [← pow_two]
    exact pow_le_pow_right₀ hw1 (by norm_num)
  have differentiableOnEqExp : Real.log (2 * k * X) ≤ t :=
    (Real.log_le_log (by linarith) (by rw [hValuePos_35]; linarith)).trans hLogIdentity_9
  have hLogNonneg : 0 ≤ Real.log (2 * k * X) := Real.log_nonneg hMulIdentity_96
  have hPowEqPowLePowLeft_27 : (X : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hX 2
  calc 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ 186 * w ^ 2 * t :=
        mul_le_mul (by linarith) differentiableOnEqExp hLogNonneg (by positivity)
    _ ≤ t * w ^ 2 * t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (sq_nonneg w)) (by linarith)
    _ = t ^ 2 * w ^ 2 := by ring
    _ ≤ w * w ^ 2 := mul_le_mul_of_nonneg_right ht2Impl (sq_nonneg w)
    _ ≤ w ^ 10 := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ hw1 (by norm_num)
    _ = J := hValuePos_35.symm


namespace RealDepData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {K : RealDepData d n}

theorem lamLeMul_2 (h : K.LamLowDepData) (hlam : (K.Q : ℝ) ^ 61 ≤ K.lam) (hk : (K.k : ℝ) = (K.Q : ℝ) ^ 122) :
    K.erImpl 60 + 1 + K.S.lam * √(n / K.k) ≤ 2 * K.erImpl 60 := by
  have hOneLeDivIdentity : 1 ≤ K.erImpl 61 := (one_le_div (h.powStrictBound_2 61)).2 hlam
  have m := h.mulBoundInProof_6 (i := 60) (j := 61) (by norm_num)
  have hQ := h.powStrictBound_2 120
  have relIndexInProof_2 : (0 : ℝ) < 1 / (10 * (K.Q : ℝ) ^ 60) := div_pos one_pos (mul_pos (by norm_num) (h.powStrictBound_2 60))
  have hsq : (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 = 1 / (100 * (K.Q : ℝ) ^ 120) := by ring
  have hq : (n : ℝ) / K.k ≤ (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 := by
    rw [hsq, hk, div_le_div_iff₀ (h.powStrictBound_2 122) (mul_pos (by norm_num) hQ)]
    calc (n : ℝ) * (100 * (K.Q : ℝ) ^ 120) ≤ K.Q * (K.Q * (K.Q : ℝ) ^ 120) :=
          mul_le_mul h.addBoundPowPosLe (mul_le_mul_of_nonneg_right h.leTransOnePosLe hQ.le) (mul_pos (by norm_num) hQ).le h.starPos.le
      _ = 1 * (K.Q : ℝ) ^ 122 := by ring
  have hs : √((n : ℝ) / K.k) ≤ 1 / (10 * (K.Q : ℝ) ^ 60) :=
    (Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_sq relIndexInProof_2.le)
  have hl : K.S.lam * √((n : ℝ) / K.k) ≤ K.erImpl 60 / 10 := by
    calc K.S.lam * √((n : ℝ) / K.k) ≤ K.S.lam * (1 / (10 * (K.Q : ℝ) ^ 60)) :=
          mul_le_mul_of_nonneg_left hs h.lamStrictBound.le
      _ = K.erImpl 60 / 10 := by simp only [RealDepData.erImpl]; ring
  linarith

end RealDepData

theorem varArithmeticFib : SubmoduleConditionArithmetic_3 := by
  intro varArithmetic logHeightInProof_8 wittVector_115 A d n S b C J t Q hpre
  have hWittVectorGt : PminBigOperatorsTheory.SubmoduleInjectiveCondition := by have k := varArithmetic.fib; unfold PminBigOperatorsTheory.SubmoduleConditionCondition at k; casesm* _ ∧ _; assumption
  have onePointInfty_2 : PminBigOperatorsTheory.SubmoduleCondition_14 := by have k := varArithmetic.fib; unfold PminBigOperatorsTheory.SubmoduleConditionCondition at k; casesm* _ ∧ _; assumption
  have onePointData : PminBigOperatorsTheory.SubmoduleSupportMonomialCondition := by have k := varArithmetic.fib; unfold PminBigOperatorsTheory.SubmoduleConditionCondition at k; casesm* _ ∧ _; assumption
  have primesCondition_5 : SubmoduleCondition_23 := by have k := varArithmetic.rep; unfold HeightTransferSubmoduleCondition at k; casesm* _ ∧ _; assumption
  have hVarArithmeticIdentity : SubmoduleCondition_31 := by have k := varArithmetic.rep; unfold HeightTransferSubmoduleCondition at k; casesm* _ ∧ _; assumption
  have hNF : PminBigOperatorsTheory.SubmoduleContainsSpecialLinear := varArithmetic.arithmeticInProof_71
  have toAffineInProof_5 : ValuationSubringMvPolynomial.evalNeEvalEval := varArithmetic.exact.dvdRflAlg
  have hN := wittVector_115 S b C J t Q hpre
  obtain ⟨hCasesm_2, hCasesm_3, -, htJ, hexpImpl⟩ := logHeightInProof_8 S b C J t Q hpre
  set K := insertRangeSubmodule S b J t Q with hK
  have hQ1Impl : (1 : ℝ) ≤ Q := by exact_mod_cast (le_trans (by norm_num) hpre.hLe_4 : 1 ≤ Q)
  have elimInProof_170 : ∀ i, i ≤ 200 → (Q : ℝ) ^ i ≤ t := fun i hi => (pow_le_pow_right₀ hQ1Impl hi).trans hpre.hLe_6
  have ht1Impl : (1 : ℝ) ≤ t := by linarith
  have hValueEqZero_15 : (K.k : ℝ) = (Q : ℝ) ^ 122 := by show ((Q ^ 122 : ℕ) : ℝ) = _; push_cast; rfl
  have zeroLeCardDistinct : (K.k : ℝ) ≤ t := hValueEqZero_15 ▸ elimInProof_170 122 (by norm_num)
  have hk2Impl : 2 ≤ K.k := hN.nodes.1
  have hkInProof : 0 < K.k := by omega
  have isCoprimeIdeal_4 : (Q : ℝ) ^ 60 ≤ J := hN.powBoundInProof_9
  have hJ1 : (1 : ℝ) ≤ J := (one_le_pow₀ hQ1Impl).trans isCoprimeIdeal_4
  have hByIdentity_76 : (9 : ℝ) ≤ J := by
    have hmarkedImpl : (100 : ℝ) ≤ Q := by exact_mod_cast hpre.hLe_4
    have := pow_le_pow_right₀ hQ1Impl (by norm_num : 1 ≤ 60)
    rw [pow_one] at this
    linarith
  have hLamIdentity_32 : (K.Q : ℝ) ^ 61 ≤ K.lam :=
    (elimInProof_170 61 (by norm_num)).trans ((le_self_pow₀ ht1Impl (by norm_num)).trans hCasesm_3)
  intro σ _ _ Z z α γ a y hinImpl
  have hfin : A.IsFiniteStepGenerated y := hinImpl.residueEqZero.1.1
  obtain ⟨F⟩ := hWittVectorGt Z z α γ y K.ρ₀ K.k K.k (fun v : Fin K.k => ((v : ℕ) : ℤ) + 1) 0 hinImpl.hElimGt hinImpl.ne
    (fun v w e => Fin.ext (by simpa using e))
    (fun v => by
      have := v.isLt
      rw [abs_of_nonneg (by positivity)]
      omega)
    hkInProof hfin hinImpl.cardGt_2.1
  have hok : ∀ s : ℕ, F.SubringLamCondition (-(s : ℤ), 1) := fun s =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  refine ⟨fun s => F.ringHomBound (-(s : ℤ), 1), fun s hs => ?_, fun s u G L a₀ hs hu hL => ?_⟩
  · have hπ : (K.k : ℝ) * Real.exp (z γ - z α) ≤ K.π := by
      have hMatrixBound : z γ + t ^ 2 ≤ z α := hinImpl.completionIdentity
      exact expLePow_18 hJ1 (by linarith) zeroLeCardDistinct hexpImpl (by linarith)
    have hFinrankIdentity : ht (-(s : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := powBoundInProof_870 hByIdentity_76 s hs
    have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
      hinImpl.sum.trans ((elimInProof_170 28 (by norm_num)).trans (le_self_pow₀ ht1Impl (by norm_num)))
    have hKBound_5 : (K.k : ℝ) ≤ t ^ 9 := zeroLeCardDistinct.trans (le_self_pow₀ ht1Impl (by norm_num))
    have hPowEqLeSelfPow_5 : (K.k : ℝ) ≤ t ^ 10 := zeroLeCardDistinct.trans (le_self_pow₀ ht1Impl (by norm_num))
    have hρ : (K.ρ₀ : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
    obtain ⟨-, hD, -, hrep⟩ := hNF F S b C J t a _ _ _ (-(s : ℤ), 1) hpre.num hpre.factorialBound hpre.nStrictBound hinImpl.ne
      hinImpl.hElimGt.1 hfin hinImpl.residueEqZero.2 hsum hinImpl.ilImpl ⟨hkInProof, hKBound_5⟩ hPowEqLeSelfPow_5 hρ hinImpl.cardGt_2.2 (hok s) hFinrankIdentity
    have fib := onePointData F S (-(s : ℤ), 1) hfin (hok s)
    have h2 := hVarArithmeticIdentity S _ _ _ _ _ _ (K.k : ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast hkInProof.ne' : (K.k : ℝ≥0) ≠ 0)] at h2
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hD.trans ?_⟩, ?_⟩
    · show J ^ 2 ≤ ((2 : ℕ) : ℝ) * J ^ 2
      have := sq_nonneg J
      push_cast
      linarith
    · refine primesCondition_5 S _ _ _ _ _ _ _ _ _ h2 ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_left (RealDepData.lamLeMul_2 hN hLamIdentity_32 hValueEqZero_15) (Nat.cast_nonneg _)
      · push_cast
        linarith
      · have hPowEqLeTrans_6 : J ^ 5 ≤ J ^ 6 := pow_le_pow_right₀ hJ1 (by norm_num)
        show ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        push_cast
        linarith
  · have starIdentitySubEqAddNeg : F.E.subalgebraMvPolynomial (0, 1) := by simpa [atTopElim] using onePointInfty_2 F (0, 1) (by simpa using hok 0)
    have hMap_291 : F.E.subalgebraMvPolynomial (((-(s : ℤ) : ℤ) : ℚ), 1) := by simpa [atTopElim] using onePointInfty_2 F _ (hok s)
    obtain ⟨c, hc1, hc2Impl, hc3⟩ := toAffineInProof_5 A d K.k F.E (-(s : ℤ)) u G L a₀ hk2Impl (by omega)
      (dvd_neg.2 (Int.natCast_dvd_natCast.2  hu)) starIdentitySubEqAddNeg hMap_291 hL
    refine ⟨c, hc1, hc2Impl, ?_⟩
    have e0 : F.ringHomBound (-((0 : ℕ) : ℤ),     1) = F.E.ringHomBound (0, 1) := by simp [PminBigOperatorsTheory.BaseRedAlgebraMapOnFunData.ringHomBound, atTopElim]
    have mvPolynomialSubring : F.ringHomBound (-(s : ℤ), 1) = F.E.ringHomBound (((-(s : ℤ) : ℤ) : ℚ), 1) := by
      simp only [PminBigOperatorsTheory.BaseRedAlgebraMapOnFunData.ringHomBound, atTopElim, Int.cast_one]
    show (L : ℝ) * BoundCondition.logRel A u G     ((F.ringHomBound (-((0 : ℕ) : ℤ), 1)).step c)
        ((F.ringHomBound (-(s : ℤ), 1)).step      ((c : ℝ) - G * K.k)) ≤ K.k * d.D y - d.D (F.ringHomBound (-((0 : ℕ) : ℤ), 1)) + K.J
    rw [e0, mvPolynomialSubring]
    refine hc3.trans ?_
    have hz : ∀ v, d.D (F.E.z v) = d.D y := fun v => by
      rw [F.lab v]
      exact d.actNatAbsEq (F.g v) hfin
    have hCardLeR : F.E.sumR = K.k * K.ρ₀ := by
      simp only [BinaryForms.Data.sumR, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hX : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) := by
      have h1 : K.k * K.ρ₀ ≤ K.ρ := hN.nodes.2.1
      have h2 : (K.ρ : ℝ) ≤ J ^ (1 / 10 : ℝ) := Nat.floor_le (Real.rpow_nonneg (by linarith) _)
      exact (Nat.cast_le.2 h1).trans h2
    have hPowBound_74 : t ^ 30 ≤ J ^ (1 / 10 : ℝ) := (pow_le_pow_right₀ ht1Impl (by omega)).trans htJ
    have htail := logLeJ (by linarith) hkInProof zeroLeCardDistinct hX hPowBound_74 hexpImpl hJ1
    have hMulNonneg_4 : K.J = J := rfl
    unfold ValuationSubringMvPolynomial.inrIdentitySubmodule
    simp only [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hCardLeR, F.diteEqLeftConstEq, hMulNonneg_4]
    linarith

end Arithmetic.E.RuleSystemTransfer
