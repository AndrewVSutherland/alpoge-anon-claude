import P.GaussianGeometryMethod.DependencyMatrices.PowBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial

theorem varArithmeticPre : SubmoduleConditionArithmetic_2 := by
  intro varArithmetic liouvilleInProof_30 liouvilleInProof_74 A d n S b C J t Q pre
  have algebraMapIdentity_22 : PminBigOperatorsTheory.SubmoduleInjectiveCondition := by
    have h := varArithmetic.fib; unfold PminBigOperatorsTheory.SubmoduleConditionCondition at h; casesm* _ ∧ _; assumption
  have offData : PminBigOperatorsTheory.SubmoduleSupportMonomialCondition := by
    have h := varArithmetic.fib; unfold PminBigOperatorsTheory.SubmoduleConditionCondition at h; casesm* _ ∧ _; assumption
  have kposIsCoprimeZeroLeft : PminBigOperatorsTheory.SubmodulePrimesCondition := by
    have h := varArithmetic.fib; unfold PminBigOperatorsTheory.SubmoduleConditionCondition at h; casesm* _ ∧ _; assumption
  have submoduleCondition_8 : SubmoduleCondition_23 := by
    have h := varArithmetic.rep; unfold HeightTransferSubmoduleCondition at h; casesm* _ ∧ _; assumption
  have hSubmoduleConditionIdentity_2 : SubmoduleCondition_31 := by
    have h := varArithmetic.rep; unfold HeightTransferSubmoduleCondition at h; casesm* _ ∧ _; assumption
  have primesCondition_2 : PrimesCondition := by
    have h := varArithmetic.leAddRightGood; unfold MaxConditionCardConditionCondition at h; casesm* _ ∧ _; assumption
  have filterLeDivIff : PrimesLogCondition_7 := by
    have h := varArithmetic.leAddRightGood; unfold MaxConditionCardConditionCondition at h; casesm* _ ∧ _; assumption
  have hVarArithmeticIdentity_2 : PminBigOperatorsTheory.SubmoduleContainsSpecialLinear := varArithmetic.arithmeticInProof_71
  have hpb := liouvilleInProof_30 S b C J t Q pre
  have hPreIdentity := liouvilleInProof_74 S b C J t Q pre
  intro σ _ _ Z z α γ a y hc
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.hLe_4
  have hQ1Impl : (1 : ℝ) ≤ Q := by linarith
  have idealMembershipAddBound : 4000 ≤ t := hpb.1
  have ht1Impl : 1 ≤ t := by linarith
  have hJ1 : 1 ≤ J := by linarith [pre.factorialBound.powBoundInProof_9]
  have hlam : t ^ b ≤ (S.lam : ℝ) := by rw [pre.num.lam]; exact Nat.le_ceil _
  have hPowIdentity_861 : 8 * (Q : ℝ) ^ 60 ≤ t :=
    calc 8 * (Q : ℝ) ^ 60 ≤ Q * (Q : ℝ) ^ 60 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (Q : ℝ) ^ 61 := by ring
      _ ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ hQ1Impl (by norm_num)
      _ ≤ t := pre.hLe_6
  have htbImpl : t ≤ t ^ b := le_self_pow₀ ht1Impl (by have := pre.factorialBound.hBBound; omega)
  have zeroLeCardDistinct : ((Q ^ 122 : ℕ) : ℝ) ≤ t := by
    push_cast
    exact (pow_le_pow_right₀ hQ1Impl (by norm_num)).trans pre.hLe_6
  have hk1Impl : (1 : ℝ) ≤ ((Q ^ 122 : ℕ) : ℝ) := by push_cast; exact one_le_pow₀ hQ1Impl
  have hρ : ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
  have torsionPoints_2 : (insertRangeSubmodule S b J t Q).erImpl 60 = (S.lam : ℝ) / (Q : ℝ) ^ 60 := rfl
  have hkeyImpl : 2 + √(12 * ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) + 8) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 :=
    addLeLam_3 pre.factorialBound.hBBound (one_le_pow₀ hQ1Impl) hPowIdentity_861 hlam hρ (Nat.cast_nonneg _)
  have hLamEqBy_27 : 1 + (S.lam : ℝ) * √((n : ℝ) / ((Q ^ 122 : ℕ) : ℝ)) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 := by
    refine lamBound_36 (by positivity) (by linarith) (Nat.cast_nonneg _) ?_ (by linarith)
    have hn : (n : ℝ) ≤ Q := by exact_mod_cast pre.addBound_6
    have e1 : (((Q : ℝ) ^ 60) ^ 2) = (Q : ℝ) ^ 120 := by rw [← pow_mul]
    have e2 : ((Q ^ 122 : ℕ) : ℝ) = (Q : ℝ) ^ 120 * (Q * Q) := by push_cast; ring
    rw [e1, e2]
    have h0 : 0 ≤ (Q : ℝ) ^ 120 := by positivity
    generalize (Q : ℝ) ^ 120 = X at h0 ⊢
    have : (n : ℝ) * 4 ≤ Q * Q := by nlinarith
    nlinarith

  have hy : A.IsFiniteStepGenerated y := hc.residueEqZero.1.1
  let N : Fin (Q ^ 122) → ℤ := fun v => -((v : ℕ) : ℤ) - 1
  have hCasesm : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have hInjectiveIdentity_13 : Function.Injective N := fun v w hvw => by
    simp only [N] at hvw; exact Fin.ext (by omega)
  have hNle : ∀ v, |N v| ≤ ((Q ^ 122 : ℕ) : ℤ) := fun v => by
    have := v.isLt
    simp only [N]; rw [abs_le]; constructor <;> omega
  have expInProof_149 : 1 ≤ Q ^ 122 := Nat.one_le_pow _ _ (by have := pre.hLe_4; omega)
  obtain ⟨F⟩ := algebraMapIdentity_22 Z z α γ y ⌊t ^ (b + 16)⌋₊ (Q ^ 122) (Q ^ 122) N 0 hc.hElimGt hc.ne hInjectiveIdentity_13 hNle expInProof_149 hy hc.cardGt_2.1
  have hok : ∀ u : ℕ, F.SubringLamCondition ((u : ℤ), 1) := fun u =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by have := hCasesm v; simp only [mul_one]; omega⟩
  have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
    hc.sum.trans (((pow_le_pow_right₀ hQ1Impl (by norm_num : 28 ≤ 200)).trans pre.hLe_6).trans
      (le_self_pow₀ ht1Impl (by norm_num)))
  have hKBound_5 : 0 < Q ^ 122 ∧ ((Q ^ 122 : ℕ) : ℝ) ≤ t ^ 9 := ⟨expInProof_149, zeroLeCardDistinct.trans (le_self_pow₀ ht1Impl (by norm_num))⟩
  have hPowEqLeSelfPow_44 : ((Q ^ 122 : ℕ) : ℝ) ≤ t ^ 10 := zeroLeCardDistinct.trans (le_self_pow₀ ht1Impl (by norm_num))
  have hnum := fun (u : ℕ) (hu : (u : ℝ) ≤ Real.exp J) =>
    hVarArithmeticIdentity_2 F S b C J t a _ _ _ ((u : ℤ), 1) pre.num pre.factorialBound pre.nStrictBound hc.ne hc.hElimGt.1 hy hc.residueEqZero.2 hsum hc.ilImpl hKBound_5
      hPowEqLeSelfPow_44 hρ hc.cardGt_2.2 (hok u) (powBoundInProof_400 hJ1 hu)
  have hπ' : 2 * 0 + 2 * ((Q ^ 122 : ℕ) : ℝ) * Real.exp (z γ - z α) ≤ 2 * J ^ (-1 / 2 : ℝ) := by
    have hx : z γ - z α ≤ -t ^ 2 := by
      have := hc.completionIdentity; change z γ + t ^ 2 ≤ z α at this; linarith
    have := expLePow_5 idealMembershipAddBound hJ1 hpb.2.2.2.2 zeroLeCardDistinct hx
    linarith
  refine ⟨fun u => F.ringHomBound ((u : ℤ), 1), fun u hu => ?_, ?_⟩
  ·
    obtain ⟨-, hD, -, hrep⟩ := hnum u hu
    have hff := offData F S ((u : ℤ), 1) hy (hok u)
    refine ⟨⟨hff.1, BinaryForms.IsIntegerStepWithin.mono hff.2.1 (le_trans hPreIdentity.nodes.2.1 (Nat.le_mul_of_pos_left _ (by norm_num))), ?_⟩, ?_⟩
    · change d.D _ ≤ ((2 : ℕ) : ℝ) * J ^ 2
      push_cast; nlinarith [sq_nonneg J]
    · have h1 := hSubmoduleConditionIdentity_2 S _ a _ _ _ _ ((Q ^ 122 : ℕ) : ℝ≥0) hrep
      rw [smul_inv_smul₀ (by positivity)] at h1
      refine submoduleCondition_8 S _ _ _ _ _ _ _ _ _ h1 ?_ ?_ ?_
      · rw [NNReal.coe_natCast, torsionPoints_2]
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      · change ((98 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) - _
        simp only [Nat.cast_ofNat]; linarith
      · change ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        have : J ^ 5 ≤ J ^ 6 := pow_le_pow_right₀ hJ1 (by norm_num)
        push_cast; linarith

  ·
    obtain ⟨τ₀, inlInProof_57, hCasesm_4, hMon_2⟩ := kposIsCoprimeZeroLeft F S hy
      (le_trans (by have := pre.hLe_4; omega) (Nat.le_self_pow (by norm_num) Q)) hCasesm
    have coeffInProof_52 : F.supportLeUniv S ≤ J ^ (3 / 2 : ℝ) := (hnum 0 (by simp [Real.exp_nonneg])).1
    have hDepGtIdentity := filterLeDivIff S τ₀ (J ^ (3 / 2 : ℝ)) 1 inlInProof_57 one_pos fun s => (hCasesm_4 s).trans coeffInProof_52
    have hμ : 2 * J ^ (3 / 2 : ℝ) / 1 ≤ J ^ 6 := by
      rw [div_one]
      have h1 : J ^ (3 / 2 : ℝ) ≤ J ^ 2 := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      have h2 : (2 : ℝ) ≤ J ^ 4 := le_trans (by linarith [pre.factorialBound.powBoundInProof_9]) (le_self_pow₀ hJ1 (by norm_num))
      have e : J ^ 6 = J ^ 2 * J ^ 4 := by ring
      nlinarith [sq_nonneg J]
    have hX : radius (F.ringHomBound (0, 1)).shiftByNegFirstMoment ≤ ((Q ^ 122 * ⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) :=
      FromColsSubTheory.rBound_2 (offData F S (0, 1) hy (hok 0)).2.1
    rw [Nat.cast_mul] at hX
    have hBoundedDegreeIdentity : radius (F.ringHomBound (0, 1)).shiftByNegFirstMoment / ((Q ^ 122 : ℕ) : ℝ) ≤ ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by linarith)]; linarith [mul_comm ((Q ^ 122 : ℕ) : ℝ) ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ)]
    refine primesCondition_2 S _ _ _ _ hDepGtIdentity hμ fun q _ hq m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [RadialMetricAction.zero_smul']
    · have hvImpl : padicValInt (q : ℕ) (((q : ℕ) ^ m : ℕ) : ℤ) = m := by
        haveI := Fact.mk q.2
        rw [padicValInt.of_nat, padicValNat.prime_pow]
      have hs := hMon_2 q ((q : ℕ) ^ m) (pow_pos q.2.pos m)
      simp only [hvImpl, NNReal.coe_natCast] at hs
      refine hs.trans ?_
      rw [torsionPoints_2]
      exact powLeMul_23 (Nat.one_le_cast.2 hm) hk1Impl hBoundedDegreeIdentity (Nat.cast_nonneg _) (inlInProof_57 q) hq hkeyImpl

end Arithmetic.E.RuleSystemTransfer
