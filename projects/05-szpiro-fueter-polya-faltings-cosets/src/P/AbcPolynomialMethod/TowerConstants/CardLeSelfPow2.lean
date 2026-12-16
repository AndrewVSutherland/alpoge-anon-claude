import P.AbcPolynomialMethod.TowerConstants.Arithmetic
import P.EffectiveVojtaInequality.RestrictionOfScalars.ConstantTupleConstantSizeC
import P.GaussianGeometryMethod.DependencyMatrices.ConstantMConditionAuxiliary

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.SubIffFamCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits MvPolynomial E E.RuleSystemTransfer E.DenseGeometryEstimates
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

theorem genEqAlgebraMap {Q J : ℝ} {K : ℕ} (hQ : 2 ≤ Q) (hK : 0 < K) (hKQ : K ≤ Q ^ 6) (hJImpl : Q ^ (200 * K) ≤ J) :
    ∃ t : ℝ, Q ^ 200 ≤ t ∧ t ^ K ≤ J ∧ Real.log J ≤ t := by
  have LatticeSubmoduleCondition : 0 < Q := by linarith
  have J0Impl : 0 < J := (pow_pos LatticeSubmoduleCondition _).trans_le hJImpl
  have K0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hL : 200 * (K : ℝ) * Real.log Q ≤ Real.log J := by
    have := Real.log_le_log (pow_pos LatticeSubmoduleCondition _) hJImpl
    rw [Real.log_pow] at this
    exact_mod_cast this
  obtain ⟨x, hx⟩ : ∃ x, Real.log J = K * (x + x) := ⟨Real.log J / K / 2, by field_simp; ring⟩
  have hQx : Q ^ 100 ≤ Real.exp x := by
    rw [← Real.exp_log (pow_pos LatticeSubmoduleCondition 100), Real.exp_le_exp, Real.log_pow]
    push_cast
    refine le_of_mul_le_mul_left ?_ K0
    linarith
  refine ⟨Real.exp (x + x), ?_, ?_, ?_⟩
  · rw [Real.exp_add, show 200 = 100 + 100 from rfl, pow_add]
    exact mul_le_mul hQx hQx (pow_pos LatticeSubmoduleCondition _).le (Real.exp_pos _).le
  · rw [← Real.exp_nat_mul, ← hx, Real.exp_log J0Impl]
  · have h₁ : 2 * (K : ℝ) ≤ Real.exp x :=
      calc 2 * (K : ℝ) ≤ Q * Q ^ 6 := mul_le_mul hQ hKQ K0.le LatticeSubmoduleCondition.le
        _ = Q ^ 7 := by ring
        _ ≤ Q ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
        _ ≤ _ := hQx
    have h₂ : x ≤ Real.exp x := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)
    rw [hx, Real.exp_add]
    calc (K : ℝ) * (x + x) = 2 * K * x := by ring
      _ ≤ 2 * K * Real.exp x := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le

theorem maxLePow_17 {n Q : ℕ} (hQ : 100 ≤ Q) (hn : n ≤ Q) : maxInProof_36 n ≤ Q ^ 6 := by
  have q : 100 * Q ≤ Q * Q := Nat.mul_le_mul_right Q hQ
  have hb : maxInProof_24 n ≤ 220 * (Q * Q) := by
    have h₁ : (108 * n + 72) * (n + 1) ≤ 109 * Q * (2 * Q) := Nat.mul_le_mul (by omega) (by omega)
    have h₂ : maxInProof_2 2000 n ≤ 20 * Q := by unfold maxInProof_2; omega
    have h₃ : 109 * Q * (2 * Q) = 218 * (Q * Q) := by ring
    unfold maxInProof_24
    omega
  have hc : maxInProof_23 n ≤ 230 * Q := by unfold maxInProof_23; omega
  have h₁ : maxInProof_24 n * maxInProof_23 n ≤ 50600 * (Q * Q * Q) := (Nat.mul_le_mul hb hc).trans_eq (by ring)
  have h₂ : Q * Q ≤ Q * Q * Q := Nat.le_mul_of_pos_right _ (by omega)
  have h₃ : 100 * 100 * 100 * (Q * Q * Q) ≤ Q ^ 6 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hQ hQ) hQ)).trans_eq (by ring)
  unfold maxInProof_36
  omega

theorem maxBound_74 {n a : ℕ} (h : n ≤ a) : maxInProof_36 n ≤ maxInProof_36 a := by
  unfold maxInProof_36 maxInProof_23 maxInProof_24 maxInProof_2
  gcongr

theorem cardIdentityPowBound (hL : LogCardCondition_2) {T : FinDecDepRulesData} {s : PrimePowerModules.UltrafilterTendstoAtTopRepData} {m a : ℕ} {J : ℝ}
    (hyp : AtomRulesTheory.OrderReductionHypotheses T s m) (hn : T.n ≤ a) (hJImpl : (constantFamilyComparisonConstant_4 a m : ℝ) ≤ J) :
    AtomRulesTheory.ArithmeticPrimeCondition T s m (constantFamilyComparisonConstant_4 a m) J := by
  obtain ⟨finsuppAntidiagIffDegree⟩ := G.nonempty_binaryGaussianModel
  obtain ⟨A⟩ := nonempty_arithmeticGaussianGeometry_of_binaryModel finsuppAntidiagIffDegree
  obtain ⟨d⟩ := nonempty_arakelovDegree A
  obtain ⟨-, n0, hQ, hMulLeQ⟩ := powBoundInProof_74 hyp
  have mono := maxBound_74 hn
  have k1Impl : 0 < maxInProof_36 T.n := by unfold maxInProof_36; omega
  have low : (100 * m ^ 3) ^ (200 * maxInProof_36 T.n) ≤ constantFamilyComparisonConstant_4 a m := Nat.pow_le_pow_right (by omega) (by omega)
  have expIdentity : 10 ^ 6 * (maxInProof_2 2000 T.n + 1) ^ 3 ≤ (100 * m ^ 3) ^ 200 := by
    generalize 100 * m ^ 3 = Q at hQ hMulLeQ
    have h₁ : maxInProof_2 2000 T.n + 1 ≤ Q * Q := le_trans (by unfold maxInProof_2; omega) (Nat.mul_le_mul_right Q hQ)
    calc 10 ^ 6 * (maxInProof_2 2000 T.n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, elimInProof_170, hK, differentiableOnEqExp⟩ := genEqAlgebraMap (Q := ((100 * m ^ 3 : ℕ) : ℝ)) (J := J)
    (by exact_mod_cast le_trans (by norm_num) hQ) k1Impl
    ((Nat.cast_le.2 (maxLePow_17 hQ hMulLeQ)).trans_eq (Nat.cast_pow _ _))
    ((Nat.cast_pow _ _).symm.trans_le ((Nat.cast_le.2 low).trans hJImpl))
  have hT : 10 ^ 6 * ((maxInProof_2 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ elimInProof_170
    rw [← Nat.cast_pow (100 * m ^ 3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 expIdentity)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := filterInProof_2.liouvilleInProof_18 varArithmetic T.n _ _ _ _ J t (containsSpecialLinearMax_2 hT hK differentiableOnEqExp) hQ hMulLeQ elimInProof_170
  obtain ⟨S, num, factorialBound, sizes⟩ := hL d (DoubleFactorialPiLeFourTheory.degLog_2 d) T.n J t _ n0 hT hK differentiableOnEqExp s₁ s₂
  exact varArithmetic_2 varArithmetic filterInProof_2 ⟨num, factorialBound, hQ, n0, hMulLeQ, elimInProof_170, sizes⟩ hyp
    (Nat.pow_le_pow_right (by omega) (by omega))

open AtomRulesTheory in
theorem filterHxSubmodule {T : FinDecDepRulesData} {s : PrimePowerModules.UltrafilterTendstoAtTopRepData} {m Q : ℕ} {J : ℝ} (hH : OrderReductionHypotheses T s m) (hJ0Impl : 0 ≤ J)
    (hF : ArithmeticPrimeCondition T s m Q J) : PrimeNeZeroCondition_75 T s m Q J := by
  have hIntegrableOnEqBy := filterInProof.hxSubmodule filterInProof.atomSup
  have hOneIdentity_19 := eqZeroOrPosAbsurd_2 hIntegrableOnEqBy depInProof_43 hokRelativeInequalityAt relativeInequalityAtDistCondition cardDep ruleUnfold filterInProof.ruleForAllData
  have hPl := unfoldAtom hIntegrableOnEqBy hOneIdentity_19 relativeInequalityAtDistCondition hokRelativeInequalityAt cardDep ruleUnfold filterInProof.ruleForAllData filterInProof.atomMemMap
  have hR : ArithmeticOrderReductionHypotheses := leRflValuePos hPl filterInProof.atomSup relativeInequalityAtDistCondition hokRelativeInequalityAt cardDep filterInProof.submoduleEvalIdentity filterInProof.univDep ruleUnfold
    filterInProof.ruleForAllData filterInProof.atomMemMap
  have hCardLeR : ArithmeticOrderReductionHypotheses_3 := filterInProof.sumCondition_4 zModUnfold varArithmetic.uniformMordellCountSharpEqRoot relAbsSub
  have hT := hH.wf
  intro M hM hMJ
  obtain ⟨q, hq, hMStrictBound, hq2Impl, hqyImpl⟩ := hF M hM hMJ
  have hIdealEqBy : 0 < J := primeCondition q J hq hJ0Impl hq2Impl
  refine ⟨q, hq, hMStrictBound, hq2Impl, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := hqyImpl y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, hHkillMvPolynomial, hEx, hU, hMinpolyIdentity_5, hCardEqLeAddRight, hred⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, hHkillMvPolynomial, hEx, hU, hMinpolyIdentity_5, hCardEqLeAddRight, fun y' hy' => ?_⟩
  have h0 := zModEqZero_2 T _ J q y e p y' hT hV hy'
  have hrd := hCardLeR T s m _ _ _ L hH (by positivity) le_rfl p W ζ σ E y' h0 (hred y' hy')
  have hdpImpl := tauArithmeticNonneg T _ J q y e hT hIdealEqBy hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have hrule := hR T s m _ _ _ L hH (by positivity) (by have : 0 ≤ m ^ 3 := Nat.zero_le _; omega) r hr
  obtain ⟨-, -, -, hValueNonneg_24, hKBound_4, hlen, hplImpl⟩ := filterInProof.ruleForAllData T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g ∧ Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have h1Impl := hdpImpl r hr f hf
    have h2' := hplImpl f hf
    refine ⟨mul_nonneg h1Impl.1 h2'.1, ?_⟩
    have := mul_le_mul h1Impl.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨hC0Impl, hC⟩ := sumCondition r.pl (fun f => Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, hr2Impl⟩ := hrd r hr
  have ht := sumCondition_3 r.pl (fun f => Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g)
    (fun f => RealValuedLattice.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => RealValuedLattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' r.S) (G.subInProof_4 s ζ E σ y' f.P))
    (fun f => RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' r.S) (G.subInProof_4 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (RealValuedLattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' r.S) (G.subInProof_4 s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    hr1 hr2Impl hrule
  have he := leTransPushNeg T.k m _ r.γ s.N hk hH.k hH.subsetAdjoinInlMem hC0Impl hC hValueNonneg_24 hKBound_4
  exact ht.trans (add_le_add le_rfl he)

open AtomRulesTheory in
theorem cardLeSelfPow : AbcStatementRelativeInequalityAt_3 := by
  intro hL T a hT hτ hι hn
  have hk : 1 ≤ T.k := hT.card.2.2
  have hPowLeT_2 : T.k + 1 ≤ 20 * T.k ^ 4 := (eqZeroOrPosLeSelfPow T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, hPolynomialIdentity_3, hsN, hSqrtEqSqrtLeSqrt, hs⟩ := addBound_198 T.dep T.n a (20 * T.k ^ 4) hT.ne hT.dep hι hn (by omega)
  obtain ⟨-, injRingHom, isCoprimeAlgebraMap_2, hmN⟩ := eqZeroOrPosLeSelfPow T.k (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN hSqrtEqSqrtLeSqrt
  intro J hJImpl M hM hMJ
  have hJ1 : ((constantFamilyComparisonConstant_4 a (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := hJImpl
  have hJ0Impl : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have monicInProof_38 : Arithmetic.intLogHeight M ≤ ((2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast injRingHom) hJ0Impl)
  obtain ⟨q, hq, hMStrictBound, hq2Impl, hy⟩ := filterHxSubmodule ⟨hT, hτ, injRingHom, isCoprimeAlgebraMap_2, hPolynomialIdentity_3, hsN, hmN⟩ hJ0Impl
    (cardIdentityPowBound hL ⟨hT, hτ, injRingHom, isCoprimeAlgebraMap_2, hPolynomialIdentity_3, hsN, hmN⟩ hn hJ1) M hM monicInProof_38
  have hIdealEqBy : 0 < J := primeCondition q J hq hJ0Impl hq2Impl
  refine ⟨q, hq, hMStrictBound, hq2Impl, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, hHkillMvPolynomial, hEx, hU, hMinpolyIdentity_5, hCardEqLeAddRight, hR⟩ := hy y e hV
  obtain ⟨hkN, hPowBound_4, hkp, hDifferentiableOnEqPullIff⟩ :=
    eqZeroOrPos_2 T.k (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) p s.N σ hk rfl hSqrtEqSqrtLeSqrt hsN hMinpolyIdentity_5 hCardEqLeAddRight
  refine ⟨p, hp, s.N * σ, hHkillMvPolynomial, hkp, hkN, hPowBound_4, fun y' hy' => ?_⟩
  obtain ⟨hAlgebraMapNeZero, hDepHalfPos⟩ := hs p W ζ σ E y' hEx hU hDifferentiableOnEqPullIff hCardEqLeAddRight
  have injectiveAlgebraMap_26 := hR y' hy'
  have hdpImpl := tauArithmeticNonneg T _ J q y e hT hIdealEqBy hV
  intro r hr
  obtain ⟨hS, hK, hPowEqBy_9, hValueNonneg_24, hKBound_4, hlen, hplImpl⟩ := filterInProof.ruleForAllData T hT (20 * T.k ^ 4) (by omega) r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g ∧ Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h1Impl := hdpImpl r hr f hf
    have h2' := hplImpl f hf
    refine ⟨mul_nonneg h1Impl.1 h2'.1, ?_⟩
    have := mul_le_mul h1Impl.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨hC0Impl, hC⟩ := sumCondition r.pl (fun f => Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have hErrBound := eqZeroOrPos T.k (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) _ r.γ _ hk rfl hAlgebraMapNeZero hC0Impl hC hValueNonneg_24 hKBound_4
  have hRelDepIdentity : 0 < G.relDep s ζ E σ := by
    by_contra h
    push_neg at h
    have : (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℝ) * G.relDep s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have hPowEqBy_10 : subalgebraMvPolynomial_2 r.S = 1 := rfl
  have ht := filterInProof.sumCondition_2 r.pl (fun f => Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g)
    (fun f => RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' r.S) (G.subInProof_4 s ζ E σ y' f.P))
    (fun f => RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' r.S) (G.subInProof_4 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => Arithmetic.comapInProof p T.dep (s.N * σ) y' r.S f.P)
    (fun f => Arithmetic.comapInProof p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' r.S) (G.subInProof_4 s ζ E σ y' (r.K T.o)))
    (Arithmetic.comapInProof p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.relDep s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ)) hRelDepIdentity (by positivity) (fun f hf => (hc f hf).1)
    (hDepHalfPos _ _ hS hK (by rw [hPowEqBy_10]; omega))
    (fun f hf => ⟨hDepHalfPos _ _ hS (hplImpl f hf).2.2.1 (by have := (hplImpl f hf).2.2.2.1; rw [hPowEqBy_10]; omega),
      hDepHalfPos _ _ hS (hplImpl f hf).2.2.2.2 (by rw [hPowEqBy_10]; show 1 + 1 ≤ _; omega)⟩)
    (injectiveAlgebraMap_26 r hr)
  exact ht.trans (add_le_add le_rfl hErrBound)

end Arithmetic.SubIffFamCondition_2
