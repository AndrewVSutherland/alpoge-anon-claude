import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.AllDegreesFormSteps.FieldIdentitySubmatrixCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction IsCompleteCAT0 Arithmetic.AllDegreesForm.GaussianGeometryMethod.ElimLogCondition
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity)

set_option maxHeartbeats 1000000 in
theorem lamLow {A : SubmoduleMaskElimMaskData} {n : ℕ} {L : LiftData A n} (h : L.FieldIdentitySubmatrixCondition) :
    ElimLogCondition.FieldIdentitySubmatrixCondition L (8 * L.U ^ 5) := by
  obtain ⟨⟨u, -, instIsUltrametricDistMatrix⟩, ⟨lam, k₁, k₂⟩, ⟨low, -, tr, pm⟩, lamBinEntropy, ⟨-, l₂, l₃, l₄⟩, ⟨-, -, pr, memOfValuationLeOne, -, -⟩,
      ⟨sz, -, H1, x⟩, -, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have U1Impl : (1 : ℝ) ≤ L.U := by linarith
  have finrankEqSubmodule : ∀ {i j : ℕ}, i < j → 100 * (L.U : ℝ) ^ i ≤ (L.U : ℝ) ^ j := fun {i j} hij =>
    (mul_le_mul_of_nonneg_right U (by positivity)).trans
        ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ U1Impl hij))
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ U1Impl
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 8 * L.U ^ 5 + 2 := ⟨_, rfl⟩
  have em : (m : ℝ) = 8 * (L.U : ℝ) ^ 5 + 2 := by rw [hm]; push_cast; ring
  have eK : ((8 * L.U ^ 5 : ℕ) : ℝ) = 8 * (L.U : ℝ) ^ 5 := by push_cast; ring
  have modelInProof_3 : 2 * (m : ℝ) + 1 ≤ (L.U : ℝ) ^ 6 := by linarith [finrankEqSubmodule (show 5 < 6 by norm_num), one 5]
  have m0 : (2 : ℝ) ≤ m := by linarith [one 5]
  have mU : ∀ {i : ℕ}, 6 ≤ i → m ≤ L.U ^ i := fun hi => by
    exact_mod_cast (show (m : ℝ) ≤ _ by linarith).trans (modelInProof_3.trans (pow_le_pow_right₀ U1Impl hi))
  have valueNeZero_21 : (0 : ℝ) < L.S.lam := by linarith [one 30]
  have lamEqInl : (1 : ℝ) ≤ L.S.lam := by linarith [one 30]
  have J : (L.U : ℝ) ^ 36 ≤ L.J := le_trans
      (le_mul_of_one_le_right (by positivity) (by linarith)) sz
  have LamAlgebraicNumbersCondition : 1 ≤ L.J := (one 36).trans J
  have coeffIffRange : m * L.ρ ≤ L.S.ratFuncSubmodule := (Nat.mul_le_mul_right _ (mU (by norm_num))).trans low
  have hMulIdentity_17 : (m : ℝ) * L.ρ ≤ L.S.ratFuncSubmodule := by exact_mod_cast coeffIffRange
  have hLeTransIdentity_14 : (4 : ℝ) ≤ L.ρ := le_trans (by nlinarith [finrankEqSubmodule (show 0 < 9 by norm_num)]) (Nat.le_ceil _)
  have R1Impl : (1 : ℝ) ≤ L.S.ratFuncSubmodule := by exact_mod_cast L.S.one_le
  have c0 := L.S.bGt.nonneg
  have sq : ((m : ℝ) * L.ρ) ^ 2 ≤ (L.S.ratFuncSubmodule : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hMulIdentity_17 2
  have term : ∀ {a : ℝ} {i : ℕ}, 0 ≤ a → a ≤ (L.U : ℝ) ^ i * L.S.ratFuncSubmodule →
      L.S.c₀ * ((m : ℝ) * L.ρ) ^ 2 * a ≤
      (L.U : ℝ) ^ i * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) := fun {a i} a0 ha =>
    (mul_le_mul (mul_le_mul_of_nonneg_left sq c0) ha a0 (by positivity)).trans_eq (by ring)
  have xNeZeroIsHomogeneousXNotMem : 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3 := by positivity
  have logLeNatAbs : ∀ {a : ℝ}, 1 ≤ a → 0 ≤ Real.log a ∧ Real.log a ≤ a := fun ha =>
    ⟨Real.log_nonneg ha, Real.log_le_self (zero_le_one.trans ha)⟩
  have hMulEqOneLeMulOfOneLeOfOneLe_3 : (1 : ℝ) ≤ m * L.ρ := by nlinarith
  have hJImpl : L.J ≤ L.h := by
    rw [LiftData.h, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_right₀ U1Impl (show 3 ≤ 30 by norm_num)])
        (by linarith)
  have top : L.top = (L.U : ℝ) ^ 4 * L.h := by rw [LiftData.top, LiftData.h]; field_simp
  have valueNeZero_2 : 0 ≤ L.μ₁ := le_trans (by positivity) l₃
  obtain ⟨ε, hε⟩ : ∃ ε, ε = L.ε := ⟨_, rfl⟩
  have hAevalIdentity_11 : (L.S.lam : ℝ) = (L.U : ℝ) ^ 5 * ε := by rw [hε, LiftData.ε]; field_simp
  have hPowEqLeOfMulLeMulLeft : (L.U : ℝ) ^ 25 ≤ ε := le_of_mul_le_mul_left (by rw [← hAevalIdentity_11, ← pow_add]; exact lam)
      (pow_pos (by linarith) 5)
  have ε0 : 0 < ε := by linarith [one 25]
  refine ⟨⟨hm ▸ coeffIffRange, ?_, ?_, by exact_mod_cast hLeTransIdentity_14⟩, ?_, ⟨by linarith, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, valueNeZero_2⟩,
      ⟨hε ▸ ε0, ?_, ?_⟩, ?_⟩
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (hm ▸ mU (by norm_num))) pm
  · have e := Real.pow_div_factorial_le_exp L.U (by positivity) 10
    rw [← hm]
    refine le_trans ?_ (e.trans (Real.exp_le_exp.2 x))
    norm_num [Nat.factorial]
    linarith [finrankEqSubmodule (show 6 < 7 by norm_num), finrankEqSubmodule (show 7 < 8 by norm_num), finrankEqSubmodule (show 8 < 9 by norm_num),
        finrankEqSubmodule (show 9 < 10 by norm_num)]
  · have p₁ : 2 * L.N * Real.exp (n * L.S.memOfValuationLeOne - L.x) ≤ L.π := le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [finrankEqSubmodule (show 0 < 20 by norm_num)]) (Nat.cast_nonneg _))
          (Real.exp_pos _).le) pr
    exact ⟨p₁, le_trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by linarith [mul_nonneg (Nat.cast_nonneg n) memOfValuationLeOne]))
      (by positivity)) p₁⟩
  · rw [top]
    nlinarith [finrankEqSubmodule (show 1 < 4 by norm_num)]
  · rw [← hm, logInProof_7]
    have t₁ := term (a := m * Real.log (2 * m)) (i := 12)
        (mul_nonneg (by linarith) (logLeNatAbs (by linarith)).1) (by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) R1Impl)
      rw [show 12 = 6 + 6 from rfl, pow_add]
      exact mul_le_mul (by linarith) ((logLeNatAbs (by linarith)).2.trans (by linarith)) (logLeNatAbs (by linarith)).1
          (by positivity))
    have t₂ := term (a := Real.log (2 * m * L.ρ)) (i := 12) (logLeNatAbs (by linarith)).1
        ((logLeNatAbs (by linarith)).2.trans (by
      rw [mul_assoc]
      exact mul_le_mul (by linarith [finrankEqSubmodule (show 0 < 12 by norm_num)]) hMulIdentity_17 (by positivity)
          (by positivity)))
    have t₃ := mul_le_mul_of_nonneg_right (finrankEqSubmodule (show 18 < 60 by norm_num)) xNeZeroIsHomogeneousXNotMem
    calc _ ≤ (L.U : ℝ) ^ 6 * (2 * ((L.U : ℝ) ^ 12 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3))) := by
          refine (mul_le_mul_of_nonneg_left
              (show _ ≤ 2 * ((L.U : ℝ) ^ 12 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3)) by linarith)
            (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = 2 * ((L.U : ℝ) ^ 18 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3)) := by ring
      _ ≤ L.h := by linarith
  · rw [← hm, logInProof_6, eK]
    have one' : (1 : ℝ) ≤ 2 * m * (m * L.ρ) := one_le_mul_of_one_le_of_one_le (by linarith) hMulEqOneLeMulOfOneLeOfOneLe_3
    have t := term (i := 60) (logLeNatAbs one').1 ((logLeNatAbs one').2.trans (mul_le_mul
      (by linarith [pow_le_pow_right₀ U1Impl (show 6 ≤ 60 by norm_num)]) hMulIdentity_17 (by positivity)
          (by positivity)))
    have hT : L.J ≤ L.top := hJImpl.trans (top ▸ le_mul_of_one_le_left (by linarith) (one 4))
    have := mul_le_mul_of_nonneg_right (show 2 + 8 * (L.U : ℝ) ^ 5 / 2 + 1 ≤ (L.U : ℝ) ^ 14 by
      linarith [finrankEqSubmodule (show 5 < 14 by norm_num), one 5]) (show 0 ≤ L.top by linarith)
    linarith
  · rw [← hm]
    have powerSeries : 0 ≤ (L.U : ℝ) ^ 14 * L.top / L.S.η := div_nonneg (mul_nonneg (by positivity)
      (top ▸ mul_nonneg (by positivity) (by linarith))) L.S.hValuePos_2.le
    have a₁ := mul_le_mul_of_nonneg_right hMulIdentity_17 powerSeries
    have a₂ : 100 * (m * L.J) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul (by linarith [finrankEqSubmodule (show 6 < 15 by norm_num)]) (by nlinarith) (by linarith)
          (by positivity)
    rw [mul_div_assoc] at l₂ ⊢
    linarith
  · rw [← hm]
    linarith [pow_le_pow_right₀ U1Impl (show 6 ≤ 36 by norm_num)]
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) valueNeZero_2) l₄
  · rw [← hm]
    exact le_trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) L.S.hValuePos_2.le)) tr
  · have s : √(2 * L.S.κ) ≤ L.S.lam := Real.sqrt_le_iff.2 ⟨valueNeZero_21.le, by nlinarith⟩
    rw [eK, ← hε]
    linarith [pow_le_pow_right₀ U1Impl (show 6 ≤ 30 by norm_num)]
  · intro r e tendstoGtAtTop e0 he r₁ r₂
    rw [eK, LiftData.κ₁, ← hε] at *
    have hMulEqBy_9 : (n : ℝ) ≤ L.U := by exact_mod_cast (show n ≤ L.U by omega)
    have lo : L.S.lam / 2 ≤ r := (pow_le_pow_iff_left₀ (by positivity) tendstoGtAtTop two_ne_zero).1
        (by nlinarith)
    have hi : r ≤ (L.U : ℝ) ^ 7 * ε := by
      refine (pow_le_pow_iff_left₀ tendstoGtAtTop (by positivity) two_ne_zero).1 (r₂.trans ?_)
      calc _ ≤ (L.U : ℝ) ^ 2 * (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 2 := mul_le_mul_of_nonneg_right
            (mul_le_mul (by nlinarith) (by nlinarith) L.S.hValueNonneg_3 (by positivity)) (by positivity)
        _ = _ := by rw [hAevalIdentity_11]; ring
    have q : (L.S.lam : ℝ) ^ 2 / L.U = (L.U : ℝ) ^ 9 * ε ^ 2 := by rw [hAevalIdentity_11]; field_simp
    have q' : (L.S.lam : ℝ) ^ 2 = (L.U : ℝ) ^ 10 * ε ^ 2 := by rw [hAevalIdentity_11]; ring
    have hMulEqLeMulOfOneLeLeft_7 : ε ≤ L.U * ε := le_mul_of_one_le_left ε0.le U1Impl
    have b₁ : 8 * (L.U : ℝ) ^ 5 * e ^ 2 ≤ 8 * ((L.U : ℝ) ^ 7 * ε ^ 2) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e0 he 2) (by positivity)).trans_eq (by ring)
    have b₂ : r * (4 * e + 4 * (8 * (L.U : ℝ) ^ 5 + 2) + 1) ≤ 5 * ((L.U : ℝ) ^ 8 * ε ^ 2) :=
      (mul_le_mul hi (show _ ≤ 5 * (L.U * ε) by linarith [finrankEqSubmodule (show 5 < 25 by norm_num), one 5])
          (by positivity)
        (by positivity)).trans_eq (by ring)
    have b₃ : (e + ε / 2) * L.S.lam ≤ 2 * ((L.U : ℝ) ^ 6 * ε ^ 2) :=
      (mul_le_mul_of_nonneg_right (show _ ≤ 2 * (L.U * ε) by linarith) valueNeZero_21.le).trans_eq
          (by rw [hAevalIdentity_11]; ring)
    have w : ∀ {i j : ℕ}, i < j → 100 * ((L.U : ℝ) ^ i * ε ^ 2) ≤ (L.U : ℝ) ^ j * ε ^ 2 :=
        fun hij =>
      (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (finrankEqSubmodule hij) (sq_nonneg ε))
    have hHeight_3 := w (show 6 < 9 by norm_num)
    have hHeight_2 := w (show 7 < 9 by norm_num)
    have hHeight := w (show 8 < 9 by norm_num)
    have hHeight_4 := w (show 9 < 10 by norm_num)
    have hPowIdentity_196 : 0 ≤ (L.U : ℝ) ^ 9 * ε ^ 2 := by positivity
    have v := mul_le_mul_of_nonneg_right (finrankEqSubmodule (show 1 < 5 by norm_num)) ε0.le
    rw [pow_one, mul_assoc] at v
    exact ⟨valueNeZero_21, lo, by linarith, by linarith, by linarith⟩

theorem housePoint : TypConditionCardConditionCondition := by
  intro algebraMapGt house point move boxFrame finishInProof_8 mulMemOfReal finish A n L hN 𝒜 _ _ z z' w j u D c ok completionIdentity u0 hu
      lift Z hElimGt
  have zero : (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0) : Bool → 𝒜 ⊕ 𝒜 → A.idealMvPowerSeries) = finsuppEqAdd w 0 := by
    funext b l
    cases b <;> cases l <;> simp [finsuppEqAdd]
  rw [zero] at lift
  obtain ⟨y, ⟨fin, lab, hD⟩, rep⟩ := lift Z hElimGt
  obtain ⟨K, un⟩ : ∃ K, ElimLogCondition.FieldIdentitySubmatrixCondition L K := ⟨_, lamLow hN⟩
  have M := algebraMapGt L.S
  have card : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast ok.card
  have cUImpl : (c : ℝ) ≤ L.U := by exact_mod_cast ok.logLeFinrank
  have hAlgebraMapNeZero_2 := hN.arithmeticOrder.1
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have evalEqZero_3 : L.S.FamImpl Z L.π := fun P hP => ((boxFrame Z _ L.x hElimGt).1 L.S ok.factorialBound P hP).imp fun E h =>
      ⟨h.1, h.2.trans
    ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.arithmeticOrder.1)⟩
  obtain ⟨N, aevalInProof_81⟩ : ∃ N : Fin (K + 2) → ℤ, ∀ v : Fin (K + 2), N v = -(((v : ℕ) : ℤ) + 1) :=
      ⟨_, fun _ => rfl⟩
  have neg : ∀ v, N v < 0 := fun v => by rw [aevalInProof_81]; omega
  have le : ∀ v, |N v| ≤ (K + 2 : ℕ) := fun v => by
    have := v.2
    rw [abs_of_neg (neg v), aevalInProof_81]
    omega
  have atTopAlgebraMap : ∀ v, ∃ g : subgroupEquiv, subalgebraMvPolynomial (submoduleInProof_21 g Z) (eNNRealIdentity (fun x => x + shift (N v) x) Z) L.π := fun v => by
    refine ((boxFrame Z _ L.x hElimGt).2 (Set.range Sum.inl) (shift (N v)) ?_ ?_ ?_).imp fun g h =>
        le_trans h
      ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.arithmeticOrder.2)
    · rintro (α | α) x x' h
      · exact congrArg (N v * ·) (h (.inr α) (by simp))
      · rfl
    · rintro x (α | α) h
      · simp at h
      · rfl
    · rintro x hx (α | α)
      · have h₁ : |(N v : ℝ)| ≤ Real.exp L.x := le_trans (by exact_mod_cast le v) un.range.2.2.1
        simp only [shift, Sum.elim_inl, Int.cast_mul, abs_mul]
        refine (mul_le_mul h₁ (hx (.inr α)) (abs_nonneg _) (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp, Sum.elim_inr]
        linarith [completionIdentity α]
      · simpa [shift] using (Real.exp_pos _).le
  choose g off using atTopAlgebraMap
  have measurableSetLeVolume : ∀ v : Fin (K + 2), ∃ y', A.FamIsClosedIInterData L.ρ (ncardCard v * A.D y) y' ∧ dist y' (ncardCard v • y) ≤
      2 := fun v => by
    unfold ncardCard
    split_ifs
    · exact ⟨y, ⟨fin, lab, by simp⟩, by simp⟩
    · obtain ⟨y', f, l, d, isOpenMemTarget⟩ := A.supportMonomialLeDist fin lab.existsComputableEffectiveCase 2⁻¹
      refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt
          (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := L.ρ) ?_))), d⟩, isOpenMemTarget⟩
      · have : (4 : ℝ) ≤ L.ρ := by exact_mod_cast un.range.2.2.2
        rw [Nat.cast_sub (by have := un.range.2.2.2; omega)]
        push_cast
        linarith
      · have := un.range.2.2.2
        omega
  choose p obj isOpenMemTarget using measurableSetLeVolume
  obtain ⟨C⟩ := L.S.bGt.aevalEqAlgebraMap.cardInProof_4 (K + 2) L.ρ (K + 2) N (fun v => g v • p v)
    (fun v v' h => Fin.ext (by rw [aevalInProof_81, aevalInProof_81] at h; omega)) le (by omega)
    fun v => ⟨(obj v).1.valuationStrictBound _, TransIsBigOCeilLtAddOneTheory.mapTopMapBot (obj v).2.1 _⟩
  have hSumEqBy : ∑ v, A.D (g v • p v) ≤ (2 + K / 2) * (D + c * L.h) := by
    refine (Finset.sum_le_sum fun v _ => (A.actNatAbsEq (g v) (obj v).1).trans_le (obj v).2.2).trans ?_
    rw [← Finset.sum_mul, minEqQ]
    exact mul_le_mul_of_nonneg_left hD (by positivity)
  have ne : ∀ v, (u : A.idealMvPowerSeries) ≠ N v := fun v h => by
    have : (u : ℤ) = N v := by exact_mod_cast h
    have := neg v
    omega
  have u1 : (0 : ℝ) < u := by exact_mod_cast u0
  have hByIdentity_47 : modularFormCard.varLocalHeight (u : A.idealMvPowerSeries) ≤ L.J := by
    have := (house (0 : A.idealMvPowerSeries) 0).2.2.2.2.2.2.1 u L.J ((Real.log_natCast_nonneg u).trans hu)
      (by simpa using (Real.log_le_iff_le_exp u1).1 hu)
    rwa [Int.cast_natCast] at this
  have ch := mul_le_mul_of_nonneg_right cUImpl un.height.1
  have red := finishInProof_8 L.S C u _ (2 * L.J) ne un.range.2.1
      (le_trans (add_le_add (hSumEqBy.trans (mul_le_mul_of_nonneg_left
    (show _ ≤ L.top by linarith [ok.ht, un.height.2.1]) (by positivity))) le_rfl) un.height.2.2.2)
        (by linarith [un.lamBinEntropy_2.2.1])
  have good := M.mono (M.and rep red) (m' := ((c + 1 : ℕ) : ℝ) * L.μ₁)
      (by rw [Nat.cast_succ c]; linarith [un.lamBinEntropy_2.1]) fun _ _ h => h
  have onePointInfinite : ∀ P ∈ L.S.W, L.S.MatrixConditionZModCondition P Z (finsuppEqAdd w 0) (arithmeticAllDegreesForm_4 j) y (c * L.ε)
      (100 * L.π) → ∀ E,
      ZModCondition ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (∀ v, dist (A.resInProof P (g v • y)) (L.S.mvPolynomialEqAeval (finsuppEqAdd w (N v)) (arithmeticAllDegreesForm_4 j) P E) ≤ c * L.ε) ∧
      ∀ v, dist (A.resInProof P (g v • p v)) (ncardCard v • A.resInProof P (g v • y)) ≤ 2 := fun P hP h E hE =>
    ⟨fun v => ((move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g v) _ hElimGt.1 (off v)
        (shiftGt_3 w (N v))).2 E
      ⟨hE.1, hE.2.trans (by linarith)⟩, fun v => by
      rw [← SubmoduleMaskElimMaskData.resIdentity, show (ncardCard v • g v • y : A.M.F) =
          g v • ncardCard v • y from (A.toMassActSubmoduleSystemChainData.subgroupEquivNatAbsEq _ _ _).symm]
      refine ((SubmoduleMaskElimMaskData.distBound_3 P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, _root_.dist_smul]
      exact isOpenMemTarget v⟩
  have frames : ∀ P ∈ L.S.W, MatrixCondition_2 P (finsuppEqAdd w 0) → ∀ t, MatrixCondition_2 P (finsuppEqAdd w t) :=
      fun P hP f t => by
    obtain ⟨E, hE⟩ := evalEqZero_3 P hP
    have := ((point L.S P _ E hP f hE.1).mvPolynomialDvdAeval (fun _ : Unit => false) (fun _ => true) (fun _ => t)
      ⟨fun _ _ _ => rfl, by simp⟩).1
    rwa [show matrixInProof_31 (fun _ : Unit => false) (fun _ => true) (fun _ => t) (finsuppEqAdd w 0) = finsuppEqAdd w t by
      funext b l; cases b <;> cases l <;> simp [finsuppEqAdd, matrixInProof_31]] at this
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, k = ∑ v : Fin (K + 2), ncardCard v := ⟨_, rfl⟩
  have algebraMapIdentity_6 : (k : ℝ) = 2 + K / 2 := by rw [hk, NNReal.coe_sum, minEqQ]
  have placeForm : ∀ P ∈ L.S.W, L.S.MatrixConditionZModCondition P Z (finsuppEqAdd w 0) (arithmeticAllDegreesForm_4 j) y (c * L.ε) (100 * L.π) ∧
      Function.Injective (fun v => (N v : ZMod P.1)) ∧ (∀ v, IsUnit (P.2 u - (N v : WittVectorSubfieldCarrier P.1))) ∧
          dist (A.resInProof P (C.ringHomBound u))
        (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1)) (fun v => A.resInProof P (g v • p v))
                 (onePointSubfield_2 (P.2 u))) ≤ 1 → ∀ E, ZModCondition ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      dist (A.resInProof P (C.ringHomBound u)) (k • L.S.mvPolynomialEqAeval (finsuppEqAdd w u) (arithmeticAllDegreesForm_4 j) P E) ≤
          k * (c * L.ε + L.ε / 2) :=
    fun P hP h E hE => by
      have := distLeAdd_20 (x := A.resInProof P (C.ringHomBound u)) (s := (u : A.idealMvPowerSeries)) hP hE.1 h.1.1 h.2.1 h.2.2.1
        (onePointInfinite P hP h.1 E hE).1 (onePointInfinite P hP h.1 E hE).2 h.2.2.2
      rw [algebraMapIdentity_6, hk]
      linarith [un.placeForm.2.2]
  have height : A.D (C.ringHomBound u) ≤ k * (D + L.κ₁ * Real.log u + (c + 1 : ℕ) * L.h) := by
    obtain ⟨P, hP, h, inj, unit, hx⟩ := M.cardInProof_4 good
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by push_cast; linarith) un.lamBinEntropy_2.2.2.2)
          un.lamBinEntropy_2.2.2.1)
    obtain ⟨E, distInProof_12⟩ := evalEqZero_3 P hP
    have hE : ZModCondition ((P.1 : ℕ) ^ n) Z E (90 * L.π) := ⟨distInProof_12.1, distInProof_12.2.trans (by linarith)⟩
    have hx := hx.trans un.placeForm.2.1
    have hm : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
    have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) un.placeForm.1.le
    have normLeEval := sumBound_41 j L.S
    obtain ⟨valueNeZero_21, lo, small, G₁, G₂⟩ := un.mvPolynomialInProof_4 (valuationLtOne L.S (arithmeticAllDegreesForm_4 j) 0) _ (Real.sqrt_nonneg _) e0
        (mul_le_mul_of_nonneg_right cUImpl un.placeForm.1.le)
      normLeEval.1 (normLeEval.2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) ok.sum 2)
        (mul_nonneg (Nat.cast_nonneg _) L.S.hValueNonneg_3)))
    have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (arithmeticAllDegreesForm_4 j)
        (arithmeticAllDegreesForm_4 j)).2
    have existsMatrixFull : ∀ (a : subgroupEquiv) (x : A.M.F), radius (a • x) = radius x := fun a x =>
      (pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1
          (by rw [← matrixEqPow, ← matrixEqPow]; exact A.toMassActSubmoduleSystemChainData.matrixIdentity_34 a x x)
    have tendstoGtAtTop := (half_pos valueNeZero_21).trans_le lo
    have low := powLeMul_13 hP hE.1 h.1 inj unit (onePointInfinite P hP h E hE).1
        (onePointInfinite P hP h E hE).2 hx mulMemOfReal tendstoGtAtTop small
      (fun v => (SubmoduleMaskElimMaskData.resIdentity_3 P _).trans (existsMatrixFull _ y)) fun t => ⟨(hr t).1, (hr t).2.1⟩
    have statement_eq_proof_type : radius (A.resInProof P (C.ringHomBound u)).shiftByNegFirstMoment = radius (C.ringHomBound u).shiftByNegFirstMoment := by
      rw [L2Filtration.shiftByNegFirstMoment, SubmoduleMaskElimMaskData.resIdentity_2, ← SubmoduleMaskElimMaskData.resIdentity_9, SubmoduleMaskElimMaskData.resIdentity_3, L2Filtration.shiftByNegFirstMoment]
    have up : radius (C.ringHomBound u).shiftByNegFirstMoment ≤ k * (valuationLtOne L.S (arithmeticAllDegreesForm_4 j) 0 + (c * L.ε + L.ε / 2)) := by
      have triImpl : radius (A.resInProof P (C.ringHomBound u)) ≤ _ + RadialMetricAction.radius
          (k • L.S.mvPolynomialEqAeval (finsuppEqAdd w u) (arithmeticAllDegreesForm_4 j) P E) :=
        dist_triangle (A.resInProof P (C.ringHomBound u)) (k • L.S.mvPolynomialEqAeval (finsuppEqAdd w u) (arithmeticAllDegreesForm_4 j) P E) 0
      rw [SubmoduleMaskElimMaskData.resIdentity_3, valuationIdentity_3, (hr u).1] at triImpl
      linarith [L2Filtration.rBound_2 hm (C.ringHomBound u), placeForm P hP ⟨h, inj, unit, hx⟩ E hE]
    have sumBound_17 : ∑ v, radius (g v • p v).shiftByNegFirstMoment ≤ (2 + K / 2) * radius y + 2 * (K + 2) := by
      refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (ncardCard v : ℝ) * radius y + 2) fun v _ =>
          ?_).trans_eq ?_
      · have triImpl : radius (p v) ≤ _ + RadialMetricAction.radius (ncardCard v • y) := dist_triangle (p v) (ncardCard v • y) 0
        rw [valuationIdentity_3] at triImpl
        linarith [L2Filtration.rBound_2 hm (g v • p v), existsMatrixFull (g v) (p v), isOpenMemTarget v]
      · rw [Finset.sum_add_distrib, ← Finset.sum_mul, minEqQ]
        simp
        ring
    rw [statement_eq_proof_type] at low
    have mvPolynomialInProof := L.S.hValueNonneg_3
    have mvPolynomialInProof_4 := mulBoundInProof_15 (S := ∑ v, radius (g v • p v).shiftByNegFirstMoment) (valueNonneg _) k.coe_nonneg
        (by linarith [un.placeForm.1]) valueNeZero_21 lo up
      (by linarith [mul_le_mul_of_nonneg_right sumBound_17 tendstoGtAtTop.le]) (by positivity) G₁ G₂
    have law := L.S.bGt.aevalEqAlgebraMap.mvPolynomialInProof_4 C u u0 neg
    have := mul_le_mul_of_nonneg_left mvPolynomialInProof_4 (Real.log_natCast_nonneg u)
    have one := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 + K / 2 by linarith) un.height.1
    rw [algebraMapIdentity_6] at this ⊢
    push_cast at law ⊢
    have err := un.height.2.2.1
    push_cast at err
    linarith
  obtain ⟨y', obj', coeffEqAeval⟩ := finish L hN Z Z id (finsuppEqAdd w u) (finsuppEqAdd w u) (arithmeticAllDegreesForm_4 j)
      (C.ringHomBound u) 1 k _ (c * L.ε + L.ε / 2) _
    (by rw [← NNReal.coe_pos, algebraMapIdentity_6]; positivity) (L.S.bGt.aevalEqAlgebraMap.height C u ne).1 height
    (M.mono good le_rfl fun P hP h => ⟨frames P hP h.1.1 u, fun E hE => by
      rw [SubReadSurjReadData.mvPolynomialEqAeval, (L.S.cont P hP).matrixNeZero.smul E _ k _ hE.1 (frames P hP h.1.1 u)]
      exact placeForm P hP ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans un.placeForm.2.1⟩ E hE⟩) evalEqZero_3 hElimGt.1
    (le_trans (show eventProbability (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [ResidueGeometry.eventProbability]) hAlgebraMapNeZero_2.le)
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y', obj', ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring] at coeffEqAeval

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
