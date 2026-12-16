import P.GaussianGeometryMethod.AllDegreesFormSteps.TopBotCondition3Shift
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.HasSumLogMulPadicValInt
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound
import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction IsCompleteCAT0
open NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)

namespace SubmoduleTopCondition_2
theorem oneStrictBound_7 {g : Nat.Primes → ℝ} {X : ℝ} {𝒬 : Finset Nat.Primes}
    (sum : ∑ q ∈ 𝒬, g q * Real.log (q : ℕ) ≤ X)
    (h : 2 * X < 𝒬.card) : ∃ q ∈ 𝒬, g q < 1 := by
  by_contra! all
  have := Finset.card_nsmul_le_sum 𝒬 (fun q => g q * Real.log (q : ℕ)) (1 / 2) fun q hq =>
    le_trans (le_trans (by linarith [Real.log_two_gt_d9])
        (Real.log_le_log two_pos (by exact_mod_cast q.2.two_le)))
      (le_mul_of_one_le_left (Real.log_natCast_nonneg _) (all q hq))
  rw [nsmul_eq_mul] at this
  linarith

theorem isCoprimeInProof_8 {F : Type} [Field F] [NumberField F] {s : 𝓞 F} (hs : s ≠ 0)
    {q : Nat.Primes}
    (h : (padicValInt q (Algebra.norm ℤ s) : ℝ) < 1) : IsCoprime s ((q : ℕ) : 𝓞 F) := by
  have zero : padicValInt q (Algebra.norm ℤ s) = 0 := Nat.lt_one_iff.1 (by exact_mod_cast h)
  have not : ¬ (q : ℕ) ∣ (Algebra.norm ℤ s).natAbs :=
      ((padicValNat.eq_zero_iff.1 zero).resolve_left q.2.ne_one).resolve_left
    (Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hs))
  refine ((Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd q.2).2 not)).cast
      (R := 𝓞 F)).of_isCoprime_of_dvd_left ?_
  rw [← Ideal.mem_span_singleton, ← Ideal.absNorm_span_singleton]
  exact Ideal.absNorm_mem _

theorem botEqTop_2 {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (inj : Function.Injective (Sum.elim top bot)) (w : σ → 𝒜 → R) (t N : R) :
    submoduleIdentityCard (fun α => if ∃ β, bot β = α then t else 1) (matrixInProof_31 top bot (fun _ => t * N) w) =
      matrixInProof_31 top bot (fun _ => N) (submoduleIdentityCard (fun α => if ∃ β, bot β = α then t else 1) w) := by
  funext α l
  simp only [submoduleIdentityCard, matrixInProof_31, mul_add, Finset.mul_sum, add_right_inj]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases h : top β = α
  · rw [if_pos h, if_pos h, if_neg fun ⟨β', e⟩ =>
        Sum.inl_ne_inr (inj (a₁ := .inl β) (a₂ := .inr β') (h.trans e.symm)),
      if_pos ⟨β, rfl⟩]
    ring
  · rw [if_neg h, if_neg h, mul_zero]

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {L : LiftData A n}
theorem addLtCard (h : L.FieldIdentitySubmatrixCondition) : (2 * L.U + 2) * L.μ₁ < L.S.card ∧ 12 * L.ρ + 8 ≤ L.ε ^ 2 ∧
    (1 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 / 2 ∧
    12 * ((L.U : ℝ) ^ 6 * L.top + (L.U : ℝ) ^ 32 * L.top + L.S.c₀ * (L.U ^ 6 * L.ρ : ℕ) * Real.log
        (2 * (L.U ^ 6 * L.ρ : ℕ)) +
      (L.U : ℝ) ^ 13 * ((L.U : ℝ) ^ 13 * L.top + logInProof_6 L.S.c₀ (L.U ^ 13) L.ρ
          (L.U ^ 13))) ≤ L.μ₁ ∧
    0 ≤ logInProof_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) := by
  have un := TopBotCondition_2.addLtCard h
  obtain ⟨coeffIffRange, -, hPowIdentity_41, -⟩ := BoundedDegreeCondition_5.addLtCard h
  obtain ⟨h0, -, hT, -⟩ := un.height
  obtain ⟨-, -, -, x1, hLeTransIdentity_7⟩ := un.range
  have hObj := un.lamBinEntropy_2.2.2.1
  obtain ⟨⟨u, -, -⟩, ⟨lam, -⟩, -, lamBinEntropy, ⟨-, -, -, l₄⟩, -, -, ⟨-, -, TrdegOverCondition, hOneBound_26⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have U1Impl : (1 : ℝ) ≤ L.U := by linarith
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t :=
      fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right U (by positivity)).trans
      ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ U1Impl hij))) t0)
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ U1Impl
  have lamEqInl : (1 : ℝ) ≤ L.S.lam := (one 30).trans lam
  have factorialBound : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := one_le_mul_of_one_le_of_one_le (one 9) lamEqInl
  have realInProof_37 : (1 : ℝ) ≤ L.ρ := factorialBound.trans (Nat.le_ceil _)
  have impCastHomEq : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) :=
      (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have c0 := L.S.bGt.nonneg
  have powerSeries := h0.trans hT
  have sq : (L.U : ℝ) ^ 30 * L.S.lam ≤ (L.S.lam : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_right lam (by positivity)).trans_eq (sq _).symm
  refine ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)) l₄, ?_,
      ?_, ?_, ?_⟩
  · rw [LiftData.ε, div_pow, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (show 12 * (L.ρ : ℝ) + 8 ≤
        40 * ((L.U : ℝ) ^ 9 * L.S.lam) by linarith)
      (show 0 ≤ ((L.U : ℝ) ^ 5) ^ 2 by positivity)
    linarith [w (zero_le_one.trans lamEqInl) (show 19 < 30 by norm_num),
        mul_nonneg (zero_le_one.trans (one 19)) (zero_le_one.trans lamEqInl)]
  · rw [le_div_iff₀ two_pos, le_div_iff₀ (by positivity)]
    linarith [w zero_le_one (show 3 < 30 by norm_num),
        le_mul_of_one_le_right (zero_le_one.trans (one 30)) lamEqInl, one 3]
  · have hMulIdentity_17 : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.ratFuncSubmodule := by exact_mod_cast coeffIffRange
    have hPowIdentity_252 : (L.U : ℝ) ^ 6 * L.ρ ≤ L.S.ratFuncSubmodule :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀         U1Impl (by norm_num)) (by positivity)).trans hMulIdentity_17
    have R1Impl : (1 : ℝ) ≤ L.S.ratFuncSubmodule := by exact_mod_cast L.S.one_le
    have xNeZeroIsHomogeneousXNotMem : 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3 := by positivity
    have SubmoduleInrInlCondition : L.J ≤ L.top := by
      rw [LiftData.top]
      exact le_mul_of_one_le_left (by linarith)
          (one_le_mul_of_one_le_of_one_le U1Impl (one_le_pow₀ lamEqInl))
    have t₁ : L.S.c₀ * ((L.U : ℝ) ^ 6 * L.ρ) * Real.log      (2 * ((L.U : ℝ) ^ 6 * L.ρ)) ≤
        2 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) :=
      ((mul_le_mul_of_nonneg_left ((Real.log_le_self         (by positivity)).trans
          (show _ ≤ 2 * (L.S.ratFuncSubmodule : ℝ) ^ 2 by
        linarith [le_self_pow₀ R1Impl two_ne_zero])) (by    positivity)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPowIdentity_252 c0) (by positivity))).trans_eq (by ring)
    have t₂ : logInProof_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U             ^ 13) ≤
        2 * ((L.U : ℝ) ^ 13 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ)    ^ 3)) := by
      rw [logInProof_6]
      push_cast
      exact ((mul_le_mul_of_nonneg_left ((Real.log_le_self   (by positivity)).trans
          (mul_le_mul_of_nonneg_left hMulIdentity_17
        (by positivity))) (by positivity)).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hMulIdentity_17 2) c0)     (by positivity))).trans_eq (by ring)
    have t₃ := mul_le_mul_of_nonneg_left t₂ (zero_le_one.trans (one 13))
    have lamBinEntropy_2 : 12 * L.S.TrdegOverCondition ≤ L.S.lamBinEntropy_2 := by
      have D0Impl : 0 ≤ L.S.TrdegOverCondition := le_trans (by positivity) TrdegOverCondition
      rw [SubReadSurjReadData.lamBinEntropy_2, le_div_iff₀ L.S.hValuePos_2, SubReadSurjReadData.lamBinEntropy]
      linarith [mul_le_of_le_one_right D0Impl hOneBound_26, show 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 2 by positivity]
    push_cast
    linarith [w xNeZeroIsHomogeneousXNotMem (show 0 < 60 by norm_num), w xNeZeroIsHomogeneousXNotMem (show 26 < 60 by norm_num),
        w powerSeries (show 0 < 50 by norm_num),
      w powerSeries (show 6 < 50 by norm_num), w powerSeries (show 26 < 50 by norm_num),
          w powerSeries (show 32 < 50 by norm_num)]
  · rw [logInProof_6]
    push_cast
    exact mul_nonneg (by positivity) (Real.log_nonneg
        (one_le_mul_of_one_le_of_one_le (by linarith [one 13])
      (one_le_mul_of_one_le_of_one_le (one 13) realInProof_37)))
end SubmoduleTopCondition_2
open SubmoduleTopCondition_2

theorem houseMove_2 : TypConditionCondition_9 := by
  intro algebraMapGt house move boxFrame metric gram swap full A n L hN 𝒜 σ _ _ _ _ B ι _ _ Z z w o top bot y
      y' g t s Y c hElimGt logBound cUImpl
    ackGt_2 obj rep nullCondition hY ackGtObj ht obj' norm sne hs
  classical
  obtain ⟨K, k, un⟩ : ∃ K k, TopBotCondition_2.NumberFieldLogHeightCondition L K k := ⟨_, _, TopBotCondition_2.addLtCard hN⟩
  obtain ⟨coeffIffRange, TrdegOverCondition, hPowIdentity_41, -⟩ := BoundedDegreeCondition_5.addLtCard hN
  obtain ⟨space, root, one, total, powLeAdd⟩ := addLtCard hN
  obtain ⟨𝒬, offInProof, many⟩ := hN.aux
  have M := algebraMapGt L.S
  obtain ⟨h0, -, hT, -, -, -, -, ArithmeticActionSpanBoundCondition⟩ := un.height
  obtain ⟨-, -, -, x1, hLeTransIdentity_7⟩ := un.range
  have hObj := un.lamBinEntropy_2.2.2.1
  have hAlgebraMapNeZero_2 := hN.arithmeticOrder.1
  have hMulLeftCancelIdentity := un.placeForm.1
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.arithmeticAllDegreesFormLe.1
  have hAddEqAddMul : c * L.ε ≤ L.U * L.ε := mul_le_mul_of_nonneg_right (Nat.cast_le.2 cUImpl) (by linarith)
  have twoInProof : c * L.μ₁ ≤ L.U * L.μ₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 cUImpl) (by linarith)
  have evalEqZero_3 : L.S.FamImpl Z (95 * L.π) := fun P hP =>
      ((boxFrame Z _ L.x hElimGt).1 L.S logBound.factorialBound P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (le_of_add_le_left logBound.card))
      zero_le_two) (Real.exp_pos _).le).trans un.arithmeticOrder).trans (by linarith))⟩
  have hm : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have K2 : 2 ≤ L.U ^ 13 := le_trans (by omega) un.weight.2.2.1
  have K1 : (1 : ℝ) ≤ (L.U ^ 13 : ℕ) := by exact_mod_cast one_le_two.trans K2
  have Kne : ((L.U ^ 13 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have int := (house (0 : A.idealMvPowerSeries) 0).2.2.2.2.2.2.1
  have scale : ∀ (N : ℕ) (x : A.M.F), A.D ((N : ℝ≥0) • x) = N * A.D x := fun N x => by
    rw [← A.natAbsIdentity_5 _ 0, A.natAbsEqMul_2, NNReal.coe_natCast]
  have existsMatrixFull : ∀ a : subgroupEquiv, A.D (a • y) = A.D y := fun a => A.actNatAbsEq a obj.1
  have steps : ∀ i, ∃ f : Nat.Primes → ℝ,
      PrimePadicValNatCondition f ((L.U : ℝ) ^ 13 * L.top + logInProof_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13)) ∧
      ∀ (q : Nat.Primes) (m : ℕ), 0 < m → f q ≤ 1 → |(t i : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤
          Real.exp Y → dist
        ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • g (t i * (q : ℕ) ^ m) • y)) ≤
            m * (5 * (L.U * L.ε)) := fun i => by
    have t0 : t i ≠ 0 := ne_zero_of_dvd_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (ht i).1
    have t1 : (1 : ℝ) ≤ |(t i : ℝ)| := by exact_mod_cast Int.one_le_abs t0
    obtain ⟨u, hu⟩ : ∃ u : σ → A.idealMvPowerSeries, u = fun α => if ∃ β, bot β = α then (t i : A.idealMvPowerSeries) else 1 :=
        ⟨_, rfl⟩
    have good := M.mono (M.and rep (M.unit (t i : A.idealMvPowerSeries) (2 * L.J) (by exact_mod_cast t0)
        ((house _ 0).2.1.trans
      (int _ _ (by linarith) (((le_mul_of_one_le_right (abs_nonneg _)
          (one_le_pow₀ (by linarith))).trans (ht i).2).trans
        (Real.exp_le_exp.2 hY)))))) le_rfl
      (q' := fun P => L.S.MatrixConditionZModCondition P Z (submoduleIdentityCard u w) (cardIffValuationIdentity o) y (c * L.ε) (95 * L.π) ∧ ∀ N :
          ℤ, |(t i : ℝ)| * |(N : ℝ)| ≤
        Real.exp Y → L.S.MatrixConditionZModCondition P Z (matrixInProof_31 top bot (fun _ => N) (submoduleIdentityCard u w)) (cardIffValuationIdentity o)
            (g (t i * N) • y) (c * L.ε)
          (95 * L.π)) fun P hP ⟨h, unit⟩ => by
      have units : ∀ α, IsUnit (P.2 (u α)) := fun α => by
        rw [hu]
        simp only
        split_ifs
        exacts [unit, map_one P.2 ▸ isUnit_one]
      refine ⟨((swap L.S P Z w o y _ _ hP logBound.order).1 u units).2
        ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩, fun N hN' => ?_⟩
      obtain ⟨φ, o₁, o₂⟩ := nullCondition (t i * N) (by rwa [Int.cast_mul, abs_mul])
      have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g (t i * N)) _ hElimGt.1 o₁ o₂
      rw [hu, ← botEqTop_2 ackGt_2.1, ← hu, ← Int.cast_mul]
      exact ((swap L.S P Z _ o _ _ _ hP logBound.order).1 u units).2
        ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩
    obtain ⟨C, hC⟩ := full L hN Z (submoduleIdentityCard u w) o top bot y
        (fun v => g (t i * -((v : ℕ) + 1))) c _ logBound.order
      (le_of_add_le_left logBound.sum) ackGt_2 obj
          (M.mono good le_rfl fun P _ h => ⟨h.1.1, fun v => h.2 _
        ((mul_le_mul_of_nonneg_left (by
          rw [← Int.cast_abs, abs_neg, abs_of_nonneg (by omega)]
          exact_mod_cast v.2) (abs_nonneg _)).trans (ht i).2)⟩)
    have close : ∀ (N : ℕ) (a : subgroupEquiv), (N : ℝ) ≤ Real.exp Y →
        L.S.SubmoduleFinrankBoundCondition Z (matrixInProof_31 top bot (fun _ => (N : A.idealMvPowerSeries)) (submoduleIdentityCard u w))
        (cardIffValuationIdentity o) (a • y) (c * L.ε) (95 * L.π) (c * L.μ₁ + 2 * (2 * L.J)) →
            ∀ (q : Nat.Primes) (m : ℕ),
        dist ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • ((L.U ^ 13 : ℕ) : ℝ≥0)⁻¹ • C.ringHomBound N))
            ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • a • y)) ≤
          m * (2 * (L.U * L.ε) + 2 * L.ε) := fun N a hN' r q m => by
      obtain ⟨hHouse_15, hHouse_12⟩ := hC N (by simpa using int N _ (by linarith) (by
        simpa using hN'.trans (Real.exp_le_exp.2 hY))) fun v _ h => by
          have : (N : ℤ) = -((v : ℤ) + 1) := by exact_mod_cast h
          omega
      have matrixInProof_15 := (abs_le.1 (metric L.S Z _ _ _ _ (((L.U ^ 13 : ℕ) : ℝ≥0) • a • y) _ _ _ _ _ evalEqZero_3
        ⟨hHouse_15.1, hHouse_15.2.1.mono coeffIffRange, hHouse_15.2.2.trans TrdegOverCondition⟩
        ⟨(obj.1.valuationStrictBound a).smul _, ((TransIsBigOCeilLtAddOneTheory.mapTopMapBot obj.2.1 a).smul _).mono coeffIffRange, by
          rw [scale, existsMatrixFull]
          refine ((mul_le_mul_of_nonneg_left
              (obj.2.2.trans (show _ ≤ (L.U : ℝ) ^ 32 * L.top by linarith))
            (Nat.cast_nonneg _)).trans_eq (by push_cast; ring)).trans TrdegOverCondition⟩ hHouse_12
        (M.mono r le_rfl fun P hP h => (move L.S P Z _ _ _ _ _ hP h).smul _) (by linarith)).1).2
      rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast, ← Nat.cast_pow] at matrixInProof_15
      refine ((A.natDegreeNeEval_2 q).integralIdentityIdentity _ _).1.trans ((L2Filtration.distBound_2 hm _ _).trans ?_)
      rw [RadialMetricAction.distIdentity, NNReal.coe_natCast]
      refine mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ?_ (one_pos.trans_le K1))
          (Nat.cast_nonneg _)
      rw [← NNReal.coe_natCast, ← RadialMetricAction.distIdentity, ← mul_smul, mul_inv_cancel₀ Kne, one_smul,
          NNReal.coe_natCast]
      refine matrixInProof_15.trans ?_
      linarith [hN.low.2.2.1, mul_le_mul_of_nonneg_left
          (show c * L.ε + L.ε / 2 + c * L.ε + 1 ≤ 2 * (L.U * L.ε) + 2 * L.ε by
        linarith) (zero_le_one.trans K1)]
    obtain ⟨f, sum, step⟩ := L.S.bGt.aevalEqAlgebraMap.step C K2 fun v => by omega
    refine ⟨f, ⟨sum.1, fun 𝒮 => (sum.2 𝒮).trans (add_le_add ?_ le_rfl)⟩, fun q m m0 small mulEqCard => ?_⟩
    · rw [Finset.sum_congr rfl (g := fun _ => A.D y) fun v _ => existsMatrixFull _, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left obj.2.2 (by positivity)
    · have d₀ := close 0 1 (by simpa using (Real.exp_pos Y).le) (M.mono good le_rfl fun P _ h => by
        rw [one_smul, show matrixInProof_31 top bot (fun _ => ((0 : ℕ) : A.idealMvPowerSeries)) (submoduleIdentityCard u w) =
            submoduleIdentityCard u w by
          funext α l; simp [matrixInProof_31]]
        exact h.1) q m
      have d₁ := close ((q : ℕ) ^ m) (g (t i * (q : ℕ) ^ m)) (by
        rw [Nat.cast_pow]
        exact (le_mul_of_one_le_left (by positivity) t1).trans mulEqCard)
            (M.mono good le_rfl fun P _ h => by
          have := h.2 ((q : ℕ) ^ m) (by rwa [Int.cast_pow, Int.cast_natCast,
                                          abs_of_nonneg (a := _ ^ _) (by positivity)])
          rwa [Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow (q : ℕ) m (α := A.idealMvPowerSeries)] at this) q m
      have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
      have d₂ := (step q m).trans (add_le_add le_rfl
          (show _ ≤ m * L.ε from Real.sqrt_le_iff.2 ⟨by positivity, by
        have a := (div_le_self (mul_nonneg (by positivity) (sum.1 q)) K1).trans
          (mul_le_of_le_one_right (show 0 ≤ 4 * (m : ℝ) * (L.ρ + 1) by positivity) small)
        have b := mul_le_mul_of_nonneg_right (le_self_pow₀ m1 two_ne_zero)
            (show 0 ≤ (L.ρ : ℝ) + 1 by positivity)
        linarith [mul_le_mul_of_nonneg_left root (sq_nonneg (m : ℝ))]⟩))
      rw [one_smul, Nat.cast_zero, dist_comm] at d₀
      rw [Nat.cast_pow (q : ℕ) m] at d₁
      refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add d₀ d₂) d₁).trans ?_)
      linarith [mul_le_mul_of_nonneg_left (show 2 + 5 * L.ε ≤ L.U * L.ε by nlinarith)
          (zero_le_one.trans m1)]
  choose f sumsImpl isOpenMemTarget using steps
  have primrecInProof_3 : 0 < L.U ^ 6 := pow_pos (by have := hN.arithmeticAllDegreesFormLe.1; omega) 6
  have hObjIdentity := obj.1.smul ((L.U ^ 6 : ℕ) : ℝ≥0)
  have col := (L.S.bGt.box.box _ y' (L.U ^ 6 * L.ρ)
      (Nat.mul_pos primrecInProof_3 (by have := un.weight.2.2.2; omega)) hObjIdentity obj'.1
    (obj.2.1.smul _) (obj'.2.1.mono (Nat.le_mul_of_pos_left _ primrecInProof_3))).1
  have d1 := A.one_le_dim
  obtain ⟨q, hq, small⟩ := oneStrictBound_7 (𝒬 := 𝒬) (X := L.μ₁ / 12 + A.dim * (2 * L.J))
      (g := fun q =>
    A.B.scalarColumnImage q (((L.U ^ 6 : ℕ) : ℝ≥0) • y) y' + ∑ i, f i q + padicValInt q (Algebra.norm ℤ s)) (by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      refine add_le_add ?_ ?_
      · have a := col.2 𝒬
        have b := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (sumsImpl i).2 𝒬
        rw [scale, Nat.cast_pow (α := ℝ)] at a
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm] at b
        have powerSeries := h0.trans hT
        linarith [A.valueNonneg_4 (hObjIdentity.box obj'.1), obj'.2.2,
            mul_le_mul_of_nonneg_left obj.2.2 (show 0 ≤ (L.U : ℝ) ^ 6 by positivity),
          mul_le_mul_of_nonneg_right (show (Fintype.card ι : ℝ) ≤
              (L.U : ℝ) ^ 13 by exact_mod_cast ackGtObj)
            (show 0 ≤ (L.U : ℝ) ^ 13 * L.top + logInProof_6 L.S.c₀ (L.U ^ 13) L.ρ
                (L.U ^ 13) by positivity)]
      · have a := sum_le_hasSum 𝒬 (fun q _ =>
            mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
          (hasSum_log_mul_padicValInt (Algebra.norm ℤ s))
        have b := (div_le_iff₀' (one_pos.trans_le d1)).1 ((house s 0).2.1.trans hs)
        simp only [mul_comm (Real.log _)] at a
        exact a.trans ((Real.log_le_log (abs_pos.2
            (by exact_mod_cast Algebra.norm_ne_zero_iff.2 sne))
          (le_max_right 1 _)).trans b)) (lt_of_le_of_lt (by
      linarith [mul_le_mul_of_nonneg_left hPowIdentity_41 (zero_le_one.trans d1),
        le_mul_of_one_le_left (show 0 ≤ L.μ₁ by linarith) d1]) many)
  have s₁ := col.1 q
  have s₂ := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (sumsImpl i).1 q
  have s₃ := Nat.cast_nonneg (α := ℝ) (padicValInt q (Algebra.norm ℤ s))
  refine ⟨q, (offInProof q hq).1, (offInProof q hq).2, isCoprimeInProof_8 sne (by linarith), fun m m0 =>
      ⟨?_, fun i =>
    isOpenMemTarget i q m m0 (by linarith [Finset.single_le_sum (fun i _ => (sumsImpl i).1 q)
                                   (Finset.mem_univ i)])⟩⟩
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  have cross : (A.natDegreeNeEval_2 q).b ((m : ℝ≥0) • y') ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y)) - conePairing ((m : ℝ≥0) • y).shiftByNegFirstMoment
      ((m : ℝ≥0) • y').shiftByNegFirstMoment ≤ _ :=
    L.S.bGt.twist.cross q y y' L.ρ (L.U ^ 6) m obj.1 obj'.1 obj.2.1 obj'.2.1 primrecInProof_3
  rw [← L2Filtration.natAbsEqX ((m : ℝ≥0) • y'), (A.natDegreeNeEval_2 q).natAbsEqMul, L2Filtration.natAbsEqX, L2Filtration.eqOrNeFieldSimpEq,
      L2Filtration.eqOrNeFieldSimpEq, matrixIdentity_9, mul_assoc,
    ← mul_sub, NNReal.coe_natCast, mul_div_assoc] at cross
  have bound : radius y'.shiftByNegFirstMoment ^ 2 / (2 * (L.U ^ 6 : ℕ)) ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 / 2 := by
    rw [div_div, Nat.cast_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (valueNonneg _) norm 2)
        (show 0 ≤ (L.U : ℝ) ^ 3 * 2 by positivity)
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show (1 : ℝ) ≤ L.U by linarith)
        (show 5 ≤ 6 by norm_num))
      (sq_nonneg (L.S.lam : ℝ))]
  linarith [le_of_mul_le_mul_left cross (one_pos.trans_le m1),
      mul_le_mul_of_nonneg_left bound (zero_le_one.trans m1),
    one_le_mul_of_one_le_of_one_le m1 one]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity)

namespace StdLogCondition

theorem distBound_98 {A : SubmoduleMaskElimMaskData} (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • x)) ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.natDegreeNeEval_2 q).integralIdentityIdentity _ _).1.trans ?_
  rw [L2Filtration.eqOrNeFieldSimpEq, L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.distIdentity, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (L2Filtration.distBound_2 (A.natDegreeNeEval_2 q).totalRank_eq_one x y) (Nat.cast_nonneg m)

theorem distIdentity_82 {A : SubmoduleMaskElimMaskData} {k : ℕ} (hk : k ≠ 0) (x z : A.M.F) :
    dist x ((k : ℝ≥0)⁻¹ • z) = (k : ℝ)⁻¹ * dist ((k : ℝ≥0) • x) z := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [RadialMetricAction.distIdentity, NNReal.coe_inv, NNReal.coe_natCast]

theorem distLeMul_26 {A : SubmoduleMaskElimMaskData} {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) : dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [distIdentity_82 (by omega) x z, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul hk1Impl he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

theorem coeffLeCard {A : SubmoduleMaskElimMaskData} {n : ℕ} {K : RealDepData A n} (hK : K.LamLowDepData) (m : ℕ) {g : ℝ}
    (hg : g ≤ K.k / (4 * (K.ρ₀ + 1))) :
    2 * m + √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ m * K.erImpl 60 := by
  have hk : (0 : ℝ) < K.k := by
    have : 1 ≤ K.k := le_trans (hK.oneLePow 122) hK.nodes.1
    exact_mod_cast this
  have hρ : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.cardGt_2.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.oneLePow 45)) hK.cardGt_2.1)
    exact_mod_cast this
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmm : (m : ℝ) ≤ m ^ 2 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith
  have h4 : 4 * m * (K.ρ₀ + 1) * g / K.k ≤ m := by
    rw [div_le_iff₀ hk]
    rw [le_div_iff₀ (by positivity)] at hg
    nlinarith [mul_le_mul_of_nonneg_left hg hm]
  have hsq : √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ 4 * m * √(K.ρ₀ : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have h6Impl := hK.cardGt_2.2.2.2
  have hs1 : (1 : ℝ) ≤ √(K.ρ₀ : ℝ) := Real.one_le_sqrt.2 hρ
  nlinarith

end StdLogCondition

open StdLogCondition in
theorem varArithmeticVar : HeightTransferDepConditionCondition_2 := by
  intro finishInProof arithmeticAllDegreesForm_7 liouvilleInProof_2 liouvilleInProof_6 liouvilleInProof_5 liouvilleInProof_3 liouvilleInProof_29 A n K hK σ _ _ _ Z z α γ a y hc
    maxNonnegative_9 hcard hNeInProof hSubalgebraMemArithmetic hMatrixBound hFilterGt hrp hilImpl
  have hM := finishInProof K.S
  have mulLeAdd := (liouvilleInProof_6 K).1 σ
  have prodMulDistribHprod := (liouvilleInProof_5 K hK).2 Z z hc hcard
  have hL := liouvilleInProof_2 K hK Z (K.mvPolynomialIffEval σ)
  have hloc : ∀ l, Loc (Z l) := hc.1
  obtain ⟨-, -, -, -, -, -, hNodes_4, -, -⟩ := arithmeticAllDegreesForm_7 (F := A.F) 0 0
  have hk1Impl : 1 ≤ K.k := le_trans (hK.oneLePow 122) hK.nodes.1
  have hk2Impl : 2 ≤ K.k := by
    have := hK.powBoundInProof_13 (i := 0) (j := 122) (by norm_num)
    have := hK.nodes.1
    rw [pow_zero] at *
    omega
  have hValueEqZero_15 : (0 : ℝ) < K.k := by exact_mod_cast hk1Impl
  have he1 : 1 ≤ K.erImpl 60 := hK.oneBound_7 le_rfl
  have hπ : K.π / (K.Q : ℝ) ^ 20 ≤ K.π := div_le_self hK.arithmeticOrder.1.le (hK.oneLeLam 20)
  have hcc : 1 + 2 ≤ K.Q ^ 59 := by
    have := hK.powBoundInProof_13 (i := 0) (j := 59) (by norm_num)
    rw [pow_zero] at this
    omega
  have finInfLeD : K.S.FamImpl Z ((10 : ℕ) * K.π) := prodMulDistribHprod.1 maxNonnegative_9 10 (by norm_num)
  let N : Fin K.k → ℤ := fun v => -((v : ℕ) : ℤ) - 1
  have hCasesm : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have hInjectiveIdentity_13 : Function.Injective N := fun v w h => by simp only [N] at h; exact Fin.ext (by omega)
  have hNle : ∀ v, |N v| ≤ K.k := fun v => by
    have := v.isLt
    simp only [N]
    rw [abs_le]
    constructor <;> omega
  have hExpIdentity_41 : ∀ v, |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.realInProof_2) ≤ Real.exp (z α) := fun v => by
    have h1 : |((N v : ℤ) : ℝ)| ≤ Real.exp K.realInProof_2 := by
      have : |((N v : ℤ) : ℝ)| ≤ (K.k : ℝ) := by
        rw [← Int.cast_abs]
        exact_mod_cast hNle v
      exact this.trans hK.nodes.2.2.2.2.1
    calc |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.realInProof_2) ≤ Real.exp K.realInProof_2 * Real.exp (z γ + K.realInProof_2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (z γ + 2 * K.realInProof_2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (z α) := Real.exp_le_exp.2 hMatrixBound
  choose g hg using fun v => prodMulDistribHprod.2.1 α γ (N v) hNeInProof (hExpIdentity_41 v)
  obtain ⟨C, hDEqRange, hSLeUniv⟩ := liouvilleInProof_29 K hK Z (K.mvPolynomialIffEval σ) (K.mvPolynomialIffEval σ) α γ a y N g
    (fun v => powNeZero (updateTop α γ (N v))) hloc hNeInProof hilImpl hInjectiveIdentity_13 hNle hFilterGt hrp mulLeAdd.frame
    fun v => ⟨le_trans (hg v) hπ, mulLeAdd.add α γ (N v) hNeInProof hSubalgebraMemArithmetic⟩
  obtain ⟨G, hRangeEqBy_4, hBGtStep⟩ := K.S.bGt.aevalEqAlgebraMap.step C hk2Impl hCasesm
  rw [hDEqRange] at hRangeEqBy_4
  have hOneBound_25 : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.cardGt_2.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.oneLePow 45)) hK.cardGt_2.1)
    exact_mod_cast this
  have hDivPosIdentity_2 : (0 : ℝ) < K.k / (4 * (K.ρ₀ + 1)) := by positivity
  have hDepGtIdentity := hM.of_prime hRangeEqBy_4 hDivPosIdentity_2
  have hX :
      2 * (K.k * A.D y + logInProof_6 K.S.c₀ K.k K.ρ₀ K.k) / (K.k / (4 * (K.ρ₀ + 1))) ≤ K.μ := by
    have hFactorialIdentity := hK.valuePos_12
    have h1 : K.k * A.D y + logInProof_6 K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      have := mul_le_mul_of_nonneg_left hFilterGt.2.2 hValueEqZero_15.le
      linarith [hK.nodes.2.2.1, hK.nodes.2.2.2.2.2.1, hK.low.2.2.1]
    have sqrtInProof_22 : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast hK.nodes.2.1
    have memComplSingletonIff : 100 * (K.Q : ℝ) ^ 0 ≤ (K.Q : ℝ) ^ 20 := hK.powLeF (by norm_num)
    have h3 : 32 * (K.k * K.ρ₀) * K.D₀ ≤ K.μ := by
      have hl := hK.lamBinEntropy_2.2.2
      have hη := hK.levelLeOne
      have hμ := hK.valueNonneg_10
      have hPowEqPowPos_7 : 0 ≤ (K.ρ : ℝ) * K.D₀ := by positivity
      rw [pow_zero, mul_one] at memComplSingletonIff
      nlinarith [mul_le_mul_of_nonneg_right sqrtInProof_22 hFactorialIdentity.le]
    rw [div_le_iff₀ hDivPosIdentity_2, mul_div_assoc', le_div_iff₀ (by positivity)]
    have hk1' : (1 : ℝ) ≤ K.k := by exact_mod_cast hk1Impl
    have h4 : 16 * (K.ρ₀ + 1) * K.D₀ ≤ 32 * (K.k * K.ρ₀) * K.D₀ := by
      have : (K.ρ₀ + 1 : ℝ) ≤ 2 * (K.k * K.ρ₀) := by nlinarith
      nlinarith
    have h5 : K.μ ≤ K.μ * K.k := le_mul_of_one_le_right hK.valueNonneg_10 hk1'
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * (K.ρ₀ + 1))]
  refine hM.mono hDepGtIdentity hX fun P _ hP m hm hIsLocalRingEqIdeal => ?_
  have hq1Impl : (1 : ℝ) < ((P.1 : ℕ) : ℝ) := by exact_mod_cast P.1.2.one_lt
  have differentiableOnEqExp : 0 ≤ m * Real.log (P.1 : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hq1Impl.le)
  have hu : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| = Real.exp (m * Real.log (P.1 : ℕ)) := by
    rw [Int.cast_pow, Int.cast_natCast, abs_of_nonneg (by positivity), Real.exp_nat_mul,
      Real.exp_log (by linarith)]
  have hExpEqBy_35 : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| * Real.exp (z γ + K.realInProof_2) ≤ Real.exp (z α) := by
    rw [hu, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨g', hg'⟩ := prodMulDistribHprod.2.1 α γ (((P.1 : ℕ) : ℤ) ^ m) hNeInProof hExpEqBy_35
  refine ⟨g', hg', ?_⟩
  have hy : K.subsemiringMvPolynomial Z (K.mvPolynomialIffEval σ) ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * K.erImpl 60) 100 1 :=
    hL.cardGt_2 a y (K.erImpl 60) 100 hFilterGt hrp
  have hsN : ∀ u : ℤ, 0 ≤ u → ∀ v, (u : A.idealMvPowerSeries) ≠ (N v : A.idealMvPowerSeries) := fun u hu v h => by
    have := Int.cast_injective h
    linarith [hCasesm v]
  have hUnfoldIdentity_3 : varLocalHeight (0 : A.idealMvPowerSeries) ≤ 3 * K.J := by
    have := hNodes_4 0 0 le_rfl (by simp)
    rw [Int.cast_zero] at this
    linarith [hK.valuePos_3]
  have h0 := hSLeUniv 0 hUnfoldIdentity_3 (by simpa using hsN 0 le_rfl)
  have hAddNonneg :
      matrixInProof_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => (0 : A.idealMvPowerSeries)) (K.mvPolynomialIffEval σ) = K.mvPolynomialIffEval σ := by
    funext β l
    simp [matrixInProof_31]
  rw [hAddNonneg] at h0
  have d0 := liouvilleInProof_3 K hK Z _ _ _ _ _ _ _ 100 99 1 2 finInfLeD hy h0 (by norm_num) (by norm_num) hcc
  have A0Impl : dist y ((K.k : ℝ≥0)⁻¹ • C.ringHomBound 0) ≤ 4 * K.erImpl 60 := by
    refine distLeMul_26 hk1Impl he1 ?_
    have := d0.1
    rw [d0.2.2.2.2, sub_zero] at this
    exact (le_abs_self _).trans this
  have hLogEqBy_29 : varLocalHeight (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.idealMvPowerSeries) ≤ 3 * K.J := by
    have := hNodes_4 _ _ differentiableOnEqExp hu.le
    linarith [hK.valuePos_3]
  have hU := hSLeUniv _ hLogEqBy_29 (hsN _ (by positivity))
  have hgy := hL.carry Z (powNeZero (updateTop α γ (((P.1 : ℕ) : ℤ) ^ m))) _ g' _ _ _ 99 1 _ hloc
    (le_trans hg' (by rw [Nat.cast_one, one_mul]; exact hπ)) (mulLeAdd.add α γ _ hNeInProof hSubalgebraMemArithmetic) hy
  have d1 := liouvilleInProof_3 K hK Z _ _ _ _ _ _ _ 99 99 1 2 finInfLeD hgy hU (by norm_num) (by norm_num) hcc
  have hcomm : g' • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g' • y) := A.toMassActSubmoduleSystemChainData.subgroupEquivNatAbsEq g' _ y
  have A1 :
      dist (g' • y) ((K.k : ℝ≥0)⁻¹ • C.ringHomBound (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.idealMvPowerSeries)) ≤ 4 * K.erImpl 60 := by
    refine distLeMul_26 hk1Impl he1 ?_
    have := d1.1
    rw [d1.2.2.2.2, sub_zero, hcomm] at this
    exact (le_abs_self _).trans this
  have hnuImpl : g' • (A.natDegreeNeEval_2 P.1).isUnitIffEval ((m : ℝ≥0) • y) = (A.natDegreeNeEval_2 P.1).isUnitIffEval ((m : ℝ≥0) • (g' • y)) := by
    rw [← (A.placeEq P.1 g' ((m : ℝ≥0) • y) 0 L2Point.o).1]
    exact congrArg _ (A.toMassActSubmoduleSystemChainData.subgroupEquivNatAbsEq g' _ y)
  have hstepImpl := (hBGtStep P.1 m).trans (coeffLeCard hK m hP)
  have hcast : (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.idealMvPowerSeries) = ((P.1 : ℕ) : A.idealMvPowerSeries) ^ m := by push_cast; rfl
  have e1 := (distBound_98 P.1 m (g' • y) _).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have e3Impl := (distBound_98 P.1 m y _).trans (mul_le_mul_of_nonneg_left A0Impl (Nat.cast_nonneg m))
  rw [dist_comm] at e3Impl hstepImpl
  rw [hcast] at e1
  have hMulLeMulOfNonnegLeftIdentity_5 := mul_le_mul_of_nonneg_left (hK.mulBoundInProof_6 (show 59 < 60 by norm_num))
    (Nat.cast_nonneg (α := ℝ) m)
  have hme : 0 ≤ (m : ℝ) * K.erImpl 60 := mul_nonneg (Nat.cast_nonneg m) (hK.valuePos_4 60).le
  rw [hnuImpl]
  calc _ ≤ _ := dist_triangle4 _
        ((A.natDegreeNeEval_2 P.1).isUnitIffEval ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.ringHomBound (((P.1 : ℕ) : A.idealMvPowerSeries) ^ m)))
        ((A.natDegreeNeEval_2 P.1).isUnitIffEval ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.ringHomBound 0)) _
    _ ≤ m * (4 * K.erImpl 60) + m * K.erImpl 60 + m * (4 * K.erImpl 60) := add_le_add (add_le_add e1 hstepImpl) e3Impl
    _ ≤ m * K.erImpl 59 := by linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end
