import P.GaussianGeometryEstimates.Ultralimits.AddLtCard
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction IsCompleteCAT0
open NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity)

set_option maxHeartbeats 800000 in
theorem houseMove : CardConditionCondition_15 := by
  intro algebraMapGt house move boxFrame metric gram finish order swap full aux liouvilleInProof_31 A n L hN 𝒜 σ _ _ _ _ z w o α γ Y D c logBound step
    atTopAlgebraMap Y₁ hY lift Z hElimGt
  obtain ⟨y, ⟨fin, lab, hD⟩, rep⟩ := lift Z hElimGt
  obtain ⟨K, k, un⟩ : ∃ K k, TopBotCondition_2.NumberFieldLogHeightCondition L K k := ⟨_, _, TopBotCondition_2.addLtCard hN⟩
  obtain ⟨coeffIffRange, TrdegOverCondition, hPowIdentity_41, errs, a, fact, rangeInclusionDep, analyticAtInProof_76⟩ := BoundedDegreeCondition_5.addLtCard hN
  have M := algebraMapGt L.S
  have ne : α ≠ γ := fun e => by rw [e] at step; omega
  have order' : ∀ β, (o ∘ Equiv.swap α γ) β ≤ n := fun β => logBound.order _
  have sum' : ∑ β, (o ∘ Equiv.swap α γ) β = ∑ β, o β := Equiv.sum_comp (Equiv.swap α γ) o
  obtain ⟨sq, -, -, prods, -⟩ := order L.S o logBound.order
  obtain ⟨sq', weights, -⟩ := order L.S _ order'
  obtain ⟨h0, hBelowErrs, hT, below, -, -, -, ArithmeticActionSpanBoundCondition⟩ := un.height
  obtain ⟨-, -, hObj, space⟩ := un.lamBinEntropy_2
  obtain ⟨-, -, ex, x1, hLeTransIdentity_7⟩ := un.range
  have hObj_2 := hN.arithmeticAllDegreesFormLe.1
  have cUImpl : (c : ℝ) + 5 ≤ L.U := by exact_mod_cast (show c + 5 ≤ L.U by have := logBound.logLeFinrank; omega)
  have sqrtInProof : ∑ β, o β ≤ L.U := le_of_add_le_left logBound.sum
  have hSumEqCastLe : ((∑ β, o β : ℕ) : ℝ) ≤ L.U := Nat.cast_le.2 sqrtInProof
  have card : Fintype.card 𝒜 ≤ L.N := le_of_add_le_left logBound.card
  have hAlgebraMapNeZero_2 := hN.arithmeticOrder.1
  have hMulLeftCancelIdentity := un.placeForm.1
  have valueNeZero_2 : 0 ≤ L.μ₁ := by linarith
  have mvPolynomialInProof := L.S.hValueNonneg_3
  have hAddEqAddMul : c * L.ε + 5 * L.ε ≤ L.U * L.ε := (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right cUImpl (by linarith))
  have twoInProof : c * L.μ₁ + 5 * L.μ₁ ≤ L.U * L.μ₁ := (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right cUImpl valueNeZero_2)
  have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have evalEqZero_3 : ∀ p, L.π ≤ p → L.S.FamImpl Z p := fun p hp P hP => ((boxFrame Z _ L.x hElimGt).1 L.S logBound.factorialBound P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 card) zero_le_two)
      (Real.exp_pos _).le).trans un.arithmeticOrder).trans hp)⟩
  have relativeInequalityAt_6 : ∑ β, min (o β) ((o ∘ Equiv.swap α γ) β) < ∑ β, o β :=
    Finset.sum_lt_sum (fun β _ => min_le_left _ _) ⟨α, Finset.mem_univ α, by simp only [Function.comp, Equiv.swap_apply_left]; omega⟩
  have hScIdentity_2 : valuationLtOne L.S (cardIffValuationIdentity (o ∘ Equiv.swap α γ)) 0 = valuationLtOne L.S (cardIffValuationIdentity o) 0 :=
    (pow_left_inj₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1 (sq'.trans (sum' ▸ sq.symm))
  obtain ⟨small, hSmallNorm, -⟩ := un.norm (valuationLtOne L.S (cardIffValuationIdentity o) 0) (Real.sqrt_nonneg _)
    (sq ▸ le_mul_of_one_le_left mvPolynomialInProof (by exact_mod_cast Nat.one_le_of_lt relativeInequalityAt_6)) (sq ▸ mul_le_mul_of_nonneg_right hSumEqCastLe mvPolynomialInProof)
  have obj : A.FamIsClosedIInterData L.ρ L.top y := ⟨fin, lab, hD.trans (below D c logBound.ht (by linarith))⟩
  have powerSeries := h0.trans hT
  have K0 : 0 < L.U ^ 13 := pow_pos (by omega) 13
  have K1 : (1 : ℝ) ≤ (L.U ^ 13 : ℕ) := by exact_mod_cast K0
  have Kne : ((L.U ^ 13 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 K0.ne'
  have split : (L.U : ℝ) ^ 45 * L.top = (L.U ^ 13 : ℕ) * ((L.U : ℝ) ^ 32 * L.top) := by push_cast; ring
  have low : ∀ {x : A.M.F}, A.FamIsClosedIInterData L.ρ ((L.U : ℝ) ^ 32 * L.top) x → L.S.SubmoduleCondition x := fun h =>
    ⟨h.1, h.2.1.mono ((Nat.le_mul_of_pos_left _ K0).trans coeffIffRange),
      h.2.2.trans (((le_mul_of_one_le_left (by linarith) K1).trans_eq split.symm).trans TrdegOverCondition)⟩
  have statement_eq_proof_type : subalgebraMvPolynomial (submoduleInProof_21 1 (eNNRealIdentity id Z)) Z L.π :=
    le_trans (show eventProbability (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [ResidueGeometry.eventProbability]) hAlgebraMapNeZero_2.le
  have shiftGt_2 : TopBotCondition id w w := ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
  obtain ⟨g, nullCondition⟩ := atTopAlgebraMap Z hElimGt
  have quot : ∀ v : Fin (L.U ^ 13), ∃ t : ℤ, ((L.U ^ 13).factorial : ℤ) = -(((v : ℕ) : ℤ) + 1) * t := fun v =>
    neg_dvd.2 (by exact_mod_cast Nat.dvd_factorial (Nat.succ_pos v) v.2)
  choose t ht using quot
  have trdegBound_6 : ∀ v, |(t v : ℝ)| ≤ (L.U ^ 13).factorial := fun v => by
    exact_mod_cast Int.le_of_dvd (by exact_mod_cast Nat.factorial_pos _) ((abs_dvd _ _).2 (Dvd.intro_left _ (ht v).symm))
  have aevalEqAlgebraMap : ∀ Q : ℕ, 0 < Q → ((L.U ^ 13).factorial : ℝ) * Q ≤ Real.exp Y →
      ∃ C : A.MvPolynomialPolynomialConstBallData (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1)) fun v => g (t v * Q) • y,
        A.FamIsClosedIInterData (L.U ^ 13 * L.ρ) ((L.U : ℝ) ^ 45 * L.top) (C.ringHomBound 0) ∧ L.S.SubmoduleFinrankBoundCondition Z w (((L.U ^ 13 : ℕ) : ℝ≥0) •
          cardIffValuationIdentity (o ∘ Equiv.swap α γ)) (C.ringHomBound 0) (((L.U ^ 13 : ℕ) : ℝ≥0) * (c * L.ε + L.ε / 2)) (90 * L.π)
          (c * L.μ₁ + L.μ₁) := fun Q LatticeSubmoduleCondition hQ => by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (L.U ^ 13).factorial * Q := ⟨_, rfl⟩
    have unit := M.mono (M.unit (m : A.idealMvPowerSeries) (2 * L.J) (by rw [hm]; exact_mod_cast (mul_pos (Nat.factorial_pos _) LatticeSubmoduleCondition).ne')
      ((house _ 0).2.1.trans ((house (0 : A.idealMvPowerSeries) 0).2.2.2.2.2.2.1 m _ (by linarith) (by
        rw [hm, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (by positivity)]
        exact hQ.trans (Real.exp_le_exp.2 hY))))) le_rfl
      (q' := fun P => IsUnit (m : WittVectorSubfieldCarrier P.1) ∧ ∀ β, IsUnit (P.2 (Function.update (1 : σ → A.idealMvPowerSeries) γ m β))) fun P _ h =>
        ⟨map_intCast P.2 m ▸ h, fun β => by
          rcases eq_or_ne β γ with rfl | hβ
          · rwa [Function.update_self]
          · rw [Function.update_of_ne hβ, Pi.one_apply, map_one]
            exact isUnit_one⟩
    obtain ⟨C, hC⟩ := full L hN Z (submoduleIdentityCard (Function.update 1 γ m) w) _ (fun _ : Unit => γ) (fun _ => α) y
      (fun v => g (t v * Q)) c _ order' (sum' ▸ sqrtInProof) ⟨by rintro (_ | _) (_ | _) h <;> simp_all, fun _ => by
        simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega⟩ obj
      (M.mono (M.and rep unit) le_rfl fun P hP ⟨h, u₁, lamSubmodule⟩ =>
        ⟨(((swap L.S P Z w o y _ _ hP logBound.order).1 _ lamSubmodule).2 h).1, fun v => by
          obtain ⟨φ, o₁, o₂⟩ := nullCondition (t v * Q) (by
            rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
            exact (mul_le_mul_of_nonneg_right (trdegBound_6 v) (Nat.cast_nonneg _)).trans hQ)
          have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g (t v * Q)) _ hElimGt.1 o₁ o₂
          exact (swap L.S P Z w o _ _ _ hP logBound.order).2 α γ _ _ m ne (by omega) (by rw [hm, ht v]; ring) u₁
            ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩⟩)
    obtain ⟨hHouse_15, hHouse_12⟩ := hC 0 (by simpa using (house (0 : A.idealMvPowerSeries) 0).2.2.2.2.2.2.1 0 (2 * L.J) (by linarith) (by
      simpa using (Real.exp_pos _).le)) fun v _ h => by
        have : (0 : ℤ) = -((v : ℤ) + 1) := by exact_mod_cast h
        omega
    rw [show ∀ w' : σ → 𝒜 → A.idealMvPowerSeries, matrixInProof_31 (fun _ : Unit => γ) (fun _ => α) (fun _ => (0 : A.idealMvPowerSeries)) w' = w' from
      fun w' => by funext β l; simp [matrixInProof_31]] at hHouse_12
    refine ⟨C, hHouse_15, M.mono (M.and hHouse_12 unit) (by linarith) fun P hP ⟨h, _, lamSubmodule⟩ => ?_⟩
    have h₁ := (move L.S P Z _ _ _ _ _ hP h).smul ((L.U ^ 13 : ℕ) : ℝ≥0)⁻¹
    rw [inv_smul_smul₀ Kne] at h₁
    have h₂ := (move L.S P Z _ _ _ _ _ hP (((swap L.S P Z w _ _ _ _ hP order').1 _ lamSubmodule).1 h₁)).smul (L.U ^ 13 : ℕ)
    rw [← mul_smul, ← mul_assoc, ← NNReal.coe_mul, mul_inv_cancel₀ Kne, one_smul, NNReal.coe_one, one_mul] at h₂
    exact ⟨h₂.1, fun E hE => (h₂.2 E ⟨hE.1, hE.2.trans (by linarith)⟩).trans_eq (by push_cast; rfl)⟩
  have scInProof_2 : ∀ {b : ℝ}, 0 ≤ b → b ≤ Real.exp L.x → ((L.U ^ 13).factorial : ℝ) * b ≤ Real.exp Y := fun b0Impl hb =>
    (mul_le_mul fact hb b0Impl (Real.exp_pos _).le).trans (by rw [← Real.exp_add, Real.exp_le_exp]; linarith)
  obtain ⟨C₀, hInlDepOff, inlDep⟩ := aevalEqAlgebraMap 1 one_pos (scInProof_2 (Nat.cast_nonneg _) (by simpa using zero_le_one.trans x1))
  obtain ⟨y', obj', coeffEqAeval⟩ := finish L hN Z Z id _ _ _ _ 1 _ ((L.U : ℝ) ^ 32 * L.top) _ _ (pos_iff_ne_zero.2 Kne) hInlDepOff.1
    (hInlDepOff.2.2.trans_eq (by rw [split, NNReal.coe_natCast])) inlDep (evalEqZero_3 _ le_rfl) hElimGt.1 statement_eq_proof_type shiftGt_2 card
    (weights.trans (sum' ▸ hSumEqCastLe))
  have hLowIdentity_4 : L.S.SubmoduleCondition y := low ⟨fin, lab, obj.2.2.trans (by linarith)⟩
  obtain ⟨-, prod, ny, -⟩ := metric L.S Z _ _ _ y y' _ _ _ _ _ (evalEqZero_3 _ (by linarith)) hLowIdentity_4 (low obj') rep coeffEqAeval (by linarith)
  have hMetricIdentity_4 := (metric L.S Z _ _ _ y' y' _ _ _ _ _ (evalEqZero_3 _ (by linarith)) (low obj') (low obj') coeffEqAeval coeffEqAeval (by linarith)).2.2.1
  rw [prods _ order', hScIdentity_2, abs_le] at prod
  rw [hScIdentity_2, abs_le] at hMetricIdentity_4
  rw [abs_le] at ny
  obtain ⟨q, hTwistAux, qx, -, twist⟩ := aux L hN Z z w o (fun _ : Unit => α) (fun _ => γ) y y' g t 1 Y c hElimGt
    ⟨logBound.card, logBound.factorialBound, logBound.order, logBound.sum, le_trans (by simp) logBound.ht, le_of_add_le_right logBound.logLeFinrank⟩
    (by have := logBound.logLeFinrank; omega) ⟨by rintro (_ | _) (_ | _) h <;> simp_all, fun _ => Nat.eq_sub_of_add_eq step⟩ obj rep
    nullCondition hY
    (Fintype.card_fin _).le (fun v => ⟨Dvd.intro_left _ (ht v).symm,
      (mul_le_mul_of_nonneg_right (trdegBound_6 v) (by positivity)).trans (scInProof_2 (by positivity) ex)⟩) obj' (by linarith [hMetricIdentity_4.2])
    one_ne_zero (by simpa using (house (0 : A.idealMvPowerSeries) 0).2.2.2.2.2.2.1 1 (2 * L.J) (by linarith) (by
      simpa using zero_le_one.trans (x1.trans hLeTransIdentity_7)))
  have q1Impl : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  have pairIdentity : (0 : ℝ) < (L.U ^ 13).factorial := by exact_mod_cast Nat.factorial_pos _
  have first : ((q : ℕ) : ℝ) ≤ Real.exp Y / (L.U ^ 13).factorial :=
    (le_div_iff₀' pairIdentity).2 (scInProof_2 (by linarith) ((Real.log_le_iff_le_exp (by linarith)).1 qx))
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (q1Impl.le.trans first) q1Impl
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => by
    rw [e, zero_add, pow_one] at hi
    linarith
  rw [le_div_iff₀' pairIdentity] at lo
  have long : Y - (a + L.x) ≤ m * Real.log (q : ℕ) := by
    have := Real.log_le_log (by positivity) hi.le
    rw [Real.log_div (Real.exp_pos _).ne' pairIdentity.ne', Real.log_exp, Real.log_pow, Nat.cast_succ] at this
    linarith [(Real.log_le_iff_le_exp pairIdentity).2 fact]
  have mvPolynomialInProof_5 : m * Real.log (q : ℕ) ≤ 2 * L.J := by
    rw [← Real.log_pow, Real.log_le_iff_le_exp (by positivity)]
    exact ((le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.factorial_pos _)).trans lo).trans
      (Real.exp_le_exp.2 hY)
  have hLogEqMulNonneg_9 : 0 ≤ m * Real.log (q : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  obtain ⟨algebraMapPrimrecSucc, isOpenMemTarget⟩ := twist m m0
  obtain ⟨C, hPowPosPos, hTopGtPow⟩ := aevalEqAlgebraMap ((q : ℕ) ^ m) (pow_pos q.2.pos m) (by rwa [Nat.cast_pow])
  have law := hN.elimInProof_3.1.mvPolynomialInProof_4 C q 0 _ 0 ((m : ℝ≥0) • y) (fin.smul _) (lab.smul m) (by omega) (fun v => by omega)
    (by rw [pow_zero]; exact isCoprime_one_right) (by
      have : NumberField.house (0 : A.F) = 0 := by simpa using house_intCast (K := A.F) 0
      simp [this])
  rw [show arithmeticAllDegreesForm_2 C 0 ((q : ℕ) ^ 0) = C.ringHomBound 0 by rw [arithmeticAllDegreesForm_2, SubmoduleMaskElimMaskData.MvPolynomialPolynomialConstBallData.ringHomBound, pow_zero, Nat.cast_one], Nat.cast_zero, zero_mul,
    zero_mul, add_zero, add_assoc] at law
  have hLowIdentity_6 : L.S.SubmoduleCondition (((L.U ^ 13 : ℕ) : ℝ≥0) • y') := ⟨obj'.1.smul _, (obj'.2.1.smul _).mono coeffIffRange, by
    rw [← A.natAbsIdentity_5 _ 0, A.natAbsEqMul_2, NNReal.coe_natCast]
    exact ((mul_le_mul_of_nonneg_left obj'.2.2 (Nat.cast_nonneg _)).trans_eq split.symm).trans TrdegOverCondition⟩
  have matrixInProof_15 := (abs_le.1 (metric L.S Z _ _ _ _ _ _ _ _ _ _ (evalEqZero_3 _ (by linarith)) ⟨hPowPosPos.1, hPowPosPos.2.1.mono coeffIffRange, hPowPosPos.2.2.trans TrdegOverCondition⟩
    hLowIdentity_6 hTopGtPow (M.mono coeffEqAeval le_rfl fun P hP h => (move L.S P Z _ _ y' _ _ hP
      ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩).smul _) (by linarith)).1).2
  rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast] at matrixInProof_15
  have ones : ∑ _v : Fin (L.U ^ 13), (1 : ℝ≥0) = (L.U ^ 13 : ℕ) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have tr := hN.low.2.2.1
  have existsMatrixFull : ∀ a : subgroupEquiv, A.D (a • y) = A.D y := fun a => A.actNatAbsEq a fin
  have total := liouvilleInProof_31 q y y' _ _ (fun v => g (t v * ((q : ℕ) ^ m : ℕ))) (fun _ => 1) m _ _ (5 * (L.U * L.ε)) 0 _
    (law.trans (add_le_add le_rfl errs)) rfl (fun v => by rw [one_smul, dist_self])
    (fun v => by rw [Nat.cast_pow]; exact isOpenMemTarget v ((mul_le_mul_of_nonneg_right (trdegBound_6 v) (by positivity)).trans lo)) (by
      rw [ones, NNReal.coe_natCast]
      linarith [mul_le_mul_of_nonneg_left (show c * L.ε + L.ε / 2 + (c * L.ε + L.ε / 2 + L.ε / 2) + 1 ≤ 5 * (L.U * L.ε) by
        linarith) (zero_le_one.trans K1)]) algebraMapPrimrecSucc
  rw [ones, NNReal.coe_natCast, mul_zero, zero_mul, add_zero, Finset.sum_congr rfl (g := fun _ => A.D y) fun v _ => existsMatrixFull _, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul] at total
  have bracket : conePairing y.shiftByNegFirstMoment y'.shiftByNegFirstMoment + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 - radius y.shiftByNegFirstMoment ^ 2 + 2 * (5 * (L.U * L.ε)) * radius y.shiftByNegFirstMoment ≤
      -L.S.κ + (L.S.lam : ℝ) ^ 2 / L.U / 10 := by
    have drop := mul_le_mul_of_nonneg_right (show ((∑ β, min (o β) ((o ∘ Equiv.swap α γ) β) : ℕ) : ℝ) + 1 ≤ (∑ β, o β : ℕ) by
      exact_mod_cast relativeInequalityAt_6) mvPolynomialInProof
    rw [← sq] at drop
    generalize valuationLtOne L.S (cardIffValuationIdentity o) 0 = r at drop small hSmallNorm ny prod
    have e1 : 1 ≤ L.U * L.ε := by linarith
    have b₁ := mul_le_mul_of_nonneg_right (show c * L.ε ≤ L.U * L.ε by linarith) (show 0 ≤ r by linarith)
    have b₂ := mul_le_mul (show c * L.ε + L.ε / 2 + L.ε / 2 ≤ L.U * L.ε by linarith)
      (show r + 2 * (c * L.ε) ≤ 2 * r by linarith) (by linarith) (by linarith)
    have b₃ := pow_le_pow_left₀ (show 0 ≤ r - L.U * L.ε by linarith) (show _ ≤ radius y.shiftByNegFirstMoment by linarith [ny.1]) 2
    have b₄ := mul_le_mul_of_nonneg_right (show r ≤ L.U * L.S.lam by linarith) (zero_le_one.trans e1)
    have hLe_60 := mul_le_mul_of_nonneg_right (show radius y.shiftByNegFirstMoment ≤ L.U * L.S.lam by linarith [ny.2]) (zero_le_one.trans e1)
    have b₆ := one_le_mul_of_one_le_of_one_le (show 1 ≤ (L.U : ℝ) * L.S.lam by linarith) e1
    have hPowEqPowLeOne : L.S.algebraicIndependentEqZero ^ 2 ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) tr
    linarith [prod.2, un.small.1, sq_nonneg (L.U * L.ε), mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (sq_nonneg (L.U * L.ε))]
  have height : A.D (C.ringHomBound 0) ≤
      ((L.U ^ 13 : ℕ) : ℝ≥0) * (L.S.κ * (D - Y) + (c + 1 : ℕ) * L.logInProof + (c + 1 : ℕ) * L.h) := by
    have b₁ := mul_le_mul_of_nonneg_left bracket hLogEqMulNonneg_9
    have b₂ := mul_le_mul_of_nonneg_right mvPolynomialInProof_5 (show 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U by positivity)
    have b₃ := mul_le_mul_of_nonneg_left long mvPolynomialInProof
    have e : L.logInProof = L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by rw [LiftData.logInProof]; ring
    rw [mul_left_comm, ← mul_add, ← mul_add] at total
    rw [NNReal.coe_natCast, Nat.cast_succ]
    exact total.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  obtain ⟨x, hFinishOnePos, hFinishOnePos_2⟩ := finish L hN Z Z id _ _ _ _ 1 _ _ _ _ (pos_iff_ne_zero.2 Kne) hPowPosPos.1 height hTopGtPow (evalEqZero_3 _ le_rfl) hElimGt.1
    statement_eq_proof_type shiftGt_2 card (weights.trans (sum' ▸ hSumEqCastLe))
  refine ⟨x, hFinishOnePos, ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring,
    show c * L.μ₁ + L.μ₁ = ((c + 1 : ℕ) : ℝ) * L.μ₁ by push_cast; ring] at hFinishOnePos_2

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
