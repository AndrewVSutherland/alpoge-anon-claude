import P.AbcPolynomialMethod.SubspaceTheoremEstimates.Matrix
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.FactorialBound
import P.AbcPolynomialMethod.SubspaceTheoremHeights.ComputableConditionCondition
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.LogLeLogIdeal
section
noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace _root_.NumberField Matrix

set_option maxHeartbeats 1600000 in
theorem lamLogDiscr_2 : ArithmeticRothCondition_7 := by
  intro IsUnitSubmonoidCondition C₃ finitePlace_24 hH hM hE hCB hclosedInProof_2 hDU argumentInProof_12 n R d s u hn K _ _ hd L h₁ hL hh₁ T infinitePlaceInProof_42 submoduleZMod_2 hLinearIndependentGt a b x lam
    hminImpl h S₀ hCardIdentity_4 hb hV k hk hk1Impl hMatrixBound hG
  classical
  set X := logDiscr_5 K h₁ + S₀ with hX
  set submoduleCompletion : ℝ := (kappa37 IsUnitSubmonoidCondition C₃ finitePlace_24 n R d s u : ℝ) with hOneLeMul_4
  set realInProof_131 := IsUnitSubmonoidCondition (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u with orderEmbOfFinInProof
  have hd1Impl : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Module.finrank_pos.ne'
  have hd0Impl : (0 : ℝ) ≤ d := by linarith
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
    rw [← Int.cast_abs]
    exact_mod_cast this
  have hT0Impl : 0 ≤ Real.log (idealAbsNorm T) := by
    apply Real.log_nonneg
    unfold idealAbsNorm
    calc (1 : ℝ) = ∏ v ∈ T, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun v _ => by
        have : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
          rw [Ne, Ideal.absNorm_eq_zero_iff]
          exact v.maximalIdeal.ne_bot
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have hOneLeSz : 1 ≤ logDiscr_5 K h₁ := by simp only [logDiscr_5]; linarith
  have hLogDiscrIdentity_2 : h₁ ≤ X := by simp only [hX, logDiscr_5]; linarith
  have hLogDiscrIdentity : logDiscr_5 K h₁ ≤ X := by simp only [hX]; linarith
  have hOrderEmbOfFin_2 : S₀ ≤ X := by simp only [hX]; linarith
  have hX1 : 1 ≤ X := by linarith
  have hValuePos_31 : (0 : ℝ) ≤ C₃ n R d := Nat.cast_nonneg _
  have hCastNonnegIdentity_9 : (0 : ℝ) ≤ finitePlace_24 n R d := Nat.cast_nonneg _
  have hCastNonnegIdentity_13 : (0 : ℝ) ≤ realInProof_131 := Nat.cast_nonneg _
  have hfac1 : (1 : ℝ) ≤ n.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hR0Impl : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hAppendEqBy : ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + realInProof_131) ≤ submoduleCompletion := by
    have hsum : (realInProof_131 : ℝ) ≤ ∑ j ∈ Finset.range n,
        (IsUnitSubmonoidCondition (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) :=
      Finset.single_le_sum
        (f := fun j => (IsUnitSubmonoidCondition (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr hk)
    have e1 : ((n : ℝ) + 2) ^ 2 ≤ ((n : ℝ) + R + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + realInProof_131)
        ≤ ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + R + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + ∑ j ∈ Finset.range n,
            (IsUnitSubmonoidCondition (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ)) := by
          gcongr
      _ = submoduleCompletion := by
          simp only [hOneLeMul_4, kappa37]
          push_cast
          ring
  have hAddIdentity_40 : (1 : ℝ) ≤ (C₃ n R d : ℝ) + finitePlace_24 n R d + 1 := by linarith
  have hP1 : 1 ≤ ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) := by
    have h2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hAddIdentity_40 h2) h3
  have hs1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith
  have hP2 : 1 ≤ ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hP1 (by linarith)
  have hFactorialEqBy_3 : ((n.factorial : ℝ) + 1) * realInProof_131 ≤ submoduleCompletion := by
    refine le_trans ?_ hAppendEqBy
    have e2 : 1 ≤ ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
        ((s : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hP1 hs1
    calc ((n.factorial : ℝ) + 1) * realInProof_131 ≤ ((n.factorial : ℝ) + 1) * (1 + realInProof_131) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((s : ℝ) + 1)) *
          (((n.factorial : ℝ) + 1) * (1 + realInProof_131)) := le_mul_of_one_le_left (by positivity) e2
      _ = _ := by ring
  have hOrderEmbOfFin : ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) ≤ submoduleCompletion := by
    refine le_trans ?_ hAppendEqBy
    have e2 : 1 ≤ ((s : ℝ) + 1) * (1 + realInProof_131) := one_le_mul_of_one_le_of_one_le hs1 (by linarith)
    calc ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1)
        ≤ (((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1)) * (((s : ℝ) + 1) * (1 + realInProof_131)) :=
          le_mul_of_one_le_right (by linarith) e2
      _ = _ := by ring
  have hFactorialEqBy_4 : 2 * ((s : ℝ) + 1) * n.factorial * ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) ≤ submoduleCompletion := by
    refine le_trans ?_ hAppendEqBy
    have t1 : 2 * (n.factorial : ℝ) ≤ ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((n.factorial : ℝ) + 1) *
        (1 + realInProof_131) := by
      have a1 : (2 : ℝ) ≤ (d : ℝ) + 1 := by linarith
      have a2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
      have a3 : (n.factorial : ℝ) ≤ n.factorial + 1 := by linarith
      have a4Impl : (1 : ℝ) ≤ 1 + realInProof_131 := by linarith
      calc 2 * (n.factorial : ℝ) = 1 * 2 * n.factorial * 1 := by ring
        _ ≤ _ := by gcongr
    calc 2 * ((s : ℝ) + 1) * n.factorial * ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1)
        = (((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((s : ℝ) + 1)) * (2 * n.factorial) := by ring
      _ ≤ (((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * ((s : ℝ) + 1)) * (((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * (1 + realInProof_131)) := mul_le_mul_of_nonneg_left t1 (by positivity)
      _ = _ := by ring
  have hG1Impl : 1 ≤ submoduleCompletion := le_trans hP2 hOrderEmbOfFin
  have hGX : submoduleCompletion * X ≤ h := hG
  have hMvPolynomialIdentity_7 : X ≤ h := le_trans (le_mul_of_one_le_left (by linarith) hG1Impl) hGX
  have listHeightLog : 0 < h := by linarith
  have hn0Impl : 0 < n := by omega
  have hmono : Monotone lam := hminImpl.monotoneLam
  have hx0 := (hminImpl.2 ⟨0, hn0Impl⟩).1
  have hLamNonneg_2 := expLeInfMatrix hclosedInProof_2 hL hh₁ T infinitePlaceInProof_42 submoduleZMod_2 hLinearIndependentGt.1 b (h + S₀) hb (x ⟨0, hn0Impl⟩) hx0.1
    (hminImpl.1.ne_zero _)
  rw [← (hminImpl.2 ⟨0, hn0Impl⟩).2.1, hd] at hLamNonneg_2
  have hExpPos : 0 < Real.exp (-(h + S₀)) *
      (((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d + 1))⁻¹ := by positivity
  have hLamEqLtOfLtOfLe_2 : 0 < lam ⟨0, hn0Impl⟩ := lt_of_lt_of_le hExpPos hLamNonneg_2
  have hLamIdentity_14 : ∀ i, 0 < lam i := fun i =>
    lt_of_lt_of_le hLamEqLtOfLtOfLe_2 (hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
  have hLogEqLogNonneg_49 : 0 ≤ Real.log n.factorial := Real.log_nonneg hfac1
  have hLogBound_70 : -(h + S₀) - ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤
      Real.log (lam ⟨0, hn0Impl⟩) := by
    have := Real.log_le_log hExpPos hLamNonneg_2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_inv, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
    push_cast at this
    linarith
  have hLogIdentity_79 : ∀ i, Real.log (lam ⟨0, hn0Impl⟩) ≤ Real.log (lam i) := fun i =>
    Real.log_le_log hLamEqLtOfLtOfLe_2 (hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
  set logLam_2 := ∑ i, Real.log (lam i) with hLEqLog
  have hMk := hM n R d K hd L h₁ hL hh₁ T infinitePlaceInProof_42 submoduleZMod_2 hLinearIndependentGt a b x lam hminImpl
  rw [Real.log_prod (s := Finset.univ) (f := lam) (fun i _ => (hLamIdentity_14 i).ne')] at hMk
  have hVMemL : (d : ℝ) * logLam_2 + infinitePlaceMult_3 (EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2) a b ≤ C₃ n R d * logDiscr_5 K h₁ :=
    (abs_le.mp hMk).2
  have hLogDiscrEqBy_2 : logLam_2 ≤ R * h + S₀ + C₃ n R d * logDiscr_5 K h₁ := by
    have h2 : (C₃ n R d : ℝ) * logDiscr_5 K h₁ ≤ d * (C₃ n R d * logDiscr_5 K h₁) :=
      le_mul_of_one_le_left (mul_nonneg hValuePos_31 (by linarith)) hd1Impl
    have : (d : ℝ) * logLam_2 ≤ d * (R * h + S₀ + C₃ n R d * logDiscr_5 K h₁) := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have hSubIdentity_9 : k - 1 < n := by omega
  set completionIdentity := Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, hSubIdentity_9⟩) with completionIdentityLog
  have hInr : Real.log (idealAbsNorm T) / d + h / ((s : ℝ) + 1) ≤ completionIdentity := hMatrixBound
  have hMatrixBound_10 : h / ((s : ℝ) + 1) ≤ completionIdentity := by linarith [div_nonneg hT0Impl hd0Impl]
  have hCompletionIdentityPos : 0 ≤ completionIdentity := le_trans (div_nonneg listHeightLog.le (by positivity)) hMatrixBound_10
  obtain ⟨g, π, hByIdentity_31, hSubmoduleZModLam, hMatrixPolyBound⟩ := hE n R d K hd L h₁ hL hh₁ T infinitePlaceInProof_42 submoduleZMod_2 hLinearIndependentGt a b x lam hminImpl
  have hSumIdentity_12 : ∀ j, ∃ t : Fin n → K, (∀ i, j ≤ i → t i = 0) ∧ g j = x j + ∑ i, t i • x i :=
    fun j => by
      obtain ⟨t, -, ht0Impl, hgjImpl⟩ := hSubmoduleZModLam j
      exact ⟨t, ht0Impl, hgjImpl⟩
  have hDimIdentityIdentity := dimIdentity_7 hSumIdentity_12 k hk.le
  obtain ⟨ξ, y, hValueNeZero_17, hOrderEmbOfFin_3, hOrderEmbOfFin_4, hGt_13, hyJImpl⟩ :=
    argumentInProof_12 K n k hk g (linearIndependentInProof_3 hminImpl.1 hSumIdentity_12)
  have hp1 : 1 ≤ n - k := by omega
  have hkp : k + (n - k) = n := by omega
  have hgint : ∀ j i, IsIntegral ℤ (g j i) := fun j i => (hByIdentity_31 j).1 i
  have hIsIntegralIdentity_2 : ∀ c i, IsIntegral ℤ (y c i) := fun c i => by
    obtain ⟨J, hJImpl, -, hyc⟩ := hyJImpl c
    rw [hyc]
    exact isIntegralDet _ fun _ _ => hgint _ _
  let y' : Fin (n.choose (n - k) - 1) → Fin (n.choose (n - k)) → 𝓞 K :=
    fun c i => ⟨y c i, hIsIntegralIdentity_2 c i⟩
  have hIntervalIntegrableEqBy : ∀ r j, IsIntegral ℤ (L r j) := fun r j => (hL r j).1
  have hOnePointDistinct : ∀ w, (onePointZMod_19 L (infinitePlaceInProof_42 w)).det ≠ 0 := fun w => detNeZero_5 (hLinearIndependentGt.1 w)
  have hMatrixIdentity_5 : ∀ v ∈ T, (onePointZMod_19 L (submoduleZMod_2 v)).det ≠ 0 :=
    fun v hvImpl => detNeZero_5 (hLinearIndependentGt.2 v hvImpl)
  let expSymElim : Finset (Fin n) :=
    Finset.univ.image fun a : Fin (n - k) => (⟨k + a.val, by have := a.isLt; omega⟩ : Fin n)
  let cond : InfinitePlace K → Fin (n.choose (n - k)) → Prop := fun w I =>
    Finset.univ.image (fun a => (π w).symm (cardOrderEmbOfFin n (n - k) I a)) = expSymElim
  let rat : ℝ := lam ⟨k - 1, hSubIdentity_9⟩ / lam ⟨k, hk⟩
  let F : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I => if cond w I then rat else 1
  let valuationLePow : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I =>
    (n - k).factorial * Real.exp (finitePlace_24 n R d * logDiscr_5 K h₁) ^ (n - k) *
      (∏ j, Real.exp (b w (cardOrderEmbOfFin n (n - k) I j))) *
      ((∏ j, lam ((π w).symm (cardOrderEmbOfFin n (n - k) I j))) * F w I)
  have hIsRatIdentity : 0 < rat := div_pos (hLamIdentity_14 _) (hLamIdentity_14 _)
  have hRatEqDivLeOne : rat ≤ 1 := (div_le_one (hLamIdentity_14 _)).mpr (hmono (Fin.mk_le_mk.mpr (Nat.sub_le k 1)))
  have hF0 : ∀ w I, 0 < F w I := fun w I => by
    simp only [F]
    split_ifs
    · exact hIsRatIdentity
    · exact one_pos
  have hbd0 : ∀ w I, 0 < valuationLePow w I := fun w I => by
    have hP : 0 < ∏ j, lam ((π w).symm (cardOrderEmbOfFin n (n - k) I j)) :=
      Finset.prod_pos fun _ _ => hLamIdentity_14 _
    exact mul_pos (mul_pos (by positivity) (Finset.prod_pos fun _ _ => Real.exp_pos _))
      (mul_pos hP (hF0 w I))
  have hinj : ∀ (w : InfinitePlace K) (I : Fin (n.choose (n - k))),
      Function.Injective fun a => (π w).symm (cardOrderEmbOfFin n (n - k) I a) :=
    fun w I => (π w).symm.injective.comp (injectiveInProof_41 n (n - k) I)
  have hwy : ∀ w I c, w ((matrixInProof_120 (n - k) (onePointZMod_19 L (infinitePlaceInProof_42 w)) *ᵥ y c) I) ≤ valuationLePow w I := by
    intro w I c
    obtain ⟨J, hJImpl, rangeInProof_117, hyc⟩ := hyJImpl c
    rw [hyc, ← (hCB K n (n - k) (onePointZMod_19 L (infinitePlaceInProof_42 w)) (onePointZMod_19 L (infinitePlaceInProof_42 w))).2.2]
    have hdetImpl := hclosedInProof_2 K w.1 (n - k)
      (Matrix.of fun a b' => (onePointZMod_19 L (infinitePlaceInProof_42 w) *ᵥ g (J.orderEmbOfFin hJImpl b')) (cardOrderEmbOfFin n (n - k) I
          a))
      (fun a => Real.exp (b w (cardOrderEmbOfFin n (n - k) I a)))
      (fun a => lam ((π w).symm (cardOrderEmbOfFin n (n - k) I a))) (fun b' => lam (J.orderEmbOfFin hJImpl b'))
      (Real.exp (finitePlace_24 n R d * logDiscr_5 K h₁))
      (Real.exp_pos _).le (fun _ => (Real.exp_pos _).le) (fun _ => (hLamIdentity_14 _).le)
      (fun _ => (hLamIdentity_14 _).le) (fun a b' => by
        have h1 := hMatrixPolyBound w ((π w).symm (cardOrderEmbOfFin n (n - k) I a)) (J.orderEmbOfFin hJImpl b')
        rw [Equiv.apply_symm_apply, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
        refine le_of_le_of_eq h1 ?_
        ring)
    have hMinLam : min (∏ a, lam ((π w).symm (cardOrderEmbOfFin n (n - k) I a)))
        (∏ b', lam (J.orderEmbOfFin hJImpl b')) ≤
        (∏ a, lam ((π w).symm (cardOrderEmbOfFin n (n - k) I a))) * F w I := by
      by_cases hc : cond w I
      · simp only [F, rat, hc, ↓reduceIte]
        have e1 : ∏ i ∈ Finset.univ.image (fun a => (π w).symm (cardOrderEmbOfFin n (n - k) I a)), lam i =
            ∏ a, lam ((π w).symm (cardOrderEmbOfFin n (n - k) I a)) :=
          Finset.prod_image fun a _ b' _ hab => hinj w I hab
        have e2 : ∏ i ∈ expSymElim, lam i = ∏ a : Fin (n - k), lam ⟨k + a.val, by have := a.isLt; omega⟩ :=
          Finset.prod_image fun a _ b' _ hab => Fin.ext (by simpa using hab)
        have hc' : Finset.univ.image (fun a => (π w).symm (cardOrderEmbOfFin n (n - k) I a)) = expSymElim := hc
        have key := orderEmbOfFinLeProd hkp hk1Impl hp1 lam (fun i => (hLamIdentity_14 i).le) hmono J hJImpl
          rangeInProof_117
        refine (min_le_right _ _).trans ?_
        rw [← e1, hc', e2, mul_div_assoc', le_div_iff₀ (hLamIdentity_14 _)]
        exact le_of_le_of_eq key (mul_comm _ _)
      · simp only [F, hc, ↓reduceIte, mul_one]
        exact min_le_left _ _
    calc w (dimInProof_4 (fun b' => onePointZMod_19 L (infinitePlaceInProof_42 w) *ᵥ g (J.orderEmbOfFin hJImpl b')) I)
        = w.1 (Matrix.of fun a b' =>
            (onePointZMod_19 L (infinitePlaceInProof_42 w) *ᵥ g (J.orderEmbOfFin hJImpl b')) (cardOrderEmbOfFin n (n - k) I a)).det := rfl
      _ ≤ _ := hdetImpl
      _ ≤ valuationLePow w I := by
        simp only [valuationLePow]
        gcongr
  have hLogIdentity_52 : ∀ w I, Real.log (F w I) ≤ 0 := fun w I => by
    simp only [F]
    split_ifs
    · exact Real.log_nonpos hIsRatIdentity.le hRatEqDivLeOne
    · simp
  have hLogIdentity_91 : ∀ w I, Real.log (valuationLePow w I) = Real.log ((n - k).factorial) +
      ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁) + ∑ j, b w (cardOrderEmbOfFin n (n - k) I j) +
      ∑ j, Real.log (lam ((π w).symm (cardOrderEmbOfFin n (n - k) I j))) + Real.log (F w I) := fun w I => by
    have hf : ((n - k).factorial : ℝ) ≠ 0 := by positivity
    have hEImpl : Real.exp (finitePlace_24 n R d * logDiscr_5 K h₁) ^ (n - k) ≠ 0 := by positivity
    have hP1 : ∏ j, Real.exp (b w (cardOrderEmbOfFin n (n - k) I j)) ≠ 0 :=
      (Finset.prod_pos fun _ _ => Real.exp_pos _).ne'
    have hP2 : ∏ j, lam ((π w).symm (cardOrderEmbOfFin n (n - k) I j)) ≠ 0 :=
      (Finset.prod_pos fun _ _ => hLamIdentity_14 _).ne'
    simp only [valuationLePow]
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero hf hEImpl) hP1) (mul_ne_zero hP2 (hF0 w I).ne'),
      Real.log_mul (mul_ne_zero hf hEImpl) hP1, Real.log_mul hf hEImpl, Real.log_mul hP2 (hF0 w I).ne',
      Real.log_pow, Real.log_exp,
      Real.log_prod (s := Finset.univ) (f := fun j => Real.exp (b w (cardOrderEmbOfFin n (n - k) I j)))
        (fun j _ => (Real.exp_pos _).ne'),
      Real.log_prod (s := Finset.univ) (f := fun j => lam ((π w).symm (cardOrderEmbOfFin n (n - k) I j)))
        (fun j _ => (hLamIdentity_14 _).ne')]
    simp only [Real.log_exp]
    ring
  have hMvPolynomialEval : ∀ w, ∑ I, Real.log (F w I) ≤ -completionIdentity := fun w => by
    let S : Finset (Fin n) := expSymElim.map (π w).toEmbedding
    have hCardEqSub : expSymElim.card = n - k := by
      rw [Finset.card_image_of_injective _ (fun a b' hab => Fin.ext (by simpa using hab))]
      simp
    have hS : S.card = n - k := by simp only [S, Finset.card_map, hCardEqSub]
    have hr : cardOrderEmbOfFin n (n - k) (cardInProof_11 n (n - k) ⟨S, hS⟩) = S.orderEmbOfFin hS := by
      simp [cardOrderEmbOfFin]
    have hc : cond w (cardInProof_11 n (n - k) ⟨S, hS⟩) := by
      show Finset.univ.image
        (fun a => (π w).symm (cardOrderEmbOfFin n (n - k) (cardInProof_11 n (n - k) ⟨S, hS⟩) a)) = expSymElim
      have e1 : (Finset.univ.image (S.orderEmbOfFin hS)).image (π w).symm =
          Finset.univ.image (fun a => (π w).symm (S.orderEmbOfFin hS a)) := by
        rw [Finset.image_image]
        rfl
      rw [hr, ← e1, Finset.image_orderEmbOfFin_univ]
      simp only [S]
      rw [Finset.map_eq_image, Finset.image_image]
      simp
    obtain ⟨I₀, hI₀⟩ : ∃ I₀, cond w I₀ := ⟨_, hc⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I₀)]
    have h1 : ∑ I ∈ Finset.univ.erase I₀, Real.log (F w I) ≤ 0 :=
      Finset.sum_nonpos fun I _ => hLogIdentity_52 w I
    have h2 : Real.log (F w I₀) = -completionIdentity := by
      simp only [F, hI₀, ↓reduceIte, rat, completionIdentityLog]
      rw [← inv_div, Real.log_inv]
    linarith
  have hLogBound_40 : ∀ w I, ∑ j, Real.log (lam ((π w).symm (cardOrderEmbOfFin n (n - k) I j))) ≤
      logLam_2 - k * Real.log (lam ⟨0, hn0Impl⟩) := fun w I => by
    let S' := Finset.univ.image fun j => (π w).symm (cardOrderEmbOfFin n (n - k) I j)
    have h1 : ∑ j, Real.log (lam ((π w).symm (cardOrderEmbOfFin n (n - k) I j))) =
        ∑ i ∈ S', Real.log (lam i) :=
      (Finset.sum_image (s := Finset.univ) (f := fun i => Real.log (lam i))
        fun a _ b' _ hab => hinj w I hab).symm
    have hcard : S'.card = n - k := by
      have := Finset.card_image_of_injective (Finset.univ : Finset (Fin (n - k))) (hinj w I)
      simpa using this
    have h2 : ∑ i ∈ S', Real.log (lam i) + ∑ i ∈ S'ᶜ, Real.log (lam i) = logLam_2 :=
      Finset.sum_add_sum_compl _ _
    have hc : S'ᶜ.card = k := by rw [Finset.card_compl, hcard, Fintype.card_fin]; omega
    have h3 : (k : ℝ) * Real.log (lam ⟨0, hn0Impl⟩) ≤ ∑ i ∈ S'ᶜ, Real.log (lam i) := by
      calc (k : ℝ) * Real.log (lam ⟨0, hn0Impl⟩) = ∑ i ∈ S'ᶜ, Real.log (lam ⟨0, hn0Impl⟩) := by
            rw [Finset.sum_const, hc, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => hLogIdentity_79 i
    linarith
  have hcast : ((n - k : ℕ) : ℝ) = n - k := by rw [Nat.cast_sub hk.le]
  have hExpBound_13 : ∀ w I, ∑ j, b w (cardOrderEmbOfFin n (n - k) I j) ≤ ((n : ℝ) - k) * (h + S₀) := fun w I => by
    calc ∑ j, b w (cardOrderEmbOfFin n (n - k) I j) ≤ ∑ j : Fin (n - k), (h + S₀) :=
          Finset.sum_le_sum fun j _ => hb w _
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast]
  have canonicalHeights_8 : Real.log n.factorial ≤ n.factorial := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n.factorial)
    linarith
  have hLogIdentity_78 : Real.log ((n - k).factorial) ≤ Real.log n.factorial :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.sub_le n k))
  have hknImpl : (k : ℝ) ≤ n := by exact_mod_cast hk.le
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hCs : (0 : ℝ) ≤ finitePlace_24 n R d * logDiscr_5 K h₁ := mul_nonneg hCastNonnegIdentity_9 (by linarith)
  have hLogDiscrEqMulNonneg : (0 : ℝ) ≤ C₃ n R d * logDiscr_5 K h₁ := mul_nonneg hValuePos_31 (by linarith)
  have hLogFactorial_2 : ((n : ℝ) + 1) * S₀ + Real.log n.factorial + n * (finitePlace_24 n R d * logDiscr_5 K h₁) +
      C₃ n R d * logDiscr_5 K h₁ + k * ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤ h := by
    have r1 : (n : ℝ) * h₁ ≤ n * X := mul_le_mul_of_nonneg_left hLogDiscrIdentity_2 (Nat.cast_nonneg _)
    have q6 : (n.factorial : ℝ) ≤ n.factorial * X := le_mul_of_one_le_right (by positivity) hX1
    have q1Impl : Real.log n.factorial + n * h₁ ≤ (n.factorial + n) * X := by linarith
    have hA : 0 ≤ Real.log n.factorial + n * h₁ := by
      have := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hh₁
      linarith
    have hAddIdentity_48 : (k : ℝ) * ((d : ℝ) + 1) ≤ n * ((d : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hknImpl (by linarith)
    have q2Impl : (k : ℝ) * ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤
        n * ((d : ℝ) + 1) * ((n.factorial + n) * X) :=
      le_trans (mul_le_mul_of_nonneg_right hAddIdentity_48 hA) (mul_le_mul_of_nonneg_left q1Impl (by positivity))
    have hZImpl := factorialBound_11 n d (C₃ n R d) (finitePlace_24 n R d) (by omega)
    have q3Impl : (n : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁) ≤ n * (finitePlace_24 n R d * X) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLogDiscrIdentity hCastNonnegIdentity_9) (Nat.cast_nonneg _)
    have q4Impl : (C₃ n R d : ℝ) * logDiscr_5 K h₁ ≤ C₃ n R d * X := mul_le_mul_of_nonneg_left hLogDiscrIdentity hValuePos_31
    have q5 : ((n : ℝ) + 1) * S₀ ≤ ((n : ℝ) + 1) * X := mul_le_mul_of_nonneg_left hOrderEmbOfFin_2 (by
        positivity)
    have setoidInProof_19 : (((n : ℝ) + 1) + n.factorial + n * finitePlace_24 n R d + C₃ n R d +
        n * ((d : ℝ) + 1) * (n.factorial + n)) * X ≤ submoduleCompletion * X :=
      mul_le_mul_of_nonneg_right (hZImpl.trans hOrderEmbOfFin) (by linarith)
    linarith
  have hIdealEqBy : 0 < ((n : ℝ) + R + 1) * h := mul_pos (by positivity) listHeightLog
  have hLogIdentity_72 : ∀ w I, Real.log (valuationLePow w I) ≤ ((n : ℝ) + R + 1) * h := fun w I => by
    rw [hLogIdentity_91]
    have e2 : ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁) ≤ n * (finitePlace_24 n R d * logDiscr_5 K h₁) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n k) hCs
    have e6 : (k : ℝ) * (-(Real.log (lam ⟨0, hn0Impl⟩))) ≤
        k * ((h + S₀) + ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁)) :=
      mul_le_mul_of_nonneg_left (by linarith) hk0Impl
    linarith [hExpBound_13 w I, hLogBound_40 w I, hLogIdentity_52 w I]
  set J : ℝ := ((n : ℝ) + R + 1) * h with hJImpl
  have hJne : J ≠ 0 := hIdealEqBy.ne'
  let c : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I => Real.log (valuationLePow w I) / J
  have hexpImpl : ∀ w I, Real.exp (c w I * J) = valuationLePow w I := fun w I => by
    simp only [c]
    rw [div_mul_cancel₀ _ hJne, Real.exp_log (hbd0 w I)]
  have hc1 : ∀ w I, c w I ≤ 1 := fun w I => (div_le_one hIdealEqBy).mpr (hLogIdentity_72 w I)
  have hper : ∀ w, ∑ I, Real.log (valuationLePow w I) ≤
      (n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁)) +
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ r, b w r +
      ((n - 1).choose (n - k - 1) : ℝ) * logLam_2 - completionIdentity := fun w => by
    rw [Finset.sum_congr rfl fun I _ => hLogIdentity_91 w I]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have s1 := sumIdentity_62 hp1 (b w)
    have e3Impl : ∑ r, Real.log (lam ((π w).symm r)) = logLam_2 :=
      Equiv.sum_comp (π w).symm fun i => Real.log (lam i)
    have s2 : ∑ I : Fin (n.choose (n - k)), ∑ j, Real.log (lam ((π w).symm (cardOrderEmbOfFin n (n - k) I
        j))) =
        ((n - 1).choose (n - k - 1) : ℝ) * logLam_2 := by
      rw [← e3Impl]
      exact sumIdentity_62 hp1 fun r => Real.log (lam ((π w).symm r))
    have := hMvPolynomialEval w
    linarith
  have hmult : ∑ w : InfinitePlace K, (w.mult : ℝ) = d := by
    rw [← hd]
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hm0 : (0 : ℝ) ≤ ((n - 1).choose (n - k - 1) : ℝ) := Nat.cast_nonneg _
  let a' : FinitePlace K → Fin (n.choose (n - k)) → ℕ := fun v I => ∑ j, a v (cardOrderEmbOfFin n (n - k) I j)
  have hLogIdentity_21 : ∑ v ∈ T, ∑ I, (a' v I : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (idealAbsNorm_2 v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hs : ∑ I : Fin (n.choose (n - k)), ∑ j, (a v (cardOrderEmbOfFin n (n - k) I j) : ℝ) =
        ((n - 1).choose (n - k - 1) : ℝ) * ∑ i, (a v i : ℝ) :=
      sumIdentity_62 hp1 fun r => (a v r : ℝ)
    simp only [a', Nat.cast_sum, ← Finset.sum_mul, idealAbsNorm_2]
    rw [hs]
    ring
  have hInfinitePlaceMult : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J =
      ∑ w, (w.mult : ℝ) * ∑ I, Real.log (valuationLePow w I) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [c]
    rw [mul_assoc, div_mul_cancel₀ _ hJne]
  have hExpBound_14 : ∑ w, (w.mult : ℝ) * ∑ I, Real.log (valuationLePow w I) ≤
      (d : ℝ) * ((n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁)) + ((n - 1).choose (n - k - 1) :
            ℝ) * logLam_2 - completionIdentity) +
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ w, (w.mult : ℝ) * ∑ r, b w r := by
    have hC : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ I, Real.log (valuationLePow w I) ≤
        (w.mult : ℝ) * ((n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁)) + ((n - 1).choose (n - k - 1) :
            ℝ) * logLam_2 - completionIdentity) +
        ((n - 1).choose (n - k - 1) : ℝ) * ((w.mult : ℝ) * ∑ r, b w r) := fun w => by
      have := mul_le_mul_of_nonneg_left (hper w) (Nat.cast_nonneg w.mult : (0 : ℝ) ≤ w.mult)
      linarith
    have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hC w
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hmult] at hsum
    linarith [hsum]
  have hInfMatrixEqMult : infinitePlaceMult_3 (EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2) a b = (∑ w, (w.mult : ℝ) * ∑ r, b w r) -
      ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (idealAbsNorm_2 v) := rfl
  have hLogFactorial : (n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
      ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁)) ≤ n.factorial * (1 + finitePlace_24 n R d * logDiscr_5 K h₁) := by
    have e1 : (n.choose (n - k) * (n - k).factorial : ℝ) ≤ n.factorial := by
      exact_mod_cast factorialBound_8 (Nat.sub_le n k)
    have e2 : Real.log ((n - k).factorial) ≤ (n - k).factorial := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n - k).factorial)
      linarith
    have e3Impl : ((n - k : ℕ) : ℝ) ≤ (n - k).factorial := by exact_mod_cast Nat.self_le_factorial _
    have inlInr : (0 : ℝ) ≤ (n.choose (n - k) : ℝ) := Nat.cast_nonneg _
    have e4 : (n.choose (n - k) : ℝ) * Real.log ((n - k).factorial) ≤ n.factorial :=
      le_trans (mul_le_mul_of_nonneg_left e2 inlInr) e1
    have e5 : (n.choose (n - k) : ℝ) * ((n - k : ℕ) : ℝ) ≤ n.factorial :=
      le_trans (mul_le_mul_of_nonneg_left e3Impl inlInr) e1
    have e6 : (n.choose (n - k) : ℝ) * ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁) ≤
        n.factorial * (finitePlace_24 n R d * logDiscr_5 K h₁) := mul_le_mul_of_nonneg_right e5 hCs
    linarith
  have hmle : ((n - 1).choose (n - k - 1) : ℝ) ≤ n.factorial := by
    have e1 : (n - 1).choose (n - k - 1) * (n - k - 1).factorial ≤ (n - 1).factorial :=
      factorialBound_8 (by omega)
    have e2 : (n - 1).choose (n - k - 1) ≤ (n - 1).factorial :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)) e1
    have e3Impl : (n - 1).factorial ≤ n.factorial := Nat.factorial_le (Nat.sub_le n 1)
    exact_mod_cast e2.trans e3Impl
  have hW : 2 * ((s : ℝ) + 1) * ((d : ℝ) * ((n.choose (n - k) : ℝ) *
      (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁))) +
      ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * logDiscr_5 K h₁)) ≤ d * h := by
    have e1 : (d : ℝ) * ((n.choose (n - k) : ℝ) *
        (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁))) +
        ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * logDiscr_5 K h₁) ≤
        d * (n.factorial * (((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * X)) := by
      have f1 := mul_le_mul_of_nonneg_left hLogFactorial hd0Impl
      have f2 : ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * logDiscr_5 K h₁) ≤
          n.factorial * (C₃ n R d * logDiscr_5 K h₁) := mul_le_mul_of_nonneg_right hmle hLogDiscrEqMulNonneg
      have f3Impl : (n.factorial : ℝ) * (C₃ n R d * logDiscr_5 K h₁) ≤
          d * (n.factorial * (C₃ n R d * logDiscr_5 K h₁)) :=
        le_mul_of_one_le_left (mul_nonneg (by positivity) hLogDiscrEqMulNonneg) hd1Impl
      have f4 : 1 + finitePlace_24 n R d * logDiscr_5 K h₁ + C₃ n R d * logDiscr_5 K h₁ ≤
          ((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * X := by
        linarith [mul_le_mul_of_nonneg_left hLogDiscrIdentity hCastNonnegIdentity_9, mul_le_mul_of_nonneg_left hLogDiscrIdentity hValuePos_31]
      have f5 : (d : ℝ) * (n.factorial * (1 + finitePlace_24 n R d * logDiscr_5 K h₁ + C₃ n R d * logDiscr_5 K h₁)) ≤
          d * (n.factorial * (((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * X)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f4 (by positivity)) hd0Impl
      linarith
    have e2 : 2 * ((s : ℝ) + 1) * (d * (n.factorial * (((C₃ n R d : ℝ) + finitePlace_24 n R d + 1) * X))) ≤
        d * (submoduleCompletion * X) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFactorialEqBy_4 (by
          linarith : (0 : ℝ) ≤ X))
        hd0Impl
      linarith
    have e3Impl : (d : ℝ) * (submoduleCompletion * X) ≤ d * h := mul_le_mul_of_nonneg_left hGX hd0Impl
    have e0 : 0 ≤ 2 * ((s : ℝ) + 1) := by positivity
    linarith [mul_le_mul_of_nonneg_left e1 e0]
  have hAddIdentity_39 : ((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1 =
      2 * ((n : ℝ) + R + 1) * ((s : ℝ) + 1) := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    push_cast
    ring
  have hMult : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J -
      ∑ v ∈ T, ∑ I, (a' v I : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) +
        Real.log (idealAbsNorm T) ≤
      -((d : ℝ) * J / (((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1)) := by
    rw [hInfinitePlaceMult, hLogIdentity_21, hAddIdentity_39]
    have hJt : (d : ℝ) * J / (2 * ((n : ℝ) + R + 1) * ((s : ℝ) + 1)) =
        d * h / (2 * ((s : ℝ) + 1)) := by
      rw [hJImpl]
      have : ((n : ℝ) + R + 1) ≠ 0 := by positivity
      field_simp
    rw [hJt]
    have hs0Impl : (0 : ℝ) < 2 * ((s : ℝ) + 1) := by positivity
    have g1 : (d : ℝ) * ((n.choose (n - k) : ℝ) *
        (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (finitePlace_24 n R d * logDiscr_5 K h₁))) +
        ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * logDiscr_5 K h₁) ≤
        d * h / (2 * ((s : ℝ) + 1)) := by
      rw [le_div_iff₀ hs0Impl]
      linarith
    have g2 : (d : ℝ) * h / ((s : ℝ) + 1) + Real.log (idealAbsNorm T) ≤ d * completionIdentity := by
      have e1 := mul_le_mul_of_nonneg_left hInr hd0Impl
      have e2 : (d : ℝ) * (Real.log (idealAbsNorm T) / d) = Real.log (idealAbsNorm T) := by
        field_simp
      rw [mul_add, e2, ← mul_div_assoc] at e1
      linarith
    have continuousLinearMapInProof : (d : ℝ) * h / (2 * ((s : ℝ) + 1)) = (d : ℝ) * h / ((s : ℝ) + 1) / 2 := by
      field_simp
    have subgroupInProof_2 := mul_le_mul_of_nonneg_left hVMemL hm0
    rw [hInfMatrixEqMult] at subgroupInProof_2
    linarith [hExpBound_14, g1, g2, continuousLinearMapInProof, subgroupInProof_2]
  have hvol : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J - logIdeal_3 T a' ≤
      -((d : ℝ) * J / (((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1)) := by
    have := logLeLogIdeal T a'
    linarith
  have hfin : ∀ v ∈ T, ∀ (I : Fin (n.choose (n - k))) (c' : Fin (n.choose (n - k) - 1)),
      v (arithmeticRoth_3 (matrixInProof_302 L hIntervalIntegrableEqBy (n - k)) (finFunctionFinEquiv (submoduleZMod_2 v)) I
        fun j => ((y' c' j : 𝓞 K) : K)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v I)⁻¹ := by
    intro v hvImpl I c'
    rw [matrixIdentity_186 hCB L hIntervalIntegrableEqBy (n - k) (submoduleZMod_2 v) (hMatrixIdentity_5 v hvImpl)]
    obtain ⟨J, hJImpl, -, hyc⟩ := hyJImpl c'
    change v ((matrixInProof_120 (n - k) (onePointZMod_19 L (submoduleZMod_2 v)) *ᵥ y c') I) ≤ _
    rw [hyc, ← (hCB K n (n - k) (onePointZMod_19 L (submoduleZMod_2 v)) (onePointZMod_19 L (submoduleZMod_2 v))).2.2]
    have hdetImpl := hDU K v.1 (fun p q => FinitePlace.add_le v p q) (n - k)
      (Matrix.of fun i b' => (onePointZMod_19 L (submoduleZMod_2 v) *ᵥ g (J.orderEmbOfFin hJImpl b')) (cardOrderEmbOfFin n (n - k) I
          i))
      (fun i => idealAbsNorm_2 v ^ (-(a v (cardOrderEmbOfFin n (n - k) I i) : ℤ)))
      (fun i b' => (hByIdentity_31 (J.orderEmbOfFin hJImpl b')).2 v hvImpl _)
    calc v (dimInProof_4 (fun b' => onePointZMod_19 L (submoduleZMod_2 v) *ᵥ g (J.orderEmbOfFin hJImpl b')) I)
        = v.1 (Matrix.of fun i b' =>
            (onePointZMod_19 L (submoduleZMod_2 v) *ᵥ g (J.orderEmbOfFin hJImpl b')) (cardOrderEmbOfFin n (n - k) I i)).det := rfl
      _ ≤ _ := hdetImpl
      _ = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v I)⁻¹ := by
        simp only [idealAbsNorm_2, _root_.zpow_neg, _root_.zpow_natCast, a']
        rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  have hFieldTermLeMul : (IsUnitSubmonoidCondition (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) *
      logDiscr_3 (matrixInProof_302 L hIntervalIntegrableEqBy (n - k)) ≤ J := by
    have hPowIdentity_120 : (IsUnitSubmonoidCondition (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) = realInProof_131 := by
      rw [Nat.choose_symm hk.le]
    rw [hPowIdentity_120]
    have hB : maxHouse (matrixInProof_302 L hIntervalIntegrableEqBy (n - k)) ≤ (n - k).factorial * Real.exp ((n - k : ℕ) *
        h₁) :=
      maxHouseLeFactorial hL hh₁ (n - k)
    have hB1 : 1 ≤ maxHouse (matrixInProof_302 L hIntervalIntegrableEqBy (n - k)) := le_max_left _ _
    have hLogBound_43 : Real.log (maxHouse (matrixInProof_302 L hIntervalIntegrableEqBy (n - k))) ≤
        Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * h₁ := by
      have := Real.log_le_log (by linarith) hB
      rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
      exact this
    have hpn : ((n - k : ℕ) : ℝ) * h₁ ≤ n * X :=
      mul_le_mul (by exact_mod_cast Nat.sub_le n k) hLogDiscrIdentity_2 hh₁ (Nat.cast_nonneg _)
    have hnfImpl : (n : ℝ) ≤ n.factorial := by exact_mod_cast Nat.self_le_factorial n
    have permInProof_12 : logDiscr_3 (matrixInProof_302 L hIntervalIntegrableEqBy (n - k)) ≤ 2 * ((n.factorial : ℝ) + 1) * X := by
      unfold logDiscr_3
      have q6 : (n.factorial : ℝ) ≤ n.factorial * X := le_mul_of_one_le_right (by positivity) hX1
      have hSubmoduleIdentity_4 : (n : ℝ) * X ≤ n.factorial * X := mul_le_mul_of_nonneg_right hnfImpl (by linarith)
      have matrixGt_5 : 1 + Real.log |(discr K : ℝ)| ≤ X := by
        simp only [hX, logDiscr_5]
        linarith
      linarith
    calc (realInProof_131 : ℝ) * logDiscr_3 (matrixInProof_302 L hIntervalIntegrableEqBy (n - k)) ≤ realInProof_131 * (2 * ((n.factorial : ℝ) + 1) * X) :=
          mul_le_mul_of_nonneg_left permInProof_12 hCastNonnegIdentity_13
      _ = 2 * (((n.factorial : ℝ) + 1) * realInProof_131) * X := by ring
      _ ≤ 2 * submoduleCompletion * X := by
          have := mul_le_mul_of_nonneg_right hFactorialEqBy_3 (show (0 : ℝ) ≤ X by linarith)
          linarith
      _ ≤ 2 * h := by linarith
      _ ≤ J := by
          rw [hJImpl]
          have : (2 : ℝ) ≤ (n : ℝ) + R + 1 := by
            have : (2 : ℝ) ≤ n := by exact_mod_cast hn
            linarith
          exact mul_le_mul_of_nonneg_right this listHeightLog.le
  have hres := hH (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u (subBound_16 hk
      hk1Impl)
    K hd (matrixInProof_302 L hIntervalIntegrableEqBy (n - k)) (matrixNeZero_12 L hIntervalIntegrableEqBy (n - k)) T
    (fun w => finFunctionFinEquiv (infinitePlaceInProof_42 w)) (fun v => finFunctionFinEquiv (submoduleZMod_2 v)) y' hOrderEmbOfFin_4 c a' J hc1
    (fun w I c' => by
      rw [hexpImpl, matrixIdentity_186 hCB L hIntervalIntegrableEqBy (n - k) (infinitePlaceInProof_42 w) (hOnePointDistinct w)]
      exact hwy w I c')
    hfin hvol hFieldTermLeMul ξ hValueNeZero_17 hGt_13
  rw [hOrderEmbOfFin_3, hDimIdentityIdentity] at hres
  exact hres
end ExplicitBounds.SubspaceTheorem
