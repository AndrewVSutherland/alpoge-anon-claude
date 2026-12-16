import P.LocalDegreesAtPrimes.ImageDefectBasics.ArithmeticAllDegreesFormCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard

namespace ArithmeticAllDegreesFormCondition_65

theorem normDivisibility_2 {F : Type} [Field F] [NumberField F] {u : 𝓞 F} {p : ℕ} (hp : p.Prime)
    (hu : u ≠ 0) (h : IsCoprime u (p : 𝓞 F)) : ¬ (p : ℤ) ∣ Algebra.norm ℤ u := by
  intro hdvd
  have : Fact p.Prime := ⟨hp⟩
  have hN : Nat.card (𝓞 F ⧸ Ideal.span {u}) = (Algebra.norm ℤ u).natAbs := by
    rw [← Ideal.absNorm_span_singleton, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hNeInProof : (Algebra.norm ℤ u).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hu)
  have : Finite (𝓞 F ⧸ Ideal.span {u}) := Nat.finite_of_card_ne_zero (hN ▸ hNeInProof)
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 F ⧸ Ideal.span {u}) p
    (hN ▸ Int.natCast_dvd.1 hdvd)
  obtain ⟨a, b, hab⟩ := h
  have hu0 : Ideal.Quotient.mk (Ideal.span {u}) u = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self u)
  have hunit : Ideal.Quotient.mk (Ideal.span {u}) b * (p : 𝓞 F ⧸ Ideal.span {u}) = 1 := by
    have := congrArg (Ideal.Quotient.mk (Ideal.span {u})) hab
    simpa [hu0] using this
  have hpx : (p : 𝓞 F ⧸ Ideal.span {u}) * x = 0 := by
    rw [← nsmul_eq_mul]; exact hx ▸ addOrderOf_nsmul_eq_zero x
  have : x = 0 := by
    calc x = Ideal.Quotient.mk (Ideal.span {u}) b * (p : 𝓞 F ⧸ Ideal.span {u}) * x := by
          rw [hunit, one_mul]
      _ = 0 := by rw [mul_assoc, hpx, mul_zero]
  rw [this, addOrderOf_zero] at hx
  exact hp.one_lt.ne hx

theorem subLeLog_4 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) {s : F} {c : ℤ}
    {Q H : ℝ}
    (h1 : Q ≤ |(c : ℝ)|) (h2 : |(c : ℝ)| ≤ H * Q) (hs : 2 * house s ≤ Q) :
    Q / 2 ≤ w (s - c) ∧ w (s - c) ≤ H * Q + Q / 2 := by
  have hw : w (s - c) = ‖w.embedding s - (c : ℂ)‖ := by
    rw [← InfinitePlace.norm_embedding_eq, map_sub, map_intCast]
  have hc : ‖(c : ℂ)‖ = |(c : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hh := norm_embedding_le_house s w.embedding
  rw [hw]
  constructor
  · have := norm_sub_norm_le (c : ℂ) (w.embedding s)
    rw [norm_sub_rev] at this
    linarith
  · have := norm_sub_le (w.embedding s) (c : ℂ)
    linarith

theorem logBound_309 {F : Type} [Field F] [NumberField F] {s : 𝓞 F} {c : ℤ} {Q H : ℕ} (hQ : 0 < Q)
    (h1 : (Q : ℝ) ≤ |(c : ℝ)|) (h2 : |(c : ℝ)| ≤ H * Q) (hs : 2 * house (s : F) ≤ Q) :
    Real.log Q - Real.log 2 ≤ normFinrank (s - (c : 𝓞 F)) ∧ normFinrank (s - (c : 𝓞 F)) ≤
        Real.log Q + Real.log (2 * H) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hH : (1 : ℝ) ≤ H := by
    by_contra! hH
    nlinarith
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hn : |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| = ∏ w : InfinitePlace F,
      w ((s : F) - c) ^ w.mult := by
    have e : (s : F) - c = ((s - (c : 𝓞 F) : 𝓞 F) : F) := by simp
    rw [e, InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  have hb := fun w : InfinitePlace F => subLeLog_4 w h1 h2 hs
  have hpowImpl : ∀ x : ℝ, ∏ w : InfinitePlace F, x ^ w.mult = x ^ Module.finrank ℚ F := fun x => by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have lo : (Q / 2 : ℝ) ^ Module.finrank ℚ F ≤ |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| := by
    rw [hn, ← hpowImpl]
    gcongr with w
    exact (hb w).1
  have hi : |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| ≤
      (2 * H * Q : ℝ) ^ Module.finrank ℚ F := by
    rw [hn, ← hpowImpl]
    gcongr with w
    linarith [(hb w).2]
  unfold normFinrank Arithmetic.intLogHeight
  constructor
  · rw [le_div_iff₀ hd, ← Real.log_div (by positivity) (by norm_num), mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (lo.trans (le_max_right _ _))
  · rw [div_le_iff₀ hd, ← Real.log_mul (by positivity) (by positivity), mul_comm, ← Real.log_pow]
    refine Real.log_le_log (by positivity)
        (max_le (one_le_pow₀ ?_) (by rw [mul_comm (Q : ℝ)]; exact hi))
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    nlinarith

theorem filterLeB {A : SubmoduleMaskElimMaskData} {y : A.M.F} {R : ℕ} (hy : BinaryForms.IsIntegerStepWithin y R) : radius y ≤ R :=
  (supportMonomialIff.2 hy).existsComputableEffectiveCase.filterLeB R.cast_nonneg A.eNNRealLeMetric.le

theorem rBound_2 {A : SubmoduleMaskElimMaskData} {y : A.M.F} {R : ℕ} (hy : BinaryForms.IsIntegerStepWithin y R) : radius y.shiftByNegFirstMoment ≤ R :=
  (L2Filtration.rBound_2 (L := A.M.Sub Unit) A.eNNRealLeMetric y).trans (filterLeB hy)

theorem rBound_5 {A : SubmoduleMaskElimMaskData} {y : A.M.F} {R : ℕ} (hy : BinaryForms.IsIntegerStepWithin y R) : |y.firstMoment| ≤ R :=
  (L2Filtration.sqEqSqValueNonnegLe (L := A.M.Sub Unit) A.eNNRealLeMetric y).trans (filterLeB hy)

theorem sumBound_129 {k : ℕ} (t L B : ℝ) (x M : Fin k → ℝ) (hx : ∀ v, |x v - t| ≤ L)
    (hM : ∀ v, |M v| ≤ B) :
    -∑ v, x v * M v ≤ -t * ∑ v, M v + k * (L * B) := by
  have h : ∀ v, -(x v * M v) ≤ -t * M v + L * B := fun v => by
    have e : x v * M v = t * M v + (x v - t) * M v := by ring
    have := neg_abs_le ((x v - t) * M v)
    rw [abs_mul] at this
    have := mul_le_mul (hx v) (hM v) (abs_nonneg _) ((abs_nonneg _).trans (hx v))
    linarith
  have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h v
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

theorem logBound_9 (F : Type) [Field F] [NumberField F] (K : ℕ) :
    ∑ j ∈ Finset.range (2 * K), logFinrank_10 F (j + 2) 1 + ∑ j ∈ Finset.range (2 * K),
        logFinrank_10 F (2 * j + 1) j ≤
      60 * (K : ℝ) ^ 2 * (1 + Real.log (Module.finrank ℚ F)) ^ 2 + 8 * K * lamBinEntropy (4 * K + 1) := by
  set l := 1 + Real.log (Module.finrank ℚ F) with starInProof_9
  have hl : 1 ≤ l := by
    have : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have := Real.log_nonneg this
    linarith
  have hmgImpl : 0 ≤ lamBinEntropy (4 * K + 1) := by
    unfold lamBinEntropy
    exact mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]))
  have one : ∀ j ∈ Finset.range (2 * K), logFinrank_10 F (j + 2) 1 + logFinrank_10 F (2 * j + 1) j ≤
      30 * K * l ^ 2 + 4 * lamBinEntropy (4 * K + 1) := fun j hj => by
    have hj := Finset.mem_range.1 hj
    have hJLeK : (j : ℝ) + 1 ≤ 2 * K := by exact_mod_cast hj
    have m1 := monotoneInProof_4 (show j + 2 ≤ 4 * K + 1 by omega)
    have prodEqMul := monotoneInProof_4 (show 2 * j + 1 ≤ 4 * K + 1 by omega)
    unfold logFinrank_10 logFinrank_6
    push_cast
    rw [← starInProof_9]
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have a1 := mul_le_mul_of_nonneg_left hJLeK (sq_nonneg l)
    have a2 : l ≤ l ^ 2 := by nlinarith
    have a3 := mul_le_mul_of_nonneg_left a2 (by linarith : (0 : ℝ) ≤ 6 * j + 6)
    have a4Impl := mul_le_mul_of_nonneg_left hJLeK (by positivity : (0 : ℝ) ≤ 6 * l ^ 2)
    nlinarith
  have := Finset.sum_le_card_nsmul _ _ _ one
  rw [← Finset.sum_add_distrib]
  refine this.trans ?_
  rw [Finset.card_range, nsmul_eq_mul]
  push_cast
  nlinarith

theorem addLeLog_17 (K : ℕ) : (K : ℝ) * lamBinEntropy (4 * K + 1) ≤ 20 * (K : ℝ) ^ 2 * Real.log (2 * K) := by
  rcases K.eq_zero_or_pos with rfl | hK
  · simp
  have h : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h₁ : Real.log (2 * (4 * K + 1)) ≤ 4 * Real.log (2 * K) := by
    have : (K : ℝ) ≤ K ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * K + 1)) ≤ Real.log ((2 * K) ^ 4) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = 4 * Real.log (2 * K) := by rw [Real.log_pow]; norm_num
  have h₂ : lamBinEntropy (4 * K + 1) ≤ 5 * K * (4 * Real.log (2 * K)) := by
    rw [lamBinEntropy, show ((4 * K + 1 : ℕ) : ℝ) = 4 * K + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  have := mul_le_mul_of_nonneg_left h₂ (by positivity : (0 : ℝ) ≤ K)
  nlinarith

theorem isCoprimeInProof_2 {F : Type} [Field F] [NumberField F] {s : 𝓞 F} {q m H : ℕ} {c : ℤ}
    (hq : q.Prime)
    (hH : H < q) (hc : c ≠ 0) (hCLeH : |c| ≤ H) (hcop : IsCoprime s ((q : 𝓞 F) ^ m))
    (hs : 2 * house (s : F) ≤ (q : ℝ) ^ m) : IsCoprime (s - c * ((q ^ m : ℕ) : 𝓞 F)) (q : 𝓞 F) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · have s0 : s = 0 := by
      by_contra h
      have := one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe s) (by simpa using h)
      norm_num at hs
      linarith
    have isRelPrimeBind : IsCoprime c (q : ℤ) := by
      have hab : c.natAbs ≤ H := by rw [Int.abs_eq_natAbs] at hCLeH; omega
      have hpos : 0 < c.natAbs := Int.natAbs_pos.2 hc
      have nd : ¬ q ∣ c.natAbs := fun h => by have := Nat.le_of_dvd hpos h; omega
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
      exact ((Nat.Prime.coprime_iff_not_dvd hq).2 nd).symm
    simpa [s0] using (isRelPrimeBind.neg_left.map (Int.castRingHom (𝓞 F)))
  · have h1 : IsCoprime s (q : 𝓞 F) := hcop.of_isCoprime_of_dvd_right (dvd_pow_self _ hm.ne')
    have e : s - c * ((q ^ m : ℕ) : 𝓞 F) = s + (q : 𝓞 F) * (-(c * (q : 𝓞 F) ^ (m - 1))) := by
      rw [show m = m - 1 + 1 by omega]
      push_cast
      rw [pow_succ]
      ring
    rw [e]
    exact h1.add_mul_left_left _

theorem subEqBot (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) {ι : Type} [Fintype ι] :
    A.B.grpOver ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (EvalIdentityCastNeZeroCondition.xEqY_6 EvalIdentityCastNeZeroCondition.subEqZero_3 (A.B.hGrpOverIdentity ℓ ⊥).1 bot_le
    (by rw [(A.B.hGrpOverIdentity ℓ ⊥).2, EvalIdentityCastNeZeroCondition.subEqZero_10, FiniteMassSubmoduleSystem.rank_bot])).symm

end ArithmeticAllDegreesFormCondition_65

open ArithmeticAllDegreesFormCondition_65 in
theorem cardCondition_21 : ArithmeticAllDegreesFormCondition_65 := by
  intro hclosedInProof midInProof_2 hDiv hVolumeBound cardCondition htraceInProof hRed A hA
  refine ⟨fun C s Q hs hQ => ⟨(cardCondition A C s Q hs hQ).1, (cardCondition A C s Q hs hQ).2.1⟩, ?_, fun C =>
      hRed A C⟩
  intro k R H N z C q m R' s y hy hyR mvPolynomialEval_43 hN hcop logMax_18
  set Q : ℕ := (q : ℕ) ^ m with hQEqAdd
  set n := (A.natDegreeNeEval_2 q).isUnitIffEval y
  have hQ : 0 < Q := pow_pos q.2.pos m
  have negYInProof : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQc : ((Q : ℕ) : ℝ) = ((q : ℕ) : ℝ) ^ m := by simp [hQEqAdd]
  have hn0Impl : (A.natDegreeNeEval_2 q).integralIdentity n = 0 := ((A.natDegreeNeEval_2 q).integralIdentityIdentity y y).2.1
  have hst : A.B.MatrixCondition_4 q n := hA.1.nu q y hy
  have listHeightLog := house_nonneg (s : A.F)
  have hs : ∀ v, s ≠ N v * Q := fun v e => by
    have h1 : house (s : A.F) = |((N v * Q : ℤ) : ℝ)| := by
      have c : (((N v : A.idealMvPowerSeries) * (Q : A.idealMvPowerSeries) : A.idealMvPowerSeries) : A.F) = ((N v * Q : ℤ) : A.F) := by simp
      rw [e, c, house_intCast, Int.cast_abs]
    have h2 : (1 : ℝ) ≤ |(N v : ℝ)| := by exact_mod_cast Int.one_le_abs (hN v)
    rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos negYInProof] at h1
    rw [← hQc] at logMax_18
    nlinarith
  have hIsCoprimeIdentity : IsCoprime s (Q : A.idealMvPowerSeries) := by simpa [hQEqAdd] using hcop
  have listHeightLog_2 : house (s : A.F) ≤ Q := by rw [hQc]; linarith
  have injectiveWord : ∀ e, A.B.toGaussianGeometry.IsStepGenerated (C.E.sections e) :=
      fun e => (C.E.submoduleSystem_2 (fun v => (C.E.fin v).2) e e).2
  obtain ⟨fin, lab, mean, steps, hFinLab⟩ := cardCondition A C s Q hs hQ
  obtain ⟨𝔓, x, hIdealMembership, hx, tor⟩ := htraceInProof A C s Q hA hs hQ hIsCoprimeIdentity
  have hEmbedding : q ∉ 𝔓 := fun hq => by
    obtain ⟨v, hvImpl⟩ := hIdealMembership q hq
    have hu : s - (N v : A.idealMvPowerSeries) * (Q : A.idealMvPowerSeries) ≠ 0 := sub_ne_zero.2 (hs v)
    refine normDivisibility_2 q.2 hu ?_ hvImpl
    exact isCoprimeInProof_2 q.2 mvPolynomialEval_43 (hN v) (C.le v) hcop logMax_18
  have hsum := hclosedInProof A q n (arithmeticAllDegreesForm_2 C s Q) (k * R) hn0Impl fin lab
  have hsecImpl := midInProof_2 A C.E q n hn0Impl
  have ev := fun j => hVolumeBound A q n s Q j (C.E.sections (j + 1)) 𝔓 hA hst hQ hIsCoprimeIdentity listHeightLog_2 (injectiveWord _) hEmbedding
  have natDegreeBound := fun j => hDiv A q n s Q j (C.E.sections j) hA hst hQ hIsCoprimeIdentity listHeightLog_2 (injectiveWord _)
  have step : ∀ j : ℕ, -degLog A q n ((arithmeticAllDegreesForm_2 C s Q).step (((k * R : ℕ) : ℝ) - j)) ≤
      degLog A q n (C.E.sections j) - degLog A q n (C.E.sections (j + 1)) -
      Real.log Q * (FiniteMassSubmoduleSystem.rank (C.E.sections j) - j * FiniteMassSubmoduleSystem.rank
          ((arithmeticAllDegreesForm_2 C s Q).step (((k * R : ℕ) : ℝ) - j))) -
      ∑ ℓ ∈ 𝔓, Real.log ℓ * (A.B.relGrpOver_4 ℓ (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1))
          (C.E.sections (j + 1))).toReal +
      (logFinrank_10 A.F (j + 2) 1 + logFinrank_10 A.F (2 * j + 1) j) := by
    intro j
    have e := ev j
    have d := natDegreeBound j
    obtain ⟨hk, hi⟩ := steps j
    dsimp only at e
    rw [hk, hi] at e
    linarith
  have A1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (2 * (k * R))) => step j
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum] at A1
  have addLeMultiplicative : ∑ j ∈ Finset.range (2 * (k * R)), degLog A q n (C.E.sections j) -
      ∑ j ∈ Finset.range (2 * (k * R)), degLog A q n (C.E.sections (j + 1)) =
      degLog A q n (C.E.sections 0) - degLog A q n (C.E.sections (2 * (k * R))) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_range_sub' _ _
  simp only [Finset.sum_sub_distrib] at hFinLab
  rw [← hsum, addLeMultiplicative, hFinLab] at A1
  have hCardLeR : C.E.sumR = k * R := by simp [BinaryForms.Data.sumR, C.range]
  rw [hCardLeR, C.diteEqLeftConstEq] at hsecImpl
  simp only [C.lab, Finset.sum_neg_distrib] at hsecImpl
  have gamEqZero_6 : degLog A q n (C.E.sections 0) ≤ 0 := by
    have d0 := A.dg.nonpos _ (injectiveWord 0)
    have b0Impl : A.B.grpOverPrimes q (C.E.sections 0) n = 0 := by
      rw [SubmoduleSystem.Sub.sIdentity_2 (C.E.sections 0) ⊥, NumberFieldPrimesPlaceDegData.grpOverPrimes, subEqBot, ClosedSubmoduleSystem.subEqZero_2 n.pt.2]
    unfold degLog
    rw [b0Impl, mul_zero, add_zero]
    exact d0
  have hsRange := logBound_9 A.F (k * R)
  have hMulIdentity_132 := addLeLog_17 (k * R)
  set f := arithmeticAllDegreesForm_2 C s Q with hf
  set t := Real.log (Q : ℝ) with ht
  set L := Real.log (2 * (H : ℝ)) with hLdef
  have hK : (((k * R : ℕ)) : ℝ) = k * R := by push_cast; ring
  rw [hK] at hsecImpl hsRange hMulIdentity_132
  have hSupportMonomialIdentity_3 : ∀ v, BinaryForms.IsIntegerStepWithin (z v) R := fun v => by
    have := C.E.int v
    rwa [C.lab, C.range] at this
  have hmf := rBound_5 lab
  have hnfImpl := rBound_2 lab
  rw [hK] at hmf hnfImpl
  have hL0Impl : 0 ≤ L := by
    have := Real.log_natCast_nonneg (2 * H)
    push_cast at this
    exact this
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hR0Impl : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hdel : ∀ v, |x v - t| ≤ (k + 1) * L := fun v => by
    have aevalInProof_81 : (1 : ℝ) ≤ |(N v : ℝ)| := by exact_mod_cast Int.one_le_abs (hN v)
    have hNsubH : |(N v : ℝ)| ≤ H := by exact_mod_cast C.le v
    have l2Impl : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    have h1 : (Q : ℝ) ≤ |((N v * Q : ℤ) : ℝ)| := by
      rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos negYInProof]
      exact le_mul_of_one_le_left negYInProof.le aevalInProof_81
    have h2 : |((N v * Q : ℤ) : ℝ)| ≤ H * Q := by
      rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos negYInProof]
      exact mul_le_mul_of_nonneg_right hNsubH negYInProof.le
    obtain ⟨lo, hi⟩ := logBound_309 (s := s) hQ h1 h2 (by rw [hQc]; exact logMax_18)
    have cast : s - ((N v * Q : ℤ) : A.idealMvPowerSeries) = s - (N v : A.idealMvPowerSeries) * (Q : A.idealMvPowerSeries) := by push_cast; ring
    rw [cast] at lo hi
    obtain ⟨x1, x2Impl⟩ := hx v
    have := mul_nonneg hk0Impl hL0Impl
    rw [abs_le]
    constructor <;> linarith
  have hM : ∀ v, |(k * R + f.firstMoment) * (R - (z v).firstMoment) - radius f.shiftByNegFirstMoment * radius (z v).shiftByNegFirstMoment| ≤
      5 * (k * R) * R :=
    fun v => by
    have a1 : |k * R + f.firstMoment| ≤ 2 * (k * R) :=
        (abs_add_le _ _).trans (by rw [abs_of_nonneg (by positivity)]; linarith)
    have a2 : |R - (z v).firstMoment| ≤ 2 * R :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg hR0Impl]; linarith [rBound_5 (hSupportMonomialIdentity_3 v)])
    have a3 := rBound_2 (hSupportMonomialIdentity_3 v)
    have p1 := mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
    have p2 := mul_le_mul hnfImpl a3 (valueNonneg _) (by positivity)
    have p3Impl := mul_nonneg (valueNonneg f.shiftByNegFirstMoment) (valueNonneg (z v).shiftByNegFirstMoment)
    rw [← abs_mul] at p1
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg p3Impl]
    linarith
  have key := sumBound_129 t ((k + 1) * L) (5 * (k * R) * R) x
    (fun v => (k * R + f.firstMoment) * (R - (z v).firstMoment) - radius f.shiftByNegFirstMoment * radius (z v).shiftByNegFirstMoment) hdel hM
  have aEqSum : ∑ v, ((k * R + f.firstMoment) * (R - (z v).firstMoment) - radius f.shiftByNegFirstMoment * radius (z v).shiftByNegFirstMoment) =
      (k * R + f.firstMoment) * (k * R - f.firstMoment) - radius f.shiftByNegFirstMoment * ∑ v, radius (z v).shiftByNegFirstMoment := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mean]
  rw [aEqSum] at key
  have sqrtLog_7 := L2Filtration.powIdentity_3 (L := A.M.Sub Unit) A.eNNRealLeMetric f
  have alg : -t * (radius f ^ 2 - (k * R) ^ 2) - t * ((k * R + f.firstMoment) * (k * R - f.firstMoment) -
      radius f.shiftByNegFirstMoment * ∑ v, radius (z v).shiftByNegFirstMoment) = t * (radius f.shiftByNegFirstMoment * (∑ v, radius (z v).shiftByNegFirstMoment - radius f.shiftByNegFirstMoment)) := by
    rw [show radius f ^ 2 = radius f.shiftByNegFirstMoment ^ 2 + f.firstMoment ^ 2 by linarith]
    ring
  have hLogLePow_12 : t = m * Real.log (q : ℕ) := by rw [ht, hQc, Real.log_pow]
  have hk2Impl : (k : ℝ) ^ 2 ≤ k ^ 3 := by
    rcases k.eq_zero_or_pos with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      exact pow_le_pow_right₀ this (by norm_num)
  have hmid : (k : ℝ) * ((k + 1) * L * (5 * (k * R) * R)) ≤ 10 * (k ^ 3 * R ^ 2 * L) := by
    have := mul_nonneg (sub_nonneg.2 hk2Impl) (mul_nonneg (sq_nonneg (R : ℝ)) hL0Impl)
    have e : (k : ℝ) * ((k + 1) * L * (5 * (k * R) * R)) =
        5 * (k ^ 3 * R ^ 2 * L) + 5 * (k ^ 2 * R ^ 2 * L) := by ring
    linarith
  have hLogEqBy_115 : 0 ≤ Real.log (2 * k * R) := by
    have := Real.log_natCast_nonneg (2 * k * R)
    push_cast at this
    exact this
  have hHK : ((k : ℝ) * R) ^ 2 * Real.log (2 * H * (k * R)) ≤ k ^ 3 * R ^ 2 * L +
      ((k : ℝ) * R) ^ 2 * Real.log (2 * k * R) := by
    rcases Nat.eq_zero_or_pos (k * R) with h0 | h1
    · have : (k : ℝ) * R = 0 := by exact_mod_cast h0
      have h3 := mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 3 * R ^ 2) hL0Impl
      rw [this]
      linarith
    · have hk1Impl : 1 ≤ k := Nat.pos_of_ne_zero fun e => by simp [e] at h1
      have hH : (1 : ℝ) ≤ H := by
        have h3 : (1 : ℤ) ≤ H := (Int.one_le_abs (hN ⟨0, hk1Impl⟩)).trans (C.le ⟨0, hk1Impl⟩)
        exact_mod_cast h3
      have hKr : (1 : ℝ) ≤ k * R := by exact_mod_cast h1
      have e : Real.log (2 * H * (k * R)) = L + Real.log (k   * R) := by
        rw [hLdef, Real.log_mul (by positivity) (by positivity)]
      have e2 : Real.log ((k : ℝ) * R) ≤ Real.log (2 * k *    R) :=
          Real.log_le_log (by positivity) (by linarith)
      have := mul_le_mul_of_nonneg_left hk2Impl (mul_nonneg (sq_nonneg (R : ℝ)) hL0Impl)
      rw [e]
      have := mul_le_mul_of_nonneg_left e2 (sq_nonneg ((k     : ℝ) * R))
      linarith
  have hErrBound : 0 ≤ logInProof_7 2000 k R H := by unfold logInProof_7; positivity
  have hAddEqLeMulOfOneLeLeft : logInProof_7 2000 k R H ≤ (k + 1) * logInProof_7 2000 k R H :=
      le_mul_of_one_le_left hErrBound (by linarith)
  have toIntegerInProof : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * L := by positivity
  have hsq : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * k * R) := by positivity
  have hdl : 0 ≤ ((k : ℝ) * R) ^ 2 * logFinrank_5 A.F := by unfold logFinrank_5; positivity
  have hLogIdentity_88 : logInProof_7 2000 k R H = 2000 * ((k : ℝ) ^ 3 * R ^ 2 * L) + 2000 *
      (((k : ℝ) * R) ^ 2 * Real.log (2 * k * R)) := by
    unfold logInProof_7; ring
  have hPowEqLog_4 : ((k : ℝ) * R) ^ 2 * logFinrank_5 A.F =
      100 * ((k : ℝ) ^ 2 * R ^ 2 * (1 + Real.log (Module.finrank ℚ A.F)) ^ 2) := by
    unfold logFinrank_5; ring
  rw [show (2 : ℝ) * (k * R) = 2 * k * R by ring] at hMulIdentity_132
  rw [← hLogLePow_12]
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
