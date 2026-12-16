import P.NumberFieldAbc.DenominatorBounds.ArithmeticAllDegreesFormCondition
import P.NumberFieldAbc.DenominatorBounds.FractionalIdeal2

noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps
open NumberField Module Arithmetic.modularFormCard Arithmetic.AdditivePointCondition_2 Arithmetic.AdditivePointCondition_2.PlaceSubmoduleCondition
open scoped nonZeroDivisors

namespace ArithmeticAllDegreesFormCondition_61

variable {F : Type} {ζ : Type} [Fintype ζ]

def integralIdentityCoeffIdentity (f : F → ℝ) (z : ζ → F) : ℝ := ∏ i, max (f (z i)) 1

omit [Fintype ζ] in
theorem oneLeMax_3 (s : Finset ζ) (f : F → ℝ) (z : ζ → F) : 1 ≤ ∏ i ∈ s, max (f (z i)) 1 := by
  exact Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
      (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb)
    le_rfl fun _ _ => le_max_right _ _

theorem oneBound_179 (f : F → ℝ) (z : ζ → F) : 1 ≤ integralIdentityCoeffIdentity f z := oneLeMax_3 _ f z

theorem valuePos_132 (f : F → ℝ) (z : ζ → F) : 0 < integralIdentityCoeffIdentity f z := one_pos.trans_le (oneBound_179 f z)

theorem mulProdEraseMemUnivLe (f : F → ℝ) (z : ζ → F) (i : ζ) : f (z i) ≤ integralIdentityCoeffIdentity f z := by
  classical
  rw [integralIdentityCoeffIdentity, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  calc f (z i) ≤ max (f (z i)) 1 := le_max_left _ _
    _ ≤ max (f (z i)) 1 * ∏ j ∈ Finset.univ.erase i, max (f (z j)) 1 :=
      le_mul_of_one_le_right (zero_le_one.trans (le_max_right _ _)) (oneLeMax_3 _ f z)

theorem oneIdentity_188 {f : F → ℝ} {z : ζ → F} (h : ∀ i, f (z i) ≤ 1) : integralIdentityCoeffIdentity f z = 1 :=
  Finset.prod_eq_one fun i _ => max_eq_right (h i)

theorem logIdentity_124 (f : F → ℝ) (z : ζ → F) : Real.log (integralIdentityCoeffIdentity f z) = ∑ i,
    Real.log (max (f (z i)) 1) :=
  Real.log_prod fun _ _ => (one_pos.trans_le (le_max_right _ _)).ne'

theorem posLogEqLog_3 {y : ℝ} (hy : 0 ≤ y) : y.posLog = Real.log (max y 1) := by
  rcases le_or_gt y 1 with h | h
  · rw [max_eq_right h, Real.log_one, Real.posLog_apply, max_eq_left (Real.log_nonpos hy h)]
  · rw [max_eq_left h.le, Real.posLog_apply, max_eq_right (Real.log_nonneg h.le)]

variable [Field F] [NumberField F]

def kindInProof (z : ζ → F) (v : FinitePlace F) : ℕ :=
  ∑ i, (-FractionalIdeal.count F v.maximalIdeal (FractionalIdeal.spanSingleton (𝓞 F)⁰ (z i))).toNat

theorem toNatEqMax_2 {N : ℝ} (hN : 1 < N) (k : ℤ) : N ^ k.toNat = max (N ^ k) 1 := by
  rcases le_or_gt 0 k with hk | hk
  · rw [← zpow_natCast, Int.toNat_of_nonneg hk, max_eq_left (one_le_zpow₀ hN.le hk)]
  · rw [Int.toNat_of_nonpos hk.le, pow_zero, max_eq_right (zpow_lt_one_of_neg₀ hN hk).le]

theorem powIdentity_335 (z : ζ → F) (v : FinitePlace F) :
    idealAbsNorm_6 v ^ kindInProof z v = integralIdentityCoeffIdentity v z := by
  rw [kindInProof, ← Finset.prod_pow_eq_pow_sum, integralIdentityCoeffIdentity]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hz : z i = 0
  · simp [hz, FractionalIdeal.spanSingleton_zero, FractionalIdeal.count_zero]
  · rw [toNatEqMax_2 (NumberFieldFinitePlaceCondition_18.oneStrictBound_16 v), ← NumberFieldFinitePlaceCondition_18.idealIdentity_11 v hz]

theorem valueEqZero_600 {z : ζ → F} {v : FinitePlace F} (h : integralIdentityCoeffIdentity v z = 1) :
    kindInProof z v = 0 := by
  by_contra hNeInProof
  have := one_lt_pow₀ (NumberFieldFinitePlaceCondition_18.oneStrictBound_16 v) hNeInProof
  rw [powIdentity_335, h] at this
  exact lt_irrefl _ this

theorem valuationDistinct_4 (z : ζ → F) : ∃ T : Finset (FinitePlace F), ∀ v ∉ T, ∀ i, v (z i) ≤ 1 := by
  have hfin : ∀ i, {v : FinitePlace F | 1 < v (z i)}.Finite := by
    intro i
    by_cases hz : z i = 0
    · refine Set.finite_empty.subset fun v hvImpl => ?_
      simp only [Set.mem_ofPred_eq, hz, map_zero] at hvImpl
      linarith
    · exact (FinitePlace.hasFiniteMulSupport hz).subset fun v hvImpl => ne_of_gt hvImpl
  refine ⟨(Set.finite_iUnion hfin).toFinset, fun v hvImpl i => ?_⟩
  by_contra h
  exact hvImpl ((Set.finite_iUnion hfin).mem_toFinset.2 (Set.mem_iUnion.2 ⟨i, lt_of_not_ge h⟩))

theorem normEqLog {x : F} (h : ∀ v : FinitePlace F, v x ≤ 1) : ∃ y : 𝓞 F, (y : F) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp⟩
  have hmem : x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [NumberFieldFinitePlaceCondition_18.heightOneSpectrumIff one_ne_zero hx]
    intro v
    rw [FractionalIdeal.count_one]
    have hvImpl := h (FinitePlace.mk v)
    rw [NumberFieldFinitePlaceCondition_18.idealIdentity_11 _ hx, FinitePlace.maximalIdeal_mk] at hvImpl
    by_contra hlt
    have := one_lt_zpow₀ (NumberFieldFinitePlaceCondition_18.oneStrictBound_16 (FinitePlace.mk v))
        (neg_pos.2 (not_le.1 hlt))
    linarith
  obtain ⟨y, hy⟩ := (FractionalIdeal.mem_one_iff _).1 hmem
  exact ⟨y, hy⟩

theorem normLeHeight {x : F} {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem logBound_127 {x : 𝓞 F} {ν : ℝ} (hν : 0 ≤ ν) (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp ν) :
    varLocalHeight x ≤ ν := by
  rw [varLocalHeight, ← Real.log_exp ν]
  exact Real.log_le_log (lt_max_of_lt_left one_pos)
      (max_le (Real.one_le_exp hν) (normLeHeight (Real.exp_pos ν).le h))

theorem existsNumberFieldValuationIdentity {I : FractionalIdeal (𝓞 F)⁰ F} {z : ζ → F}
    (hI : ∀ a ∈ I, ∀ v : FinitePlace F, v a * integralIdentityCoeffIdentity v z ≤ 1) {u : F} (hu : u ∈ I)
    (hu0 : u ≠ 0) {ν : ℝ}
    (hν : 0 ≤ ν) (hw : ∀ w : InfinitePlace F, w u * integralIdentityCoeffIdentity w z ≤ Real.exp ν) :
    ∃ (n : 𝓞 F) (m : ζ → 𝓞 F), n ≠ 0 ∧ (n : F) = u ∧ varLocalHeight n ≤ ν ∧ ∀ i, (m i : F) = n * z i ∧
        varLocalHeight (m i) ≤ ν := by
  have hfin : ∀ v : FinitePlace F, v u ≤ 1 := fun v =>
    (le_mul_of_one_le_right (by positivity) (oneBound_179 v z)).trans (hI u hu v)
  obtain ⟨n, hn⟩ := normEqLog hfin
  have hfin' : ∀ i, ∀ v : FinitePlace F, v (u * z i) ≤ 1 := fun i v => by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left (mulProdEraseMemUnivLe v z i) (by positivity)).trans (hI u hu v)
  choose m hm using fun i => normEqLog (hfin' i)
  refine ⟨n, m, ?_, hn, logBound_127 hν fun w => ?_, fun i => ⟨by rw [hm, hn], logBound_127 hν fun w => ?_⟩⟩
  · rintro rfl
    exact hu0 (by simp [← hn])
  · rw [hn]
    exact (le_mul_of_one_le_right (by positivity) (oneBound_179 w z)).trans (hw w)
  · rw [hm, map_mul]
    exact (mul_le_mul_of_nonneg_left (mulProdEraseMemUnivLe w z i) (by positivity)).trans (hw w)

theorem uNeIdeal (hB : NumberFieldFractionalIdealCondition) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (L : InfinitePlace F → ℝ)
    (h : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤
        Real.exp (∑ w, (w.mult : ℝ) * L w)) :
    ∃ u ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ w : InfinitePlace F,
      finrankExp F * Real.exp (L w) ≤ w u ∧ w u ≤ 3 * finrankExp F * Real.exp (L w) := by
  refine hB F I (fun w => Real.exp (L w)) (Units.ne_zero I) (fun w => Real.exp_pos _) ?_
  rw [Real.exp_sum] at h
  simpa only [← Real.exp_nat_mul] using h

theorem uNeZero_2 {u : F} {N : InfinitePlace F → ℝ} (hN : ∀ w, 0 < N w)
    (h : ∀ w : InfinitePlace F, N w ≤ w u) :
    u ≠ 0 := by
  rintro rfl
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have := h w
  rw [map_zero] at this
  linarith [hN w]

theorem infinitePlaceEqFinrank_9 (z : ζ → F) (c : ℝ) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * (c - Real.log (integralIdentityCoeffIdentity w z)) =
      finrank ℚ F * c - ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (integralIdentityCoeffIdentity w z) := by
  have hmult : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  rw [← hmult, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring

omit [NumberField F] in
theorem mulLeExp_8 {z : ζ → F} {w : InfinitePlace F} {x c ν M : ℝ} (hM : 0 < M)
    (hx : x ≤ M * Real.exp (c - Real.log (integralIdentityCoeffIdentity w z))) (hc : c ≤ ν - Real.log M) : x * integralIdentityCoeffIdentity w z ≤
        Real.exp ν := by
  have he := valuePos_132 w z
  calc x * integralIdentityCoeffIdentity w z ≤ M * Real.exp (c - Real.log (integralIdentityCoeffIdentity w z)) * integralIdentityCoeffIdentity w z :=
        mul_le_mul_of_nonneg_right hx he.le
    _ = Real.exp (Real.log M + c) := by
        rw [Real.exp_sub, Real.exp_log he, Real.exp_add, Real.exp_log hM]
        field_simp
    _ ≤ Real.exp ν := Real.exp_le_exp.2 (by linarith)

theorem valueNonneg_11 : 0 ≤ cfInProof F := by
  rw [cfInProof]
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast this

theorem logBound_241 : Real.log 6 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith

theorem valuePos_38 : 0 < finrankExp F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [finrankExp]
  positivity

theorem logLeMul_13 : Real.log (3 * finrankExp F) ≤ 2 * cfInProof_2 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hl := Real.log_nonneg hd
  have hr := valueNonneg_11 (F := F)
  have hd0Impl : (finrank ℚ F : ℝ) ≠ 0 := by linarith
  have : Real.log (3 * finrankExp F) = Real.log 6 + 2 * Real.log
      (finrank ℚ F) + cfInProof F := by
    rw [finrankExp, show (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (cfInProof F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (cfInProof F) by ring,
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul (by norm_num) (pow_ne_zero 2 hd0Impl),
      Real.log_pow, Real.log_exp]
    push_cast
    ring
  rw [this, cfInProof_2]
  nlinarith [logBound_241, mul_nonneg hl hr]

end ArithmeticAllDegreesFormCondition_61

open ArithmeticAllDegreesFormCondition_61 in
theorem valuationDistinctOneIdentity : ArithmeticAllDegreesFormCondition_61 := by
  intro hB F _ _ ζ _ z ν hν
  classical
  obtain ⟨T, hT⟩ := valuationDistinct_4 z
  have hexc : ∀ v ∉ T, integralIdentityCoeffIdentity (⇑v) z = 1 := fun v hvImpl => oneIdentity_188 (hT v hvImpl)
  have hsupp : (Function.support fun v : FinitePlace F => (kindInProof z v : ℤ)).Finite := by
    refine T.finite_toSet.subset fun v hvImpl => ?_
    by_contra h
    exact hvImpl (by simp [valueEqZero_600 (hexc v h)])
  obtain ⟨I, hIdealIff, hKindHsupp⟩ := hcountFractionalIdeal F (fun v => (kindInProof z v : ℤ)) hsupp
  have hmem : ∀ a ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ v : FinitePlace F, v a * integralIdentityCoeffIdentity v z ≤ 1 := by
    intro a ha v
    have h : v a ≤ idealAbsNorm_6 v ^ (-(kindInProof z v : ℤ)) := (hIdealIff a).1 ha v
    rw [zpow_neg, zpow_natCast, powIdentity_335] at h
    calc v a * integralIdentityCoeffIdentity v z ≤ (integralIdentityCoeffIdentity v z)⁻¹ * integralIdentityCoeffIdentity v z :=
          mul_le_mul_of_nonneg_right h (valuePos_132 _ _).le
      _ = 1 := inv_mul_cancel₀ (valuePos_132 _ _).ne'
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) :
      ℝ) := ⟨_, rfl⟩
  have hA0Impl : 0 < A := by rw [hA, hKindHsupp]; exact Real.exp_pos _
  have hLogLeAdd_3 : Real.log A = ∑ v ∈ T, Real.log (integralIdentityCoeffIdentity v z) := by
    rw [hA, hKindHsupp, Real.log_exp, finsum_eq_sum_of_support_subset _ (s := T) ?_]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Int.cast_natCast, ← Real.log_pow, powIdentity_335]
    · intro v hvImpl
      by_contra h
      exact hvImpl (by simp [valueEqZero_600 (hexc v h)])
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (integralIdentityCoeffIdentity w z) :=
      ⟨_, rfl⟩
  have carrierInProof_15 : ∑ i, Height.logHeight₁ (z i) = P + Real.log A := by
    rw [hLogLeAdd_3, hP]
    have hfin : ∀ i, ∑ᶠ v : FinitePlace F, (v (z i)).posLog = ∑ v ∈ T,
        Real.log (max (v (z i)) 1) := by
      intro i
      rw [finsum_eq_sum_of_support_subset _ (s := T) ?_]
      · exact Finset.sum_congr rfl fun v _ => posLogEqLog_3 (by positivity)
      · intro v hvImpl
        by_contra h
        exact hvImpl (by
          show (v (z i)).posLog = 0
          rw [posLogEqLog_3 (by positivity), max_eq_right (hT v h i), Real.log_one])
    have hinf : ∀ i, ∑ w : InfinitePlace F, (w.mult : ℝ) * (w (z i)).posLog =
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (z i)) 1) := fun i =>
      Finset.sum_congr rfl fun w _ => by rw [posLogEqLog_3 (by positivity)]
    simp only [logHeight₁_eq, hinf, hfin, Finset.sum_add_distrib, logIdentity_124, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_comm
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ0 : 0 < finrankExp F := valuePos_38
  have h3μ : 0 < 3 * finrankExp F := by positivity
  have hcov := logLeMul_13 (F := F)
  have absoluteValueInProof_13 : P + Real.log A ≤ finrank ℚ F * (ν - Real.log (3 * finrankExp F)) := by
    rw [← carrierInProof_15]
    have hsum : ∑ i, AbcStatement.ht (z i) = (∑ i, Height.logHeight₁ (z i)) / finrank ℚ F := by
      simp only [AbcStatement.ht, Finset.sum_div]
    rw [hsum] at hν
    have h2 : (∑ i, Height.logHeight₁ (z i)) / finrank ℚ F ≤ ν - Real.log (3 * finrankExp F) := by
      linarith
    rwa [div_le_iff₀ hd, mul_comm] at h2
  have realInProof_32 : 0 ≤ ν := by
    have hfe : 0 ≤ cfInProof_2 F := by
      have hl := Real.log_nonneg (show (1 : ℝ) ≤
          finrank ℚ F by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))
      rw [cfInProof_2]
      linarith [valueNonneg_11 (F := F)]
    have hFinrankIdentity : 0 ≤ ∑ i, AbcStatement.ht (z i) :=
      Finset.sum_nonneg fun i _ => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ, c = (Real.log A + P) / finrank ℚ F := ⟨_, rfl⟩
  have hLogEqDivLeIff_2 : c₀ ≤ ν - Real.log (3 * finrankExp F) := by rw [hc₀, div_le_iff₀ hd]; linarith
  have hInfinitePlaceEqLog : ∑ w : InfinitePlace F, (w.mult : ℝ) * (c₀ - Real.log (integralIdentityCoeffIdentity w z)) = Real.log A := by
    rw [infinitePlaceEqFinrank_9, ← hP, hc₀, mul_div_cancel₀ _ hd.ne', add_sub_cancel_right]
  obtain ⟨u₀, hLogInProof_12, minimalPeriodInProof⟩ := uNeIdeal hB I (fun w => c₀ - Real.log (integralIdentityCoeffIdentity w z))
    (by rw [← hA, hInfinitePlaceEqLog, Real.exp_log hA0Impl])
  have hMulPosDistinct_2 : u₀ ≠ 0 := uNeZero_2 (fun w => mul_pos hμ0 (Real.exp_pos _)) fun w => (minimalPeriodInProof w).1
  obtain ⟨n₀, m₀, hFractionalIdeal_6, hn₀, hl₀, hm₀⟩ := existsNumberFieldValuationIdentity hmem hLogInProof_12 hMulPosDistinct_2 realInProof_32 fun w =>
    mulLeExp_8 h3μ (minimalPeriodInProof w).2 hLogEqDivLeIff_2
  obtain ⟨u₁, hLogFinrankExp, hu₁⟩ := uNeIdeal hB I
      (fun w => ν - Real.log (3 * finrankExp F) - Real.log (integralIdentityCoeffIdentity w z))
    (by
      rw [← hA, infinitePlaceEqFinrank_9, ← hP, ← Real.exp_log hA0Impl]
      exact Real.exp_le_exp.2 (by linarith))
  have hMulPosDistinct : u₁ ≠ 0 := uNeZero_2 (fun w => mul_pos hμ0 (Real.exp_pos _)) fun w => (hu₁ w).1
  obtain ⟨n₁, m₁, hAddValuation, hn₁, hl₁, hm₁⟩ := existsNumberFieldValuationIdentity hmem hLogFinrankExp hMulPosDistinct realInProof_32 fun w =>
    mulLeExp_8 h3μ (hu₁ w).2 le_rfl
  refine ⟨fun s => bif s then n₁ else n₀, fun s => bif s then m₁ else m₀, ?_, ?_, ?_⟩
  · intro s
    cases s
    · exact ⟨hFractionalIdeal_6, hl₀, hm₀⟩
    · exact ⟨hAddValuation, hl₁, hm₁⟩
  · intro v hvImpl
    show ν - 2 ≤ Real.log (v (n₁ : F))
    rw [hn₁]
    have h := (hu₁ v).1
    rw [oneIdentity_188 hvImpl, Real.log_one, sub_zero] at h
    have hpos : 0 < finrankExp F * Real.exp (ν - Real.log (3 * finrankExp F)) :=
        mul_pos hμ0 (Real.exp_pos _)
    have differentiableOnEqExp := Real.log_le_log hpos h
    rw [Real.log_mul hμ0.ne' (Real.exp_pos _).ne', Real.log_exp,
        Real.log_mul (by norm_num) hμ0.ne'] at differentiableOnEqExp
    have h3 : Real.log 3 ≤ 2 := (Real.log_le_log (by norm_num) (by norm_num : (3 : ℝ) ≤ 6)).trans
        logBound_241
    linarith
  · intro S hS
    show ∑ v ∈ S, -Real.log (v (n₀ : F)) ≤ _
    rw [hn₀]
    have hpos : ∀ v : FinitePlace F, 0 < v u₀ := fun v => FinitePlace.pos_iff.mpr hMulPosDistinct_2
    obtain ⟨U, hU⟩ : ∃ U : Finset (FinitePlace F), U =
        T ∪ S ∪ (FinitePlace.hasFiniteMulSupport hMulPosDistinct_2).toFinset :=
      ⟨_, rfl⟩
    have hSU : S ⊆ U := by rw [hU]; intro v hvImpl; simp [hvImpl]
    have hTU : T ⊆ U := by rw [hU]; intro v hvImpl; simp [hvImpl]
    have hprodImpl : ∑ v ∈ U, Real.log (v u₀) = -∑ w : InfinitePlace F,
        (w.mult : ℝ) * Real.log (w u₀) := by
      have h := prod_abs_eq_one hMulPosDistinct_2
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := U) fun v hvImpl => by
        rw [hU]; exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hvImpl)] at h
      have hl := congrArg Real.log h
      rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ =>
          pow_ne_zero _ (InfinitePlace.pos_iff.mpr hMulPosDistinct_2).ne')
              (Finset.prod_ne_zero_iff.2 fun v _ => (hpos v).ne'),
        Real.log_prod fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hMulPosDistinct_2).ne',
        Real.log_prod fun v _ => (hpos v).ne'] at hl
      simp only [Real.log_pow] at hl
      linarith
    have hexcU : ∑ v ∈ U, Real.log (integralIdentityCoeffIdentity v z) = Real.log A := by
      rw [hLogLeAdd_3]
      refine (Finset.sum_subset hTU fun v _ hvImpl => ?_).symm
      rw [hexc v hvImpl, Real.log_one]
    have hinf : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w u₀) ≤
        finrank ℚ F * Real.log (3 * finrankExp F) + Real.log A := by
      calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w u₀)
          ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) *
              ((Real.log (3 * finrankExp F) + c₀) - Real.log (integralIdentityCoeffIdentity w z)) := by
            refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have h := (minimalPeriodInProof w).2
            have := Real.log_le_log (InfinitePlace.pos_iff.mpr hMulPosDistinct_2) h
            rw [Real.log_mul h3μ.ne' (Real.exp_pos _).ne', Real.log_exp] at this
            linarith
        _ = finrank ℚ F * Real.log (3 * finrankExp F) + Real.log A := by
            rw [infinitePlaceEqFinrank_9, ← hP, hc₀, mul_add, mul_div_cancel₀ _ hd.ne']
            ring
    calc ∑ v ∈ S, -Real.log (v u₀) = ∑ v ∈ S, -Real.log (v u₀ * integralIdentityCoeffIdentity v z) := by
          refine Finset.sum_congr rfl fun v hvImpl => ?_
          rw [oneIdentity_188 (hS v hvImpl), mul_one]
      _ ≤ ∑ v ∈ U, -Real.log (v u₀ * integralIdentityCoeffIdentity v z) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hSU fun v _ _ => ?_
          exact neg_nonneg.2 (Real.log_nonpos (mul_pos (hpos v) (valuePos_132 _ _)).le
              (hmem u₀ hLogInProof_12 v))
      _ = -∑ v ∈ U, Real.log (v u₀) - ∑ v ∈ U, Real.log (integralIdentityCoeffIdentity v z) := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Real.log_mul (hpos v).ne' (valuePos_132 _ _).ne']
          ring
      _ ≤ finrank ℚ F * (2 * cfInProof_2 F) := by
          rw [hprodImpl, hexcU, neg_neg]
          nlinarith [mul_le_mul_of_nonneg_left hcov hd.le]

end Arithmetic.AllDegreesForm.UniformVojtaSteps
