module
public import P.DiophantineApplications.BoundedHeightCurvePoints.BirationalData
public import P.DiophantineApplications.BoundedHeightCurvePoints.NatDegreeLtOfLeOfLt

@[expose] public section

noncomputable section

namespace Corollaries.IntegralPointsOnCurves.AlgOfSizeQuotOfSizeCondition

open NumberField Height Real Module Polynomial Arithmetic.V.EffectiveForm Arithmetic.SuperellipticCurves Corollaries.Curves

namespace NumberFieldMonicCondition

def subalgebraMetric {k : Type} [Field k] (A : k[X][X]) (B : k[X]) (z : ℚ × ℚ) : k :=
  A.evalEval (z.1 : k) (z.2 : k) / B.eval (z.1 : k)

variable {F : Type} [Field F] [NumberField F]

theorem logHeightLeTotalWeight_2 (q : ℚ) : logHeight₁ (q : F) ≤ 2 * finrank ℚ F * logHeight₁ q := by
  have hR : (1 : ℝ) ≤ (max q.num.natAbs q.den : ℕ) := by exact_mod_cast le_max_of_le_right q.den_pos
  have hnum : logHeight₁ (q.num : F) ≤ finrank ℚ F * log (max q.num.natAbs q.den : ℕ) := by
    refine Arithmetic.MvPolynomialIsHomogeneousCondition_7.ArithmeticCondition_138.logHeightLeFinrank_6 q.num hR ?_
    have h1 : |(q.num : ℝ)| = (q.num.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h1]
    exact_mod_cast le_max_left _ _
  have hden : logHeight₁ (q.den : F) ≤ finrank ℚ F * log (max q.num.natAbs q.den : ℕ) := by
    refine (Arithmetic.MvPolynomialIsHomogeneousCondition_7.ArithmeticCondition_138.heightLeFinrank_2 (F := F) q.den).trans ?_
    gcongr
    exact_mod_cast le_max_right _ _
  rw [Rat.cast_def, div_eq_mul_inv, Rat.logHeight₁_eq_log_max]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_inv]
  linarith

theorem logHeightGt_2 {d n : ℕ} {J J' : ℝ} {A : F[X][X]} {B : F[X]}
    (h : ArithmeticAbelianHeightsCondition_14 (fun c : F => logHeight₁ c ≤ J) d n A B) (hJImpl : J ≤ J') :
    ArithmeticAbelianHeightsCondition_14 (fun c : F => logHeight₁ c ≤ J') d n A B :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i j => (h.2.2.2.2.1 i j).trans hJImpl, fun j => (h.2.2.2.2.2 j).trans hJImpl⟩

variable {n : ℕ} {J : ℝ} {P : ℚ[X][X]} {T : Finset (ℚ × ℚ)}

open scoped Classical in
theorem filterLeMul {k : Type} [Field k] [CharZero k] (common : CharZeroMonicCondition) (hP : P.Monic)
    (hirr : Irreducible P) (hdegImpl : DegreeLe P n) (hT : CountConditionCondition P J T) {H : k[X][X]} (hH : H ≠ 0)
    (hlt : H.natDegree < P.natDegree) (hc : ∀ i, (H.coeff i).natDegree ≤ n) :
    (T.filter fun z : ℚ × ℚ => H.evalEval (z.1 : k) (z.2 : k) = 0).card ≤ 16 * n ^ 3 := by
  have h := common k n P H hP hirr hdegImpl hH hlt hc
  have hsub : ((T.filter fun z : ℚ × ℚ => H.evalEval (z.1 : k) (z.2 : k) = 0 : Finset _) : Set (ℚ × ℚ)) ⊆
      {z : ℚ × ℚ | P.evalEval z.1 z.2 = 0 ∧ H.evalEval (z.1 : k) (z.2 : k) = 0} := by
    intro z hz
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hz ⊢
    exact ⟨(hT z hz.1).2.2, hz.2⟩
  have := (Set.encard_le_encard hsub).trans h
  rw [Set.encard_coe_eq_coe_finsetCard] at this
  exact_mod_cast this

theorem filterLePow_4 (common : CharZeroMonicCondition) (hP : P.Monic) (hirr : Irreducible P) (hdegImpl : DegreeLe P n)
    (hT : CountConditionCondition P J T) (hpos : 0 < P.natDegree) (c : ℚ) :
    (T.filter fun z => z.1 = c).card ≤ 16 * n ^ 3 := by
  have hn : 1 ≤ n := hpos.trans_le hdegImpl.1
  refine le_trans (Finset.card_le_card ?_) (filterLeMul (k := ℚ) common hP hirr hdegImpl hT
    (H := C (X - C c)) (C_ne_zero.mpr (X_sub_C_ne_zero _)) (by rw [natDegree_C]; exact hpos) ?_)
  · intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    refine ⟨hz.1, ?_⟩
    rw [evalEval_C]
    simp [hz.2]
  · intro i
    rw [coeff_C]
    split_ifs
    · rw [natDegree_X_sub_C]; exact hn
    · simp

open scoped Classical in
theorem filterLePow_3 (common : CharZeroMonicCondition) (hP : P.Monic) (hirr : Irreducible P) (hdegImpl : DegreeLe P n)
    (hT : CountConditionCondition P J T) {S : F → Prop} {A : F[X][X]} {B : F[X]} (hAB : ArithmeticAbelianHeightsCondition_14 S P.natDegree n A B)
    (hnc : ∀ c, A ≠ C (C c * B)) {s : Finset (ℚ × ℚ)} (hs : s ⊆ T)
    (hB : ∀ z ∈ s, B.eval (z.1 : F) ≠ 0) (c : F) :
    (s.filter fun z => subalgebraMetric A B z = c).card ≤ 16 * n ^ 3 := by
  obtain ⟨gam_3, hasCompactSupportInProof_5, -, hBd, -, -⟩ := hAB
  refine le_trans (Finset.card_le_card ?_) (filterLeMul common hP hirr hdegImpl hT
    (H := A - C (C c * B)) (sub_ne_zero.mpr (hnc c)) ?_ ?_)
  · intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    refine ⟨hs hz.1, ?_⟩
    have h := hz.2
    rw [subalgebraMetric, div_eq_iff (hB z hz.1)] at h
    rw [evalEval_sub, evalEval_C, h]
    simp
  · refine (natDegree_sub_le _ _).trans_lt ?_
    rw [natDegree_C]
    exact max_lt gam_3 (by omega)
  · intro i
    rw [coeff_sub, coeff_C]
    refine (natDegree_sub_le _ _).trans (max_le (hasCompactSupportInProof_5 i) ?_)
    split_ifs
    · exact (natDegree_C_mul_le c B).trans hBd
    · simp

end NumberFieldMonicCondition

open NumberFieldMonicCondition in
theorem natDegreeLtOfLeOfLt (common : CharZeroMonicCondition) (meet : NumberFieldAevalIdentityCondition) (G G' : ℕ → ℕ) (hG : Lift G G')
    (line : NumberFieldLogHeightCondition_10 G) : NumberFieldMonicCondition G' := by
  classical
  intro n J P T F _ _ hJImpl hP hirr hdegImpl hT hF hD
  obtain ⟨A, A', B, e, E, hA, -, hnc, he, triMapIntCastEq, hE, zeroRe⟩ := hD
  have hpos : 0 < P.natDegree := lt_of_le_of_lt (Nat.zero_le _) hA.1
  have hfin : (finrank ℚ F : ℝ) ≤ n := by exact_mod_cast hF.1
  have hJ0Impl : (0 : ℝ) ≤ J := by linarith
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hLogIdentity_3 : log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hFinrankEqBy_8 : (finrank ℚ F : ℝ) * log 2 ≤ n := by
    simpa using mul_le_mul hfin hLogIdentity_3 (log_nonneg (by norm_num)) hn
  have hq : ∀ q : ℚ, logHeight₁ q ≤ J → logHeight₁ (q : F) ≤ n * (2 * J) := fun q hq' => by
    have h := logHeightLeTotalWeight_2 (F := F) q
    nlinarith [mul_le_mul hfin hq' (zero_le_logHeight₁ q) hn]
  have hd0Impl : e 1 - e 0 ≠ 0 := sub_ne_zero.mpr (he.ne (by decide))
  have hLogHeightIdentity_13 : ∀ x a, logHeight₁ (x - e a) ≤ n + logHeight₁ x + J := fun x a => by
    have := logHeight₁_sub_le x (e a)
    rw [totalWeight_eq_finrank] at this
    linarith [triMapIntCastEq a]
  have hdivJ : ∀ x y : F, logHeight₁ (x / y) ≤ logHeight₁ x + logHeight₁ y := fun x y => by
    rw [div_eq_mul_inv]
    exact (logHeight₁_mul_le _ _).trans_eq (by rw [logHeight₁_inv])
  obtain ⟨J', hJ'⟩ : ∃ J', J' = 20 * ((n : ℝ) + 1) ^ 4 * J := ⟨_, rfl⟩
  obtain ⟨n', hn'⟩ : ∃ n', n' = 20 * (n + 1) ^ 5 := ⟨_, rfl⟩
  have ha1Impl : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
  have realInProof_56 : (n : ℝ) + J ≤ ((n : ℝ) + 1) ^ 4 * J := by
    have : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  have hJJ : J ≤ ((n : ℝ) + 1) ^ 4 * J := le_mul_of_one_le_left hJ0Impl ha1Impl
  have hφ : ∀ z ∈ T, logHeight₁ ((subalgebraMetric A B z - e 0) / (e 1 - e 0)) ≤ J' := by
    intro z hz
    have hu : logHeight₁ (subalgebraMetric A B z) ≤ 8 * ((n : ℝ) + 1) ^ 4 * (2 * J) :=
      SdiffSubsetSdiffRightEvalEvalSubTheory.logHeightLePow_3 (logHeightGt_2 hA (J' := 2 * J) (by linarith)) hdegImpl.1 hfin
        (by linarith) (hq _ (hT z hz).1) (hq _ (hT z hz).2.1)
    have h1 := hLogHeightIdentity_13 (subalgebraMetric A B z) 0
    have h2 := hLogHeightIdentity_13 (e 1) 0
    have h3 := hdivJ (subalgebraMetric A B z - e 0) (e 1 - e 0)
    rw [hJ']
    linarith [triMapIntCastEq 1]
  have hlam : logHeight₁ ((e 2 - e 0) / (e 1 - e 0)) ≤ J' := by
    have h1 := hLogHeightIdentity_13 (e 2) 0
    have h2 := hLogHeightIdentity_13 (e 1) 0
    have h3 := hdivJ (e 2 - e 0) (e 1 - e 0)
    rw [hJ']
    linarith [triMapIntCastEq 1, triMapIntCastEq 2]
  obtain ⟨T₁, hT₁⟩ : ∃ s, s = T.filter fun z => z.1 ∉ E := ⟨_, rfl⟩
  obtain ⟨T₂, hT₂⟩ : ∃ s, s = T₁.filter fun z => ∏ a, (subalgebraMetric A B z - e a) ≠ 0 := ⟨_, rfl⟩
  have hm₁ : ∀ z, z ∈ T₁ ↔ z ∈ T ∧ z.1 ∉ E := fun z => by rw [hT₁, Finset.mem_filter]
  have hm₂ : ∀ z, z ∈ T₂ ↔ z ∈ T₁ ∧ ∏ a, (subalgebraMetric A B z - e a) ≠ 0 := fun z => by rw [hT₂, Finset.mem_filter]
  have hsq : ∀ z ∈ T₁, subalgebraMetric A' B z ^ 2 = ∏ a, (subalgebraMetric A B z - e a) := fun z hz =>
    (zeroRe z ((hm₁ z).1 hz).1 ((hm₁ z).1 hz).2).2
  have hB₁ : ∀ z ∈ T₁, B.eval (z.1 : F) ≠ 0 := fun z hz => (zeroRe z ((hm₁ z).1 hz).1 ((hm₁ z).1 hz).2).1
  have oneLeExpExp : ∀ z ∈ T₂, aevalIdentity_39 ![1, (e 2 - e 0) / (e 1 - e 0)] ((subalgebraMetric A B z - e 0) / (e 1 - e 0)) =
      subalgebraMetric A' B z ^ 2 / (e 1 - e 0) ^ 3 := fun z hz => by
    rw [SdiffSubsetSdiffRightEvalEvalSubTheory.aevalIdentityEqProd e hd0Impl, hsq z ((hm₂ z).1 hz).1]
  have hvImpl : ∀ z ∈ T₂, subalgebraMetric A' B z ≠ 0 := fun z hz h0 => by
    apply ((hm₂ z).1 hz).2
    rw [← hsq z ((hm₂ z).1 hz).1, h0]
    simp
  have hrn : ∀ z ∈ T₂, aevalIdentity_39 ![1, (e 2 - e 0) / (e 1 - e 0)] ((subalgebraMetric A B z - e 0) / (e 1 - e 0)) ≠ 0 :=
    fun z hz => by rw [oneLeExpExp z hz]; exact div_ne_zero (pow_ne_zero _ (hvImpl z hz)) (pow_ne_zero _ hd0Impl)
  have hnn' : n + 1 ≤ n' := by
    have : n + 1 ≤ (n + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have hXc : ((T₂.image fun z => (subalgebraMetric A B z - e 0) / (e 1 - e 0)).card : ℝ) ≤ G n' * exp (J' / (n' + 1)) := by
    refine line 1 n' J' F ![1, (e 2 - e 0) / (e 1 - e 0)] (fun _ => 0) _ (by omega) ⟨hF.1.trans (by omega), ?_⟩
      ?_ (SdiffSubsetSdiffRightEvalEvalSubTheory.subNeZeroDivNeZero e he) ?_ ?_ ?_
    · rw [hJ']; linarith [hF.2]
    · rw [hJ']; nlinarith
    · intro j
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, logHeight₁_one]
        rw [hJ']; positivity
      · simpa using hlam
    · intro _
      rw [logHeight₁_zero, hJ']
      positivity
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨hrn z hz, hφ z ((hm₁ z).1 ((hm₂ z).1 hz).1).1, fun x₀ hx₀ => ?_⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx₀
      have hm := meet F 2 1 _ _ _ (subalgebraMetric A' B z / subalgebraMetric A' B w) (SdiffSubsetSdiffRightEvalEvalSubTheory.subNeZeroDivNeZero e he) (hrn z hz)
        (hrn w hw) (by rw [oneLeExpExp z hz, oneLeExpExp w hw]; field_simp [hvImpl w hw, hd0Impl])
      norm_num [Nat.choose] at hm
      refine (Arithmetic.SuperellipticCurves.LiftCondition_11.finsumMemUnionNormFinrankLe
        ((Arithmetic.SuperellipticCurves.LiftCondition_11.vAddAevalIdentity Arithmetic.IsDedekindDomainHeightOneSpectrumTheory.heightOneSpectrumSupport _ (hrn z hz)).subset
          Set.sdiff_subset) (Set.sdiff_subset_sdiff_right Set.subset_union_left)).trans ?_
      have : (n : ℝ) ≤ n' := by exact_mod_cast (Nat.le_succ n).trans hnn'
      linarith
  have hexpImpl : exp (J' / (n' + 1)) ≤ exp (J / (n + 1)) := by
    rw [exp_le_exp, hJ', hn', div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  have hc1 : (T.filter fun z => z.1 ∈ E).card ≤ 16 * n ^ 3 * n := by
    refine (Finset.card_le_mul_card_image (f := fun z : ℚ × ℚ => z.1) _ (16 * n ^ 3)
      fun c _ => ?_).trans ?_
    · refine le_trans (Finset.card_le_card ?_) (filterLePow_4 common hP hirr hdegImpl hT hpos c)
      intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1.1, hz.2⟩
    · gcongr
      refine (Finset.card_le_card ?_).trans hE
      intro c hc
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
      exact (Finset.mem_filter.mp hz).2
  have hc2Impl : (T₁.filter fun z => ¬∏ a, (subalgebraMetric A B z - e a) ≠ 0).card ≤ 16 * n ^ 3 * 3 := by
    refine (Finset.card_le_mul_card_image (f := fun z => subalgebraMetric A B z) _ (16 * n ^ 3) fun c _ => ?_).trans ?_
    · refine filterLePow_3 common hP hirr hdegImpl hT hA hnc ?_ ?_ c
      · intro z hz
        exact ((hm₁ z).1 (Finset.mem_filter.mp hz).1).1
      · intro z hz
        exact hB₁ z (Finset.mem_filter.mp hz).1
    · gcongr
      refine (Finset.card_le_card (t := Finset.univ.image e) ?_).trans (Finset.card_image_le.trans (by simp))
      intro c hc
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
      have h := (Finset.mem_filter.mp hz).2
      obtain ⟨a, -, ha⟩ := Finset.prod_eq_zero_iff.mp (not_not.mp h)
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, (sub_eq_zero.mp ha).symm⟩
  have hc3 : T₂.card ≤ 16 * n ^ 3 * (T₂.image fun z => (subalgebraMetric A B z - e 0) / (e 1 - e 0)).card := by
    refine Finset.card_le_mul_card_image _ _ fun x hx => ?_
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hx
    refine le_trans (Finset.card_le_card ?_) (filterLePow_3 common hP hirr hdegImpl hT hA hnc
      (s := T₁) (fun z hz => ((hm₁ z).1 hz).1) hB₁ (subalgebraMetric A B w))
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    refine ⟨((hm₂ z).1 hz.1).1, ?_⟩
    have h := hz.2
    rwa [div_left_inj' hd0Impl, sub_left_inj] at h
  have hs1 : (T.filter fun z => z.1 ∈ E).card + T₁.card = T.card := by
    rw [hT₁]; exact Finset.card_filter_add_card_filter_not _
  have hs2Impl : (T₁.filter fun z => ¬∏ a, (subalgebraMetric A B z - e a) ≠ 0).card + T₂.card = T₁.card := by
    rw [hT₂, add_comm]; exact Finset.card_filter_add_card_filter_not _
  have hN : (T.card : ℝ) ≤ 16 * n ^ 3 * n + 16 * n ^ 3 * 3 +
      16 * n ^ 3 * (T₂.image fun z => (subalgebraMetric A B z - e 0) / (e 1 - e 0)).card := by
    have : T.card ≤ 16 * n ^ 3 * n + 16 * n ^ 3 * 3 +
        16 * n ^ 3 * (T₂.image fun z => (subalgebraMetric A B z - e 0) / (e 1 - e 0)).card := by linarith
    exact_mod_cast this
  have hPolynomialDvdG : ((16 * n ^ 3 * n + 16 * n ^ 3 * 3 + 16 * n ^ 3 * G (20 * (n + 1) ^ 5) : ℕ) : ℝ) ≤ G' n := by
    exact_mod_cast SdiffSubsetSdiffRightEvalEvalSubTheory.cardLePow hG n
  push_cast at hPolynomialDvdG
  rw [hn'] at hXc
  have hE1 : 1 ≤ exp (J / (n + 1)) := one_le_exp (by positivity)
  have hX := hXc.trans (mul_le_mul_of_nonneg_left (hn' ▸ hexpImpl) (Nat.cast_nonneg _))
  have hc : (0 : ℝ) ≤ 16 * n ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hX hc, mul_le_mul_of_nonneg_right hPolynomialDvdG (exp_pos (J / (n + 1))).le,
    mul_le_mul_of_nonneg_left hE1 (by positivity : (0 : ℝ) ≤ 16 * n ^ 3 * n + 16 * n ^ 3 * 3)]

end Corollaries.IntegralPointsOnCurves.AlgOfSizeQuotOfSizeCondition
