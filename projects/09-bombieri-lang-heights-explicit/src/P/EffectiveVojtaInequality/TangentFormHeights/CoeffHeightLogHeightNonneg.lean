import P.EffectiveVojtaInequality.TangentFormHeights.ArithmeticCondition3

noncomputable section

namespace Arithmetic.TangentFormHeights.IdealMvPolynomialBaseDenData

open NumberField Height MvPolynomial Module

namespace ArithmeticCondition_549

variable {F : Type} [Field F]

theorem finsuppMemUnivImage (hM : UnivImageDegreeCondition) {q : ℕ} (k : Fin q) (D : ℕ) : Finsupp.single k D ∈ univImage q D :=
  ((hM q D).1 _).2 (Finsupp.degree_single k D)

theorem aevalAevalDistinct {q : ℕ} {ι : Type} (f : ι → MvPolynomial (Fin q) F)
    (hz : ∀ t : Fin q → AlgebraicClosure F, (∀ a, aeval t (f a) = 0) → t = 0) {x : Fin q → F} (hx : x ≠ 0) :
    (fun a => eval x (f a)) ≠ 0 := by
  intro h
  apply hx
  have ht := hz (algebraMap F (AlgebraicClosure F) ∘ x) fun a => by
    have ha : eval x (f a) = 0 := congrFun h a
    rw [aeval_algebraMap_apply]
    simp [ha]
  funext k
  simpa using congrFun ht k

theorem univImageNeZero (hM : UnivImageDegreeCondition) {q D : ℕ} {x : Fin q → F} (hx : x ≠ 0) :
    (fun μ : univImage q D => eval x (monomial μ.1 (1 : F))) ≠ 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  replace hk : x k ≠ 0 := hk
  intro h
  have h1 := congrFun h ⟨_, finsuppMemUnivImage hM k D⟩
  simp [eval_monomial] at h1
  exact hk h1.1

theorem monomialEqSupport {q : ℕ} {ι : Type} (f : ι → MvPolynomial (Fin q) F) (s : Fin q →₀ ℕ) (a : ι)
    (ν : Fin q →₀ ℕ) :
    (monomial s 1 * f a).coeff ν = 0 ∨
      ∃ p : Σ i, (f i).support, (monomial s 1 * f a).coeff ν = (f p.1).coeff p.2 := by
  rw [coeff_monomial_mul']
  split_ifs
  · by_cases h : (f a).coeff (ν - s) = 0
    · left
      simp [h]
    · right
      exact ⟨⟨a, ⟨ν - s, mem_support_iff.mpr h⟩⟩, by simp⟩
  · left
    rfl

theorem univImageEqSingle (hM : UnivImageDegreeCondition) {q : ℕ} (k : Fin q) (D : ℕ) :
    (fun ν : univImage q D => (X k ^ D : MvPolynomial (Fin q) F).coeff ν.1) =
      Pi.single (⟨Finsupp.single k D, finsuppMemUnivImage hM k D⟩ : univImage q D) 1 := by
  classical
  funext ν
  rw [coeff_X_pow, Pi.single_apply]
  by_cases h : ν = ⟨Finsupp.single k D, finsuppMemUnivImage hM k D⟩
  · subst h
    simp
  · have h' : Finsupp.single k D ≠ ν.1 := fun h' => h (Subtype.ext h'.symm)
    simp [h, h']

theorem mLeFactorial {q m : ℕ} (hq : 0 < q) (hm : 0 < m) : m ≤ factorialInProof_4 q m ∧ 2 ≤ factorialInProof_4 q m := by
  have h1 : m ≤ m ^ 2 ^ q := Nat.le_self_pow (by positivity) m
  have h2 : m ^ 2 ^ q ≤ q * m ^ 2 ^ q := Nat.le_mul_of_pos_left _ hq
  have h3 : 1 ≤ q * m ^ 2 ^ q := Nat.mul_pos hq (by positivity)
  unfold factorialInProof_4
  omega

theorem logBound_5 {q m R : ℕ} (hq : 0 < q) (hm : 0 < m) (hR : R ≤ (factorialInProof_4 q m + 1) ^ (q - 1)) {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ((R - 1 : ℕ) : ℝ) * c + 2 * d * (R : ℝ) ^ 2 + d * Real.log R ≤ factorialMvPolynomial_4 q m * (c + d) := by
  set N := factorialInProof_4 q m + 1
  have hN : 3 ≤ N := by have := (mLeFactorial hq hm).2; omega
  have hpowImpl : N ^ (q - 1) ≤ N ^ (2 * q) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : R - 1 ≤ factorialMvPolynomial_4 q m := by
    show R - 1 ≤ N ^ (2 * q)
    omega
  have h2 : 3 * R ^ 2 ≤ factorialMvPolynomial_4 q m := by
    have hsq : R ^ 2 ≤ N ^ (2 * (q - 1)) := by
      rw [pow_mul']
      exact Nat.pow_le_pow_left hR 2
    have h9Impl : 3 ≤ N ^ 2 := by nlinarith
    calc 3 * R ^ 2 ≤ N ^ 2 * N ^ (2 * (q - 1)) := Nat.mul_le_mul h9Impl hsq
      _ = factorialMvPolynomial_4 q m := by
        unfold factorialMvPolynomial_4
        rw [← pow_add]
        congr 1
        omega
  have differentiableOnEqExp : Real.log R ≤ (R : ℝ) ^ 2 := by
    have hl : Real.log R ≤ R := Real.log_le_self (Nat.cast_nonneg R)
    have hR2Impl : (R : ℝ) ≤ (R : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos R with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ R := by exact_mod_cast h
        nlinarith
    linarith
  have h1Impl : ((R - 1 : ℕ) : ℝ) ≤ factorialMvPolynomial_4 q m := by exact_mod_cast h1
  have h2' : 3 * (R : ℝ) ^ 2 ≤ factorialMvPolynomial_4 q m := by exact_mod_cast h2
  nlinarith [mul_le_mul_of_nonneg_right h1Impl hc, mul_le_mul_of_nonneg_left differentiableOnEqExp hd,
    mul_le_mul_of_nonneg_left h2' hd]

end ArithmeticCondition_549

open ArithmeticCondition_549 in
theorem coeffHeightLogHeightNonneg : ArithmeticCondition_549 := by
  intro hN hM spanInProof_20 hcardInProof_8 logHeightInProof_31 depthInProof_20 primesCondition_5 q m ι F _ _ _ f hf hz x
  classical
  have hc : 0 ≤ coeffHeightImpl f := logHeight_nonneg _
  have h0 : 0 ≤ logHeight (fun a => eval x (f a)) + factorialMvPolynomial_4 q m * (coeffHeightImpl f + finrank ℚ F) := by
    have := logHeight_nonneg (fun a => eval x (f a))
    positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using h0
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [logHeight_eq_zero_of_subsingleton x]
    simpa using h0
  by_cases hx : x = 0
  · subst hx
    rw [logHeight_zero]
    simpa using h0
  obtain ⟨hAlgebraMapBound_7, -⟩ := mLeFactorial hq hm
  set E := factorialInProof_4 q m
  set R := (univImage q E).card
  set d := (finrank ℚ F : ℝ) with hd
  let e : univImage q (E - m) × ι → MvPolynomial (Fin q) F := fun p => monomial p.1.1 1 * f p.2
  have he : ∀ b, (e b).IsHomogeneous E := fun b => by
    have h1 : (monomial b.1.1 (1 : F)).IsHomogeneous (E - m) :=
      isHomogeneous_monomial _ (((hM q (E - m)).1 _).1 b.1.2)
    simpa [Nat.sub_add_cancel hAlgebraMapBound_7] using h1.mul (hf b.2)
  obtain ⟨selImpl, hdetImpl⟩ := hcardInProof_8 F q E _ e he (spanInProof_20 hN q m ι F f hq hf hz)
  set M := Matrix.of fun μ ν : univImage q E => (e (selImpl μ)).coeff ν
  let w : univImage q E → F := fun μ => eval x (e (selImpl μ))
  let A : Fin q × univImage q E → F := fun p => M.adjugate ⟨Finsupp.single p.1 E, finsuppMemUnivImage hM p.1 E⟩ p.2
  have hidImpl : M.det • x ^ E = fun k => ∑ μ, A (k, μ) * w μ := by
    funext k
    have h1 := congrArg (eval x) (logHeightInProof_31 F q E _ e selImpl he (X k ^ E) (isHomogeneous_X_pow _ _))
    simp only [map_mul, eval_C, map_pow, eval_X, map_sum] at h1
    rw [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, h1, univImageEqSingle hM k E, Matrix.single_one_vecMul]
    rfl
  have hlinImpl : (E : ℝ) * logHeight x ≤ d * Real.log R + logHeight A + logHeight w := by
    rw [← logHeight_pow, ← logHeight_smul_eq_logHeight _ hdetImpl, hidImpl, hd, ← totalWeight_eq_finrank]
    simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using logHeight_linearMap_apply_le A w
  have hA : logHeight A ≤ ((R - 1 : ℕ) : ℝ) * coeffHeightImpl f + 2 * d * (R : ℝ) ^ 2 := by
    have h1 : logHeight A ≤ logHeight (fun p : univImage q E × univImage q E => M.adjugate p.1 p.2) :=
      logHeight_comp_le (fun p : Fin q × univImage q E => ((⟨Finsupp.single p.1 E, finsuppMemUnivImage hM p.1 E⟩ :
        univImage q E), p.2)) (fun p : univImage q E × univImage q E => M.adjugate p.1 p.2)
    have h2 := depthInProof_20 F (univImage q E) (Σ a, (f a).support) M (fun p => (f p.1).coeff p.2)
      (fun μ ν => monomialEqSupport f (selImpl μ).1.1 (selImpl μ).2 ν.1) hdetImpl
    rw [Fintype.card_coe] at h2
    exact h1.trans h2
  have hw : logHeight w ≤ ((E - m : ℕ) : ℝ) * logHeight x + logHeight (fun a => eval x (f a)) := by
    have h1 : logHeight w ≤ logHeight (fun p : univImage q (E - m) × ι =>
        eval x (monomial p.1.1 (1 : F)) * eval x (f p.2)) := by
      have hcomp : w = (fun p : univImage q (E - m) × ι => eval x (monomial p.1.1 (1 : F)) * eval x (f p.2)) ∘ selImpl :=
        funext fun μ => map_mul _ _ _
      rw [hcomp]
      exact logHeight_comp_le _ _
    rw [logHeight_fun_mul_eq (univImageNeZero hM hx) (aevalAevalDistinct f hz hx)] at h1
    linarith [primesCondition_5 F q (E - m) x]
  have hconst := logBound_5 hq hm ((hM q E).2 hq) hc (Nat.cast_nonneg (finrank ℚ F))
  rw [Nat.cast_sub hAlgebraMapBound_7] at hw
  nlinarith

end Arithmetic.TangentFormHeights.IdealMvPolynomialBaseDenData
