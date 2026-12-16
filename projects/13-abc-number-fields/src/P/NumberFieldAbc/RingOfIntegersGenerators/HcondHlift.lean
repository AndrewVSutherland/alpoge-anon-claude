import P.NumberFieldAbc.RingOfIntegersGenerators.HouseDegree

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial

section ExpSymSubmoduleValuationSubringData
variable {R : Type} [CommRing R] {r : ℕ}

private def DegreeCoeffCondition_3 (n : ℕ) (p : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < n → p.coeff μ = 0

private lemma absurdNotLtZero_3 (p : MvPolynomial (Fin r) R) : DegreeCoeffCondition_3 0 p :=
  fun _ h => absurd h (Nat.not_lt_zero _)

private lemma DegreeCoeffCondition_3.mono {a b : ℕ} {p : MvPolynomial (Fin r) R} (h : DegreeCoeffCondition_3 a p)
    (hb : b ≤ a) : DegreeCoeffCondition_3 b p :=
  fun μ hμ => h μ (lt_of_lt_of_le hμ hb)

private lemma DegreeCoeffCondition_3.mul {a b : ℕ} {p q : MvPolynomial (Fin r) R} (hp : DegreeCoeffCondition_3 a p)
    (hq : DegreeCoeffCondition_3 b q) : DegreeCoeffCondition_3 (a + b) (p * q) := by
  intro μ hμ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hdegImpl : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  by_cases h1 : x.1.degree < a
  · rw [hp _ h1, zero_mul]
  · rw [hq _ (by omega), mul_zero]

private lemma finsuppDegreeEqZeroIff_2 {p : MvPolynomial (Fin r) R} (h : constantCoeff p = 0) :
    DegreeCoeffCondition_3 1 p := by
  intro μ hμ
  have hμ0 : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst hμ0
  exact h

private lemma DegreeCoeffCondition_3.pow {a : ℕ} {p : MvPolynomial (Fin r) R} (hp : DegreeCoeffCondition_3 a p) (k : ℕ) :
    DegreeCoeffCondition_3 (a * k) (p ^ k) := by
  induction k with
  | zero => rw [Nat.mul_zero]; exact absurdNotLtZero_3 _
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hp

private lemma sumMemProd_6 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) R)
    (a : ι → ℕ) (h : ∀ i ∈ s, DegreeCoeffCondition_3 (a i) (f i)) :
    DegreeCoeffCondition_3 (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using absurdNotLtZero_3 (1 : MvPolynomial (Fin r) R)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma sumMembership_41 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) R) {n : ℕ}
    (h : ∀ i ∈ s, DegreeCoeffCondition_3 n (f i)) : DegreeCoeffCondition_3 n (∑ i ∈ s, f i) := by
  intro μ hμ
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi μ hμ

private lemma aevalInProof_27 {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {n : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : DegreeCoeffCondition_3 n p) : DegreeCoeffCondition_3 n (aeval Φ p) := by
  rw [aeval_def, eval₂_eq']
  refine sumMembership_41 _ _ fun d hd => ?_
  have hn : n ≤ d.degree := by
    by_contra hlt
    exact (mem_support_iff.1 hd) (hp d (by omega))
  have hprodImpl : DegreeCoeffCondition_3 d.degree (∏ i, Φ i ^ d i) := by
    have := sumMemProd_6 Finset.univ (fun i => Φ i ^ d i) (fun i => 1 * d i)
      fun i _ => (finsuppDegreeEqZeroIff_2 (hΦ i)).pow (d i)
    simpa [Finsupp.degree_eq_sum] using this
  simpa using (absurdNotLtZero_3 (algebraMap R (MvPolynomial (Fin r) R) (p.coeff d))).mul
    (hprodImpl.mono hn)

private lemma aevalInProof_6 {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {m : ℕ} {η η' : MvPolynomial (Fin r) R}
    (h : DegreeCoeffCondition m η η') : DegreeCoeffCondition m (aeval Φ η) (aeval Φ η') := by
  have hd : DegreeCoeffCondition_3 m (η - η') := fun μ hμ => by rw [coeff_sub, h μ hμ, sub_self]
  intro μ hμ
  have := aevalInProof_27 hΦ hd μ hμ
  rwa [map_sub, coeff_sub, sub_eq_zero] at this

end ExpSymSubmoduleValuationSubringData

section PairFilterLogUpdateCommData
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

omit [NumberField F] in
private lemma constantCoeffEqAeval (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    constantCoeff (mvPolynomialInProof_25 s P) = aeval s P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvPolynomialInProof_25]
  | add p q hp hq => simp only [mvPolynomialInProof_25, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp => simp only [mvPolynomialInProof_25, map_mul] at hp ⊢; rw [hp]; simp

private lemma constantCoeffRingHomMem {s : Fin r → 𝓞 F} {m : ℕ} (hm : 1 ≤ m)
    {P P' : MvPolynomial (Fin r) ℤ} (hP : P ∈ evalEqZero_4 s)
    (h : DegreeCoeffCondition m (mvPolynomialInProof_25 s P') (mvPolynomialInProof_25 s P)) : P' ∈ evalEqZero_4 s := by
  have h0 := h 0 (by simp; omega)
  change constantCoeff (mvPolynomialInProof_25 s P') = constantCoeff (mvPolynomialInProof_25 s P) at h0
  rw [constantCoeffEqAeval, constantCoeffEqAeval] at h0
  simp only [evalEqZero_4, RingHom.mem_ker] at hP ⊢
  rw [h0]
  exact hP

private lemma degreeLtM {m : ℕ} {μ : Fin r →₀ ℕ} (h : μ ∈ addSubmonoidIffCoeff r m) :
    μ.degree < m := by
  simp only [addSubmonoidIffCoeff, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_finsuppAntidiag] at h
  obtain ⟨k, ⟨_, hk⟩, hsum, _⟩ := h
  rw [Finsupp.degree_eq_sum, hsum]
  exact hk

private lemma degreeBoundInProof (μ : Fin r →₀ ℕ) (i : Fin r) : μ i ≤ μ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (μ j)) (Finset.mem_univ i)

variable (F) in
private lemma valueNonneg_11 : 0 ≤ cfInProof F := by
  unfold cfInProof
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have h := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

variable (F) in
private lemma unfoldFinrankLe : 2 ≤ finrankExp F := by
  unfold finrankExp
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (cfInProof F) := Real.one_le_exp (valueNonneg_11 F)
  have hd2Impl : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith

variable (F) in
private lemma logBound_131 : Real.log (finrankExp F) ≤ logInProof_4 F := by
  unfold logInProof_4
  have hc := unfoldFinrankLe F
  have := Real.log_le_log (by linarith) (by linarith : finrankExp F ≤ 3 * finrankExp F)
  linarith [valueNonneg_11 F]

variable (F) in
private lemma valueNonneg_71 : 0 ≤ logInProof_4 F := by
  have := Real.log_nonneg (by linarith [unfoldFinrankLe F] : (1 : ℝ) ≤ finrankExp F)
  linarith [logBound_131 F]

variable (F) in
private lemma logNonneg_12 : 0 ≤ Real.log (expLog F) := by
  unfold expLog
  rw [Real.log_exp]
  positivity

variable (F) in
private lemma indicatorIdentityBound : (2 : ℝ) ≤ indicatorIdentity_2 F := by
  unfold indicatorIdentity_2
  push_cast
  linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (Nat.clog 2 (finrank ℚ F) : ℝ))]

private lemma powLeExp_24 (m : ℕ) : (8 : ℝ) ^ m ≤ Real.exp (3 * m) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (8 : ℝ) ^ m = 2 ^ (3 * m) := by rw [pow_mul]; norm_num
    _ ≤ Real.exp 1 ^ (3 * m) := pow_le_pow_left₀ (by norm_num) h2 _
    _ = Real.exp (3 * m) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf

private lemma expBound_15 {a b H : ℝ} (ha : a ≤ H - 1) (hb : b ≤ H - 1) :
    Real.exp a + Real.exp b ≤ Real.exp H := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hH : Real.exp H = Real.exp (H - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have h1 := Real.exp_le_exp.2 ha
  have h3 := Real.exp_le_exp.2 hb
  have h4 := Real.exp_pos (H - 1)
  nlinarith

end PairFilterLogUpdateCommData

theorem hcondHlift : ArithmeticAllDegreesFormCondition_39 := by
  intro hcondImpl hlift hnormal hinv hshift horder F _ _ r m s i₁ i₂ ℓ Λ δ hs h12 hδ hTotalDegreeLeS hMvPolynomial_4 hcondHlift_2
  obtain ⟨hValueNonneg_25, hMulBound_27, hSize_7⟩ := hs.size
  have hValueNonnegIdentity_8 := valueNonneg_71 F
  have hbl := logNonneg_12 F
  have torsionPoints := indicatorIdentityBound F
  have hr1 : (1 : ℝ) ≤ r := by
    have : 1 ≤ r := Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact i₁.elim0
    exact_mod_cast this
  have hDegree : (r : ℝ) ≤ Λ := by linarith
  have hLogIdentity_181 : logInProof_4 F ≤ Λ := by linarith
  have hByIdentity_30 : ℓ ≤ Λ := by
    have := mul_le_mul_of_nonneg_left hr1 hValueNonneg_25
    linarith
  have hValueNonneg_23 : 0 ≤ Λ := by linarith
  have hL0Impl : 0 ≤ Λ + indicatorIdentity_2 F := by linarith
  have hH0 : 0 ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + indicatorIdentity_2 F) := mul_nonneg (by positivity) hL0Impl
  have hE0 : (0 : ℝ) ≤ m ^ 5 * logInProof_4 F + 40 * m ^ 4 * (r + indicatorIdentity_2 F) * (r + 1) ^ m :=
    add_nonneg (mul_nonneg (by positivity) hValueNonnegIdentity_8) (by positivity)
  have honeImpl : house ((1 : 𝓞 F) : F) = 1 := by simpa using house_intCast (K := F) 1
  by_cases hm : m < 2
  · have hPowEqSubring : addSubmonoidIffCoeff r m = ∅ := by
      unfold addSubmonoidIffCoeff
      rw [Finset.Ico_eq_empty_of_le (by omega : m ≤ 1), Finset.biUnion_empty]
    refine ⟨⟨X, ⟨X, fun i => ⟨constantCoeff_X _ i, constantCoeff_X _ i⟩, fun η => ?_⟩,
      fun _ => 0, ?_, fun _ => 1, fun _ => ⟨one_ne_zero, ?_⟩, fun _ => 0, ?_, ?_, ?_⟩⟩
    · simp only [aeval_X_left_apply]
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · rw [hPowEqSubring]
      simp
    · rw [honeImpl]
      exact Real.one_le_exp hH0
    · simp [hPowEqSubring]
    · simp [hPowEqSubring]
    · rw [hPowEqSubring, Finset.sum_empty]
      exact hE0
  have hm2Impl : 2 ≤ m := by omega
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm2Impl
  have hM1 : (1 : ℝ) ≤ m := by linarith
  have hsurj : Function.Surjective (valueImpl s) := fun x => by
    obtain ⟨c, hc, _⟩ := hs.matrixCard.lift x
    exact ⟨c, hc⟩
  have hValueNonneg_24 : δ ^ m ^ 3 ≠ 0 := pow_ne_zero _ hδ
  have hHcondIdentity := hcondImpl F r m s δ hsurj hMvPolynomial_4
  have formHeightInProof_12 : house ((δ ^ m ^ 3 : 𝓞 F) : F) ≤ Real.exp (m ^ 3 * logInProof_4 F) := by
    have hc : ((δ ^ m ^ 3 : 𝓞 F) : F) = (δ : F) ^ m ^ 3 := by push_cast; rfl
    rw [hc, house_pow]
    calc house (δ : F) ^ m ^ 3 ≤ Real.exp (logInProof_4 F) ^ m ^ 3 :=
          pow_le_pow_left₀ (house_nonneg _) hTotalDegreeLeS _
      _ = Real.exp (m ^ 3 * logInProof_4 F) := by rw [← Real.exp_nat_mul]; push_cast; rfl
  have hMatrixEqLeTrans_4 := unfoldFinrankLe F
  have hLeadingCoeffIdentity_3 := logBound_131 F
  have hLogEqLogNonneg_99 : 0 ≤ Real.log (finrankExp F) := Real.log_nonneg (by linarith)
  obtain ⟨β, hAddIdentity_9⟩ : ∃ β : ℝ, β = Real.log (finrankExp F) + m ^ 3 * logInProof_4 F := ⟨_, rfl⟩
  obtain ⟨A, hAEqAdd⟩ : ∃ A : ℝ, A = ℓ + 3 * β + 3 * m * (r + 3) := ⟨_, rfl⟩
  have hPowEqMulNonneg_14 : 0 ≤ (m : ℝ) ^ 3 * logInProof_4 F := mul_nonneg (by positivity) hValueNonnegIdentity_8
  have filterInProof_54 : 0 ≤ β := by rw [hAddIdentity_9]; linarith
  have hSubringMembership_2 : β ≤ A := by
    rw [hAEqAdd]
    have : (0 : ℝ) ≤ 3 * m * (r + 3) := by positivity
    linarith
  have hA0Impl : 0 ≤ A := by linarith
  have hMulMembership_2 : finrankExp F * house ((δ ^ m ^ 3 : 𝓞 F) : F) ≤ Real.exp β := by
    rw [hAddIdentity_9, Real.exp_add, Real.exp_log (by linarith)]
    exact mul_le_mul_of_nonneg_left formHeightInProof_12 (by linarith)
  obtain ⟨NF⟩ := hnormal F r m s i₁ i₂ (δ ^ m ^ 3) β A hm2Impl h12 hValueNonneg_24 hHcondIdentity hcondHlift_2 hMulMembership_2 hSubringMembership_2
  obtain ⟨Φ, hΦ⟩ := hinv (𝓞 F) r m i₁ NF.a NF.h NF.first.1 fun i => (NF.hTotalDegreeLtM i).1
  have hsh := hshift F r m s i₁ i₂ ℓ β A NF Φ (δ ^ m ^ 3) h12 hValueNonneg_25 filterInProof_54 hAEqAdd.ge hΦ hValueNonneg_24 hHcondIdentity hMulMembership_2
  obtain ⟨⟨rank, hInjectiveIdentity_26, hrank⟩, hsum, hcard, hpure⟩ := horder r m i₁ i₂
  have mvPowerSeriesConstantCoeff_4 : ∀ i, constantCoeff (Φ i) = 0 := fun i => (hΦ.1 i).1
  have hM3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
    simpa using pow_le_pow_right₀ hM1 (by norm_num : 1 ≤ 3)
  have hmono : ∀ k ≤ 5, (m : ℝ) ^ k * (Λ + indicatorIdentity_2 F) ≤ (m : ℝ) ^ 5 * (Λ + indicatorIdentity_2 F) :=
    fun k hk => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 hk) hL0Impl
  have hA : A ≤ 15 * (m : ℝ) ^ 3 * (Λ + indicatorIdentity_2 F) := by
    have p1 : (m : ℝ) ^ 3 * logInProof_4 F ≤ (m : ℝ) ^ 3 * Λ :=
      mul_le_mul_of_nonneg_left hLogIdentity_181 (by positivity)
    have p2 : (m : ℝ) * r ≤ m * Λ := mul_le_mul_of_nonneg_left hDegree (by positivity)
    have primrecGtPair : (m : ℝ) * Λ ≤ m ^ 3 * Λ := mul_le_mul_of_nonneg_right hM3 hValueNonneg_23
    have primrecGt : Λ ≤ (m : ℝ) ^ 3 * Λ := le_mul_of_one_le_left hValueNonneg_23 (one_le_pow₀ hM1)
    have baseInProof : (m : ℝ) ^ 3 * 2 ≤ m ^ 3 * (Λ + indicatorIdentity_2 F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have powBoundInProof_23 : 0 ≤ (m : ℝ) ^ 3 * indicatorIdentity_2 F := by positivity
    rw [hAEqAdd, hAddIdentity_9]
    linarith
  have hPowEqPowLePowRight_18 : 500 * (m : ℝ) ^ 5 * (Λ + indicatorIdentity_2 F) ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + indicatorIdentity_2 F) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) 5) (by norm_num)) hL0Impl
  have hIndicatorIdentityEqBy_3 : (2 : ℝ) ≤ (m : ℝ) ^ 5 * (Λ + indicatorIdentity_2 F) := by
    have := hmono 0 (by norm_num)
    simp only [pow_zero, one_mul] at this
    linarith
  have hAevalDistinct : (m : ℝ) ^ 3 * (r + indicatorIdentity_2 F) ≤ (m : ℝ) ^ 3 * (Λ + indicatorIdentity_2 F) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨wt, hwt⟩ : ∃ wt : (Fin r →₀ ℕ) → ℝ, ∀ μ, wt μ = 30 * (m : ℝ) ^ 3 * (r + indicatorIdentity_2 F) +
      (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logInProof_4 F else 0) + 3 * m + ℓ * μ.degree -
        ((μ i₁ : ℝ) - μ i₂) * A := ⟨_, fun _ => rfl⟩
  refine ⟨⟨Φ, ⟨_, hΦ⟩, rank, hInjectiveIdentity_26, fun μ => if μ.degree = μ i₁ then δ ^ m ^ 3 else 1, ?_, wt,
    ?_, ?_, ?_⟩⟩
  · intro μ
    split_ifs
    · refine ⟨hValueNonneg_24, formHeightInProof_12.trans (Real.exp_le_exp.2 ?_)⟩
      have := hmono 3 (by norm_num)
      have : (m : ℝ) ^ 3 * logInProof_4 F ≤ (m : ℝ) ^ 3 * (Λ + indicatorIdentity_2 F) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    · exact ⟨one_ne_zero, by rw [honeImpl]; exact Real.one_le_exp hH0⟩
  · intro μ hμ
    have hD : (μ.degree : ℝ) ≤ m := by exact_mod_cast (degreeLtM hμ).le
    have ha1Impl : (μ i₁ : ℝ) ≤ μ.degree := by exact_mod_cast degreeBoundInProof μ i₁
    have ha2Impl : (μ i₂ : ℝ) ≤ μ.degree := by exact_mod_cast degreeBoundInProof μ i₂
    have hp : 0 ≤ (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logInProof_4 F else 0) ∧
        (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logInProof_4 F else 0) ≤
          (m : ℝ) ^ 3 * logInProof_4 F := by
      split_ifs
      · exact ⟨hPowEqMulNonneg_14, le_rfl⟩
      · exact ⟨le_rfl, hPowEqMulNonneg_14⟩
    have e1 : ℓ * μ.degree ≤ Λ * m := mul_le_mul hByIdentity_30 hD (Nat.cast_nonneg _) hValueNonneg_23
    have e2 : 0 ≤ ℓ * μ.degree := mul_nonneg hValueNonneg_25 (Nat.cast_nonneg _)
    have e3Impl : (μ i₂ : ℝ) * A ≤ m * A := mul_le_mul_of_nonneg_right (ha2Impl.trans hD) hA0Impl
    have e4 : 0 ≤ (μ i₂ : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) hA0Impl
    have e5 : (μ i₁ : ℝ) * A ≤ m * A := mul_le_mul_of_nonneg_right (ha1Impl.trans hD) hA0Impl
    have e6 : 0 ≤ (μ i₁ : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) hA0Impl
    have e7Impl : (m : ℝ) * A ≤ m * (15 * (m : ℝ) ^ 3 * (Λ + indicatorIdentity_2 F)) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have e8 : (m : ℝ) ^ 3 * logInProof_4 F ≤ (m : ℝ) ^ 3 * (Λ + indicatorIdentity_2 F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have intermediateFieldIndepConditionMap : (m : ℝ) * 2 ≤ m * (Λ + indicatorIdentity_2 F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have subNeZero : Λ * m ≤ m * (Λ + indicatorIdentity_2 F) := by
      have : 0 ≤ (m : ℝ) * indicatorIdentity_2 F := by positivity
      linarith
    have e11 : 0 ≤ 30 * (m : ℝ) ^ 3 * (r + indicatorIdentity_2 F) := by positivity
    have h1 := hmono 1 (by norm_num)
    have h3 := hmono 3 (by norm_num)
    have h4 := hmono 4 (by norm_num)
    rw [hwt μ, abs_le]
    constructor <;> linarith
  · intro μ hμ n
    have hdegImpl := degreeLtM hμ
    obtain ⟨P, hMvPolynomialIdentity_21, hCoeffIdentity_15, hAevalAevalIdentity_3, hPle⟩ := hsh μ hμ n
    have hc0 : 0 ≤ (if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) := by
      split_ifs
      · exact house_nonneg _
      · exact zero_le_one
    have hc : (if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) ≤
        Real.exp (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logInProof_4 F else 0) := by
      split_ifs
      · exact formHeightInProof_12
      · simp
    obtain ⟨P', hFoldrCoeffIdentity, hValuationEqBy_10⟩ := hlift F r m s ℓ Λ _ hs
      (add_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hc0 (by positivity))
        (Real.exp_pos _).le)) (Real.exp_pos _).le) P hPle
    refine ⟨P', constantCoeffRingHomMem (by omega) hMvPolynomialIdentity_21 hFoldrCoeffIdentity, ?_, ?_, ?_⟩
    · rw [aevalInProof_6 mvPowerSeriesConstantCoeff_4 hFoldrCoeffIdentity μ hdegImpl]
      exact hCoeffIdentity_15
    · intro ν hν hlt
      rw [aevalInProof_6 mvPowerSeriesConstantCoeff_4 hFoldrCoeffIdentity ν (degreeLtM hν)]
      refine hAevalAevalIdentity_3 ν hν ?_ ?_
      · rintro rfl
        exact lt_irrefl _ hlt
      · intro hE
        exact absurd hlt (not_lt.2 (hrank μ hμ ν hν hE).le)
    · refine ⟨hValuationEqBy_10.1, fun ν => (hValuationEqBy_10.2 ν).trans ?_⟩
      have key : Real.exp (30 * m ^ 3 * (r + indicatorIdentity_2 F)) *
          ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
            Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) ≤ Real.exp (wt μ) := by
        have e : wt μ = 30 * (m : ℝ) ^ 3 * (r + indicatorIdentity_2 F) +
            ((if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logInProof_4 F else 0) +
              (3 * m + (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A))) := by rw [hwt μ]; ring
        rw [e, Real.exp_add, Real.exp_add, Real.exp_add, mul_assoc _ (8 ^ m)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hc (mul_le_mul_of_nonneg_right
          (powLeExp_24 m) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le)
          (Real.exp_pos _).le
      have hOneBound_24 : 30 * (m : ℝ) ^ 3 * (r + indicatorIdentity_2 F) + 6 * m ^ 2 * A ≤
          500 * ((m : ℝ) + 1) ^ 5 * (Λ + indicatorIdentity_2 F) - 1 := by
        have f1 : 6 * (m : ℝ) ^ 2 * A ≤ 6 * m ^ 2 * (15 * (m : ℝ) ^ 3 * (Λ + indicatorIdentity_2 F)) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
        have h3 := hmono 3 (by norm_num)
        linarith
      have hOneBound_31 : 200 * (m : ℝ) ^ 3 * Λ ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + indicatorIdentity_2 F) - 1 := by
        have h3 := hmono 3 (by norm_num)
        have : (m : ℝ) ^ 3 * Λ ≤ (m : ℝ) ^ 3 * (Λ + indicatorIdentity_2 F) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      calc Real.exp (30 * m ^ 3 * (r + indicatorIdentity_2 F)) * (|(n : ℝ)| *
            ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
              Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) + Real.exp (6 * m ^ 2 * A)) +
            Real.exp (200 * m ^ 3 * Λ)
          = |(n : ℝ)| * (Real.exp (30 * m ^ 3 * (r + indicatorIdentity_2 F)) *
            ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
              Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A))) +
            (Real.exp (30 * m ^ 3 * (r + indicatorIdentity_2 F) + 6 * m ^ 2 * A) +
              Real.exp (200 * m ^ 3 * Λ)) := by rw [Real.exp_add]; ring
        _ ≤ |(n : ℝ)| * Real.exp (wt μ) + Real.exp (500 * ((m : ℝ) + 1) ^ 5 * (Λ + indicatorIdentity_2 F)) :=
          add_le_add (mul_le_mul_of_nonneg_left key (abs_nonneg _))
            (expBound_15 hOneBound_24 hOneBound_31)
  · have htermImpl : ∀ μ ∈ addSubmonoidIffCoeff r m, ((m : ℝ) - μ.degree) * (wt μ - ℓ * μ.degree) =
        ((m : ℝ) - μ.degree) * (30 * (m : ℝ) ^ 3 * (r + indicatorIdentity_2 F) + 3 * m) +
          ((m : ℝ) - μ.degree) * (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logInProof_4 F else 0) -
          A * (((m : ℝ) - μ.degree) * ((μ i₁ : ℝ) - μ i₂)) := fun μ _ => by rw [hwt μ]; ring
    rw [Finset.sum_congr rfl htermImpl, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum, mul_zero, sub_zero]
    have h1 : ∑ μ ∈ addSubmonoidIffCoeff r m, ((m : ℝ) - μ.degree) * (30 * (m : ℝ) ^ 3 * (r + indicatorIdentity_2 F) + 3 * m) ≤
        ∑ μ ∈ addSubmonoidIffCoeff r m, (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + indicatorIdentity_2 F) + 3 * m) :=
      Finset.sum_le_sum fun μ _ => mul_le_mul_of_nonneg_right
        (by linarith [(Nat.cast_nonneg μ.degree : (0 : ℝ) ≤ _)]) (by positivity)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : ∑ μ ∈ addSubmonoidIffCoeff r m, ((m : ℝ) - μ.degree) *
          (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logInProof_4 F else 0) ≤
        ∑ μ ∈ (addSubmonoidIffCoeff r m).filter (fun μ => μ.degree = μ i₁),
          (m : ℝ) * ((m : ℝ) ^ 3 * logInProof_4 F) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun μ _ => ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_right
          (by linarith [(Nat.cast_nonneg μ.degree : (0 : ℝ) ≤ _)]) hPowEqMulNonneg_14
      · simp
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have hUnivEqHcard : ((addSubmonoidIffCoeff r m).card : ℝ) ≤ ((r : ℝ) + 1) ^ m := by exact_mod_cast hcard
    have hFilterEqBy_6 : (((addSubmonoidIffCoeff r m).filter fun μ => μ.degree = μ i₁).card : ℝ) ≤ m := by
      exact_mod_cast hpure
    have hT : (2 : ℝ) ≤ r + indicatorIdentity_2 F := by linarith
    have k1Impl := mul_le_mul_of_nonneg_right hUnivEqHcard
      (by positivity : (0 : ℝ) ≤ (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + indicatorIdentity_2 F) + 3 * m))
    have k2Impl : (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + indicatorIdentity_2 F) + 3 * m) ≤
        40 * m ^ 4 * (r + indicatorIdentity_2 F) := by
      have f1 : (m : ℝ) ^ 2 ≤ m ^ 4 := pow_le_pow_right₀ hM1 (by norm_num)
      have f2 : (m : ℝ) ^ 4 * 2 ≤ m ^ 4 * (r + indicatorIdentity_2 F) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
      have f3Impl : (0 : ℝ) ≤ (m : ℝ) ^ 4 := by positivity
      linarith
    have k3 := mul_le_mul_of_nonneg_left k2Impl (by positivity : (0 : ℝ) ≤ ((r : ℝ) + 1) ^ m)
    have k4 := mul_le_mul_of_nonneg_right hFilterEqBy_6
      (mul_nonneg (by positivity) hPowEqMulNonneg_14 : (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) ^ 3 * logInProof_4 F))
    linarith

end Arithmetic.AllDegreesForm
