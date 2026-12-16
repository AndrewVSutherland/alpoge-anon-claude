import P.NumberFieldAbc.RingOfIntegersGenerators.HouseDegree
import P.NumberFieldAbc.RingOfIntegersGenerators.CoeffAdd

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial Finset CoeffAddConstantCoeffMapTheory

section ProjectiveVarietiesMeasurableSet

private lemma mvPolynomialIdentity_262 {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (a : Fin r → R)
    (h : Fin r → MvPolynomial (Fin r) R) (ha : a i₁ = 0) (hh : h i₁ = 0) :
    mvPolynomialInProof_120 i₁ a h i₁ = X i₁ := by
  simp [mvPolynomialInProof_120, ha, hh]

private lemma constantCoeffEqAeval {F : Type} [Field F] {r : ℕ}
    (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : constantCoeff (mvPolynomialInProof_25 s P) = aeval s P := by
  unfold mvPolynomialInProof_25
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp]; simp

private lemma mvPolynomialEqMonomial_2 {R : Type} [CommRing R] {r : ℕ} (s : Finset (Fin r)) (e : Fin r → ℕ) :
    ∏ i ∈ s, (X i : MvPolynomial (Fin r) R) ^ e i =
      monomial (∑ i ∈ s, Finsupp.single i (e i)) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih, X_pow_eq_monomial, monomial_mul_monomial, one_mul]

private lemma mvPolynomialEqRange_4 {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (c : R) (a : ℕ) :
    (C c + X i₁ : MvPolynomial (Fin r) R) ^ a =
      ∑ k ∈ range (a + 1), C (c ^ (a - k) * (a.choose k : R)) * X i₁ ^ k := by
  rw [add_comm, add_pow]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, map_natCast]; ring

private lemma univErase_9 {r : ℕ} (i₁ : Fin r) (μ : Fin r →₀ ℕ) :
    let b := ∑ i ∈ univ.erase i₁, Finsupp.single i (μ i)
    b i₁ = 0 ∧ (∀ j, j ≠ i₁ → b j = μ j) ∧ μ = Finsupp.single i₁ (μ i₁) + b := by
  classical
  intro b
  have hb : ∀ j, b j = if j = i₁ then 0 else μ j := by
    intro j
    simp only [b, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    rw [sum_ite_eq']
    by_cases hj : j = i₁ <;> simp [hj]
  refine ⟨by rw [hb, ite_eq_left rfl], fun j hj => by rw [hb, ite_eq_right hj], ?_⟩
  ext j
  rw [Finsupp.add_apply, hb, Finsupp.single_apply]
  by_cases hj : j = i₁
  · subst hj; simp
  · simp [hj, Ne.symm hj]

private lemma univIdentity_31 {R : Type} [CommRing R] {r : ℕ} (i₁ i₂ : Fin r) (hNeInProof : i₁ ≠ i₂)
    (c : R) (μ ν : Fin r →₀ ℕ) :
    (ν = μ → ((C c + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i :
        MvPolynomial (Fin r) R).coeff ν = 1) ∧
    (ν ≠ μ → ¬ DegreeMvPolynomialCondition i₁ i₂ ν μ → ((C c + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i :
        MvPolynomial (Fin r) R).coeff ν = 0) := by
  classical
  obtain ⟨hb1, hbj, hμ⟩ := univErase_9 i₁ μ
  set b := ∑ i ∈ univ.erase i₁, Finsupp.single i (μ i) with hBEqMatrix
  set a := μ i₁ with hAEqAdd_2
  have hcoeff : ((C c + X i₁) ^ a * ∏ i ∈ univ.erase i₁, X i ^ μ i :
      MvPolynomial (Fin r) R).coeff ν = if b ≤ ν then ∑ k ∈ range (a + 1),
        c ^ (a - k) * (a.choose k : R) * (if Finsupp.single i₁ k = ν - b then 1 else 0) else 0 := by
    rw [mvPolynomialEqMonomial_2, ← hBEqMatrix, mvPolynomialEqRange_4, coeff_mul_monomial']
    split_ifs with h
    · rw [mul_one, coeff_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [coeff_C_mul, coeff_X_pow]
    · rfl
  have hform : ∀ k, b + Finsupp.single i₁ k = Finsupp.single i₁ k + b := fun k => add_comm _ _
  refine ⟨fun hνμ => ?_, fun hνμ hE => ?_⟩
  · rw [hcoeff, hνμ, ite_eq_left (by rw [hμ]; exact le_add_self)]
    have hsub : μ - b = Finsupp.single i₁ a := by
      conv_lhs => rw [hμ]
      rw [add_tsub_cancel_right]
    rw [hsub, sum_eq_single a]
    · simp
    · intro k _ hk
      rw [ite_eq_right fun h => hk (Finsupp.single_injective i₁ h), mul_zero]
    · intro h; exact absurd (mem_range.2 (Nat.lt_succ_self a)) h
  · rw [hcoeff]
    split_ifs with hAddIdentityIdentity
    · refine sum_eq_zero fun k hk => ?_
      rw [ite_eq_right, mul_zero]
      intro hk'
      have hν : ν = Finsupp.single i₁ k + b := by rw [hk', tsub_add_cancel_of_le hAddIdentityIdentity]
      have hka : k ≤ a := Nat.lt_succ_iff.1 (mem_range.1 hk)
      rcases lt_or_eq_of_le hka with hlt | heq
      · apply hE
        right
        have e1 : ν i₁ = k := by rw [hν]; simp [hb1]
        have e2 : ν i₂ = μ i₂ := by
          rw [hν, hμ]; simp [hNeInProof]
        have e3Impl : ν.degree = k + b.degree := by rw [hν, map_add, Finsupp.degree_single]
        have e4 : μ.degree = a + b.degree := by
          conv_lhs => rw [hμ]
          rw [map_add, Finsupp.degree_single]
        refine ⟨?_, e2, ?_⟩
        · rw [e1, e3Impl, e4]; omega
        · rw [e1]; omega
      · exact hνμ (by rw [hν, heq, ← hμ])
    · rfl

end ProjectiveVarietiesMeasurableSet

section Bounds

private lemma degreeIff_3 {r m : ℕ} (μ : Fin r →₀ ℕ) :
    μ ∈ addSubmonoidIffCoeff r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [addSubmonoidIffCoeff, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true,
    Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact hk
  · intro h; exact ⟨_, h, rfl⟩

private lemma notUnfold_2 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ¬ DegreeMvPolynomialCondition i₁ i₂ μ μ := by
  unfold DegreeMvPolynomialCondition DegreeMvPoCondition; omega

private lemma notUnfold {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ¬ DegreeMvPoCondition i₁ i₂ 0 μ := by
  unfold DegreeMvPoCondition; simp

private lemma degreeIdentity_10 {r : ℕ} {i₁ i₂ : Fin r} {μ : Fin r →₀ ℕ}
    (h : DegreeMvPolynomialCondition i₁ i₂ 0 μ) : μ.degree = μ i₁ := by
  have hle := Finsupp.le_degree i₁ μ
  unfold DegreeMvPolynomialCondition DegreeMvPoCondition at h; simp at h; omega

private lemma logNonneg_34 {m r : ℕ} {ℓ β A : ℝ} (hm : 2 ≤ m) (hℓ : 0 ≤ ℓ) (hβ : 0 ≤ β)
    (hA : ℓ + 3 * β + 3 * m * (r + 3) ≤ A) :
    (m : ℝ) ^ r * Real.exp β * ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (6 * m ^ 2 * A) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hMLeR_2 : (m : ℝ) ^ r ≤ Real.exp (r * m) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Real.add_one_le_exp (m : ℝ)]) r
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have ha : (m : ℝ) ^ r * Real.exp β ≤ Real.exp (r * m + β) := by
    rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right hMLeR_2 (Real.exp_pos _).le
  have ha1Impl : 1 + (m : ℝ) ^ r * Real.exp β ≤ Real.exp (r * m + β + 1) := by
    have h1 : 1 ≤ Real.exp (r * m + β) := Real.one_le_exp (by positivity)
    rw [Real.exp_add (r * m + β) 1]
    nlinarith [mul_le_mul_of_nonneg_left he1 (Real.exp_pos (r * m + β)).le]
  have hY : 4 * Real.exp (ℓ + A) ≤ Real.exp (ℓ + A + 2) := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [mul_le_mul he1 he1 (by norm_num) (Real.exp_pos 1).le]
    calc 4 * Real.exp (ℓ + A) ≤ Real.exp 2 * Real.exp (ℓ + A) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = Real.exp (ℓ + A + 2) := by rw [← Real.exp_add]; ring_nf
  have hSubgroupZModEqSubmodule : (4 * Real.exp (ℓ + A)) ^ m ≤ Real.exp (m * (ℓ + A + 2)) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) hY m
  have hK : (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m ≤
      Real.exp (r * m + β + 1 + m * (ℓ + A + 2)) := by
    calc _ ≤ Real.exp (r * m + β + 1) * Real.exp (m * (ℓ + A + 2)) :=
          mul_le_mul ha1Impl hSubgroupZModEqSubmodule (by positivity) (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  have hExpBound_11 : ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (m * (r * m + β + 1 + m * (ℓ + A + 2))) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) hK m
  have hallImpl : (m : ℝ) ^ r * Real.exp β *
      ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (r * m + β + m * (r * m + β + 1 + m * (ℓ + A + 2))) := by
    calc _ ≤ Real.exp (r * m + β) * Real.exp (m * (r * m + β + 1 + m * (ℓ + A + 2))) :=
          mul_le_mul ha hExpBound_11 (by positivity) (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  refine hallImpl.trans (Real.exp_le_exp.2 ?_)
  have hm2Impl : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg _
  have isCoprimeAlgebraMap_2 := mul_le_mul_of_nonneg_left hA hm2Impl
  have e1 : (r : ℝ) * m ≤ m ^ 3 * r := by nlinarith [mul_nonneg hr0 (by linarith : (0:ℝ) ≤ m - 1)]
  have e2 : (m : ℝ) * (r * m) ≤ m ^ 3 * r := by
    nlinarith [mul_nonneg hr0 (by linarith : (0:ℝ) ≤ m - 1)]
  have e3Impl : β ≤ m ^ 2 * β := by nlinarith [mul_nonneg hβ (by nlinarith : (0:ℝ) ≤ (m:ℝ) ^ 2 - 1)]
  have e4 : (m : ℝ) * β ≤ m ^ 2 * β := by
    nlinarith [mul_nonneg hβ (by nlinarith : (0:ℝ) ≤ (m:ℝ) ^ 2 - m)]
  have e5 : (m : ℝ) ≤ m ^ 3 := by nlinarith
  have e6 : (m : ℝ) ^ 2 ≤ m ^ 3 := by nlinarith
  nlinarith

private lemma supportHouseLeDegree {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ A : ℝ)
    {i₁ i₂ : Fin r} (hNeInProof : i₁ ≠ i₂) (μ : Fin r →₀ ℕ) (Γ : Fin r → MvPolynomial (Fin r) F)
    (h1 : supportHouse_3 ℓ (Γ i₁) ≤ 8 * Real.exp (ℓ - A)) (h2 : supportHouse_3 ℓ (Γ i₂) ≤ 8 * Real.exp (ℓ + A))
    (h3 : ∀ i, i ≠ i₂ → supportHouse_3 ℓ (Γ i) ≤ 8 * Real.exp ℓ) :
    supportHouse_3 ℓ (∏ i, Γ i ^ μ i) ≤
      8 ^ μ.degree * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A) := by
  classical
  set w : Fin r → ℝ := fun i => if i = i₁ then -A else if i = i₂ then A else 0 with hw
  have hΓ : ∀ i, supportHouse_3 ℓ (Γ i) ≤ 8 * Real.exp (ℓ + w i) := by
    intro i
    by_cases hi1 : i = i₁
    · subst hi1; simpa [hw, sub_eq_add_neg] using h1
    · by_cases hi2Impl : i = i₂
      · subst hi2Impl; simpa [hw, hi1] using h2
      · simpa [hw, hi1, hi2Impl] using h3 i hi2Impl
  have hptImpl : ∀ i, (μ i : ℝ) * (ℓ + w i) = ℓ * μ i + ((if i = i₁ then -((μ i₁ : ℝ) * A) else 0) +
      (if i = i₂ then (μ i₂ : ℝ) * A else 0)) := by
    intro i
    by_cases hi1 : i = i₁
    · subst hi1; simp [hw, hNeInProof]; ring
    · by_cases hi2Impl : i = i₂
      · subst hi2Impl; simp [hw, hi1]; ring
      · simp [hw, hi1, hi2Impl]; ring
  have hsum : ∑ i, (μ i : ℝ) * (ℓ + w i) = ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A := by
    rw [sum_congr rfl fun i _ => hptImpl i, sum_add_distrib, sum_add_distrib, ← mul_sum]
    simp only [sum_ite_eq', mem_univ, ite_true, Finsupp.degree_eq_sum, Nat.cast_sum]
    ring
  calc supportHouse_3 ℓ (∏ i, Γ i ^ μ i) ≤ ∏ i, supportHouse_3 ℓ (Γ i ^ μ i) := prodBound_2 _ _ _
    _ ≤ ∏ i, (8 * Real.exp (ℓ + w i)) ^ μ i :=
        prod_le_prod₀ (fun i _ => valueNonneg_41 _ _) fun i _ =>
          (powBoundInProof_62 _ _ _).trans (pow_le_pow_left₀ (valueNonneg_41 _ _) (hΓ i) _)
    _ = 8 ^ μ.degree * Real.exp (∑ i, (μ i : ℝ) * (ℓ + w i)) := by
      rw [Real.exp_sum, Finsupp.degree_eq_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [mul_pow, Real.exp_nat_mul]
    _ = _ := by rw [hsum]

private lemma supportHouseLePow {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F}
    {i₁ i₂ : Fin r} {β A : ℝ} (N : MvPolynomialHouseExpHouseData s m i₁ i₂ β A) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hA : 0 ≤ A)
    (hSubringMembership_2 : β ≤ A) (hm : 1 ≤ m) (i : Fin r) :
    supportHouse_3 ℓ (N.supportMemIdeal i) ≤ (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m := by
  set ι := algebraMap (𝓞 F) F
  set y : Fin r → MvPolynomial (Fin r) F := fun j => map ι (X j - C (N.a j) * X i₁) with hy
  have matrixInProof_954 : N.supportMemIdeal i = y i + aeval y (map ι (N.h i)) := by
    simp only [MvPolynomialHouseExpHouseData.supportMemIdeal, mvPolynomialInProof_120, polynomialIdentity_10, map_add, aeval_X, y, ι]
  set Y := 4 * Real.exp (ℓ + A) with hAlgebraMapEqAeval
  have hHahnSeriesIdentity : 1 ≤ Y := by
    have := Real.one_le_exp (by linarith : 0 ≤ ℓ + A); rw [hAlgebraMapEqAeval]; linarith
  have hX : ∀ j, supportHouse_3 ℓ (X j : MvPolynomial (Fin r) F) ≤ Real.exp ℓ := by
    intro j
    have h := monomialLeHouse (F := F) ℓ (Finsupp.single j 1) 1
    rw [← X, Finsupp.degree_single, Nat.cast_one, mul_one] at h
    exact h.trans (by have := houseLeOne (F := F); nlinarith [Real.exp_pos ℓ])
  have ha : ∀ j, house (ι (N.a j)) ≤ 3 * Real.exp A := by
    intro j
    by_cases hj : j = i₂
    · subst hj; exact houseLeB_2 _ fun w => (N.hExpBound_3 w).2
    · have := N.leSupMemUnivLe j hj
      have h2 : Real.exp β ≤ Real.exp A := Real.exp_le_exp.2 hSubringMembership_2
      have h3 := Real.exp_pos A
      exact this.trans (by linarith)
  have hyjImpl : ∀ j, supportHouse_3 ℓ (y j) ≤ Y := by
    intro j
    have e : y j = X j - C (ι (N.a j)) * X i₁ := by simp [y]
    rw [e]
    refine (subLeAdd_2 _ _ _).trans ?_
    have h1 := (mulBoundInProof_10 ℓ (C (ι (N.a j))) (X i₁)).trans
      (mul_le_mul ((mvPolynomialLeHouse _ _).trans (ha j)) (hX i₁) (valueNonneg_41 _ _) (by positivity))
    have h2 := hX j
    have hexpImpl : Real.exp (ℓ + A) = Real.exp ℓ * Real.exp A := Real.exp_add ℓ A
    have hA1 : 1 ≤ Real.exp A := Real.one_le_exp hA
    rw [hAlgebraMapEqAeval, hexpImpl]
    nlinarith [Real.exp_pos ℓ]
  have hh : supportHouse_3 ℓ (aeval y (map ι (N.h i))) ≤ (m : ℝ) ^ r * Real.exp β * Y ^ m := by
    refine aevalLeSupport_2 ℓ y _ (fun κ hκ => ?_) (fun κ => ?_) hyjImpl hHahnSeriesIdentity
    · have hκ' := support_map_subset _ _ hκ
      have := le_totalDegree hκ'
      have h2 := (N.hTotalDegreeLtM i).2
      have h3 : κ.degree = κ.sum fun _ e => e := Finsupp.degree_apply κ
      omega
    · rw [coeff_map]; exact N.h_le i κ
  rw [matrixInProof_954]
  refine (addBound_36 _ _ _).trans ?_
  have hSubgroupZModEqSubmodule : Y ≤ Y ^ m := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ m := pow_le_pow_right₀ hHahnSeriesIdentity hm
  have := hyjImpl i
  nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ Y) m]

end Bounds

private lemma constantCoeffIdentity_13 {R : Type} [CommRing R] {r r' : ℕ}
    {Φ : Fin r' → MvPolynomial (Fin r) R} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (f : MvPolynomial (Fin r') R) : constantCoeff (aeval Φ f) = constantCoeff f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, hΦ n]; simp

theorem algebraMapMvPolynomial_5 : ArithmeticAllDegreesFormCondition_47 := by
  intro hSR hMC F _ _ r m s i₁ i₂ ℓ β A N Φ γ hNeInProof hℓ hβ hA hinv hValueNonneg_24 hγ hcov μ hμ M
  classical
  set ι : 𝓞 F →+* F := algebraMap (𝓞 F) F with hι
  set G := mvPolynomialInProof_120 i₁ N.a N.h with hG
  set G' : Fin r → MvPolynomial (Fin r) F := fun i => map ι (G i) with hG'
  set Φ' : Fin r → MvPolynomial (Fin r) F := fun i => map ι (Φ i) with latticeInProof_18
  have hDiscriminantIdentity : ConstantCoeffMvPolynomialCondition m Φ' G' := constantCoeffMapMapZeroGt ι hinv
  have mvPowerSeriesConstantCoeff_4 : ∀ i, constantCoeff (Φ' i) = 0 := fun i => (hDiscriminantIdentity.1 i).1
  have hG0Impl : ∀ i, constantCoeff (G' i) = 0 := fun i => (hDiscriminantIdentity.1 i).2
  have hInjectiveEqIsFractionRing : Function.Injective ι := RingOfIntegers.coe_injective
  obtain ⟨hμ1, hμm⟩ := (degreeIff_3 μ).1 hμ
  have hm2Impl : 2 ≤ m := by omega
  have hA0Impl : 0 ≤ A := by nlinarith
  have hSubringMembership_2 : β ≤ A := by nlinarith
  obtain ⟨Γ, hunitInProof_4, hOneBound_42, hAddEqAddBound_2, hRealIdentity_2⟩ := hSR F r m s i₁ i₂ ℓ β A N hNeInProof hℓ hβ hA
  have hMon : ∀ ν : Fin r →₀ ℕ, ν.degree < m → ¬ DegreeMvPoCondition i₁ i₂ ν μ →
      (aeval Φ' (∏ i, Γ i ^ μ i)).coeff ν = if ν = μ then 1 else 0 :=
    fun ν hν hD => hMC F r m i₁ i₂ Φ' G' Γ hNeInProof hDiscriminantIdentity hunitInProof_4 μ ν hν hD
  have hrel : ∀ i, ∃ P : MvPolynomial (Fin r) ℤ, i ≠ i₁ → DegreeCoeffCondition m (mvPolynomialInProof_25 s P) (G i) := by
    intro i
    by_cases hi : i = i₁
    · exact ⟨0, fun h => absurd hi h⟩
    · obtain ⟨P, hP⟩ := N.rel i hi; exact ⟨P, fun _ => hP⟩
  choose PrImpl primeInProof_32 using hrel
  have hGX : G' i₁ = X i₁ := by
    simp only [G', G, mvPolynomialIdentity_262 i₁ N.a N.h N.first.1 N.first.2, map_X]
  have hSingleEqHahnSeries : ∀ i, DegreeCoeffCondition m (aeval Φ' (G' i)) (X i) := by
    intro i; have := (hDiscriminantIdentity.2 (X i)).1; rwa [aeval_X] at this
  set pure : Prop := μ.degree = μ i₁ with hpure
  set Q : MvPolynomial (Fin r) ℤ :=
    if pure then 0 else X i₁ ^ μ i₁ * ∏ i ∈ univ.erase i₁, PrImpl i ^ μ i with hQ
  set countableAlgebraicNumbers := aeval Φ' (map ι (mvPolynomialInProof_25 s Q)) with hBoundedDegreeIdentity_3
  have hPure : pure → countableAlgebraicNumbers = 0 := by
    intro h; simp [countableAlgebraicNumbers, Q, h, mvPolynomialInProof_25]
  have hDegreeStrictBound : ¬ pure → ∀ ν : Fin r →₀ ℕ, ν.degree < m →
      (ν = μ → countableAlgebraicNumbers.coeff ν = 1) ∧ (ν ≠ μ → ¬ DegreeMvPolynomialCondition i₁ i₂ ν μ → countableAlgebraicNumbers.coeff ν = 0) := by
    intro hp ν hν
    set Ψ : MvPolynomial (Fin r) ℤ →+* MvPolynomial (Fin r) F :=
      (aeval Φ').toRingHom.comp ((map ι).comp (aeval fun i => C (s i) + X i).toRingHom) with hΨ
    have hUnivIdentity_25 : countableAlgebraicNumbers = Ψ (X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, Ψ (PrImpl i) ^ μ i := by
      rw [hBoundedDegreeIdentity_3, hQ, ite_eq_right hp]
      change Ψ (X i₁ ^ μ i₁ * ∏ i ∈ univ.erase i₁, PrImpl i ^ μ i) = _
      rw [map_mul, map_pow, map_prod]
      simp_rw [map_pow]
    have hAddEqBy_13 : DegreeCoeffCondition m (Ψ (X i₁)) (C (ι (s i₁)) + X i₁) := by
      have e : Ψ (X i₁) = C (ι (s i₁)) + aeval Φ' (G' i₁) := by
        rw [hGX]; simp [Ψ]
      rw [e]; exact coeffAdd (arithmeticAllDegreesForm_30 m _) (hSingleEqHahnSeries i₁)
    have hPowEqBy_98 : ∀ i ∈ univ.erase i₁, DegreeCoeffCondition m (Ψ (PrImpl i) ^ μ i) (X i ^ μ i) := by
      intro i hi
      have hi' : i ≠ i₁ := ne_of_mem_erase hi
      refine succPowSucc_6 (arithmeticAllDegreesForm_34 ?_ (hSingleEqHahnSeries i)) _
      exact aevalInProof_6 mvPowerSeriesConstantCoeff_4 (coeffMap ι (primeInProof_32 i hi'))
    have hJImpl : DegreeCoeffCondition m countableAlgebraicNumbers ((C (ι (s i₁)) + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i) := by
      rw [hUnivIdentity_25]; exact coeffMulSumCongr (succPowSucc_6 hAddEqBy_13 _) (prodMembership_4 _ hPowEqBy_98)
    obtain ⟨h1, h2⟩ := univIdentity_31 i₁ i₂ hNeInProof (ι (s i₁)) μ ν
    exact ⟨fun e => (hJImpl ν hν).trans (h1 e), fun e hE => (hJImpl ν hν).trans (h2 e hE)⟩
  set lead : 𝓞 F := if pure then γ else 1 with hlead
  set W : MvPolynomial (Fin r) F := C (ι ((M : 𝓞 F) * lead)) * ∏ i, Γ i ^ μ i with hW
  set cW := aeval Φ' W with hcWImpl
  have hDegree_2 : ∀ ν : Fin r →₀ ℕ, ν.degree < m → ¬ DegreeMvPoCondition i₁ i₂ ν μ →
      cW.coeff ν = if ν = μ then ι ((M : 𝓞 F) * lead) else 0 := by
    intro ν hν hD
    rw [hcWImpl, hW, map_mul, aeval_C, algebraMap_eq, coeff_C_mul, hMon ν hν hD]
    split_ifs <;> simp
  choose cardIdentity_2 hzr using fun ν : Fin r →₀ ℕ =>
    houseBound_16 γ hValueNonneg_24 (cW.coeff ν - (M : F) * countableAlgebraicNumbers.coeff ν)
  set S := (addSubmonoidIffCoeff r m).filter fun ν => DegreeMvPolynomialCondition i₁ i₂ ν μ with hS
  have algebraMapInProof_178 : μ ∉ S := fun h => notUnfold_2 i₁ i₂ μ (mem_filter.1 h).2
  obtain ⟨z, hz⟩ : ∃ z : MvPolynomial (Fin r) (𝓞 F),
      z = ∑ ν ∈ S, monomial ν (cardIdentity_2 ν) + (if pure then monomial μ (M : 𝓞 F) else 0) := ⟨_, rfl⟩
  have hCoeffMemS : ∀ ν ∈ S, z.coeff ν = cardIdentity_2 ν := by
    intro ν hν
    have hne' : μ ≠ ν := fun h => algebraMapInProof_178 (h ▸ hν)
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, hν, hne']
  have hCoeffEqPure : z.coeff μ = if pure then (M : 𝓞 F) else 0 := by
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, algebraMapInProof_178]
  have hzo : ∀ ν, ν ∉ S → ν ≠ μ → z.coeff ν = 0 := by
    intro ν hν hne'
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, hν, Ne.symm hne']
  obtain ⟨P', hP'⟩ := hγ (aeval G z)
  set P : MvPolynomial (Fin r) ℤ := C M * Q + P' with hP
  set T := map ι (mvPolynomialInProof_25 s P) with hT
  have hSpanIdentity_6 : T = C (M : F) * map ι (mvPolynomialInProof_25 s Q) + map ι (mvPolynomialInProof_25 s P') := by
    simp [T, P, mvPolynomialInProof_25]
  have hcoord : ∀ ν : Fin r →₀ ℕ, ν.degree < m →
      (aeval Φ' T).coeff ν = (M : F) * countableAlgebraicNumbers.coeff ν + ι γ * ι (z.coeff ν) := by
    have h1 : DegreeCoeffCondition m (map ι (mvPolynomialInProof_25 s P')) (C (ι γ) * aeval G' (map ι z)) := by
      have := coeffMap ι hP'
      rwa [map_mul, map_C, polynomialIdentity_10] at this
    have h2 : DegreeCoeffCondition m (aeval Φ' (map ι (mvPolynomialInProof_25 s P'))) (C (ι γ) * map ι z) := by
      refine arithmeticAllDegreesForm_34 (aevalInProof_6 mvPowerSeriesConstantCoeff_4 h1) ?_
      rw [map_mul, aeval_C, algebraMap_eq]
      exact coeffMulSumCongr (arithmeticAllDegreesForm_30 m _) (hDiscriminantIdentity.2 _).1
    intro ν hν
    rw [hSpanIdentity_6, map_add, map_mul, aeval_C, algebraMap_eq, coeff_add', coeff_C_mul, h2 ν hν,
      coeff_C_mul, coeff_map]
  obtain ⟨e, he⟩ : ∃ e : (Fin r →₀ ℕ) → F,
      e = fun ν => ι γ * ι (cardIdentity_2 ν) + (M : F) * countableAlgebraicNumbers.coeff ν - cW.coeff ν := ⟨_, rfl⟩
  have hHouseEqBy_3 : ∀ ν, house (e ν) ≤ Real.exp β := by
    intro ν
    have h : e ν = -((cW.coeff ν - (M : F) * countableAlgebraicNumbers.coeff ν) - (γ : F) * (cardIdentity_2 ν : F)) := by
      rw [he]; ring
    rw [h, houseIdentity]; exact (hzr ν).trans hcov
  obtain ⟨E, hE⟩ : ∃ E : MvPolynomial (Fin r) F, E = ∑ ν ∈ S, monomial ν (e ν) := ⟨_, rfl⟩
  have hEcImpl : ∀ κ, E.coeff κ = if κ ∈ S then e κ else 0 := by
    intro κ; rw [hE]; simp [coeff_monomial]
  have hByIdentity_227 : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → ¬ DegreeMvPoCondition i₁ i₂ κ μ := by
    intro κ hκ hS' hD
    by_cases h0 : κ.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff κ).1 h0] at hD; exact notUnfold i₁ i₂ μ hD
    · exact hS' (mem_filter.2 ⟨(degreeIff_3 κ).2 ⟨by omega, hκ⟩, Or.inl hD⟩)
  have hByIdentity_142 : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → ¬ pure → ¬ DegreeMvPolynomialCondition i₁ i₂ κ μ := by
    intro κ hκ hS' hp hEImpl
    by_cases h0 : κ.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff κ).1 h0] at hEImpl; exact hp (degreeIdentity_10 hEImpl)
    · exact hS' (mem_filter.2 ⟨(degreeIff_3 κ).2 ⟨by omega, hκ⟩, hEImpl⟩)
  have hCoeffIdentity_46 : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → κ ≠ μ → countableAlgebraicNumbers.coeff κ = 0 := by
    intro κ hκ hS' hne'
    by_cases hp : pure
    · rw [hPure hp, mvPolynomialEqZero_19]
    · exact (hDegreeStrictBound hp κ hκ).2 hne' (hByIdentity_142 κ hκ hS' hp)
  have hJ2 : DegreeCoeffCondition m (aeval Φ' T) (cW + E) := by
    intro κ hκ
    rw [hcoord κ hκ, coeff_add', hEcImpl]
    by_cases hIntermediateFieldEqTop_4 : κ ∈ S
    · rw [ite_eq_left hIntermediateFieldEqTop_4, hCoeffMemS κ hIntermediateFieldEqTop_4, he]; ring
    · rw [ite_eq_right hIntermediateFieldEqTop_4, add_zero, hDegree_2 κ hκ (hByIdentity_227 κ hκ hIntermediateFieldEqTop_4)]
      by_cases hCase : κ = μ
      · rw [ite_eq_left hCase, hCase, hCoeffEqPure]
        by_cases hp : pure
        · rw [hPure hp, mvPolynomialEqZero_19]; simp [lead, hp]; ring
        · rw [(hDegreeStrictBound hp μ hμm).1 rfl]; simp [lead, hp]
      · rw [ite_eq_right hCase, hCoeffIdentity_46 κ hκ hIntermediateFieldEqTop_4 hCase, hzo κ hIntermediateFieldEqTop_4 hCase]; simp
  have hTSubsetIcc : DegreeCoeffCondition m T (W + aeval G' E) := by
    have h1 : DegreeCoeffCondition m T (aeval G' (aeval Φ' T)) := arithmeticAllDegreesForm_40 (hDiscriminantIdentity.2 T).2
    have h2 : DegreeCoeffCondition m (aeval G' (aeval Φ' T)) (aeval G' (cW + E)) := aevalInProof_6 hG0Impl hJ2
    have h3 : DegreeCoeffCondition m (aeval G' (cW + E)) (W + aeval G' E) := by
      rw [map_add]; exact coeffAdd (hDiscriminantIdentity.2 W).2 (arithmeticAllDegreesForm_30 m _)
    exact arithmeticAllDegreesForm_34 h1 (arithmeticAllDegreesForm_34 h2 h3)
  have hAevalIdentity_107 : ∀ ν, ι ((aeval Φ (mvPolynomialInProof_25 s P)).coeff ν) = (aeval Φ' T).coeff ν := by
    intro ν; rw [← coeff_map, polynomialIdentity_10]
  have hDegreeEqMapZero : (0 : Fin r →₀ ℕ).degree < m := by rw [map_zero]; omega
  have h0S : (0 : Fin r →₀ ℕ) ∉ S := fun h => by
    have := (degreeIff_3 _).1 (mem_filter.1 h).1; rw [map_zero] at this; omega
  have hLe_118 : (0 : Fin r →₀ ℕ) ≠ μ := fun h => by rw [← h, map_zero] at hμ1; omega
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  ·
    rw [evalEqZero_4, RingHom.mem_ker]
    apply hInjectiveEqIsFractionRing
    rw [map_zero]
    have h : ι (aeval s P) = (aeval Φ' T).coeff 0 := by
      rw [← constantCoeffEqAeval, ← constantCoeff_map, ← hT, ← constantCoeffIdentity_13 mvPowerSeriesConstantCoeff_4,
        constantCoeff_eq]
    rw [h, hcoord 0 hDegreeEqMapZero, hCoeffIdentity_46 0 hDegreeEqMapZero h0S hLe_118, hzo 0 h0S hLe_118]
    simp
  ·
    apply hInjectiveEqIsFractionRing
    rw [hAevalIdentity_107, hcoord μ hμm, hCoeffEqPure]
    by_cases hp : pure
    · rw [hPure hp, mvPolynomialEqZero_19, ite_eq_left hp, hlead, ite_eq_left hp, map_mul, map_intCast]
      ring
    · rw [(hDegreeStrictBound hp μ hμm).1 rfl, ite_eq_right hp, hlead, ite_eq_right hp]
      simp
  ·
    intro ν hν hne' hEImpl
    have hPowBound_82 : ν ∉ S := fun h => hEImpl (mem_filter.1 h).2
    have hSubmoduleChartIdentity_3 := ((degreeIff_3 ν).1 hν).2
    apply hInjectiveEqIsFractionRing
    rw [hAevalIdentity_107, hcoord ν hSubmoduleChartIdentity_3, hCoeffIdentity_46 ν hSubmoduleChartIdentity_3 hPowBound_82 hne', hzo ν hPowBound_82 hne']
    simp
  ·
    intro κ hκ
    have hc : (((mvPolynomialInProof_25 s P).coeff κ : 𝓞 F) : F) = W.coeff κ + (aeval G' E).coeff κ := by
      rw [← coeff_add', ← hTSubsetIcc κ hκ, hT, coeff_map]
    have hK1 : 1 ≤ (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m := by
      have h1 : 1 ≤ 1 + (m : ℝ) ^ r * Real.exp β := by
        have := Real.exp_pos β; have := pow_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) r; nlinarith
      have h2 : 1 ≤ (4 * Real.exp (ℓ + A)) ^ m := by
        apply one_le_pow₀
        have := Real.one_le_exp (by linarith : 0 ≤ ℓ + A); linarith
      nlinarith
    have realInProof_64 : supportHouse_3 ℓ (aeval G' E) ≤ Real.exp (6 * m ^ 2 * A) := by
      refine (aevalLeSupport_2 ℓ G' E (fun ν hν => ?_) (fun ν => ?_)
        (fun i => supportHouseLePow N ℓ hℓ hA0Impl hSubringMembership_2 (by omega) i) hK1).trans
        (logNonneg_34 hm2Impl hℓ hβ hA)
      · have hν' := mem_support_iff.1 hν
        rw [hEcImpl] at hν'
        split_ifs at hν' with hPowBound_82
        · exact ((degreeIff_3 ν).1 (mem_filter.1 hPowBound_82).1).2
        · exact absurd rfl hν'
      · rw [hEcImpl]; split_ifs
        · exact hHouseEqBy_3 ν
        · rw [numberFieldEqZero]; exact (Real.exp_pos β).le
    have hi'0InProof : house (ι ((M : 𝓞 F) * lead)) ≤
        |(M : ℝ)| * (if μ.degree = μ i₁ then house (γ : F) else 1) := by
      rw [map_mul, map_intCast]
      refine (house_mul_le _ _).trans (mul_le_mul (houseBound_7 M) ?_ (house_nonneg _)
        (abs_nonneg _))
      rw [hlead]
      split_ifs
      · exact le_rfl
      · rw [map_one]; exact houseLeOne
    have clsInProof_10 := supportHouseLeDegree ℓ A hNeInProof μ Γ hOneBound_42 hAddEqAddBound_2 hRealIdentity_2
    have h8Impl : (8 : ℝ) ^ μ.degree ≤ 8 ^ m := pow_le_pow_right₀ (by norm_num) hμm.le
    have hSupportHouseLeDegree : supportHouse_3 ℓ W ≤ |(M : ℝ)| * ((if μ.degree = μ i₁ then house (γ : F) else 1) *
        8 ^ m * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) := by
      rw [hW]
      refine (mulBoundInProof_10 _ _ _).trans ?_
      have hL0Impl : 0 ≤ (if μ.degree = μ i₁ then house (γ : F) else 1) := by
        split_ifs
        · exact house_nonneg _
        · exact zero_le_one
      calc supportHouse_3 ℓ (C (ι ((M : 𝓞 F) * lead))) * supportHouse_3 ℓ (∏ i, Γ i ^ μ i)
          ≤ (|(M : ℝ)| * (if μ.degree = μ i₁ then house (γ : F) else 1)) *
            (8 ^ m * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) := by
            refine mul_le_mul ((mvPolynomialLeHouse _ _).trans hi'0InProof) (clsInProof_10.trans ?_)
              (valueNonneg_41 _ _) (by positivity)
            exact mul_le_mul_of_nonneg_right h8Impl (Real.exp_pos _).le
        _ = _ := by ring
    rw [hc]
    calc house (W.coeff κ + (aeval G' E).coeff κ) * Real.exp (ℓ * κ.degree)
        ≤ (house (W.coeff κ) + house ((aeval G' E).coeff κ)) * Real.exp (ℓ * κ.degree) :=
          mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le
      _ = house (W.coeff κ) * Real.exp (ℓ * κ.degree) +
          house ((aeval G' E).coeff κ) * Real.exp (ℓ * κ.degree) := by ring
      _ ≤ supportHouse_3 ℓ W + supportHouse_3 ℓ (aeval G' E) :=
          add_le_add (houseBound_5 _ _ _) (houseBound_5 _ _ _)
      _ ≤ _ := add_le_add hSupportHouseLeDegree realInProof_64

theorem arithmeticAllDegreesForm_31 : ArithmeticAllDegreesFormCondition_47 := algebraMapMvPolynomial_5

end Arithmetic.AllDegreesForm
