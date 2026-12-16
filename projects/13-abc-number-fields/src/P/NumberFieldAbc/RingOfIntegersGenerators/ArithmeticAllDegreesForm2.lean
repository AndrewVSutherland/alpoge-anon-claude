import P.NumberFieldAbc.RingOfIntegersGenerators.HouseDegree
import P.NumberFieldAbc.RingOfIntegersGenerators.HuFractionalIdeal

namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial

private theorem sumMemCard_4 (hA : MvPolynomialExpCondition_3) {r k : ℕ} {ℓ B : ℝ} {ι : Type}
    (u : Finset ι) (f : ι → MvPolynomial (Fin r) ℤ) (hf : ∀ j ∈ u, DegreeOfCoeffCondition ℓ k (f j) B) :
    DegreeOfCoeffCondition ℓ k (∑ j ∈ u, f j) (u.card * B) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (hA r k k ℓ 0 0).1
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_mul, one_mul,
      add_comm ((u.card : ℝ) * B) B]
    exact (hA r k k ℓ B (u.card * B)).2.2.1 _ _ (hf a (Finset.mem_insert_self a u))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem finrankLeExp_5 {F : Type} [Field F] [NumberField F] {r : ℕ} {s : Fin r → 𝓞 F}
    {ℓ Λ : ℝ} (hP : EqnMonicCondition s ℓ Λ) (hr : 0 < r) :
    8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ ∧ expLog F ≤ Real.exp Λ ∧
      expLog F * Real.exp (cfInProof F) ≤ Real.exp Λ ∧ Real.exp ℓ ≤ Real.exp Λ ∧
      Real.exp r ≤ Real.exp Λ := by
  obtain ⟨hValueNonneg_25, hMulBound_27, hsize⟩ := hP.size
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hd1Impl : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hL : 0 ≤ cfInProof F := div_nonneg (Real.log_nonneg hD) (Nat.cast_nonneg _)
  have hELeL : 1 ≤ Real.exp (cfInProof F) := Real.one_le_exp hL
  have hS : 1 ≤ expLog F := Real.one_le_exp (by positivity)
  have torsionPoints_2 : 2 ≤ Real.exp r := by linarith [Real.add_one_le_exp (r : ℝ)]
  have hd2Impl : 1 ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd1Impl
  have hc : 0 < 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (cfInProof F)) := by positivity
  have hmainImpl : 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (cfInProof F)) *
      Real.exp (cfInProof F) * expLog F * Real.exp r ≤ Real.exp Λ := by
    have h := Real.exp_le_exp.2 hsize
    rwa [Real.exp_add, Real.exp_add, logInProof_4, Real.exp_add, finrankExp, Real.exp_log hc,
      Real.exp_log (by linarith)] at h
  have hde : 1 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.exp (cfInProof F) :=
    one_le_mul_of_one_le_of_one_le hd2Impl hELeL
  have hBallMembership : 1 ≤ Real.exp (cfInProof F) * expLog F := one_le_mul_of_one_le_of_one_le hELeL hS
  have hSLImpl : expLog F * Real.exp (cfInProof F) ≤ Real.exp Λ := by
    calc expLog F * Real.exp (cfInProof F)
        ≤ (6 * ((finrank ℚ F : ℝ) ^ 2 * Real.exp (cfInProof F)) * Real.exp r) *
          (expLog F * Real.exp (cfInProof F)) :=
          le_mul_of_one_le_left (by positivity) (by nlinarith)
      _ = _ := by ring
      _ ≤ _ := hmainImpl
  refine ⟨?_, ?_, hSLImpl, Real.exp_le_exp.2 (by nlinarith), ?_⟩
  · calc 8 * (finrank ℚ F : ℝ) ^ 2
        ≤ (6 * (Real.exp (cfInProof F) * (Real.exp (cfInProof F) * expLog F)) *
          Real.exp r) * (finrank ℚ F : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h1 : 1 ≤ Real.exp (cfInProof F) * (Real.exp (cfInProof F) * expLog F) :=
            one_le_mul_of_one_le_of_one_le hELeL hBallMembership
          nlinarith
      _ = _ := by ring
      _ ≤ _ := hmainImpl
  · nlinarith
  · calc Real.exp r
        ≤ (6 * ((finrank ℚ F : ℝ) ^ 2 * Real.exp (cfInProof F)) *
          (Real.exp (cfInProof F) * expLog F)) * Real.exp r :=
          le_mul_of_one_le_left (by positivity) (by nlinarith)
      _ = _ := by ring
      _ ≤ _ := hmainImpl

theorem hdiffPos : ArithmeticAllDegreesFormCondition_62 := by
  intro hT hJImpl hA hN hV F _ _ r s ℓ Λ δ hP hδ hPowEqLeSelfPow_2 i
  obtain ⟨ω, hω⟩ := finrankFinrankPos_4 F
  obtain ⟨ω', -, hsum, hmul, hHdiff_2, hdiff⟩ := hT F ω hω
  choose z hz using hdiff δ hδ
  obtain ⟨hPowIdentity_128, hESImpl, hSLImpl, hPosInProof, hMulEqJ⟩ := finrankLeExp_5 hP i.pos
  have hd1Impl : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have lift : ∀ x : 𝓞 F, ∃ P : MvPolynomial (Fin r) ℤ,
      DegreeOfCoeffCondition ℓ 1 P (8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) + Real.exp (2 * Λ)) ∧
        aeval s P = x := by
    intro x
    obtain ⟨c, hc, hw⟩ := hV F r s ℓ Λ hP x
    obtain ⟨P, hP1, hP2⟩ := (hN F r 1 1 1 s ℓ _ 0 hP.normLeHeight).2.2 c hw
    exact ⟨P, hP1, hP2.trans hc⟩
  choose Ω mvPowerSeriesPderiv hKInProof_4 using fun j => lift (ω j)
  choose laurentSeries hLz laurentSeriesLift using fun j => lift (z j)
  have h1 : ∀ j, s i * aeval s (Ω j) =
      ∑ k, ((ω.repr (s i * ω j) k : ℤ) : 𝓞 F) * aeval s (Ω k) := by
    intro j
    simp only [hKInProof_4]
    conv_lhs => rw [← ω.sum_repr (s i * ω j)]
    simp only [zsmul_eq_mul]
  have h2 : ∀ k, s i * aeval s (laurentSeries k) =
      ∑ j, ((ω.repr (s i * ω j) k : ℤ) : 𝓞 F) * aeval s (laurentSeries j) := by
    intro k
    simp only [laurentSeriesLift]
    apply RingOfIntegers.ext
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_sum, map_intCast] at hz hmul ⊢
    rw [hz k, mul_left_comm, hmul (s i) k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hz j]
    ring
  have h3 : ∑ j, aeval s (Ω j) * aeval s (laurentSeries j) = δ := by
    simp only [hKInProof_4, laurentSeriesLift]
    apply RingOfIntegers.ext
    push_cast
    simp_rw [hz]
    calc ∑ j, ((ω j : 𝓞 F) : F) * ((δ : F) * ω' j)
        = (δ : F) * ∑ j, ((ω j : 𝓞 F) : F) * ω' j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = δ := by rw [hsum, mul_one]
  refine ⟨_, hJImpl F r _ s i (fun j k => ω.repr (s i * ω j) k) Ω laurentSeries δ h1 h2 h3, ?_⟩
  set E := Real.exp Λ with hE
  have hPowIdentity_16 : 8 ≤ E := by nlinarith
  have hE1 : 1 ≤ E := by linarith
  have hSubmoduleIdentity_3 : (finrank ℚ F : ℝ) ≤ E := by nlinarith
  have hE2Impl : Real.exp (2 * Λ) = E ^ 2 := by
    rw [hE, ← Real.exp_nat_mul]
    norm_num
  have naturalInProof_42 : ∀ k : ℕ, Real.exp (k * r) ≤ E ^ k := fun k => by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hMulEqJ k
  have hstepImpl : ∀ (c : ℝ) (n : ℕ), c ≤ E → c * E ^ n ≤ E ^ (n + 1) := fun c n h => by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have mono : ∀ (k k' : ℕ) (B B' : ℝ) (P : MvPolynomial (Fin r) ℤ), k ≤ k' → B ≤ B' →
      DegreeOfCoeffCondition ℓ k P B → DegreeOfCoeffCondition ℓ k' P B' :=
    fun k k' B B' P hk hB h => (hA r k k' ℓ B B').2.2.2.2 P hk hB h
  have hLogHeightEqBy_3 : ∀ j, house ((ω j : 𝓞 F) : F) ≤ E := fun j => (hω.normLeHeight j).trans hSLImpl
  have houseInProof_9 : ∀ j, house ((z j : 𝓞 F) : F) ≤ 2 * E ^ 2 := by
    intro j
    rw [hz j]
    calc house ((δ : F) * ω' j) ≤ house (δ : F) * house (ω' j) := house_mul_le _ _
      _ ≤ E * (2 * E) :=
          mul_le_mul hPowEqLeSelfPow_2 (by linarith [hHdiff_2 j]) (house_nonneg _) (Real.exp_pos _).le
      _ = 2 * E ^ 2 := by ring
  have ht : ∀ j k, |((ω.repr (s i * ω j) k : ℤ) : ℝ)| ≤ E ^ 3 := by
    intro j k
    have hh : house (((s i * ω j : 𝓞 F)) : F) ≤ E * E := by
      calc house (((s i * ω j : 𝓞 F)) : F)
          = house (((s i : 𝓞 F) : F) * ((ω j : 𝓞 F) : F)) := by norm_cast
        _ ≤ house ((s i : 𝓞 F) : F) * house ((ω j : 𝓞 F) : F) := house_mul_le _ _
        _ ≤ E * E := mul_le_mul ((hP.normLeHeight i).trans hPosInProof) (hLogHeightEqBy_3 j) (house_nonneg _)
            (Real.exp_pos _).le
    calc _ ≤ expLog F * house (((s i * ω j : 𝓞 F)) : F) := hω.hReprLeExpLog _ k
      _ ≤ E * (E * E) := mul_le_mul hESImpl hh (house_nonneg _) (Real.exp_pos _).le
      _ = E ^ 3 := by ring
  have hPowEqMono_13 : ∀ j, DegreeOfCoeffCondition ℓ 1 (Ω j) (E ^ 3) := fun j => mono 1 1 _ _ _ le_rfl (by
      rw [hE2Impl]
      have := mul_le_mul hPowIdentity_128 (hLogHeightEqBy_3 j) (house_nonneg _) (by positivity)
      have : 2 * E ^ 2 ≤ E ^ 3 := hstepImpl 2 2 (by linarith)
      linarith) (mvPowerSeriesPderiv j)
  have frameInProof_5 : ∀ j, DegreeOfCoeffCondition ℓ 1 (laurentSeries j) (E ^ 4) := fun j => mono 1 1 _ _ _ le_rfl (by
      rw [hE2Impl]
      have := mul_le_mul hPowIdentity_128 (houseInProof_9 j) (house_nonneg _) (by positivity)
      have : 3 * E ^ 3 ≤ E ^ 4 := hstepImpl 3 3 (by linarith)
      have : E ^ 2 ≤ E ^ 3 := pow_le_pow_right₀ hE1 (by norm_num)
      linarith) (hLz j)
  have hX : DegreeOfCoeffCondition ℓ 1 (X i : MvPolynomial (Fin r) ℤ) E :=
    mono 1 1 _ _ _ le_rfl hPosInProof ((hA r 1 1 ℓ 0 0).2.1 i)
  have hPowIdentity_308 : ∀ j, DegreeOfCoeffCondition ℓ 2 (X i * Ω j) (E ^ 5) := fun j =>
    mono _ 2 _ _ _ le_rfl (by
      have := mul_le_mul_of_nonneg_right (naturalInProof_42 1) (by positivity : (0 : ℝ) ≤ E * E ^ 3)
      linarith) ((hN F r 1 1 1 s ℓ E (E ^ 3) hP.normLeHeight).2.1 _ _ hX (hPowEqMono_13 j))
  have hRangeIdentity_11 : ∀ j, DegreeOfCoeffCondition ℓ 2 (∑ k, C (ω.repr (s i * ω j) k) * Ω k) (E ^ 7) := fun j =>
    mono 2 2 _ _ _ le_rfl (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact hstepImpl _ 6 hSubmoduleIdentity_3) (sumMemCard_4 hA Finset.univ _ fun k _ =>
        mono 1 2 _ _ _ (by norm_num) (by
          have := mul_le_mul_of_nonneg_right (ht j k) (by positivity : (0 : ℝ) ≤ E ^ 3)
          linarith) ((hA r 1 1 ℓ (E ^ 3) 0).2.2.2.1 (Ω k) _ (hPowEqMono_13 k)))
  have hκ : ∀ j, DegreeOfCoeffCondition ℓ 2 (X i * Ω j - ∑ k, C (ω.repr (s i * ω j) k) * Ω k) (E ^ 8) := by
    intro j
    have hneg := (hA r 2 2 ℓ (E ^ 7) 0).2.2.2.1 _ (-1) (hRangeIdentity_11 j)
    have haddImpl := (hA r 2 2 ℓ (E ^ 5) _).2.2.1 _ _ (hPowIdentity_308 j) hneg
    rw [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg] at haddImpl
    refine mono 2 2 _ _ _ le_rfl ?_ haddImpl
    have : 2 * E ^ 7 ≤ E ^ 8 := hstepImpl 2 7 (by linarith)
    have : E ^ 5 ≤ E ^ 7 := pow_le_pow_right₀ hE1 (by norm_num)
    norm_num
    linarith
  have lAlgebraMap : ∀ j, DegreeOfCoeffCondition ℓ 3 ((X i * Ω j - ∑ k, C (ω.repr (s i * ω j) k) * Ω k) * laurentSeries j)
      (E ^ 14) := fun j =>
    mono _ 3 _ _ _ le_rfl (by
      have := mul_le_mul_of_nonneg_right (naturalInProof_42 2) (by positivity : (0 : ℝ) ≤ E ^ 8 * E ^ 4)
      linarith) ((hN F r 2 1 1 s ℓ (E ^ 8) (E ^ 4) hP.normLeHeight).2.1 _ _ (hκ j) (frameInProof_5 j))
  refine mono 3 4 _ _ _ (by norm_num) ?_ (sumMemCard_4 hA Finset.univ _ fun j _ => lAlgebraMap j)
  rw [Finset.card_univ, Fintype.card_fin,
    show (40 : ℝ) * Λ = ((40 : ℕ) : ℝ) * Λ by norm_num, Real.exp_nat_mul]
  exact (hstepImpl _ 14 hSubmoduleIdentity_3).trans (pow_le_pow_right₀ hE1 (by norm_num))

end Arithmetic.AllDegreesForm

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial

private theorem coeffIdentity_135 {σ R : Type*} [CommRing R] {μ : σ →₀ ℕ}
    (hμ : μ.degree = 1) (p q : MvPolynomial σ R) :
    (p * q).coeff μ = p.coeff 0 * q.coeff μ + p.coeff μ * q.coeff 0 := by
  classical
  have h0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have hanti : Finset.HasAntidiagonal.antidiagonal μ = {(0, μ), (μ, 0)} := by
    ext ⟨a, b⟩
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro rfl
      rw [map_add] at hμ
      rcases (by omega : a.degree = 0 ∨ b.degree = 0) with h | h
      · rw [Finsupp.degree_eq_zero_iff] at h; subst h; simp
      · rw [Finsupp.degree_eq_zero_iff] at h; subst h; simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [coeff_mul, hanti, Finset.sum_pair (by simp [Ne.symm h0])]

private theorem constantCoeffEqAeval_2 {σ R : Type*} [CommRing R] (s : σ → R)
    (P : MvPolynomial σ ℤ) : constantCoeff (aeval (fun i => C (s i) + X i) P) = aeval s P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem mvPolynomialMvPolynomial_4 : NumberFieldMvPolynomialCondition_78 := by
  intro F _ _ r n s i t ω L δ hω hL hδ μ hμ
  have hT0Impl : ∀ P : MvPolynomial (Fin r) ℤ, (mvPolynomialInProof_25 s P).coeff 0 = aeval s P := fun P => by
    exact constantCoeffEqAeval_2 s P
  have hValueNonneg_22 : ∀ j, aeval s (X i * ω j - ∑ k, C (t j k) * ω k) = 0 := fun j => by
    simp [hω j]
  have hsum : mvPolynomialInProof_25 s (∑ j, (X i * ω j - ∑ k, C (t j k) * ω k) * L j) =
      ∑ j, mvPolynomialInProof_25 s (X i * ω j - ∑ k, C (t j k) * ω k) * mvPolynomialInProof_25 s (L j) := by
    simp only [mvPolynomialInProof_25, map_sum, map_mul]
  rw [hsum]
  rcases (by omega : μ.degree = 0 ∨ μ.degree = 1) with h | h
  · rw [Finsupp.degree_eq_zero_iff] at h
    subst h
    simp only [← constantCoeff_eq, map_sum, map_mul, constantCoeff_X, mul_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [constantCoeff_eq, hT0Impl, hValueNonneg_22, zero_mul]
  · simp only [coeff_sum, coeffIdentity_135 h, hT0Impl, hValueNonneg_22, zero_mul, zero_add]
    have hμ0 : (0 : Fin r →₀ ℕ) ≠ μ := by rintro rfl; simp at h
    have hlinImpl : ∀ j, (mvPolynomialInProof_25 s (X i * ω j - ∑ k, C (t j k) * ω k)).coeff μ =
        (if Finsupp.single i 1 = μ then aeval s (ω j) else 0) +
          s i * (mvPolynomialInProof_25 s (ω j)).coeff μ - ∑ k, (t j k : 𝓞 F) * (mvPolynomialInProof_25 s (ω k)).coeff μ := by
      intro j
      have e : mvPolynomialInProof_25 s (X i * ω j - ∑ k, C (t j k) * ω k) =
          (C (s i) + X i) * mvPolynomialInProof_25 s (ω j) - ∑ k, C (t j k : 𝓞 F) * mvPolynomialInProof_25 s (ω k) := by
        simp [mvPolynomialInProof_25]
      rw [e, coeff_sub, coeffIdentity_135 h, coeff_sum]
      simp only [coeff_C_mul]
      simp [coeff_C, coeff_X, hμ0, hT0Impl]
      ring
    have hr : (C δ : MvPolynomial (Fin r) (𝓞 F)).coeff 0 *
          (X i : MvPolynomial (Fin r) (𝓞 F)).coeff μ +
        (C δ : MvPolynomial (Fin r) (𝓞 F)).coeff μ *
          (X i : MvPolynomial (Fin r) (𝓞 F)).coeff 0 =
        if Finsupp.single i 1 = μ then δ else 0 := by
      simp [coeff_C, coeff_X, hμ0]
    have key : ∑ j, (s i * (mvPolynomialInProof_25 s (ω j)).coeff μ -
        ∑ k, (t j k : 𝓞 F) * (mvPolynomialInProof_25 s (ω k)).coeff μ) * aeval s (L j) = 0 := by
      have e : ∀ j, (s i * (mvPolynomialInProof_25 s (ω j)).coeff μ -
          ∑ k, (t j k : 𝓞 F) * (mvPolynomialInProof_25 s (ω k)).coeff μ) * aeval s (L j) =
          (∑ k, (t k j : 𝓞 F) * aeval s (L k)) * (mvPolynomialInProof_25 s (ω j)).coeff μ -
            ∑ k, (t j k : 𝓞 F) * (mvPolynomialInProof_25 s (ω k)).coeff μ * aeval s (L j) := by
        intro j
        rw [← hL j]
        simp only [sub_mul, Finset.sum_mul]
        ring
      rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, sub_eq_zero]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have hsplit : ∀ j, ((if Finsupp.single i 1 = μ then aeval s (ω j) else 0) +
        s i * (mvPolynomialInProof_25 s (ω j)).coeff μ - ∑ k, (t j k : 𝓞 F) * (mvPolynomialInProof_25 s (ω k)).coeff μ) *
          aeval s (L j) = (if Finsupp.single i 1 = μ then aeval s (ω j) else 0) * aeval s (L j) +
        (s i * (mvPolynomialInProof_25 s (ω j)).coeff μ -
          ∑ k, (t j k : 𝓞 F) * (mvPolynomialInProof_25 s (ω k)).coeff μ) * aeval s (L j) := fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => by rw [hlinImpl j, hsplit j], Finset.sum_add_distrib, key,
      add_zero, hr]
    by_cases hi : Finsupp.single i 1 = μ <;> simp [hi, hδ]

theorem arithmeticAllDegreesForm_21 : NumberFieldMvPolynomialCondition_78 := mvPolynomialMvPolynomial_4

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open MvPolynomial

private lemma mvPolynomialInProof_334 {r : ℕ} (ℓ : ℝ) (k : ℕ) :
    DegreeOfCoeffCondition ℓ k (0 : MvPolynomial (Fin r) ℤ) 0 := by
  refine ⟨fun i => by simp [degreeOf_zero], fun μ => by simp⟩

private lemma mvPolynomialExp_3 {r : ℕ} (ℓ : ℝ) (i : Fin r) :
    DegreeOfCoeffCondition ℓ 1 (X i : MvPolynomial (Fin r) ℤ) (Real.exp ℓ) := by
  classical
  refine ⟨fun j => ?_, fun μ => ?_⟩
  · rw [degreeOf_X]
    split_ifs <;> simp
  · rw [coeff_X]
    split_ifs with h
    · subst h
      simp [Finsupp.degree_single]
    · simpa using (Real.exp_pos ℓ).le

private lemma bInProof {r : ℕ} {ℓ B B' : ℝ} {k : ℕ} {P Q : MvPolynomial (Fin r) ℤ}
    (hP : DegreeOfCoeffCondition ℓ k P B) (hQ : DegreeOfCoeffCondition ℓ k Q B') : DegreeOfCoeffCondition ℓ k (P + Q) (B + B') := by
  refine ⟨fun i => (degreeOf_add_le i P Q).trans (max_le (hP.1 i) (hQ.1 i)), fun μ => ?_⟩
  have hw : 0 ≤ Real.exp (ℓ * μ.degree) := (Real.exp_pos _).le
  calc |((P + Q).coeff μ : ℝ)| * Real.exp (ℓ * μ.degree)
      ≤ (|(P.coeff μ : ℝ)| + |(Q.coeff μ : ℝ)|) * Real.exp (ℓ * μ.degree) := by
        rw [show ((P + Q).coeff μ : ℝ) = P.coeff μ + Q.coeff μ by simp]
        exact mul_le_mul_of_nonneg_right (abs_add_le _ _) hw
    _ = |(P.coeff μ : ℝ)| * Real.exp (ℓ * μ.degree) +
          |(Q.coeff μ : ℝ)| * Real.exp (ℓ * μ.degree) := add_mul _ _ _
    _ ≤ B + B' := add_le_add (hP.2 μ) (hQ.2 μ)

private lemma degreeOfCMulLeCoeffCMul {r : ℕ} {ℓ B : ℝ} {k : ℕ} {P : MvPolynomial (Fin r) ℤ} (n : ℤ)
    (hP : DegreeOfCoeffCondition ℓ k P B) : DegreeOfCoeffCondition ℓ k (C n * P) (|(n : ℝ)| * B) := by
  refine ⟨fun i => (degreeOf_C_mul_le P i n).trans (hP.1 i), fun μ => ?_⟩
  rw [coeff_C_mul, Int.cast_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hP.2 μ) (abs_nonneg _)

private lemma arithmeticAllDegreesForm_43 {r : ℕ} {ℓ B B' : ℝ} {k k' : ℕ} {P : MvPolynomial (Fin r) ℤ}
    (hk : k ≤ k') (hB : B ≤ B') (hP : DegreeOfCoeffCondition ℓ k P B) : DegreeOfCoeffCondition ℓ k' P B' :=
  ⟨fun i => (hP.1 i).trans hk, fun μ => (hP.2 μ).trans hB⟩

theorem mvPolynomialInProof_652 : MvPolynomialExpCondition_3 := fun _ _ _ ℓ _ _ =>
  ⟨mvPolynomialInProof_334 ℓ _, mvPolynomialExp_3 ℓ, fun _ _ hP hQ => bInProof hP hQ,
    fun _ n hP => degreeOfCMulLeCoeffCMul n hP, fun _ hk hB hP => arithmeticAllDegreesForm_43 hk hB hP⟩

theorem mvPolynomialInProof_293 : MvPolynomialExpCondition_3 := mvPolynomialInProof_652

end Arithmetic.AllDegreesForm

end

namespace Arithmetic.AllDegreesForm
open Polynomial

private theorem idealEqN {A : Type} [CommRing A] [IsJacobsonRing A] {n : ℕ}
    (h : ∀ M : Ideal A, M.IsMaximal → ∃ g : Fin (n + 1) → A, Ideal.span (Set.range g) = M)
    (N : Ideal A[X]) (hN : N.IsMaximal) :
    ∃ g : Fin (n + 2) → A[X], Ideal.span (Set.range g) = N := by
  have hM : (N.comap (C : A →+* A[X])).IsMaximal :=
    _root_.Polynomial.isMaximal_comap_C_of_isJacobsonRing N
  obtain ⟨g, hg⟩ := h _ hM
  let _ : Field (A ⧸ N.comap (C : A →+* A[X])) := Ideal.Quotient.field _
  let φ : A[X] →+* (A ⧸ N.comap (C : A →+* A[X]))[X] := mapRingHom (Ideal.Quotient.mk _)
  have hφ : Function.Surjective φ := map_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨q, hq⟩ := (IsPrincipalIdealRing.principal (N.map φ)).principal
  obtain ⟨f, rfl⟩ := hφ q
  have hkerImpl : RingHom.ker φ ≤ Ideal.span (Set.range (C ∘ g)) := by
    intro x hx
    rw [Set.range_comp, ← Ideal.map_span, hg]
    refine Ideal.mem_map_C_iff.2 fun k => ?_
    rw [RingHom.mem_ker] at hx
    have hk := congrArg (fun y => Polynomial.coeff y k) hx
    simpa [φ, Ideal.Quotient.eq_zero_iff_mem] using hk
  have hCNImpl : Ideal.span (Set.range (C ∘ g)) ≤ N := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hi : g i ∈ N.comap (C : A →+* A[X]) := hg ▸ Ideal.subset_span ⟨i, rfl⟩
    exact hi
  have hfN : f ∈ N := by
    have hf : φ f ∈ N.map φ := by rw [hq]; exact Submodule.mem_span_singleton_self _
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ hφ] at hf
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hf
    exact N.add_mem hy (hCNImpl (hkerImpl hz))
  refine ⟨Fin.cons f (C ∘ g), ?_⟩
  rw [Fin.range_cons, Ideal.span_insert]
  apply le_antisymm
  · refine sup_le ?_ hCNImpl
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hfN
  · intro x hx
    have sumSubtypeAddSumSubtype_2 : φ x ∈ N.map φ := Ideal.mem_map_of_mem φ hx
    rw [hq] at sumSubtypeAddSumSubtype_2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 sumSubtypeAddSumSubtype_2
    obtain ⟨c', rfl⟩ := hφ c
    have hdiff : x - c' * f ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, map_sub, map_mul, ← smul_eq_mul, hc, sub_self]
    rw [show x = c' * f + (x - c' * f) by ring]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self f))
      (hkerImpl hdiff)

private theorem isJacobsonRingInProof : IsJacobsonRing ℤ := by
  refine isJacobsonRing_iff_prime_eq.2 fun P hP => ?_
  by_cases h : P = ⊥
  · subst h
    refine le_antisymm (fun x hx => ?_) bot_le
    have hu := Ideal.mem_jacobson_bot.1 hx x
    rw [Ideal.mem_bot]
    rcases Int.isUnit_iff.1 hu with h1 | h1 <;> nlinarith
  · have : P.IsMaximal := _root_.IsPrime.to_maximal_ideal h
    exact Ideal.jacobson_eq_self_of_isMaximal

private theorem mvPolynomialEqM (r : ℕ) (M : Ideal (MvPolynomial (Fin r) ℤ))
    (hM : M.IsMaximal) :
    ∃ g : Fin (r + 1) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range g) = M := by
  induction r with
  | zero =>
    have : IsPrincipalIdealRing (MvPolynomial (Fin 0) ℤ) :=
      IsPrincipalIdealRing.of_surjective (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 0) ℤ)
        (MvPolynomial.C_surjective (Fin 0))
    obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal M).principal
    exact ⟨fun _ => a, by rw [Set.range_const, ha]⟩
  | succ n ih =>
    have := isJacobsonRingInProof
    let e := (MvPolynomial.finSuccEquiv ℤ n).toRingEquiv
    have hN : (M.comap e.symm).IsMaximal := Ideal.comap_isMaximal_of_surjective _ e.symm.surjective
    obtain ⟨g, hg⟩ := idealEqN ih _ hN
    refine ⟨fun i => e.symm (g i), ?_⟩
    rw [show Set.range (fun i => e.symm (g i)) = e.symm '' Set.range g from Set.range_comp _ _,
      ← Ideal.map_span, hg, Ideal.map_comap_of_surjective _ e.symm.surjective]

theorem arithmeticAllDegreesForm_26 : IdealMvPolynomialCondition_19 :=
  fun r M _ hM _ _ => mvPolynomialEqM r M hM

end Arithmetic.AllDegreesForm
