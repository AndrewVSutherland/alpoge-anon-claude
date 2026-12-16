import P.NumberFieldAbc.RingOfIntegersGenerators.HouseDegree
import P.NumberFieldAbc.RingOfIntegersGenerators.HuFractionalIdeal

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial

variable {F : Type} [Field F] {r : ℕ}

private def finsuppSingle_29 (J : Finset (Fin r)) : Fin r →₀ ℕ := ∑ i ∈ J, Finsupp.single i 1

private def mvPolynomialInProof_646 (J : Finset (Fin r)) : MvPolynomial (Fin r) ℤ := monomial (finsuppSingle_29 J) 1

private def mvPolynomialInProof_618 : (Finset (Fin r) → ℤ) →ₗ[ℤ] MvPolynomial (Fin r) ℤ :=
  Fintype.linearCombination ℤ mvPolynomialInProof_646

private theorem finsuppSingleIdentity_4 (J : Finset (Fin r)) (i : Fin r) :
    finsuppSingle_29 J i = if i ∈ J then 1 else 0 := by
  simp [finsuppSingle_29, Finsupp.finsetSum_apply, Finsupp.single_apply]

private theorem injectiveFinsuppSingle : Function.Injective (finsuppSingle_29 (r := r)) := by
  intro J J' h
  ext i
  have := congrArg (· i) h
  simp only [finsuppSingleIdentity_4] at this
  by_cases hi : i ∈ J <;> by_cases hi' : i ∈ J' <;> simp_all

private theorem finsuppSingleEqCard (J : Finset (Fin r)) : (finsuppSingle_29 J).degree = J.card := by
  simp [finsuppSingle_29, map_sum, Finsupp.degree_single]

private theorem mvPolynomialIdentity_308 (i : Fin r) : mvPolynomialInProof_646 {i} = X i := by
  simp [mvPolynomialInProof_646, finsuppSingle_29, X]

private theorem aevalEqProd_4 (s : Fin r → 𝓞 F) (J : Finset (Fin r)) :
    aeval s (mvPolynomialInProof_646 J) = ∏ i ∈ J, s i := by
  rw [mvPolynomialInProof_646, finsuppSingle_29, monomial_sum_one, map_prod]
  simp [aeval_monomial]

private theorem aevalEqSum_9 (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    aeval s (mvPolynomialInProof_618 c) = ∑ J, c J • ∏ i ∈ J, s i := by
  simp [mvPolynomialInProof_618, Fintype.linearCombination_apply, map_sum, aevalEqProd_4]

private theorem integrableEqExp (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    valueImpl s c = ∑ J, c J • ∏ i ∈ J, s i := by
  simp [valueImpl, phaseInProof, zsmul_eq_mul]

private theorem monomialEqZero (c : Finset (Fin r) → ℤ) (J : Finset (Fin r)) :
    (mvPolynomialInProof_618 c).coeff (finsuppSingle_29 J) = c J := by
  rw [mvPolynomialInProof_618, Fintype.linearCombination_apply, coeff_sum]
  simp only [mvPolynomialInProof_646, coeff_smul, coeff_monomial, smul_eq_mul, injectiveFinsuppSingle.eq_iff,
    mul_ite, mul_one, mul_zero]
  simp

private theorem mvPolynomialEqZero_40 (c : Finset (Fin r) → ℤ) (μ : Fin r →₀ ℕ)
    (hμ : ∀ J, finsuppSingle_29 J ≠ μ) : (mvPolynomialInProof_618 c).coeff μ = 0 := by
  rw [mvPolynomialInProof_618, Fintype.linearCombination_apply, coeff_sum]
  refine Finset.sum_eq_zero fun J _ => ?_
  simp only [mvPolynomialInProof_646, coeff_smul, coeff_monomial, smul_eq_mul, hμ J, ↓reduceIte, mul_zero]

private theorem mvPolynomialCoeff_10 {ℓ B : ℝ} {c : Finset (Fin r) → ℤ} (hc : ExpCardCondition ℓ c B)
    (hB : 0 ≤ B) (μ : Fin r →₀ ℕ) :
    |(((mvPolynomialInProof_618 c).coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B := by
  by_cases h : ∃ J, finsuppSingle_29 J = μ
  · obtain ⟨J, rfl⟩ := h
    rw [monomialEqZero, finsuppSingleEqCard]
    exact hc J
  · push Not at h
    simp [mvPolynomialEqZero_40 c μ h, hB]

private def fieldEqRange (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (p : Finset (Fin r) × Finset (Fin r)) : MvPolynomial (Fin r) ℤ :=
  mvPolynomialInProof_646 p.1 * mvPolynomialInProof_646 p.2 - mvPolynomialInProof_618 (σ ((∏ i ∈ p.1, s i) * ∏ i ∈ p.2, s i))

private theorem idealMembership_13 (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (n : ℤ) (p : Finset (Fin r) × Finset (Fin r)) :
    n • fieldEqRange s σ p ∈ Ideal.span (Set.range (fieldEqRange s σ)) := by
  rw [zsmul_eq_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self p))

private theorem ringHomMemKerMem [NumberField F] (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (hσ : ∀ x, aeval s (mvPolynomialInProof_618 (σ x)) = x) (p : Finset (Fin r) × Finset (Fin r)) :
    fieldEqRange s σ p ∈ evalEqZero_4 s := by
  rw [evalEqZero_4, RingHom.mem_ker]
  simp [fieldEqRange, hσ, aevalEqProd_4]

private theorem mvPolynomialMemIdeal_9 (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (P : MvPolynomial (Fin r) ℤ) :
    ∃ c, P - mvPolynomialInProof_618 c ∈ Ideal.span (Set.range (fieldEqRange s σ)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Pi.single ∅ a, ?_⟩
    have : mvPolynomialInProof_618 (r := r) (Pi.single ∅ a) = C a := by
      simp [mvPolynomialInProof_618, Fintype.linearCombination_apply_single, mvPolynomialInProof_646, finsuppSingle_29,
        smul_eq_C_mul]
    rw [this, sub_self]
    exact zero_mem _
  | add P Q hP hQ =>
    obtain ⟨c, hc⟩ := hP
    obtain ⟨c', hc'⟩ := hQ
    refine ⟨c + c', ?_⟩
    rw [map_add]
    convert add_mem hc hc' using 1
    ring
  | mul_X P i hP =>
    obtain ⟨c, hc⟩ := hP
    refine ⟨σ (∑ J, c J • ((∏ k ∈ J, s k) * ∏ k ∈ ({i} : Finset (Fin r)), s k)), ?_⟩
    have key : mvPolynomialInProof_618 c * X i -
        mvPolynomialInProof_618 (σ (∑ J, c J • ((∏ k ∈ J, s k) * ∏ k ∈ ({i} : Finset (Fin r)), s k))) =
        ∑ J, c J • fieldEqRange s σ (J, {i}) := by
      simp only [fieldEqRange, smul_sub, Finset.sum_sub_distrib, map_sum, map_zsmul,
        ← mvPolynomialIdentity_308, mvPolynomialInProof_618, Fintype.linearCombination_apply, Finset.sum_mul,
        smul_mul_assoc]
    have : P * X i - mvPolynomialInProof_618 (σ (∑ J, c J • ((∏ k ∈ J, s k) *
        ∏ k ∈ ({i} : Finset (Fin r)), s k))) =
        (P - mvPolynomialInProof_618 c) * X i + ∑ J, c J • fieldEqRange s σ (J, {i}) := by
      rw [← key]; ring
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ hc)
      (Ideal.sum_mem _ fun J _ => idealMembership_13 s σ _ _)

private theorem mvPolynomialMemIdeal_3 (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (c : Finset (Fin r) → ℤ) (hc : aeval s (mvPolynomialInProof_618 c) = 0) :
    mvPolynomialInProof_618 c ∈ Ideal.span (Set.range (fieldEqRange s σ)) := by
  have key : mvPolynomialInProof_618 c = ∑ J, c J • fieldEqRange s σ (∅, J) := by
    have h0 : σ (∑ J, c J • ∏ i ∈ J, s i) = 0 := by
      rw [← aevalEqSum_9, hc, map_zero]
    have h1 : ∑ J, c J • mvPolynomialInProof_618 (σ (∏ i ∈ J, s i)) =
        mvPolynomialInProof_618 (σ (∑ J, c J • ∏ i ∈ J, s i)) := by
      simp only [map_sum, map_zsmul]
    have h2 : mvPolynomialInProof_646 (r := r) ∅ = 1 := by simp [mvPolynomialInProof_646, finsuppSingle_29]
    simp only [fieldEqRange, smul_sub, Finset.sum_sub_distrib, Finset.prod_empty, one_mul]
    rw [h1, h0, map_zero, sub_zero]
    simp only [h2, one_mul, mvPolynomialInProof_618, Fintype.linearCombination_apply]
  rw [key]
  exact Ideal.sum_mem _ fun J _ => idealMembership_13 s σ _ _

private theorem idealIdentity_39 [NumberField F] (s : Fin r → 𝓞 F)
    (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (hσ : ∀ x, aeval s (mvPolynomialInProof_618 (σ x)) = x) :
    Ideal.span (Set.range (fieldEqRange s σ)) = evalEqZero_4 s := by
  refine le_antisymm (Ideal.span_le.2 ?_) fun P hP => ?_
  · rintro _ ⟨p, rfl⟩
    exact ringHomMemKerMem s σ hσ p
  · obtain ⟨c, hc⟩ := mvPolynomialMemIdeal_9 s σ P
    have hrel : ∀ Q ∈ Ideal.span (Set.range (fieldEqRange s σ)), aeval s Q = 0 := fun Q hQ => by
      have := Ideal.span_le.2 (by rintro _ ⟨p, rfl⟩; exact ringHomMemKerMem s σ hσ p) hQ
      rwa [evalEqZero_4, RingHom.mem_ker] at this
    have hP' : aeval s P = 0 := by rwa [evalEqZero_4, RingHom.mem_ker] at hP
    have hmcImpl : aeval s (mvPolynomialInProof_618 c) = 0 := by
      have := hrel _ hc
      rw [map_sub, hP', zero_sub, neg_eq_zero] at this
      exact this
    have := add_mem hc (mvPolynomialMemIdeal_3 s σ c hmcImpl)
    rwa [sub_add_cancel] at this

private theorem mvPolynomialExp {ℓ B : ℝ} (hℓ : 0 ≤ ℓ) (hB : 0 ≤ B) (J J' : Finset (Fin r))
    {c : Finset (Fin r) → ℤ} (hc : ExpCardCondition ℓ c B) :
    DegreeOfCoeffCondition ℓ 2 (mvPolynomialInProof_646 J * mvPolynomialInProof_646 J' - mvPolynomialInProof_618 c) (Real.exp (2 * ℓ * r) + B) := by
  have hprodImpl : mvPolynomialInProof_646 J * mvPolynomialInProof_646 J' = monomial (finsuppSingle_29 J + finsuppSingle_29 J') 1 := by
    simp [mvPolynomialInProof_646]
  refine ⟨fun i => ?_, fun μ => ?_⟩
  · rw [degreeOf_le_iff]
    intro μ hμ
    rw [MvPolynomial.mem_support_iff, coeff_sub, hprodImpl, coeff_monomial] at hμ
    by_cases h : finsuppSingle_29 J + finsuppSingle_29 J' = μ
    · subst h
      simp only [Finsupp.add_apply, finsuppSingleIdentity_4]
      split_ifs <;> omega
    · simp only [h, ↓reduceIte, zero_sub, neg_ne_zero] at hμ
      by_cases h' : ∃ K, finsuppSingle_29 K = μ
      · obtain ⟨K, rfl⟩ := h'
        rw [finsuppSingleIdentity_4]
        split_ifs <;> omega
      · push Not at h'
        exact absurd (mvPolynomialEqZero_40 c μ h') hμ
  · have hcard : ∀ K : Finset (Fin r), (K.card : ℝ) ≤ r := fun K => by
      exact_mod_cast K.card_le_univ.trans_eq (Fintype.card_fin r)
    have h1 : |(((monomial (finsuppSingle_29 J + finsuppSingle_29 J') (1 : ℤ)).coeff μ : ℤ) : ℝ)| *
        Real.exp (ℓ * μ.degree) ≤ Real.exp (2 * ℓ * r) := by
      rw [coeff_monomial]
      split_ifs with h
      · subst h
        rw [map_add, finsuppSingleEqCard, finsuppSingleEqCard]
        simp only [Int.cast_one, abs_one, one_mul, Real.exp_le_exp]
        push_cast
        nlinarith [hcard J, hcard J']
      · simp [Real.exp_pos, le_of_lt]
    rw [coeff_sub, hprodImpl, Int.cast_sub]
    calc _ ≤ (|(((monomial (finsuppSingle_29 J + finsuppSingle_29 J') (1 : ℤ)).coeff μ : ℤ) : ℝ)| +
          |(((mvPolynomialInProof_618 c).coeff μ : ℤ) : ℝ)|) * Real.exp (ℓ * μ.degree) := by
          gcongr
          exact abs_sub _ _
      _ = _ := add_mul _ _ _
      _ ≤ _ := add_le_add h1 (mvPolynomialCoeff_10 hc hB μ)

private theorem sumApplySmulApply {ℓ A B : ℝ} {d : ℕ} (a : Fin d → ℤ) (L : Fin d → Finset (Fin r) → ℤ)
    (ha : ∀ i, |(a i : ℝ)| ≤ A) (hL : ∀ i, ExpCardCondition ℓ (L i) B) (hA : 0 ≤ A) :
    ExpCardCondition ℓ (∑ i, a i • L i) (d * (A * B)) := by
  intro J
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  calc _ ≤ (∑ i, |(a i : ℝ)| * |(L i J : ℝ)|) * Real.exp (ℓ * J.card) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul])
    _ = ∑ i, |(a i : ℝ)| * (|(L i J : ℝ)| * Real.exp (ℓ * J.card)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ _i : Fin d, A * B :=
        Finset.sum_le_sum fun i _ => mul_le_mul (ha i) (hL i J) (by positivity) hA
    _ = _ := by simp

private theorem houseLeExp_5 [NumberField F] {ℓ : ℝ} (s : Fin r → 𝓞 F)
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ)
    (J : Finset (Fin r)) : house (((∏ i ∈ J, s i : 𝓞 F)) : F) ≤ Real.exp (ℓ * J.card) := by
  induction J using Finset.induction_on with
  | empty => simpa using (house_intCast (K := F) 1).le
  | insert a J ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    push_cast
    calc _ ≤ house ((s a : 𝓞 F) : F) * house (((∏ i ∈ J, s i : 𝓞 F)) : F) := by
          push_cast
          exact house_mul_le _ _
      _ ≤ Real.exp ℓ * Real.exp (ℓ * J.card) :=
          mul_le_mul (hs a) ih (house_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf

private theorem valueNonneg_48 [NumberField F] : 0 ≤ cfInProof F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem sqrtBound_3 {d S R E H X : ℝ} (hd : 1 ≤ d) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (hE : 6 * d ^ 2 * R ^ 2 * S ≤ E) (hH : H ≤ E ^ 2) (hClosedBallMembership : 0 ≤ X) (hX : X ≤ E ^ 2) :
    H + d * (S * X) * (8 * d ^ 2 * (S * R) + E ^ 2) ≤ E ^ 8 := by
  have hd2Impl : d ≤ d ^ 2 := by nlinarith
  have hR2Impl : R ≤ R ^ 2 := by nlinarith
  have hdSImpl : 0 ≤ d * S := by positivity
  have hM : 1 ≤ d ^ 2 * R ^ 2 * S := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith)) hS
  have hModularFormEqBy : 6 ≤ E := by nlinarith
  have h1 : d * S ≤ E / 6 := by
    have : d * S ≤ d ^ 2 * R ^ 2 * S := by
      have : d ≤ d ^ 2 * R ^ 2 := by nlinarith
      nlinarith
    linarith
  have h2 : 8 * d ^ 2 * (S * R) ≤ 2 * E := by
    have : d ^ 2 * S * R ≤ d ^ 2 * R ^ 2 * S := by
      have : 0 ≤ d ^ 2 * S := by positivity
      nlinarith
    nlinarith
  have h3 : d * (S * X) * (8 * d ^ 2 * (S * R) + E ^ 2) ≤ E / 6 * E ^ 2 * (2 * E + E ^ 2) := by
    rw [← mul_assoc]
    gcongr
  have hE1 : 1 ≤ E := by linarith
  have memComplSingletonIff_5 : E ^ 2 ≤ E ^ 5 := pow_le_pow_right₀ hE1 (by norm_num)
  have hPowEqPowLePowRight_2 : E ^ 4 ≤ E ^ 5 := pow_le_pow_right₀ hE1 (by norm_num)
  have hPowEqPowLePowRight_12 : 2 * E ^ 5 ≤ E ^ 8 := by
    have : (2 : ℝ) ≤ E ^ 3 := by nlinarith
    calc 2 * E ^ 5 ≤ E ^ 3 * E ^ 5 := by gcongr
      _ = E ^ 8 := by ring
  nlinarith

theorem liftFinsuppInProof_2 : ArithmeticAllDegreesFormCondition_25 := by
  intro _ lift F _ _ r s ℓ Λ hP
  obtain ⟨ω, hω⟩ := finrankFinrankPos_4 F
  choose L basisInProof_18 primeFactorsInProof_7 using fun i => lift F r s ℓ Λ hP (ω i)
  let σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ) := Finsupp.linearCombination ℤ L ∘ₗ ω.repr.toLinearMap
  have hσ : ∀ x, aeval s (mvPolynomialInProof_618 (σ x)) = x := by
    intro x
    have h1 : ∀ i, aeval s (mvPolynomialInProof_618 (L i)) = ω i := fun i => by
      rw [aevalEqSum_9, ← integrableEqExp, basisInProof_18]
    calc aeval s (mvPolynomialInProof_618 (σ x)) = ((aeval s).toLinearMap ∘ₗ mvPolynomialInProof_618)
          (Finsupp.linearCombination ℤ L (ω.repr x)) := rfl
      _ = Finsupp.linearCombination ℤ (((aeval s).toLinearMap ∘ₗ mvPolynomialInProof_618) ∘ L) (ω.repr x) :=
          Finsupp.apply_linearCombination _ _ _ _
      _ = Finsupp.linearCombination ℤ ω (ω.repr x) := by
          congr 2
          funext i
          exact h1 i
      _ = x := ω.linearCombination_repr x
  have hcard : Fintype.card (Finset (Fin r) × Finset (Fin r)) = 4 ^ r := by
    simp [Fintype.card_prod, Fintype.card_finset, ← mul_pow]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨fieldEqRange s σ ∘ e.symm, ?_, fun j => ?_⟩
  · rw [e.symm.surjective.range_comp]
    exact idealIdentity_39 s σ hσ
  obtain ⟨hℓ, hMulBound_27, hsize⟩ := hP.size
  set d : ℝ := (finrank ℚ F : ℝ)
  set S := expLog F
  set R := Real.exp (cfInProof F)
  set E := Real.exp Λ
  have hd : 1 ≤ d := Nat.one_le_cast.2 Module.finrank_pos
  have hS : 1 ≤ S := Real.one_le_exp (by positivity)
  have hR : 1 ≤ R := Real.one_le_exp valueNonneg_48
  have hE2Impl : Real.exp (2 * Λ) = E ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hPowIdentity_16 : Real.exp (8 * Λ) = E ^ 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hE : 6 * d ^ 2 * R ^ 2 * S ≤ E := by
    have h3 : Real.exp (logInProof_4 F) = 6 * d ^ 2 * R ^ 2 := by
      rw [logInProof_4, Real.exp_add, Real.exp_log (by unfold finrankExp; positivity),
        finrankExp]
      ring
    have := Real.exp_le_exp.2 hsize
    rw [Real.exp_add, Real.exp_add, h3, Real.exp_log (by positivity)] at this
    have hr : 1 ≤ Real.exp (r : ℝ) := Real.one_le_exp (by positivity)
    have : 0 ≤ 6 * d ^ 2 * R ^ 2 * S := by positivity
    nlinarith
  change DegreeOfCoeffCondition ℓ 2 (fieldEqRange s σ (e.symm j)) _
  generalize e.symm j = p
  obtain ⟨J, J'⟩ := p
  set x : 𝓞 F := (∏ i ∈ J, s i) * ∏ i ∈ J', s i
  have hx : house ((x : 𝓞 F) : F) ≤ E ^ 2 := by
    have hcardImpl : ∀ K : Finset (Fin r), ℓ * K.card ≤ Λ := fun K => by
      have : (K.card : ℝ) ≤ r := by exact_mod_cast K.card_le_univ.trans_eq (Fintype.card_fin r)
      nlinarith
    calc house ((x : 𝓞 F) : F) ≤ house (((∏ i ∈ J, s i : 𝓞 F)) : F) *
          house (((∏ i ∈ J', s i : 𝓞 F)) : F) := by
          simp only [x]
          push_cast
          exact house_mul_le _ _
      _ ≤ E * E := mul_le_mul ((houseLeExp_5 s hP.normLeHeight J).trans (Real.exp_le_exp.2 (hcardImpl J)))
          ((houseLeExp_5 s hP.normLeHeight J').trans (Real.exp_le_exp.2 (hcardImpl J')))
          (house_nonneg _) (Real.exp_pos _).le
      _ = E ^ 2 := by ring
  have hOneLeAlgebraMap : σ x = ∑ i, ω.repr x i • L i := by
    simp [σ, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  have hw : ExpCardCondition ℓ (σ x) (d *
      ((S * house ((x : 𝓞 F) : F)) * (8 * d ^ 2 * (S * R) + E ^ 2))) := by
    rw [hOneLeAlgebraMap]
    refine sumApplySmulApply _ _ (fun i => hω.hReprLeExpLog x i) (fun i K => (primeFactorsInProof_7 i K).trans ?_)
      (mul_nonneg (by linarith) (house_nonneg _))
    rw [hE2Impl]
    gcongr
    exact hω.normLeHeight i
  have hB0 : 0 ≤ 8 * d ^ 2 * (S * R) + E ^ 2 :=
    add_nonneg (mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))) (sq_nonneg _)
  have aevalEqEvalEval := mvPolynomialExp hℓ (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (mul_nonneg (by linarith) (house_nonneg _)) hB0)) J J' hw
  change DegreeOfCoeffCondition ℓ 2 (mvPolynomialInProof_646 J * mvPolynomialInProof_646 J' - mvPolynomialInProof_618 (σ x)) _
  refine ⟨aevalEqEvalEval.1, fun μ => (aevalEqEvalEval.2 μ).trans ?_⟩
  rw [hPowIdentity_16]
  have hH : Real.exp (2 * ℓ * r) ≤ E ^ 2 := by
    rw [← hE2Impl, Real.exp_le_exp]
    linarith
  have := sqrtBound_3 hd hS hR hE hH (house_nonneg _) hx
  simpa [mul_assoc] using this

theorem liftFinsuppInProof : ArithmeticAllDegreesFormCondition_25 := liftFinsuppInProof_2

end Arithmetic.AllDegreesForm
