import P.NumberFieldHouses.HouseAndTraceBounds.NumberFieldHouseCondition

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial

variable {F : Type} [Field F] [NumberField F] {r : ℕ}

private lemma houseEqZero_3 : house (0 : F) = 0 := by
  simpa using house_intCast (K := F) 0

private lemma houseEqOne_2 : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1

private def supportHouse_2 (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F)) : ℝ :=
  ∑ μ ∈ η.support, house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree)

private lemma supportHouseEqHouse_6 (ℓ : ℝ) {η : MvPolynomial (Fin r) (𝓞 F)}
    {S : Finset (Fin r →₀ ℕ)} (h : η.support ⊆ S) :
    supportHouse_2 ℓ η = ∑ μ ∈ S, house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree) := by
  refine Finset.sum_subset h fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ]
  simp [houseEqZero_3]

private lemma supportHouseNonneg_3 (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F)) :
    0 ≤ supportHouse_2 ℓ η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le

private lemma houseLeSupportHouse_5 (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F))
    (ν : Fin r →₀ ℕ) :
    house ((η.coeff ν : 𝓞 F) : F) * Real.exp (ℓ * ν.degree) ≤ supportHouse_2 ℓ η := by
  by_cases hν : ν ∈ η.support
  · exact Finset.single_le_sum
      (f := fun μ => house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree))
      (fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le) hν
  · rw [notMem_support_iff.mp hν]
    simpa [houseEqZero_3] using supportHouseNonneg_3 ℓ η

private lemma supportHouseEqZero_3 (ℓ : ℝ) : supportHouse_2 ℓ (0 : MvPolynomial (Fin r) (𝓞 F)) = 0 := by
  simp [supportHouse_2]

private lemma supportHouseBound_14 (ℓ : ℝ) (p q : MvPolynomial (Fin r) (𝓞 F)) :
    supportHouse_2 ℓ (p + q) ≤ supportHouse_2 ℓ p + supportHouse_2 ℓ q := by
  classical
  rw [supportHouseEqHouse_6 ℓ (S := p.support ∪ q.support) support_add,
    supportHouseEqHouse_6 ℓ (S := p.support ∪ q.support) Finset.subset_union_left,
    supportHouseEqHouse_6 ℓ (S := p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  have hc : (((p + q).coeff μ : 𝓞 F) : F) = (p.coeff μ : F) + (q.coeff μ : F) := by simp
  rw [← add_mul, hc]
  gcongr
  exact house_add_le _ _

private lemma supportHouseBound_5 (ℓ : ℝ) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial (Fin r) (𝓞 F)) :
    supportHouse_2 ℓ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportHouse_2 ℓ (f i) :=
  Finset.le_sum_of_subadditive (supportHouse_2 ℓ) (supportHouseEqZero_3 ℓ).le (supportHouseBound_14 ℓ) s f

private lemma supportHouseLeHouse_3 (ℓ : ℝ) (ν : Fin r →₀ ℕ) (a : 𝓞 F) :
    supportHouse_2 ℓ (monomial ν a) ≤ house (a : F) * Real.exp (ℓ * ν.degree) := by
  classical
  rw [supportHouseEqHouse_6 ℓ support_monomial_subset]
  simp

private lemma supportHouseBound_11 (ℓ : ℝ) (p q : MvPolynomial (Fin r) (𝓞 F)) :
    supportHouse_2 ℓ (p * q) ≤ supportHouse_2 ℓ p * supportHouse_2 ℓ q := by
  classical
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  refine (supportHouseBound_5 ℓ _ _).trans ?_
  rw [supportHouse_2, supportHouse_2, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun μ _ =>
    (supportHouseBound_5 ℓ _ _).trans (Finset.sum_le_sum fun μ' _ => ?_)
  rw [monomial_mul_monomial]
  refine (supportHouseLeHouse_3 ℓ _ _).trans ?_
  rw [map_add, Nat.cast_add, mul_add, Real.exp_add]
  push_cast
  calc house ((p.coeff μ : F) * (q.coeff μ' : F)) *
        (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * μ'.degree))
      ≤ house (p.coeff μ : F) * house (q.coeff μ' : F) *
        (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * μ'.degree)) := by
        gcongr
        exact house_mul_le _ _
    _ = _ := by ring

private lemma supportHouseEqOne (ℓ : ℝ) : supportHouse_2 ℓ (1 : MvPolynomial (Fin r) (𝓞 F)) = 1 := by
  classical
  rw [← C_1, C_apply, supportHouseEqHouse_6 ℓ support_monomial_subset]
  simp [houseEqOne_2]

private lemma supportHouseBound_34 (ℓ : ℝ) {ι : Type} (s : Finset ι)
    (g : ι → MvPolynomial (Fin r) (𝓞 F)) :
    supportHouse_2 ℓ (∏ i ∈ s, g i) ≤ ∏ i ∈ s, supportHouse_2 ℓ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportHouseEqOne]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (supportHouseBound_11 ℓ _ _).trans
      (mul_le_mul_of_nonneg_left ih (supportHouseNonneg_3 ℓ _))

private lemma supportHouseBound_12 (ℓ : ℝ) (p : MvPolynomial (Fin r) (𝓞 F)) (n : ℕ) :
    supportHouse_2 ℓ (p ^ n) ≤ supportHouse_2 ℓ p ^ n := by
  induction n with
  | zero => simp [supportHouseEqOne]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (supportHouseBound_11 ℓ _ _).trans
      (mul_le_mul_of_nonneg_right ih (supportHouseNonneg_3 ℓ _))

private lemma supportHouseLeHouse_2 (ℓ : ℝ) (a : 𝓞 F) :
    supportHouse_2 ℓ (C a : MvPolynomial (Fin r) (𝓞 F)) ≤ house (a : F) := by
  rw [C_apply]
  refine (supportHouseLeHouse_3 ℓ _ _).trans ?_
  simp

private lemma supportHouseLeExp_8 (ℓ : ℝ) (i : Fin r) :
    supportHouse_2 ℓ (X i : MvPolynomial (Fin r) (𝓞 F)) ≤ Real.exp ℓ := by
  refine (supportHouseLeHouse_3 ℓ (Finsupp.single i 1) (1 : 𝓞 F)).trans ?_
  simp [houseEqOne_2]

private lemma addLeTotalDegree {P : MvPolynomial (Fin r) ℤ} {k : ℕ}
    (h : ∀ i, P.degreeOf i ≤ k) {μ : Fin r →₀ ℕ} (hμ : μ ∈ P.support) (i : Fin r) : μ i ≤ k :=
  (monomial_le_degreeOf i hμ).trans (h i)

private lemma degreeLeE {P : MvPolynomial (Fin r) ℤ} {k : ℕ}
    (h : ∀ i, P.degreeOf i ≤ k) {μ : Fin r →₀ ℕ} (hμ : μ ∈ P.support) : μ.degree ≤ k * r := by
  rw [Finsupp.degree_eq_sum]
  calc ∑ i, μ i ≤ ∑ _i : Fin r, k := Finset.sum_le_sum fun i _ => addLeTotalDegree h hμ i
    _ = k * r := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

private lemma supportLeTotalDegree {P : MvPolynomial (Fin r) ℤ} {k : ℕ} (h : ∀ i, P.degreeOf i ≤ k) :
    P.support.card ≤ (k + 1) ^ r := by
  classical
  have hmaps : ∀ μ ∈ P.support,
      (⇑μ : Fin r → ℕ) ∈ Fintype.piFinset fun _ : Fin r => Finset.range (k + 1) := by
    intro μ hμ
    simp only [Fintype.mem_piFinset, Finset.mem_range]
    exact fun i => Nat.lt_succ_of_le (addLeTotalDegree h hμ i)
  calc P.support.card ≤ (Fintype.piFinset fun _ : Fin r => Finset.range (k + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun μ : Fin r →₀ ℕ => (⇑μ : Fin r → ℕ))
        · intro μ hμ
          exact hmaps μ hμ
        · intro μ _ ν _ hμν
          exact DFunLike.coe_injective hμν
    _ = (k + 1) ^ r := by simp

private lemma powLeExp_21 (k r : ℕ) : ((k : ℝ) + 1) ^ r ≤ Real.exp (k * r) := by
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (k : ℝ)]) r

private lemma powLeExp_4 (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n

private lemma supportHouseLeSupport {s : Fin r → 𝓞 F} {ℓ : ℝ}
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) (P : MvPolynomial (Fin r) ℤ) :
    supportHouse_2 ℓ (mvPolynomialInProof_25 s P) ≤
      ∑ μ ∈ P.support, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) * 2 ^ μ.degree := by
  have hlinImpl : ∀ i, supportHouse_2 ℓ (C (s i) + X i : MvPolynomial (Fin r) (𝓞 F)) ≤
      2 * Real.exp ℓ := fun i => by
    have h1 := supportHouseLeHouse_2 (r := r) ℓ (s i)
    have h2 := supportHouseLeExp_8 (F := F) ℓ i
    linarith [supportHouseBound_14 ℓ (C (s i)) (X i), hs i]
  rw [mvPolynomialInProof_25, aeval_def, eval₂_eq']
  refine (supportHouseBound_5 ℓ _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  refine (supportHouseBound_11 ℓ _ _).trans ?_
  have hconst : supportHouse_2 ℓ (algebraMap ℤ (MvPolynomial (Fin r) (𝓞 F)) (P.coeff μ)) ≤
      |((P.coeff μ : ℤ) : ℝ)| := by
    rw [eq_intCast, ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F))]
    refine (supportHouseLeHouse_2 ℓ _).trans ?_
    simp
  have hprodImpl : supportHouse_2 ℓ (∏ i, (C (s i) + X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i) ≤
      ∏ i, (2 * Real.exp ℓ) ^ μ i :=
    (supportHouseBound_34 ℓ _ _).trans (Finset.prod_le_prod₀
      (fun i _ => supportHouseNonneg_3 ℓ _)
      (fun i _ => (supportHouseBound_12 ℓ _ _).trans
        (pow_le_pow_left₀ (supportHouseNonneg_3 ℓ _) (hlinImpl i) _)))
  calc _ ≤ |((P.coeff μ : ℤ) : ℝ)| * ∏ i, (2 * Real.exp ℓ) ^ μ i :=
        mul_le_mul hconst hprodImpl (supportHouseNonneg_3 ℓ _) (abs_nonneg _)
    _ = _ := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, mul_pow, mul_comm ℓ,
          Real.exp_nat_mul]
        ring

private lemma expInProof_78 {s : Fin r → 𝓞 F} {ℓ B : ℝ} {k m : ℕ}
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) {P : MvPolynomial (Fin r) ℤ}
    (hP : DegreeOfCoeffCondition ℓ k P B) : DegreeHouseCondition ℓ m (mvPolynomialInProof_25 s P) (Real.exp (2 * k * r) * B) := by
  obtain ⟨hdegImpl, hcoefImpl⟩ := hP
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hcoefImpl 0)
  intro ν _
  refine (houseLeSupportHouse_5 ℓ _ ν).trans ((supportHouseLeSupport hs P).trans ?_)
  have hcard : (P.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ r := by
    exact_mod_cast supportLeTotalDegree hdegImpl
  have htwo : (2 : ℝ) ^ (k * r) ≤ Real.exp (k * r) := by
    have := powLeExp_4 (k * r)
    push_cast at this
    exact this
  calc ∑ μ ∈ P.support, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) * 2 ^ μ.degree
      ≤ ∑ _μ ∈ P.support, B * 2 ^ (k * r) := Finset.sum_le_sum fun μ hμ =>
        mul_le_mul (hcoefImpl μ) (pow_le_pow_right₀ one_le_two (degreeLeE hdegImpl hμ))
          (by positivity) hB
    _ = P.support.card * (B * 2 ^ (k * r)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) ^ r * (B * 2 ^ (k * r)) := by gcongr
    _ ≤ Real.exp (k * r) * (B * Real.exp (k * r)) := by
        gcongr
        exact powLeExp_21 k r
    _ = Real.exp (2 * k * r) * B := by
        rw [show (2 : ℝ) * k * r = k * r + k * r by ring, Real.exp_add]
        ring

open Finset.HasAntidiagonal in
private lemma expInProof_103 {ℓ B B' : ℝ} {k k' : ℕ} {P P' : MvPolynomial (Fin r) ℤ}
    (hP : DegreeOfCoeffCondition ℓ k P B) (hP' : DegreeOfCoeffCondition ℓ k' P' B') :
    DegreeOfCoeffCondition ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')) := by
  classical
  obtain ⟨hdegImpl, hcoefImpl⟩ := hP
  obtain ⟨coeffInProof_54, hPointSubmoduleEqBy⟩ := hP'
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hcoefImpl 0)
  have hB' : 0 ≤ B' := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hPointSubmoduleEqBy 0)
  refine ⟨fun i => (degreeOf_mul_le i P P').trans (add_le_add (hdegImpl i) (coeffInProof_54 i)), fun ν => ?_⟩
  have htermImpl : ∀ x ∈ antidiagonal ν,
      |((P.coeff x.1 : ℤ) : ℝ) * (P'.coeff x.2 : ℝ)| * Real.exp (ℓ * ν.degree) ≤
        if x.1 ∈ P.support then B * B' else 0 := by
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    split_ifs with h
    · rw [← hx, map_add, Nat.cast_add, mul_add, Real.exp_add, abs_mul]
      calc _ = (|(P.coeff x.1 : ℝ)| * Real.exp (ℓ * x.1.degree)) *
            (|(P'.coeff x.2 : ℝ)| * Real.exp (ℓ * x.2.degree)) := by ring
        _ ≤ B * B' := mul_le_mul (hcoefImpl _) (hPointSubmoduleEqBy _) (by positivity) hB
    · rw [notMem_support_iff.mp h]
      simp
  have hcard : ((antidiagonal ν).filter fun x => x.1 ∈ P.support).card ≤
      P.support.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x hx y hy hxy
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
      have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hy).1
      refine Prod.ext hxy ?_
      rw [← h2, ← hxy] at h1
      exact add_left_cancel h1
  have hcardImpl : (((antidiagonal ν).filter fun x => x.1 ∈ P.support).card : ℝ) ≤
      ((k : ℝ) + 1) ^ r := by
    exact_mod_cast hcard.trans (supportLeTotalDegree hdegImpl)
  rw [coeff_mul]
  push_cast
  calc |∑ x ∈ antidiagonal ν, (P.coeff x.1 : ℝ) * P'.coeff x.2| * Real.exp (ℓ * ν.degree)
      ≤ ∑ x ∈ antidiagonal ν,
          |(P.coeff x.1 : ℝ) * P'.coeff x.2| * Real.exp (ℓ * ν.degree) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
    _ ≤ ∑ x ∈ antidiagonal ν, if x.1 ∈ P.support then B * B' else 0 :=
        Finset.sum_le_sum htermImpl
    _ = ((antidiagonal ν).filter fun x => x.1 ∈ P.support).card * (B * B') := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) ^ r * (B * B') := by gcongr
    _ ≤ Real.exp (k * r) * (B * B') := by
        gcongr
        exact powLeExp_21 k r

private def finsuppEquivFunOnFinite_10 (J : Finset (Fin r)) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ J then 1 else 0

private lemma arithmeticAllDegreesFormMem (J : Finset (Fin r)) (i : Fin r) :
    finsuppEquivFunOnFinite_10 J i = if i ∈ J then 1 else 0 := by
  simp [finsuppEquivFunOnFinite_10]

private lemma injectiveInProof_102 :
    Function.Injective (finsuppEquivFunOnFinite_10 (r := r)) := by
  intro J J' h
  ext i
  have := DFunLike.congr_fun h i
  simp only [arithmeticAllDegreesFormMem] at this
  split_ifs at this <;> simp_all

private lemma degreeEqCard_2 (J : Finset (Fin r)) :
    (finsuppEquivFunOnFinite_10 J).degree = J.card := by
  rw [Finsupp.degree_eq_sum]
  simp [arithmeticAllDegreesFormMem]

omit [NumberField F] in
private lemma aevalEqPhase (s : Fin r → 𝓞 F) (J : Finset (Fin r)) (a : ℤ) :
    aeval s (monomial (finsuppEquivFunOnFinite_10 J) a) = (a : 𝓞 F) * phaseInProof s ∅ J := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [phaseInProof, arithmeticAllDegreesFormMem, pow_ite, Finset.prod_ite_mem]

private lemma monomialEqZero (c : Finset (Fin r) → ℤ) (μ : Fin r →₀ ℕ) :
    (∃ J, finsuppEquivFunOnFinite_10 J = μ ∧
        (∑ J', monomial (finsuppEquivFunOnFinite_10 J') (c J')).coeff μ = c J) ∨
      (∑ J', monomial (finsuppEquivFunOnFinite_10 J') (c J') : MvPolynomial (Fin r) ℤ).coeff μ = 0 := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases h : ∃ J, finsuppEquivFunOnFinite_10 J = μ
  · obtain ⟨J, rfl⟩ := h
    left
    refine ⟨J, rfl, ?_⟩
    simp [injectiveInProof_102.eq_iff]
  · right
    exact Finset.sum_eq_zero fun J _ => by
      simp [show finsuppEquivFunOnFinite_10 J ≠ μ from fun h' => h ⟨J, h'⟩]

omit [NumberField F] in
private lemma aevalEqValue_2 (s : Fin r → 𝓞 F) {ℓ B : ℝ} {c : Finset (Fin r) → ℤ}
    (hc : ExpCardCondition ℓ c B) : ∃ P, DegreeOfCoeffCondition ℓ 1 P B ∧ aeval s P = valueImpl s c := by
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hc ∅)
  refine ⟨∑ J, monomial (finsuppEquivFunOnFinite_10 J) (c J), ⟨fun i => ?_, fun μ => ?_⟩, ?_⟩
  · refine degreeOf_le_iff.mpr fun μ hμ => ?_
    rcases monomialEqZero c μ with ⟨J, rfl, -⟩ | h
    · rw [arithmeticAllDegreesFormMem]
      split_ifs <;> simp
    · exact absurd h (mem_support_iff.mp hμ)
  · rcases monomialEqZero c μ with ⟨J, rfl, h⟩ | h
    · rw [h, degreeEqCard_2]
      exact hc J
    · rw [h]
      simpa using hB
  · rw [map_sum, valueImpl]
    exact Finset.sum_congr rfl fun J _ => aevalEqPhase s J (c J)

theorem expHP_2 : NumberFieldHouseCondition := by
  intro F _ _ r k k' m s ℓ B B' hs
  exact ⟨fun P hP => expInProof_78 hs hP, fun P P' hP hP' => expInProof_103 hP hP',
    fun c hc => aevalEqValue_2 s hc⟩

theorem expHP : NumberFieldHouseCondition := expHP_2

end Arithmetic.AllDegreesForm
