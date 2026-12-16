import P.NumberFieldHouses.HouseAndTraceBounds.NumberFieldHouseCondition

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial

section taylorInProof_2
variable {R : Type} [CommRing R] {r : ℕ}

private def idealMvPolynomial_27 (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) where
  carrier := {η | ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = 0}
  add_mem' := by
    intro a b ha hb μ hμ
    simp [ha μ hμ, hb μ hμ]
  zero_mem' := by
    intro μ _
    simp
  smul_mem' := by
    classical
    intro c η hη μ hμ
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h := congrArg Finsupp.degree hp
    rw [map_add] at h
    have h2 : p.2.degree < m := by omega
    simp [hη _ h2]

private theorem coeffEqZero_12 {m : ℕ} {η : MvPolynomial (Fin r) R} :
    η ∈ idealMvPolynomial_27 R r m ↔ ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = 0 :=
  Iff.rfl

private theorem absurdNotLtZeroMem (η : MvPolynomial (Fin r) R) : η ∈ idealMvPolynomial_27 R r 0 :=
  coeffEqZero_12.2 fun _ h => absurd h (Nat.not_lt_zero _)

private theorem ltOfLtOfLeLe {a b : ℕ} (h : a ≤ b) : idealMvPolynomial_27 R r b ≤ idealMvPolynomial_27 R r a :=
  fun _ hη => coeffEqZero_12.2 fun μ hμ => coeffEqZero_12.1 hη μ (lt_of_lt_of_le hμ h)

private theorem mulMemAdd_7 {a b : ℕ} {x y : MvPolynomial (Fin r) R}
    (hx : x ∈ idealMvPolynomial_27 R r a) (hy : y ∈ idealMvPolynomial_27 R r b) : x * y ∈ idealMvPolynomial_27 R r (a + b) := by
  classical
  refine coeffEqZero_12.2 fun μ hμ => ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h := congrArg Finsupp.degree hp
  rw [map_add] at h
  rcases lt_or_ge p.1.degree a with h1 | h1
  · simp [coeffEqZero_12.1 hx _ h1]
  · have h2 : p.2.degree < b := by omega
    simp [coeffEqZero_12.1 hy _ h2]

private theorem mvPolynomialMembership_24 (i : Fin r) :
    (X i : MvPolynomial (Fin r) R) ∈ idealMvPolynomial_27 R r 1 := by
  refine coeffEqZero_12.2 fun μ hμ => ?_
  obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  simp

private theorem monomialMemDegree (ν : Fin r →₀ ℕ) (c : R) :
    monomial ν c ∈ idealMvPolynomial_27 R r ν.degree := by
  classical
  refine coeffEqZero_12.2 fun μ hμ => ?_
  rw [coeff_monomial]
  split_ifs with h
  · subst h
    exact absurd hμ (lt_irrefl _)
  · rfl

private theorem subMembership_21 {η : MvPolynomial (Fin r) R} {a : R} (h : η.coeff 0 = a) :
    η - C a ∈ idealMvPolynomial_27 R r 1 := by
  refine coeffEqZero_12.2 fun μ hμ => ?_
  obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  simp [h]

private theorem subIff_26 {m : ℕ} {η η' : MvPolynomial (Fin r) R} :
    DegreeCoeffCondition m η η' ↔ η - η' ∈ idealMvPolynomial_27 R r m := by
  simp only [DegreeCoeffCondition, coeffEqZero_12, coeff_sub, sub_eq_zero]

private theorem depMembership_11 {ι : Type} (S : Finset ι) (a : ι → ℕ)
    (x y : ι → MvPolynomial (Fin r) R) (hx : ∀ k ∈ S, x k ∈ idealMvPolynomial_27 R r (a k))
    (hxy : ∀ k ∈ S, x k - y k ∈ idealMvPolynomial_27 R r (a k + 1)) :
    ∏ k ∈ S, x k ∈ idealMvPolynomial_27 R r (∑ k ∈ S, a k) ∧
      ∏ k ∈ S, x k - ∏ k ∈ S, y k ∈ idealMvPolynomial_27 R r (∑ k ∈ S, a k + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨absurdNotLtZeroMem _, by simp⟩
  | insert k S hk ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
      (fun j hj => hxy j (Finset.mem_insert_of_mem hj))
    have hk1Impl := hx k (Finset.mem_insert_self k S)
    have hk2Impl := hxy k (Finset.mem_insert_self k S)
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk]
    refine ⟨mulMemAdd_7 hk1Impl h1, ?_⟩
    have e : x k * ∏ j ∈ S, x j - y k * ∏ j ∈ S, y j =
        (x k - y k) * ∏ j ∈ S, x j + y k * (∏ j ∈ S, x j - ∏ j ∈ S, y j) := by ring
    rw [e]
    refine Ideal.add_mem _ ?_ ?_
    · have h3 := mulMemAdd_7 hk2Impl h1
      rwa [show a k + 1 + ∑ j ∈ S, a j = a k + ∑ j ∈ S, a j + 1 by ring] at h3
    · have hyk : y k ∈ idealMvPolynomial_27 R r (a k) := by
        have h4 := Ideal.sub_mem _ hk1Impl (ltOfLtOfLeLe (Nat.le_succ _) hk2Impl)
        simpa using h4
      have h5 := mulMemAdd_7 hyk h2
      rwa [← add_assoc] at h5

private theorem powMemDep_3 {a : ℕ} {x y : MvPolynomial (Fin r) R}
    (hx : x ∈ idealMvPolynomial_27 R r a) (hxy : x - y ∈ idealMvPolynomial_27 R r (a + 1)) (n : ℕ) :
    x ^ n ∈ idealMvPolynomial_27 R r (n * a) ∧ x ^ n - y ^ n ∈ idealMvPolynomial_27 R r (n * a + 1) := by
  have h := depMembership_11 (Finset.range n) (fun _ => a) (fun _ => x) (fun _ => y)
    (fun _ _ => hx) (fun _ _ => hxy)
  simpa [Finset.prod_const, Finset.sum_const, Finset.card_range] using h

end taylorInProof_2

section Taylor
variable {F : Type} [Field F] {r : ℕ}

private theorem addIdentity_76 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    mvPolynomialInProof_25 s (P + Q) = mvPolynomialInProof_25 s P + mvPolynomialInProof_25 s Q :=
  map_add (aeval fun i => C (s i) + X i) P Q

private theorem mulIdentity_143 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    mvPolynomialInProof_25 s (P * Q) = mvPolynomialInProof_25 s P * mvPolynomialInProof_25 s Q :=
  map_mul (aeval fun i => C (s i) + X i) P Q

private theorem powIdentity_151 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) (n : ℕ) :
    mvPolynomialInProof_25 s (P ^ n) = mvPolynomialInProof_25 s P ^ n :=
  map_pow (aeval fun i => C (s i) + X i) P n

private theorem prodIdentity_11 {ι : Type} (s : Fin r → 𝓞 F) (S : Finset ι)
    (P : ι → MvPolynomial (Fin r) ℤ) : mvPolynomialInProof_25 s (∏ k ∈ S, P k) = ∏ k ∈ S, mvPolynomialInProof_25 s (P k) :=
  map_prod (aeval fun i => C (s i) + X i) P S

private theorem valueEqZero_409 (s : Fin r → 𝓞 F) : mvPolynomialInProof_25 s 0 = 0 :=
  map_zero (aeval fun i => C (s i) + X i)

private theorem coeffEqAeval_4 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    (mvPolynomialInProof_25 s P).coeff 0 = aeval s P := by
  have h : (constantCoeff : MvPolynomial (Fin r) (𝓞 F) →+* 𝓞 F).toIntAlgHom.comp
      (aeval fun i => C (s i) + X i) = aeval s :=
    MvPolynomial.algHom_ext fun i => by simp
  exact DFunLike.congr_fun h P

private theorem totalDegreeEqAeval_3 (s : Fin r → 𝓞 F) (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P)) (a : 𝓞 F) :
    ∃ P : MvPolynomial (Fin r) ℤ, aeval s P = a :=
  hs a

private def MvPolynomialCondition_31 (s : Fin r → 𝓞 F) (m : ℕ) (η : MvPolynomial (Fin r) (𝓞 F)) : Prop :=
  ∃ P, η - mvPolynomialInProof_25 s P ∈ idealMvPolynomial_27 (𝓞 F) r m

private theorem subZero (s : Fin r → 𝓞 F) {m : ℕ} {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : η ∈ idealMvPolynomial_27 (𝓞 F) r m) : MvPolynomialCondition_31 s m η :=
  ⟨0, by rwa [valueEqZero_409, sub_zero]⟩

private theorem MvPolynomialCondition_31.add {s : Fin r → 𝓞 F} {m : ℕ} {η η' : MvPolynomial (Fin r) (𝓞 F)}
    (h : MvPolynomialCondition_31 s m η) (h' : MvPolynomialCondition_31 s m η') : MvPolynomialCondition_31 s m (η + η') := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨P', hP'⟩ := h'
  refine ⟨P + P', ?_⟩
  rw [addIdentity_76, show η + η' - (mvPolynomialInProof_25 s P + mvPolynomialInProof_25 s P') =
    (η - mvPolynomialInProof_25 s P) + (η' - mvPolynomialInProof_25 s P') by ring]
  exact Ideal.add_mem _ hP hP'

private theorem sumMembership_32 {ι : Type} {s : Fin r → 𝓞 F} {m : ℕ} (S : Finset ι)
    (η : ι → MvPolynomial (Fin r) (𝓞 F)) (h : ∀ k ∈ S, MvPolynomialCondition_31 s m (η k)) :
    MvPolynomialCondition_31 s m (∑ k ∈ S, η k) :=
  Finset.sum_induction η (MvPolynomialCondition_31 s m) (fun _ _ => MvPolynomialCondition_31.add)
    (subZero s (Submodule.zero_mem _)) h

private theorem MvPolynomialCondition_31.mulIdentity_143 {s : Fin r → 𝓞 F} {m : ℕ} {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : MvPolynomialCondition_31 s m η) (Q : MvPolynomial (Fin r) ℤ) : MvPolynomialCondition_31 s m (mvPolynomialInProof_25 s Q * η) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨Q * P, ?_⟩
  rw [Arithmetic.AllDegreesForm.mulIdentity_143, ← mul_sub]
  exact Ideal.mul_mem_left _ _ hP

private theorem degreeMonomial {s : Fin r → 𝓞 F} (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P))
    {d : MvPolynomial (Fin r) (𝓞 F)} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, d * X i - mvPolynomialInProof_25 s (Q i) ∈ idealMvPolynomial_27 (𝓞 F) r 2) (μ : Fin r →₀ ℕ) (a : 𝓞 F) :
    MvPolynomialCondition_31 s (μ.degree + 1) (d ^ μ.degree * monomial μ a) := by
  obtain ⟨Pa, hPa⟩ := totalDegreeEqAeval_3 s hs a
  have hDerivativeIdentity_3 : ∀ i, d * X i ∈ idealMvPolynomial_27 (𝓞 F) r 1 := fun i =>
    Ideal.mul_mem_left _ _ (mvPolynomialMembership_24 i)
  have hpowImpl : ∀ i, (d * X i) ^ μ i ∈ idealMvPolynomial_27 (𝓞 F) r (μ i) ∧
      (d * X i) ^ μ i - mvPolynomialInProof_25 s (Q i) ^ μ i ∈ idealMvPolynomial_27 (𝓞 F) r (μ i + 1) := fun i => by
    simpa using powMemDep_3 (hDerivativeIdentity_3 i) (hQ i) (μ i)
  have hprodImpl := depMembership_11 μ.support μ (fun i => (d * X i) ^ μ i)
    (fun i => mvPolynomialInProof_25 s (Q i) ^ μ i) (fun i _ => (hpowImpl i).1) (fun i _ => (hpowImpl i).2)
  rw [← Finsupp.degree_apply] at hprodImpl
  have arithmeticSubmoduleMatrix_87 : C a - mvPolynomialInProof_25 s Pa ∈ idealMvPolynomial_27 (𝓞 F) r 1 := by
    have h := subMembership_21 (R := 𝓞 F) (r := r) (a := a) (η := C a) (by simp)
    have h' := subMembership_21 (R := 𝓞 F) (η := mvPolynomialInProof_25 s Pa)
      ((coeffEqAeval_4 s Pa).trans hPa)
    simpa using Ideal.sub_mem _ h h'
  refine ⟨Pa * ∏ i ∈ μ.support, Q i ^ μ i, ?_⟩
  have e1 : d ^ μ.degree * monomial μ a = C a * ∏ i ∈ μ.support, (d * X i) ^ μ i := by
    rw [monomial_eq, Finsupp.prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    simp only [mul_pow, Finset.prod_mul_distrib]
    ring
  rw [e1, Arithmetic.AllDegreesForm.mulIdentity_143, prodIdentity_11]
  simp only [powIdentity_151]
  rw [show C a * ∏ i ∈ μ.support, (d * X i) ^ μ i -
      mvPolynomialInProof_25 s Pa * ∏ i ∈ μ.support, mvPolynomialInProof_25 s (Q i) ^ μ i =
      (C a - mvPolynomialInProof_25 s Pa) * ∏ i ∈ μ.support, (d * X i) ^ μ i +
        mvPolynomialInProof_25 s Pa * (∏ i ∈ μ.support, (d * X i) ^ μ i -
          ∏ i ∈ μ.support, mvPolynomialInProof_25 s (Q i) ^ μ i) by ring]
  refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ hprodImpl.2)
  have h := mulMemAdd_7 arithmeticSubmoduleMatrix_87 hprodImpl.1
  rwa [add_comm 1] at h

private theorem asSumMulSum {s : Fin r → 𝓞 F} (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P))
    {d : MvPolynomial (Fin r) (𝓞 F)} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, d * X i - mvPolynomialInProof_25 s (Q i) ∈ idealMvPolynomial_27 (𝓞 F) r 2) (j : ℕ)
    {η : MvPolynomial (Fin r) (𝓞 F)} (hη : η ∈ idealMvPolynomial_27 (𝓞 F) r j) :
    MvPolynomialCondition_31 s (j + 1) (d ^ j * η) := by
  rw [η.as_sum, Finset.mul_sum]
  refine sumMembership_32 _ _ fun ν _ => ?_
  rcases lt_trichotomy ν.degree j with h | h | h
  · rw [coeffEqZero_12.1 hη ν h, monomial_zero, mul_zero]
    exact subZero s (Submodule.zero_mem _)
  · subst h
    exact degreeMonomial hs hQ ν _
  · exact subZero s (Ideal.mul_mem_left _ _
      (ltOfLtOfLeLe (by omega) (monomialMemDegree ν _)))

private theorem subZeroSucc {s : Fin r → 𝓞 F} (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P))
    {mvPolynomialInProof_1033 : MvPolynomial (Fin r) ℤ} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, mvPolynomialInProof_25 s mvPolynomialInProof_1033 * X i - mvPolynomialInProof_25 s (Q i) ∈ idealMvPolynomial_27 (𝓞 F) r 2) (k : ℕ)
    (η : MvPolynomial (Fin r) (𝓞 F)) : MvPolynomialCondition_31 s k (mvPolynomialInProof_25 s mvPolynomialInProof_1033 ^ (k ^ 2) * η) := by
  induction k with
  | zero => exact subZero s (absurdNotLtZeroMem _)
  | succ k ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨Q', hQ'⟩ := asSumMulSum hs hQ k hP
    refine ⟨mvPolynomialInProof_1033 ^ (2 * k + 1) * P + mvPolynomialInProof_1033 ^ (k + 1) * Q', ?_⟩
    rw [addIdentity_76, Arithmetic.AllDegreesForm.mulIdentity_143, Arithmetic.AllDegreesForm.mulIdentity_143, powIdentity_151,
      powIdentity_151]
    rw [show mvPolynomialInProof_25 s mvPolynomialInProof_1033 ^ ((k + 1) ^ 2) * η -
        (mvPolynomialInProof_25 s mvPolynomialInProof_1033 ^ (2 * k + 1) * mvPolynomialInProof_25 s P + mvPolynomialInProof_25 s mvPolynomialInProof_1033 ^ (k + 1) * mvPolynomialInProof_25 s Q') =
        mvPolynomialInProof_25 s mvPolynomialInProof_1033 ^ (k + 1) * (mvPolynomialInProof_25 s mvPolynomialInProof_1033 ^ k * (mvPolynomialInProof_25 s mvPolynomialInProof_1033 ^ (k ^ 2) * η -
          mvPolynomialInProof_25 s P) - mvPolynomialInProof_25 s Q') by ring]
    exact Ideal.mul_mem_left _ _ hQ'

private theorem powLeK {m k : ℕ} (hm : 1 ≤ m) (h : m ^ 3 < k + m) : m ^ 2 ≤ k := by
  rcases Nat.lt_or_ge m 2 with h1 | h1
  · obtain rfl : m = 1 := by omega
    omega
  · have h2 : m ^ 2 * 2 ≤ m ^ 3 := by
      rw [show m ^ 3 = m ^ 2 * m by ring]
      exact Nat.mul_le_mul_left _ h1
    have h3 : 2 * m ≤ m ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ h1
    omega

end Taylor

theorem eqZeroOrPosAbsurd : NumberFieldSurjectiveCondition := by
  intro F _ _ r m s δ hs hδ η
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, fun μ hμ => absurd hμ (Nat.not_lt_zero _)⟩
  choose Q hQ using hδ
  obtain ⟨mvPolynomialInProof_1033, hNatDegreeIdentity_4⟩ := totalDegreeEqAeval_3 s hs δ
  set d := mvPolynomialInProof_25 s mvPolynomialInProof_1033 with hd
  have hε : C δ - d ∈ idealMvPolynomial_27 (𝓞 F) r 1 := by
    have h := subMembership_21 (R := 𝓞 F) (r := r) (a := δ) (η := C δ) (by simp)
    have h' := subMembership_21 (R := 𝓞 F) (η := d) ((coeffEqAeval_4 s mvPolynomialInProof_1033).trans hNatDegreeIdentity_4)
    simpa using Ideal.sub_mem _ h h'
  have cardInProof_132 : ∀ i, d * X i - mvPolynomialInProof_25 s (Q i) ∈ idealMvPolynomial_27 (𝓞 F) r 2 := fun i => by
    have h1 := mulMemAdd_7 hε (mvPolynomialMembership_24 (R := 𝓞 F) i)
    have h2 := (subIff_26 (R := 𝓞 F)).1 (hQ i)
    rw [show d * X i - mvPolynomialInProof_25 s (Q i) =
      -((C δ - d) * X i) - (mvPolynomialInProof_25 s (Q i) - C δ * X i) by ring]
    exact Ideal.sub_mem _ ((Ideal.neg_mem_iff _).2 h1) h2
  have hmainImpl : MvPolynomialCondition_31 s m (C (δ ^ m ^ 3) * η) := by
    rw [map_pow, show C δ = d + (C δ - d) by ring, add_pow, Finset.sum_mul]
    refine sumMembership_32 _ _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    by_cases injRingHom : m ≤ m ^ 3 - k
    · refine subZero s ?_
      have h := (powMemDep_3 (y := C δ - d) hε
        (by rw [sub_self]; exact Submodule.zero_mem _) (m ^ 3 - k)).1
      rw [mul_one] at h
      set c : MvPolynomial (Fin r) (𝓞 F) := ((m ^ 3).choose k : MvPolynomial (Fin r) (𝓞 F))
      rw [show d ^ k * (C δ - d) ^ (m ^ 3 - k) * c * η =
        (C δ - d) ^ (m ^ 3 - k) * (d ^ k * c * η) by ring]
      exact Ideal.mul_mem_right _ _ (ltOfLtOfLeLe injRingHom h)
    · have hk2Impl : m ^ 2 ≤ k := powLeK hm (by omega)
      set c : MvPolynomial (Fin r) (𝓞 F) := ((m ^ 3).choose k : MvPolynomial (Fin r) (𝓞 F))
      have h := (subZeroSucc hs cardInProof_132 m ((C δ - d) ^ (m ^ 3 - k) * c * η)).mulIdentity_143
        (mvPolynomialInProof_1033 ^ (k - m ^ 2))
      rw [powIdentity_151, ← hd] at h
      convert h using 1
      rw [← Nat.sub_add_cancel hk2Impl, pow_add, Nat.add_sub_cancel]
      ring
  obtain ⟨P, hP⟩ := hmainImpl
  exact ⟨P, (subIff_26 (R := 𝓞 F)).2 (by rw [← neg_sub]; exact (Ideal.neg_mem_iff _).2 hP)⟩

end Arithmetic.AllDegreesForm
