import P.NumberFieldAbc.RingOfIntegersGenerators.HouseDegree

noncomputable section
namespace Arithmetic.AllDegreesForm.TraceMulEqOneCommOfEquivTheory
open NumberField Module MvPolynomial

section Norm
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

def univImage_2 (r k : ℕ) : Finset (Fin r →₀ ℕ) :=
  Finset.univ.image fun f : Fin r → Fin (k + 1) => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)

lemma univImageMembership {k : ℕ} {μ : Fin r →₀ ℕ} (h : ∀ i, μ i ≤ k) : μ ∈ univImage_2 r k := by
  refine Finset.mem_image.2 ⟨fun i => ⟨μ i, Nat.lt_succ_of_le (h i)⟩, Finset.mem_univ _, ?_⟩
  ext i
  simp

lemma univImageLePow (k : ℕ) : (univImage_2 r k).card ≤ (k + 1) ^ r := by
  refine Finset.card_image_le.trans ?_
  simp [Finset.card_univ]

lemma finsuppEqSum_3 (μ : Fin r →₀ ℕ) : μ.degree = ∑ i, μ i := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)

private lemma houseEqZero_5 : house (0 : F) = 0 := by simp [house]

private lemma houseEqOne_4 : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1

private lemma houseIdentity_4 (ℓ : ℝ) {η : MvPolynomial (Fin r) F} {S : Finset (Fin r →₀ ℕ)}
    (h : η.support ⊆ S) :
    supportHouse_3 ℓ η = ∑ μ ∈ S, house (η.coeff μ) * Real.exp (ℓ * μ.degree) := by
  unfold supportHouse_3
  refine Finset.sum_subset h (fun μ _ hμ => ?_)
  rw [notMem_support_iff.mp hμ, houseEqZero_5, zero_mul]

lemma valueNonneg_41 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : 0 ≤ supportHouse_3 ℓ η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le

lemma houseBound_5 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) (μ : Fin r →₀ ℕ) :
    house (η.coeff μ) * Real.exp (ℓ * μ.degree) ≤ supportHouse_3 ℓ η := by
  by_cases hμ : μ ∈ η.support
  · exact Finset.single_le_sum (f := fun μ => house (η.coeff μ) * Real.exp (ℓ * μ.degree))
      (fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le) hμ
  · rw [notMem_support_iff.mp hμ, houseEqZero_5, zero_mul]
    exact valueNonneg_41 ℓ η

lemma addBound_36 (ℓ : ℝ) (η η' : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (η + η') ≤ supportHouse_3 ℓ η + supportHouse_3 ℓ η' := by
  classical
  rw [houseIdentity_4 ℓ (support_add (p := η) (q := η')),
    houseIdentity_4 ℓ (Finset.subset_union_left (s₁ := η.support) (s₂ := η'.support)),
    houseIdentity_4 ℓ (Finset.subset_union_right (s₁ := η.support) (s₂ := η'.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [show (η + η').coeff μ = η.coeff μ + η'.coeff μ from by simp, ← add_mul]
  exact mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le

lemma unfoldSupportNegEq (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : supportHouse_3 ℓ (-η) = supportHouse_3 ℓ η := by
  unfold supportHouse_3
  rw [support_neg]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [coeff_neg]
  congr 1
  simp [house]

lemma subLeAdd_2 (ℓ : ℝ) (η η' : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (η - η') ≤ supportHouse_3 ℓ η + supportHouse_3 ℓ η' := by
  rw [sub_eq_add_neg, ← unfoldSupportNegEq ℓ η']
  exact addBound_36 ℓ η (-η')

private lemma supportHouseEqZero (ℓ : ℝ) : supportHouse_3 ℓ (0 : MvPolynomial (Fin r) F) = 0 := by
  simp [supportHouse_3]

lemma sumBound_13 (ℓ : ℝ) {ι : Type} (S : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (∑ i ∈ S, f i) ≤ ∑ i ∈ S, supportHouse_3 ℓ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [supportHouseEqZero]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (addBound_36 ℓ _ _).trans (add_le_add le_rfl ih)

lemma monomialLeHouse (ℓ : ℝ) (μ : Fin r →₀ ℕ) (x : F) :
    supportHouse_3 ℓ (monomial μ x) ≤ house x * Real.exp (ℓ * μ.degree) := by
  classical
  rw [houseIdentity_4 ℓ (support_monomial_subset (s := μ) (a := x)), Finset.sum_singleton,
    coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h)]

lemma mvPolynomialLeHouse (ℓ : ℝ) (x : F) : supportHouse_3 ℓ (C x : MvPolynomial (Fin r) F) ≤ house x := by
  rw [C_apply]
  refine (monomialLeHouse ℓ 0 x).trans ?_
  simp

lemma mvPolynomialLeOne_3 (ℓ : ℝ) : supportHouse_3 ℓ (1 : MvPolynomial (Fin r) F) ≤ 1 := by
  have := mvPolynomialLeHouse (r := r) ℓ (1 : F)
  rw [houseEqOne_4] at this
  simpa using this

lemma supportHouseLeExp_2 (ℓ : ℝ) (i : Fin r) : supportHouse_3 ℓ (X i : MvPolynomial (Fin r) F) ≤ Real.exp ℓ := by
  have := monomialLeHouse (r := r) ℓ (Finsupp.single i 1) (1 : F)
  rw [houseEqOne_4, one_mul] at this
  simpa [X, Finsupp.degree_single] using this

lemma mulBoundInProof_10 (ℓ : ℝ) (η η' : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (η * η') ≤ supportHouse_3 ℓ η * supportHouse_3 ℓ η' := by
  classical
  have h : η * η' = ∑ a ∈ η.support, ∑ b ∈ η'.support, monomial (a + b) (η.coeff a * η'.coeff b)
      := by
    conv_lhs => rw [as_sum η, as_sum η']
    rw [Finset.sum_mul_sum]
    simp [monomial_mul_monomial]
  rw [h]
  refine (sumBound_13 ℓ _ _).trans ?_
  unfold supportHouse_3
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (sumBound_13 ℓ _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (monomialLeHouse ℓ _ _).trans ?_
  rw [map_add, Nat.cast_add, mul_add, Real.exp_add]
  have h1 := house_mul_le (η.coeff a) (η'.coeff b)
  have h2 := Real.exp_pos (ℓ * a.degree)
  have h3 := Real.exp_pos (ℓ * b.degree)
  calc house (η.coeff a * η'.coeff b) * (Real.exp (ℓ * a.degree) * Real.exp (ℓ * b.degree))
      ≤ house (η.coeff a) * house (η'.coeff b) * (Real.exp (ℓ * a.degree) * Real.exp (ℓ *
          b.degree)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

lemma powBoundInProof_62 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) (k : ℕ) :
    supportHouse_3 ℓ (η ^ k) ≤ supportHouse_3 ℓ η ^ k := by
  induction k with
  | zero => simpa using mvPolynomialLeOne_3 (F := F) (r := r) ℓ
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (mulBoundInProof_10 ℓ _ _).trans
      (mul_le_mul_of_nonneg_right ih (valueNonneg_41 ℓ η))

lemma supportHouseLeHouse (ℓ : ℝ) (x : F) (η : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (C x * η) ≤ house x * supportHouse_3 ℓ η :=
  (mulBoundInProof_10 ℓ _ _).trans (mul_le_mul_of_nonneg_right (mvPolynomialLeHouse ℓ x) (valueNonneg_41 ℓ η))

lemma supportHouseLePow_2 (ℓ : ℝ) (k : ℕ) (P : MvPolynomial (Fin r) ℤ) (B : ℝ) (hP : DegreeOfCoeffCondition ℓ k P
    B) :
    supportHouse_3 ℓ (map (Int.castRingHom F) P) ≤ (k + 1) ^ r * B := by
  classical
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hP.2 0)
  have hsub : (map (Int.castRingHom F) P).support ⊆ univImage_2 r k := by
    intro μ hμ
    have hμ' : μ ∈ P.support := support_map_subset _ _ hμ
    exact univImageMembership fun i => (monomial_le_degreeOf i hμ').trans (hP.1 i)
  rw [houseIdentity_4 ℓ hsub]
  calc ∑ μ ∈ univImage_2 r k, house ((map (Int.castRingHom F) P).coeff μ) * Real.exp (ℓ * μ.degree)
      ≤ ∑ _μ ∈ univImage_2 r k, B := Finset.sum_le_sum fun μ _ => by
        rw [coeff_map, eq_intCast, house_intCast]
        simpa [Int.cast_abs] using hP.2 μ
    _ = (univImage_2 r k).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k + 1) ^ r * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        exact_mod_cast univImageLePow k

lemma prodBound_2 (ℓ : ℝ) {ι : Type} (S : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (∏ i ∈ S, f i) ≤ ∏ i ∈ S, supportHouse_3 ℓ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using mvPolynomialLeOne_3 (F := F) (r := r) ℓ
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (mulBoundInProof_10 ℓ _ _).trans
      (mul_le_mul_of_nonneg_left ih (valueNonneg_41 ℓ _))

lemma aevalLeSupport_2 (ℓ : ℝ) (R : MvPolynomial (Fin r) F) (g : Fin r → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (aeval g R) ≤ ∑ ν ∈ R.support, house (R.coeff ν) * ∏ i, supportHouse_3 ℓ (g i) ^ ν i := by
  classical
  conv_lhs => rw [as_sum R]
  rw [map_sum]
  refine (sumBound_13 ℓ _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  refine (supportHouseLeHouse ℓ _ _).trans (mul_le_mul_of_nonneg_left ?_ (house_nonneg _))
  refine (prodBound_2 ℓ _ _).trans (Finset.prod_le_prod₀ (fun i _ => valueNonneg_41 ℓ _)
    (fun i _ => powBoundInProof_62 ℓ _ _))
end Norm

section ExpSymSubmoduleValuationSubringData
variable {R : Type} [CommRing R] {r : ℕ}

def icoInProof_7 (m : ℕ) (x : R) : R :=
  ∑ k ∈ Finset.Ico m (2 * m), x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : R)

private lemma mvPolynomialEqZero_18 (μ : Fin r →₀ ℕ) : (0 : MvPolynomial (Fin r) R).coeff μ = 0 := by
    simp

private lemma coeffIdentity_70 (μ : Fin r →₀ ℕ) (f g : MvPolynomial (Fin r) R) :
    (f + g).coeff μ = f.coeff μ + g.coeff μ := by simp

lemma icoIdentity {S : Type} [CommRing S] (φ : R →+* S) (m : ℕ) (x : R) :
    φ (icoInProof_7 m x) = icoInProof_7 m (φ x) := by
  simp [icoInProof_7, map_sum, map_mul, map_pow, map_sub, map_one, map_natCast]

lemma coeffMulSumEqZero {a b : ℕ} {f g : MvPolynomial (Fin r) R} (hf : DegreeCoeffCondition a f 0) (hg : DegreeCoeffCondition b g
    0) :
    DegreeCoeffCondition (a + b) (f * g) 0 := by
  classical
  intro μ hμ
  rw [coeff_mul, mvPolynomialEqZero_18]
  apply Finset.sum_eq_zero
  intro x hx
  have hx' : x.1 + x.2 = μ := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hd : x.1.degree + x.2.degree = μ.degree := by rw [← hx', map_add]
  by_cases h1 : x.1.degree < a
  · rw [hf x.1 h1, mvPolynomialEqZero_18, zero_mul]
  · have h2 : x.2.degree < b := by omega
    rw [hg x.2 h2, mvPolynomialEqZero_18,         mul_zero]

private lemma absurdNotLtZero_2 {a : ℕ} {f : MvPolynomial (Fin r) R} (hf : DegreeCoeffCondition a f 0)
    (g : MvPolynomial (Fin r) R) : DegreeCoeffCondition a (f * g) 0 := by
  have h0 : DegreeCoeffCondition 0 g 0 := fun μ hμ => absurd hμ (Nat.not_lt_zero _)
  simpa using coeffMulSumEqZero hf h0

private lemma sumMembership_44 {a : ℕ} {ι : Type} (S : Finset ι) (f : ι → MvPolynomial (Fin r) R)
    (hf : ∀ i ∈ S, DegreeCoeffCondition a (f i) 0) : DegreeCoeffCondition a (∑ i ∈ S, f i) 0 := by
  intro μ hμ
  rw [coeff_sum, mvPolynomialEqZero_18]
  exact Finset.sum_eq_zero fun i hi => by rw [hf i hi μ hμ, mvPolynomialEqZero_18]

lemma degreeFinsupp_2 {f : MvPolynomial (Fin r) R} (hf : constantCoeff f = 0) (k : ℕ) : DegreeCoeffCondition k (f
    ^ k) 0 := by
  have h1 : DegreeCoeffCondition 1 f 0 := by
    intro μ hμ
    have : μ.degree = 0 := by omega
    rw [(Finsupp.degree_eq_zero_iff μ).mp this, ← constantCoeff_eq, hf, mvPolynomialEqZero_18]
  induction k with
  | zero => exact fun μ hμ => absurd hμ (Nat.not_lt_zero _)
  | succ k ih => rw [pow_succ]; exact coeffMulSumEqZero ih h1

lemma icoInProof_5 (m : ℕ) {x : MvPolynomial (Fin r) R} (hx : constantCoeff x = 0)
    (g : MvPolynomial (Fin r) R) : DegreeCoeffCondition m (icoInProof_7 m x * g) 0 := by
  rw [icoInProof_7, Finset.sum_mul]
  apply sumMembership_44
  intro k hk
  have hmkImpl : m ≤ k := (Finset.mem_Ico.mp hk).1
  have hpowImpl : x ^ k = x ^ m * x ^ (k - m) := by rw [← pow_add, Nat.add_sub_cancel' hmkImpl]
  rw [hpowImpl]
  have : x ^ m * x ^ (k - m) * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial
      (Fin r) R) * g =
      x ^ m * (x ^ (k - m) * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin
          r) R) * g) := by
    ring
  rw [this]
  exact absurdNotLtZero_2 (degreeFinsupp_2 hx m) _

lemma icoInProof_8 (m : ℕ) (hm : 1 ≤ m) {x : MvPolynomial (Fin r) R} (hx :
    constantCoeff x = 1)
    (g : MvPolynomial (Fin r) R) : DegreeCoeffCondition m (icoInProof_7 m x * g) g := by
  have hsplit : (1 : MvPolynomial (Fin r) R) = ∑ k ∈ Finset.range m,
      x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R) +
      icoInProof_7 m x := by
    have h := add_pow x (1 - x) (2 * m - 1)
    rw [add_sub_cancel, one_pow, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)] at h
    rw [icoInProof_7, Finset.sum_range_add_sum_Ico
      (fun k => x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R))
      (by omega : m ≤ 2 * m)]
    exact h
  have hy : constantCoeff (1 - x) = 0 := by rw [map_sub, map_one, hx, sub_self]
  have hlowImpl : DegreeCoeffCondition m ((∑ k ∈ Finset.range m,
      x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R)) * g) 0
          := by
    rw [Finset.sum_mul]
    apply sumMembership_44
    intro k hk
    have hk' : k < m := Finset.mem_range.mp hk
    have hpowImpl : (1 - x) ^ (2 * m - 1 - k) = (1 - x) ^ m * (1 - x) ^ (2 * m - 1 - k - m) := by
      rw [← pow_add]; congr 1; omega
    rw [hpowImpl]
    have : x ^ k * ((1 - x) ^ m * (1 - x) ^ (2 * m - 1 - k - m)) *
        ((2 * m - 1).choose k : MvPolynomial (Fin r) R) * g = (1 - x) ^ m * (x ^ k *
        (1 - x) ^ (2 * m - 1 - k - m) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R) * g) := by
            ring
    rw [this]
    exact absurdNotLtZero_2 (degreeFinsupp_2 hy m) _
  intro μ hμ
  have h := hlowImpl μ hμ
  have hg : g = (∑ k ∈ Finset.range m,
      x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R)) * g +
      icoInProof_7 m x * g := by
    rw [← add_mul, ← hsplit, one_mul]
  conv_rhs => rw [hg]
  rw [coeffIdentity_70, h, mvPolynomialEqZero_18, zero_add]

lemma powerSeriesEqEval (p : Fin r → R) (f : MvPolynomial (Fin r) R) :
    constantCoeff (aeval (fun i => C (p i) + X i) f) = eval p f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf, aeval_X, eval_X, map_add, constantCoeff_C, constantCoeff_X,
        add_zero]

lemma icoLeMul (m : ℕ) {x : MvPolynomial (Fin r) R} (i : Fin r) (hx : x.degreeOf
    i ≤ 1) :
    (icoInProof_7 m x).degreeOf i ≤ 2 * m - 1 := by
  classical
  have hsub : (1 - x).degreeOf i ≤ 1 := by
    refine (degreeOf_sub_le i 1 x).trans ?_
    rw [← C_1, degreeOf_C]
    omega
  rw [icoInProof_7, degreeOf_le_iff]
  intro μ hμ
  obtain ⟨k, hk, realInProof_88⟩ := Finset.mem_biUnion.mp (support_sum hμ)
  have hk2Impl : k < 2 * m := (Finset.mem_Ico.mp hk).2
  have htermImpl : (x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r)
      R)).degreeOf i
      ≤ 2 * m - 1 := by
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [← map_natCast C, degreeOf_C, add_zero]
    refine (degreeOf_mul_le _ _ _).trans ?_
    have h1 := (degreeOf_pow_le i x k).trans (Nat.mul_le_mul_left k hx)
    have h2 := (degreeOf_pow_le i (1 - x) (2 * m - 1 - k)).trans (Nat.mul_le_mul_left _ hsub)
    omega
  exact (monomial_le_degreeOf i realInProof_88).trans htermImpl
end ExpSymSubmoduleValuationSubringData

section Trace
variable {F : Type} [Field F] [NumberField F]

private lemma normLeHouse_6 (φ : F →+* ℂ) (x : F) : ‖φ x‖ ≤ house x := by
  rw [house_eq_sup']
  have := Finset.le_sup' (f := fun φ : F →+* ℂ => ‖φ x‖₊) (Finset.mem_univ φ)
  exact_mod_cast this

lemma traceLeFinrank (x : F) : |((Algebra.trace ℚ F x : ℚ) : ℝ)| ≤ finrank ℚ F * house x := by
  have h := trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ) (x := x)
  have h1 : |((Algebra.trace ℚ F x : ℚ) : ℝ)| = ‖((Algebra.trace ℚ F x : ℚ) : ℂ)‖ := by
    rw [Complex.norm_ratCast]
  rw [h1, show ((Algebra.trace ℚ F x : ℚ) : ℂ) = algebraMap ℚ ℂ (Algebra.trace ℚ F x) from rfl, h]
  calc ‖∑ σ : F →ₐ[ℚ] ℂ, σ x‖ ≤ ∑ σ : F →ₐ[ℚ] ℂ, ‖σ x‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : F →ₐ[ℚ] ℂ, house x := by
        gcongr with σ
        exact normLeHouse_6 σ.toRingHom x
    _ = finrank ℚ F * house x := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card ℚ F ℂ, nsmul_eq_mul]

lemma houseBound_6 (q : ℚ) : house (q : F) ≤ |(q : ℝ)| := by
  rw [house_eq_sup']
  have : (Finset.univ.sup' Finset.univ_nonempty fun φ : F →+* ℂ => ‖φ (q : F)‖₊) ≤ ‖(q : ℂ)‖₊ := by
    apply Finset.sup'_le
    intro φ _
    rw [map_ratCast]
  have h2 : ((‖(q : ℂ)‖₊ : NNReal) : ℝ) = |(q : ℝ)| := by
    rw [coe_nnnorm, Complex.norm_ratCast]
  rw [← h2]
  exact_mod_cast this

lemma linearMapEqFinBasis (x : F) : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ σ : F →ₐ[ℚ] ℂ, σ x := by
  rw [← trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ)]
  rfl

open Classical in
lemma sumIdentity_113 (b b' : Fin (finrank ℚ F) → F)
    (h : ∀ i j, Algebra.trace ℚ F (b' i * b j) = if i = j then 1 else 0) (σ τ : F →ₐ[ℚ] ℂ) :
    ∑ i, τ (b' i) * σ (b i) = if τ = σ then 1 else 0 := by
  let M : Matrix (Fin (finrank ℚ F)) (F →ₐ[ℚ] ℂ) ℂ := Matrix.of fun i σ => σ (b' i)
  let N : Matrix (F →ₐ[ℚ] ℂ) (Fin (finrank ℚ F)) ℂ := Matrix.of fun σ j => σ (b j)
  have hMN : M * N = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [M, N, Matrix.of_apply]
    have := linearMapEqFinBasis (F := F) (b' i * b j)
    simp only [map_mul] at this
    rw [← this, h i j]
    split_ifs <;> simp
  have e : Fin (finrank ℚ F) ≃ (F →ₐ[ℚ] ℂ) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, AlgHom.card ℚ F ℂ])
  have hNM : N * M = 1 := (Matrix.mul_eq_one_comm_of_equiv e).1 hMN
  have := congrFun (congrFun hNM σ) τ
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simp only [M, N, Matrix.of_apply] at this
  rw [show (∑ i, τ (b' i) * σ (b i)) = ∑ i, σ (b i) * τ (b' i) from
    Finset.sum_congr rfl fun i _ => mul_comm _ _, this]
  by_cases hστ : σ = τ
  · subst hστ; simp
  · simp [hστ, Ne.symm hστ]

lemma valueNonneg_48 : 0 ≤ cfInProof F := by
  unfold cfInProof
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  have h := NumberField.discr_ne_zero F
  have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs h
  have : (1 : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := by exact_mod_cast this
  simpa [Int.cast_abs] using this

lemma valueNonneg_71 : 0 ≤ logInProof_4 F := by
  unfold logInProof_4 finrankExp
  have h0 := valueNonneg_48 (F := F)
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (cfInProof F) := Real.one_le_exp h0
  have : (1 : ℝ) ≤ 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (cfInProof F)) := by
    have : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    nlinarith
  have := Real.log_nonneg this
  linarith

lemma logNonneg_12 : 0 ≤ Real.log (expLog F) := by
  unfold expLog
  rw [Real.log_exp]
  positivity

lemma indicatorIdentityBound : 2 ≤ indicatorIdentity_2 F := by
  unfold indicatorIdentity_2; omega

lemma finrankLeExp : (finrank ℚ F : ℝ) ≤ Real.exp (indicatorIdentity_2 F) := by
  have h1 : finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ Nat.clog 2 (finrank ℚ F) ≤ 2 ^ indicatorIdentity_2 F :=
    Nat.pow_le_pow_right (by norm_num) (by unfold indicatorIdentity_2; omega)
  have h3 : (finrank ℚ F : ℝ) ≤ (2 : ℝ) ^ indicatorIdentity_2 F := by exact_mod_cast h1.trans h2
  have h4 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  calc (finrank ℚ F : ℝ) ≤ (2 : ℝ) ^ indicatorIdentity_2 F := h3
    _ ≤ Real.exp 1 ^ indicatorIdentity_2 F := pow_le_pow_left₀ (by norm_num) h4 _
    _ = Real.exp (indicatorIdentity_2 F) := by rw [← Real.exp_nat_mul, mul_one]
end Trace

end Arithmetic.AllDegreesForm.TraceMulEqOneCommOfEquivTheory
