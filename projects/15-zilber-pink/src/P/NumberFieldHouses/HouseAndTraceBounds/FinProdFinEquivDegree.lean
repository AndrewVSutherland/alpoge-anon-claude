import P.NumberFieldHouses.HouseAndTraceBounds.HouseDegree

noncomputable section
namespace Arithmetic.AllDegreesForm.ProdFinsetSumIndexSdiffEmptyTheory
open NumberField Module MvPolynomial Finset

variable {r k : ℕ}

abbrev blockSizeAddLeAdd (j : Fin (r * k)) : Fin r := (finProdFinEquiv.symm j).1

def finProdFinEquivInProof (J : Finset (Fin (r * k))) : Fin r →₀ ℕ := ∑ j ∈ J, Finsupp.single (blockSizeAddLeAdd j) 1

def univFilter_14 (μ : Fin r →₀ ℕ) : Finset (Fin (r * k)) :=
  univ.filter fun j => ((finProdFinEquiv.symm j).2 : ℕ) < μ (finProdFinEquiv.symm j).1

theorem filterIdentity_16 (J : Finset (Fin (r * k))) (i : Fin r) :
    finProdFinEquivInProof J i = (J.filter fun j => blockSizeAddLeAdd j = i).card := by
  simp [finProdFinEquivInProof, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]

theorem degreeEqCard (J : Finset (Fin (r * k))) : (finProdFinEquivInProof J).degree = J.card := by
  simp [finProdFinEquivInProof, map_sum]

theorem prodIdentity_38 {M : Type} [CommMonoid M] (J : Finset (Fin (r * k))) (f : Fin r → M) :
    (finProdFinEquivInProof J).prod (fun i n => f i ^ n) = ∏ j ∈ J, f (blockSizeAddLeAdd j) := by
  rw [finProdFinEquivInProof, ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Finsupp.prod_single_index]

theorem univFilter_13 {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    finProdFinEquivInProof (univFilter_14 (k := k) μ) = μ := by
  ext i
  rw [filterIdentity_16]
  have : ((univFilter_14 (k := k) μ).filter fun j => blockSizeAddLeAdd j = i) =
      (univ.filter fun t : Fin k => (t : ℕ) < μ i).map
        ⟨fun t => finProdFinEquiv (i, t), fun a b h => by simpa using h⟩ := by
    ext j
    simp only [univFilter_14, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(finProdFinEquiv.symm j).2, by rw [← h2]; exact h1, ?_⟩
      rw [← h2]
      exact finProdFinEquiv.apply_symm_apply j
    · rintro ⟨t, ht, rfl⟩
      change ((finProdFinEquiv.symm (finProdFinEquiv (i, t))).2 : ℕ) <
          μ (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 ∧
        (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 = i
      rw [Equiv.symm_apply_apply]
      exact ⟨ht, rfl⟩
  rw [this, card_map]
  have h := Fin.card_filter_val_lt (n := k) (m := μ i)
  have := hμ i
  rw [h]
  omega

theorem degreeIff_2 {m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ addSubmonoidIffCoeff r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [addSubmonoidIffCoeff, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true,
    Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact hn
  · intro h
    exact ⟨_, h, rfl⟩

theorem degreeIffMem {m : ℕ} (I : CardCarrier_2 m (r * k)) : finProdFinEquivInProof I.1 ∈ addSubmonoidIffCoeff r m := by
  rw [degreeIff_2, degreeEqCard]
  exact I.2

def DegreeCoeffCondition_2 {R : Type} [CommRing R] (d : ℕ) (p : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < d → p.coeff μ = 0

theorem DegreeCoeffCondition_2.mul {R : Type} [CommRing R] {a b : ℕ} {p q : MvPolynomial (Fin r) R}
    (hp : DegreeCoeffCondition_2 a p) (hq : DegreeCoeffCondition_2 b q) : DegreeCoeffCondition_2 (a + b) (p * q) := by
  classical
  intro μ hμ
  rw [coeff_mul]
  refine sum_eq_zero fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have h : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  by_cases h1 : x.1.degree < a
  · rw [hp _ h1, zero_mul]
  · rw [hq _ (by omega), mul_zero]

theorem absurdNotLtZero_5 {R : Type} [CommRing R] (p : MvPolynomial (Fin r) R) : DegreeCoeffCondition_2 0 p :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem finsuppDegreeEqZeroIff {R : Type} [CommRing R] {p : MvPolynomial (Fin r) R}
    (hp : constantCoeff p = 0) : DegreeCoeffCondition_2 1 p := by
  intro μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst this
  rwa [← constantCoeff_eq]

theorem succPowSucc_11 {R : Type} [CommRing R] {p : MvPolynomial (Fin r) R}
    (hp : DegreeCoeffCondition_2 1 p) (n : ℕ) : DegreeCoeffCondition_2 n (p ^ n) := by
  induction n with
  | zero => exact absurdNotLtZero_5 _
  | succ n ih => rw [pow_succ]; exact ih.mul hp

def aevalMonomial {R : Type} [CommRing R] (Φ : Fin r → MvPolynomial (Fin r) R)
    (μ ν : Fin r →₀ ℕ) : R :=
  (aeval Φ (monomial ν (1 : R))).coeff μ

theorem degreeAeval {R : Type} [CommRing R] {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) (ν : Fin r →₀ ℕ) :
    DegreeCoeffCondition_2 ν.degree (aeval Φ (monomial ν (1 : R))) := by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod, Finsupp.degree_apply]
  generalize ν.support = S
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty]
    exact absurdNotLtZero_5 _
  | insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (succPowSucc_11 (finsuppDegreeEqZeroIff (hΦ i)) _).mul ih

theorem aevalMonomialEqZero {R : Type} [CommRing R] {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {μ ν : Fin r →₀ ℕ} (h : μ.degree < ν.degree) :
    aevalMonomial Φ μ ν = 0 :=
  degreeAeval hΦ ν μ h

theorem monomialIdentity_15 {R : Type} [CommRing R] (ν : Fin r →₀ ℕ) (a : R) :
    monomial ν a = C a * monomial ν 1 := by
  rw [C_mul_monomial, mul_one]

theorem aevalEqAevalMonomial_2 {R : Type} [CommRing R] (Φ : Fin r → MvPolynomial (Fin r) R)
    (μ ν : Fin r →₀ ℕ) (a : R) :
    (aeval Φ (monomial ν a)).coeff μ = a * aevalMonomial Φ μ ν := by
  rw [monomialIdentity_15, map_mul, aeval_C, algebraMap_eq, coeff_C_mul, aevalMonomial]

theorem aevalEqCoeff_6 {R : Type} [CommRing R] {m : ℕ}
    {Φ : Fin r → MvPolynomial (Fin r) R} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    {T : MvPolynomial (Fin r) R} (hT : constantCoeff T = 0) {μ : Fin r →₀ ℕ}
    (hμ : μ.degree < m) :
    (aeval Φ T).coeff μ = ∑ ν ∈ addSubmonoidIffCoeff r m, T.coeff ν * aevalMonomial Φ μ ν := by
  classical
  conv_lhs => rw [← support_sum_monomial_coeff T]
  rw [map_sum, coeff_sum]
  simp_rw [aevalEqAevalMonomial_2]
  refine (sum_subset subset_union_left fun ν _ hν => ?_).trans
    (sum_subset subset_union_right fun ν _ hν => ?_).symm
  · rw [notMem_support_iff.1 hν, zero_mul]
  · rw [degreeIff_2, not_and_or, not_le, not_lt] at hν
    rcases hν with h | h
    · have : ν = 0 := (Finsupp.degree_eq_zero_iff ν).1 (by omega)
      rw [this, ← constantCoeff_eq, hT, zero_mul]
    · rw [aevalMonomialEqZero hΦ (by omega), mul_zero]

section ExpSymSubmoduleValuationSubringData
variable {F : Type} [Field F]

def mvPolynomialInProof_106 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) (I : Finset (Fin (r * k))) :
    𝓞 F :=
  ∑ J, (c J : 𝓞 F) * phaseInProof (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I J

def mvPolynomialInProof_114 (c : Finset (Fin (r * k)) → ℤ) : MvPolynomial (Fin r) ℤ :=
  ∑ J, monomial (finProdFinEquivInProof J) (c J)

theorem monomialEqPowerset (s : Fin r → 𝓞 F) (J : Finset (Fin (r * k))) (a : ℤ) :
    mvPolynomialInProof_25 s (monomial (finProdFinEquivInProof J) a) =
      ∑ I ∈ J.powerset, monomial (finProdFinEquivInProof I) ((a : 𝓞 F) * ∏ j ∈ J \ I, s (blockSizeAddLeAdd j)) := by
  rw [mvPolynomialInProof_25, aeval_monomial, prodIdentity_38]
  have haddImpl : ∀ j : Fin (r * k),
      (C (s (blockSizeAddLeAdd j)) + X (blockSizeAddLeAdd j) : MvPolynomial (Fin r) (𝓞 F)) =
        X (blockSizeAddLeAdd j) + C (s (blockSizeAddLeAdd j)) := fun _ => add_comm _ _
  simp only [haddImpl]
  rw [prod_add, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  have hX :
      ∏ j ∈ I, (X (blockSizeAddLeAdd j) : MvPolynomial (Fin r) (𝓞 F)) = monomial (finProdFinEquivInProof I) 1 := by
    rw [finProdFinEquivInProof, monomial_sum_one]
    rfl
  rw [hX, ← map_prod C, eq_intCast,
    ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F)) a, mul_comm (monomial _ _),
    ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]

theorem mvPolynomialEqMonomial (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    mvPolynomialInProof_25 s (mvPolynomialInProof_114 c) = ∑ I, monomial (finProdFinEquivInProof I) (mvPolynomialInProof_106 s c I) := by
  have h1 : mvPolynomialInProof_25 s (mvPolynomialInProof_114 c) = ∑ J, mvPolynomialInProof_25 s (monomial (finProdFinEquivInProof J) (c J)) :=
    map_sum (aeval _) _ _
  rw [h1]
  simp_rw [monomialEqPowerset, mvPolynomialInProof_106, map_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  have hpowImpl : J.powerset = univ.filter (· ⊆ J) := by
    ext
    simp
  rw [hpowImpl, sum_filter]
  refine sum_congr rfl fun I _ => ?_
  unfold phaseInProof
  split_ifs
  · rfl
  · simp

theorem valueEqAeval_2 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    valueImpl (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = aeval s (mvPolynomialInProof_114 c) := by
  rw [valueImpl, mvPolynomialInProof_114, map_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [aeval_monomial, prodIdentity_38, phaseInProof, ite_eq_left (empty_subset J), sdiff_empty, eq_intCast]

theorem aevalEqAevalMonomial {m : ℕ} (s : Fin r → 𝓞 F)
    {Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (c : Finset (Fin (r * k)) → ℤ)
    (hc : valueImpl (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = 0)
    {μ : Fin r →₀ ℕ} (hμ : μ.degree < m) :
    (aeval Φ (mvPolynomialInProof_25 s (mvPolynomialInProof_114 c))).coeff μ =
      ∑ I : CardCarrier_2 m (r * k), aevalMonomial Φ μ (finProdFinEquivInProof I.1) * mvPolynomialInProof_106 s c I.1 := by
  rw [mvPolynomialEqMonomial, map_sum, coeff_sum]
  simp_rw [aevalEqAevalMonomial_2, mul_comm (mvPolynomialInProof_106 s c _)]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun I : Finset (Fin (r * k)) => 1 ≤ I.card ∧ I.card < m), add_eq_left]
  refine sum_eq_zero fun I _ => ?_
  rcases not_and_or.1 I.2 with h | h
  · have hI : I.1 = ∅ := card_eq_zero.1 (by omega)
    rw [hI]
    have : mvPolynomialInProof_106 s c ∅ = 0 := hc
    rw [this, mul_zero]
  · rw [aevalMonomialEqZero hΦ (by rw [degreeEqCard]; omega), zero_mul]

end ExpSymSubmoduleValuationSubringData

end Arithmetic.AllDegreesForm.ProdFinsetSumIndexSdiffEmptyTheory
