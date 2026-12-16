module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.DedekindZetaEqIdeal
public import Mathlib.NumberTheory.EulerProduct.ExpLog
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

@[expose] public section

namespace ZeroFreeHalfPlane

open Filter Ideal NumberField UniqueFactorizationMonoid

variable (K : Type*) [Field K] [NumberField K]

theorem countableInProof_24 : Countable (𝓞 K) :=
  (Module.Free.chooseBasis ℤ (𝓞 K)).equivFun.toEquiv.injective.countable

theorem countableIdeal : Countable (Ideal (𝓞 K)) := by
  have := countableInProof_24 K
  refine Function.Surjective.countable
    (f := fun s : Finset (𝓞 K) ↦ Ideal.span (s : Set (𝓞 K))) fun I ↦ ?_
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  exact ⟨s, hs⟩

noncomputable def idealInProof_55 : Ideal (𝓞 K) → ℕ :=
  (@exists_injective_nat _ (countableIdeal K)).choose

theorem injectiveIdeal_2 : Function.Injective (idealInProof_55 K) :=
  (@exists_injective_nat _ (countableIdeal K)).choose_spec

noncomputable def nthPrime (I : Ideal (𝓞 K)) : ℕ :=
  Nat.nth Nat.Prime (idealInProof_55 K I)

theorem injectiveNthPrime : Function.Injective (nthPrime K) :=
  (Nat.nth_injective Nat.infinite_setOfPred_prime).comp (injectiveIdeal_2 K)

theorem nthPrimePrime (I : Ideal (𝓞 K)) : (nthPrime K I).Prime :=
  Nat.prime_nth_prime _

noncomputable def normalizedFactorsNthPrime (I : Ideal (𝓞 K)) : ℕ :=
  ((normalizedFactors I).map (nthPrime K)).prod

omit [NumberField K] in
theorem iNeZero {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : I ≠ 0 := by
  rwa [Ideal.zero_eq_bot]

theorem mulIdentity_850 {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJImpl : J ≠ ⊥) :
    normalizedFactorsNthPrime K (I * J) = normalizedFactorsNthPrime K I * normalizedFactorsNthPrime K J := by
  simp [normalizedFactorsNthPrime, normalizedFactors_mul (iNeZero K hI) (iNeZero K hJImpl)]

theorem nthPrimeIdentity {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    normalizedFactorsNthPrime K P = nthPrime K P := by
  simp [normalizedFactorsNthPrime, normalizedFactors_irreducible (Ideal.prime_of_isPrime h0 hP).irreducible]

theorem topEqOne_4 : normalizedFactorsNthPrime K ⊤ = 1 := by
  simp [normalizedFactorsNthPrime, ← Ideal.one_eq_top, normalizedFactors_one]

theorem normalizedFactorsIdentity_2 (I : Ideal (𝓞 K)) :
    normalizedFactors (normalizedFactorsNthPrime K I) = (normalizedFactors I).map (nthPrime K) :=
  normalizedFactors_prod_of_prime fun p hp ↦ by
    obtain ⟨P, -, rfl⟩ := Multiset.mem_map.1 hp
    exact (nthPrimePrime K P).prime

theorem injectiveNeBot : Function.Injective
    (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ normalizedFactorsNthPrime K I.1) := by
  intro I J h
  have h1 := congrArg normalizedFactors h
  simp only [normalizedFactorsIdentity_2] at h1
  have h2 := Multiset.map_injective (injectiveNthPrime K) h1
  refine Subtype.ext ?_
  rw [← associated_iff_eq.mp (prod_normalizedFactors (iNeZero K I.2)),
    ← associated_iff_eq.mp (prod_normalizedFactors (iNeZero K J.2)), h2]

open scoped Classical in
noncomputable def idealIsPrime_10 (w : ℂ) (p : ℕ) : ℂ :=
  if h : ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, nthPrime K P.1 = p then
    (absNorm h.choose.1 : ℂ) ^ (-w)
  else 0

theorem nthPrimeEqAbsNorm (w : ℂ) (P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}) :
    idealIsPrime_10 K w (nthPrime K P.1) = (absNorm P.1 : ℂ) ^ (-w) := by
  have h : ∃ Q : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, nthPrime K Q.1 = nthPrime K P.1 :=
    ⟨P, rfl⟩
  rw [idealIsPrime_10, dite_eq_left_of_eq_true (eq_true h), injectiveNthPrime K h.choose_spec]

theorem nthPrimeEqP {w : ℂ} {p : ℕ} (h : idealIsPrime_10 K w p ≠ 0) :
    ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, nthPrime K P.1 = p := by
  by_contra hn
  exact h (by rw [idealIsPrime_10, dite_eq_right_of_eq_false (eq_false hn)])

noncomputable def toFunFactorization_2 (w : ℂ) : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p k ↦ idealIsPrime_10 K w p ^ k
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [mul_eq_zero, hm, hn, or_self, ↓reduceIte, Nat.factorization_mul hm hn]
    exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _

theorem neZeroFactorizationEq_2 (w : ℂ) {p : ℕ} (hp : p.Prime) :
    toFunFactorization_2 K w p = idealIsPrime_10 K w p := by
  simp [toFunFactorization_2, hp.ne_zero, hp.factorization]

noncomputable def primeInProof_4 (w : ℂ) : Ideal (𝓞 K) →* ℂ where
  toFun I := (absNorm I : ℂ) ^ (-w)
  map_one' := by simp
  map_mul' I J := by simp [map_mul, Complex.natCast_mul_natCast_cpow]

theorem absNormIdentity_2 (w : ℂ) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    toFunFactorization_2 K w (normalizedFactorsNthPrime K I) = (absNorm I : ℂ) ^ (-w) := by
  have h1 : (absNorm I : ℂ) ^ (-w) = primeInProof_4 K w I := rfl
  conv_rhs => rw [h1, ← associated_iff_eq.mp (prod_normalizedFactors (iNeZero K hI))]
  rw [normalizedFactorsNthPrime, map_multiset_prod, map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun P hP ↦ ?_
  have hp := prime_of_normalized_factor P hP
  have h0 : P ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact hp.ne_zero
  simp only [Function.comp_apply]
  rw [neZeroFactorizationEq_2 K w (nthPrimePrime K P),
    nthPrimeEqAbsNorm K w ⟨P, Ideal.isPrime_of_prime hp, h0⟩]
  rfl

theorem nIdentity_25 (w : ℂ) (n : ℕ) (hn : toFunFactorization_2 K w n ≠ 0) :
    ∃ I : {I : Ideal (𝓞 K) // I ≠ ⊥}, normalizedFactorsNthPrime K I.1 = n := by
  induction n using Nat.recOnMul with
  | zero => exact absurd (map_zero _) hn
  | one => exact ⟨⟨⊤, top_ne_bot⟩, topEqOne_4 K⟩
  | prime p hp =>
    obtain ⟨P, hP⟩ := nthPrimeEqP K (neZeroFactorizationEq_2 K w hp ▸ hn)
    exact ⟨⟨P.1, P.2.2⟩, (nthPrimeIdentity K P.2.1 P.2.2).trans hP⟩
  | mul a b ha hb =>
    rw [map_mul, mul_ne_zero_iff] at hn
    obtain ⟨I, hI⟩ := ha hn.1
    obtain ⟨J, hJImpl⟩ := hb hn.2
    refine ⟨⟨I.1 * J.1, fun h ↦ ?_⟩, ?_⟩
    · rcases Ideal.mul_eq_bot.mp h with h | h
      exacts [I.2 h, J.2 h]
    · rw [mulIdentity_850 K I.2 J.2, hI, hJImpl]

theorem valueEqZero_1092 (w : ℂ) (n : ℕ)
    (hn : n ∉ Set.range fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ normalizedFactorsNthPrime K I.1) :
    toFunFactorization_2 K w n = 0 := by
  by_contra h
  obtain ⟨I, hI⟩ := nIdentity_25 K w n h
  exact hn ⟨I, hI⟩

theorem summableInProof_9 {w : ℂ} (hw : 1 < w.re) :
    Summable fun n ↦ ‖toFunFactorization_2 K w n‖ := by
  rw [← (injectiveNeBot K).summable_iff fun n hn ↦ by
    rw [valueEqZero_1092 K w n hn, norm_zero]]
  refine (summableGtIdeal K hw).congr fun I ↦ ?_
  simp only [Function.comp_apply, absNormIdentity_2 K w I.2]
  rw [Complex.norm_natCast_cpow_of_pos (fractionalIdealPos K I), Complex.neg_re]

theorem sumEqIdeal (w : ℂ) :
    ∑' n, toFunFactorization_2 K w n = ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, (absNorm I.1 : ℂ) ^ (-w) := by
  rw [← (injectiveNeBot K).tsum_eq (f := fun n ↦ toFunFactorization_2 K w n) fun n hn ↦ by
    by_contra h
    exact hn (valueEqZero_1092 K w n h)]
  exact tsum_congr fun I ↦ absNormIdentity_2 K w I.2

theorem primesEqIdeal_2 (w : ℂ) :
    ∑' p : Nat.Primes, -Complex.log (1 - toFunFactorization_2 K w p) =
      ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
        -Complex.log (1 - (absNorm P.1 : ℂ) ^ (-w)) := by
  have hg : Function.Injective fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      (⟨nthPrime K P.1, nthPrimePrime K P.1⟩ : Nat.Primes) := fun P Q h ↦
    Subtype.ext (injectiveNthPrime K (congrArg Subtype.val h))
  refine Eq.trans (hg.tsum_eq (f := fun p : Nat.Primes ↦ -Complex.log (1 - toFunFactorization_2 K w p))
    fun p hp ↦ ?_).symm ?_
  rotate_left
  · refine tsum_congr fun P ↦ ?_
    simp only
    rw [neZeroFactorizationEq_2 K w (nthPrimePrime K P.1), nthPrimeEqAbsNorm]
  · have h1 : idealIsPrime_10 K w p ≠ 0 := by
      intro h
      apply hp
      simp only
      rw [neZeroFactorizationEq_2 K w p.2, h, sub_zero, Complex.log_one, neg_zero]
    obtain ⟨P, hP⟩ := nthPrimeEqP K h1
    exact ⟨P, Subtype.ext hP⟩

theorem expEqDedekindZeta_2 {w : ℂ} (hw : 1 < w.re) :
    Complex.exp (∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
      -Complex.log (1 - (absNorm P.1 : ℂ) ^ (-w))) = dedekindZeta K w := by
  rw [← primesEqIdeal_2 K w,
    EulerProduct.exp_tsum_primes_log_eq_tsum (summableInProof_9 K hw), sumEqIdeal K w,
    dedekindZetaEqIdeal K hw]

end ZeroFreeHalfPlane
