module

public import P.ArtinLFunctions.ArtinHolomorphy.Coeff
public import P.ArtinLFunctions.ArtinLSeriesFactorization.Prime
public import P.ArtinLFunctions.ArtinLSeriesFactorization.LogAbsNorm

@[expose] public section

namespace ArtinLSeries.ExpTsumPrimesLogEqTsumNatCastMulTheory

open Ideal NumberField UniqueFactorizationMonoid

variable (K : Type*) [Field K] [NumberField K]

open scoped Classical in
noncomputable def idealIsPrime_8 (F : Ideal (𝓞 K) →* ℂ) (p : ℕ) : ℂ :=
  if h : ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, ZeroFreeHalfPlane.nthPrime K P.1 = p then
    F h.choose.1
  else 0

theorem idealIsPrimeEq (F : Ideal (𝓞 K) →* ℂ)
    (P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}) :
    idealIsPrime_8 K F (ZeroFreeHalfPlane.nthPrime K P.1) = F P.1 := by
  have h : ∃ Q : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
      ZeroFreeHalfPlane.nthPrime K Q.1 = ZeroFreeHalfPlane.nthPrime K P.1 := ⟨P, rfl⟩
  rw [idealIsPrime_8, dite_eq_left_of_eq_true (eq_true h), ZeroFreeHalfPlane.injectiveNthPrime K h.choose_spec]

theorem pIdentity_71 (F : Ideal (𝓞 K) →* ℂ) {p : ℕ}
    (h : idealIsPrime_8 K F p ≠ 0) :
    ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, ZeroFreeHalfPlane.nthPrime K P.1 = p := by
  by_contra hn
  exact h (by rw [idealIsPrime_8, dite_eq_right_of_eq_false (eq_false hn)])

noncomputable def toFunFactorization (F : Ideal (𝓞 K) →* ℂ) : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p k ↦ idealIsPrime_8 K F p ^ k
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [mul_eq_zero, hm, hn, or_self, ↓reduceIte, Nat.factorization_mul hm hn]
    exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _

theorem neZeroFactorizationEq (F : Ideal (𝓞 K) →* ℂ) {p : ℕ} (hp : p.Prime) :
    toFunFactorization K F p = idealIsPrime_8 K F p := by
  simp [toFunFactorization, hp.ne_zero, hp.factorization]

theorem convRhsAssociatedIffEqEq (F : Ideal (𝓞 K) →* ℂ) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    toFunFactorization K F (ZeroFreeHalfPlane.normalizedFactorsNthPrime K I) = F I := by
  conv_rhs =>
    rw [← associated_iff_eq.mp (prod_normalizedFactors (ZeroFreeHalfPlane.iNeZero K hI))]
  rw [ZeroFreeHalfPlane.normalizedFactorsNthPrime, map_multiset_prod, map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun P hP ↦ ?_
  have hp := prime_of_normalized_factor P hP
  have h0 : P ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact hp.ne_zero
  simp only [Function.comp_apply]
  rw [neZeroFactorizationEq K F (ZeroFreeHalfPlane.nthPrimePrime K P),
    idealIsPrimeEq K F ⟨P, Ideal.isPrime_of_prime hp, h0⟩]

theorem nIdentity_25 (F : Ideal (𝓞 K) →* ℂ) (n : ℕ) (hn : toFunFactorization K F n ≠ 0) :
    ∃ I : {I : Ideal (𝓞 K) // I ≠ ⊥}, ZeroFreeHalfPlane.normalizedFactorsNthPrime K I.1 = n := by
  induction n using Nat.recOnMul with
  | zero => exact absurd (map_zero _) hn
  | one => exact ⟨⟨⊤, top_ne_bot⟩, ZeroFreeHalfPlane.topEqOne_4 K⟩
  | prime p hp =>
    obtain ⟨P, hP⟩ := pIdentity_71 K F (neZeroFactorizationEq K F hp ▸ hn)
    exact ⟨⟨P.1, P.2.2⟩, (ZeroFreeHalfPlane.nthPrimeIdentity K P.2.1 P.2.2).trans hP⟩
  | mul a b ha hb =>
    rw [map_mul, mul_ne_zero_iff] at hn
    obtain ⟨I, hI⟩ := ha hn.1
    obtain ⟨J, hJImpl⟩ := hb hn.2
    refine ⟨⟨I.1 * J.1, fun h ↦ ?_⟩, ?_⟩
    · rcases Ideal.mul_eq_bot.mp h with h | h
      exacts [I.2 h, J.2 h]
    · rw [ZeroFreeHalfPlane.mulIdentity_850 K I.2 J.2, hI, hJImpl]

theorem valueEqZero_837 (F : Ideal (𝓞 K) →* ℂ) (n : ℕ)
    (hn : n ∉ Set.range fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ ZeroFreeHalfPlane.normalizedFactorsNthPrime K I.1) :
    toFunFactorization K F n = 0 := by
  by_contra h
  obtain ⟨I, hI⟩ := nIdentity_25 K F n h
  exact hn ⟨I, hI⟩

theorem summableInProof_14 (F : Ideal (𝓞 K) →* ℂ)
    (hF : Summable fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ ‖F I.1‖) :
    Summable fun n ↦ ‖toFunFactorization K F n‖ := by
  rw [← (ZeroFreeHalfPlane.injectiveNeBot K).summable_iff fun n hn ↦ by
    rw [valueEqZero_837 K F n hn, norm_zero]]
  refine hF.congr fun I ↦ ?_
  simp only [Function.comp_apply, convRhsAssociatedIffEqEq K F I.2]

theorem sumEqIdeal_2 (F : Ideal (𝓞 K) →* ℂ) :
    ∑' n, toFunFactorization K F n = ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, F I.1 := by
  rw [← (ZeroFreeHalfPlane.injectiveNeBot K).tsum_eq (f := fun n ↦ toFunFactorization K F n) fun n hn ↦ by
    by_contra h
    exact hn (valueEqZero_837 K F n h)]
  exact tsum_congr fun I ↦ convRhsAssociatedIffEqEq K F I.2

theorem primesEqIdeal (F : Ideal (𝓞 K) →* ℂ) :
    ∑' p : Nat.Primes, -Complex.log (1 - toFunFactorization K F p) =
      ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, -Complex.log (1 - F P.1) := by
  have hg : Function.Injective fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      (⟨ZeroFreeHalfPlane.nthPrime K P.1, ZeroFreeHalfPlane.nthPrimePrime K P.1⟩ : Nat.Primes) := fun P Q h ↦
    Subtype.ext (ZeroFreeHalfPlane.injectiveNthPrime K (congrArg Subtype.val h))
  refine Eq.trans (hg.tsum_eq (f := fun p : Nat.Primes ↦ -Complex.log (1 - toFunFactorization K F p))
    fun p hp ↦ ?_).symm ?_
  rotate_left
  · refine tsum_congr fun P ↦ ?_
    simp only
    rw [neZeroFactorizationEq K F (ZeroFreeHalfPlane.nthPrimePrime K P.1), idealIsPrimeEq]
  · have h1 : idealIsPrime_8 K F p ≠ 0 := by
      intro h
      apply hp
      simp only
      rw [neZeroFactorizationEq K F p.2, h, sub_zero, Complex.log_one, neg_zero]
    obtain ⟨P, hP⟩ := pIdentity_71 K F h1
    exact ⟨P, Subtype.ext hP⟩

theorem expEqIdeal (F : Ideal (𝓞 K) →* ℂ)
    (hF : Summable fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ ‖F I.1‖) :
    Complex.exp (∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, -Complex.log (1 - F P.1)) =
      ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, F I.1 := by
  rw [← primesEqIdeal K F,
    EulerProduct.exp_tsum_primes_log_eq_tsum (summableInProof_14 K F hF), sumEqIdeal_2 K F]

variable {K}

noncomputable def idealInProof_37 (c : NumberFieldToFunIdealModulusData K) (s : ℂ) : Ideal (𝓞 K) →* ℂ where
  toFun I := c.toFun I * (absNorm I : ℂ) ^ (-s)
  map_one' := by
    change c.toFun 1 * ((absNorm (1 : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) = 1
    rw [map_one, Nat.cast_one, Complex.one_cpow, mul_one, Ideal.one_eq_top, c.map_top]
  map_mul' I J := by
    change c.toFun (I * J) * ((absNorm (I * J) : ℕ) : ℂ) ^ (-s) =
      c.toFun I * (absNorm I : ℂ) ^ (-s) * (c.toFun J * (absNorm J : ℂ) ^ (-s))
    rw [c.map_mul, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring

theorem idealEqToFun (c : NumberFieldToFunIdealModulusData K) (s : ℂ) (I : Ideal (𝓞 K)) :
    idealInProof_37 c s I = c.toFun I * (absNorm I : ℂ) ^ (-s) := rfl

theorem idealLeAbsNorm (c : NumberFieldToFunIdealModulusData K) (s : ℂ) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ‖idealInProof_37 c s I‖ ≤ (absNorm I : ℝ) ^ (-s.re) := by
  rw [idealEqToFun, norm_mul,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero fun h ↦ hI (absNorm_eq_zero_iff.mp h)),
    Complex.neg_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (c.norm_le_one I)

theorem idealLtOne (c : NumberFieldToFunIdealModulusData K) {s : ℂ} (hs : 1 < s.re) {P : Ideal (𝓞 K)}
    (hP : P.IsPrime) (h0 : P ≠ ⊥) : ‖idealInProof_37 c s P‖ < 1 := by
  refine (idealLeAbsNorm c s h0).trans_lt ?_
  have h2 := ZeroFreeHalfPlane.idealBound_3 K hP h0
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < absNorm P))
    (by linarith)

theorem summableNeIdeal (c : NumberFieldToFunIdealModulusData K) {s : ℂ} (hs : 1 < s.re) :
    Summable fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ ‖idealInProof_37 c s I.1‖ :=
  (ZeroFreeHalfPlane.summableGtIdeal K hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun I ↦ idealLeAbsNorm c s I.2

theorem coeffEqIdeal_2 (c : NumberFieldToFunIdealModulusData K) {n : ℕ} (hn : n ≠ 0) :
    c.coeff n =
      ∑' y : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = n}, c.toFun y.1.1 := by
  let e : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = n} ≃
      {I : Ideal (𝓞 K) // absNorm I = n} :=
    { toFun := fun I ↦ ⟨I.1.1, I.2⟩
      invFun := fun I ↦ ⟨⟨I.1, ZeroFreeHalfPlane.iNeBot K I.2 hn⟩, I.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine Eq.trans ?_ (e.tsum_eq fun I : {I : Ideal (𝓞 K) // absNorm I = n} ↦ c.toFun I.1).symm
  rw [tsum_eq_finsum (Set.toFinite _), NumberFieldToFunIdealModulusData.coeff]
  exact (finsum_subtype_eq_finsum_cond (f := c.toFun) fun I ↦ absNorm I = n).symm

theorem idealIdentity_32 (c : NumberFieldToFunIdealModulusData K) {s : ℂ} (hs : 1 < s.re) :
    c.lSeriesCoeff s = ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, idealInProof_37 c s I.1 := by
  have hsum := (summableNeIdeal c hs).of_norm
  have h1 := ((Equiv.sigmaFiberEquiv fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦
    absNorm I.1).hasSum_iff.mpr hsum.hasSum).sigma fun n ↦ (Summable.of_finite).hasSum
  rw [← h1.tsum_eq, NumberFieldToFunIdealModulusData.lSeriesCoeff, LSeries]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hc : ∀ y : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = n},
      idealInProof_37 c s ((Equiv.sigmaFiberEquiv fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦
        absNorm I.1) ⟨n, y⟩).1 = c.toFun y.1.1 * (n : ℂ) ^ (-s) := fun y ↦ by
    simp [Equiv.sigmaFiberEquiv, idealEqToFun, y.2]
  simp only [Function.comp_def]
  simp_rw [hc]
  rw [tsum_mul_right, LSeries.term_def, if_neg hn, coeffEqIdeal_2 c hn, Complex.cpow_neg,
    div_eq_mul_inv]

theorem expIdentity_83 (c : NumberFieldToFunIdealModulusData K) {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
      -Complex.log (1 - idealInProof_37 c s P.1)) = c.lSeriesCoeff s := by
  rw [expEqIdeal K (idealInProof_37 c s) (summableNeIdeal c hs), idealIdentity_32 c hs]

theorem hasSumLog {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j : ℕ ↦ z ^ (j + 1) / ((j : ℂ) + 1)) (-Complex.log (1 - z)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log hz)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero, div_zero,
    sub_zero] at h
  convert h using 2 with j
  push_cast
  rfl

end ArtinLSeries.ExpTsumPrimesLogEqTsumNatCastMulTheory
