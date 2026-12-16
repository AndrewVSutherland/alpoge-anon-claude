import P.EffectiveAbelianVarieties.EffectiveNumberFieldBounds.OneLeFinrank

namespace ComputableAlgebraicNumbers.PadicAlgClNormedFieldTheory

open NumberField IsDedekindDomain WithZero Module IntermediateField
open scoped nonZeroDivisors

local notation "AlgebraicNumbersImpl" => AlgebraicClosure ℚ
local notation "snocLast" => IntermediateField ℚ (AlgebraicClosure ℚ)

theorem classGroupEqIdeal {k : Type} [Field k] [NumberField k] (C : ClassGroup (𝓞 k)) {n b : ℕ} (hn : finrank ℚ k ≤ n)
    (hb : (discr k).natAbs ≤ b) :
    ∃ I : (Ideal (𝓞 k))⁰, ClassGroup.mk0 I = C ∧ Ideal.absNorm (I : Ideal (𝓞 k)) ≤ 2 ^ n * b := by
  obtain ⟨I, h1, h2⟩ := exists_ideal_in_class_of_norm_le C
  refine ⟨I, h1, ?_⟩
  have h3 : (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces k ≤ 2 ^ n := by
    have h4 : 4 / Real.pi ≤ 2 := by
      rw [div_le_iff₀ Real.pi_pos]; linarith [Real.two_le_pi]
    have h5 := InfinitePlace.card_add_two_mul_card_eq_rank k
    exact (pow_le_pow_left₀ (by positivity) h4 _).trans
      (pow_le_pow_right₀ one_le_two (by omega))
  have h4 : ((finrank ℚ k).factorial : ℝ) / (finrank ℚ k : ℝ) ^ (finrank ℚ k) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_le_pow _) (by positivity)
  have h5 : √|(discr k : ℝ)| ≤ b := by
    have h6Impl : (1 : ℝ) ≤ |(discr k : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero k)
    have h7 : |(discr k : ℝ)| ≤ b := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hb
    exact (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
  have h6Impl : (Ideal.absNorm (I : Ideal (𝓞 k)) : ℝ) ≤ 2 ^ n * (1 * b) := by
    refine h2.trans ?_
    gcongr
  exact_mod_cast (by simpa using h6Impl : (Ideal.absNorm (I : Ideal (𝓞 k)) : ℝ) ≤ 2 ^ n * b)

theorem finrankBound_40 (k : Type) [Field k] [NumberField k] :
    finrank ℚ (normalClosure ℚ k AlgebraicNumbersImpl) ≤ finrank ℚ k ^ finrank ℚ k := by
  classical
  have key : ∀ s : Finset (k →ₐ[ℚ] AlgebraicNumbersImpl),
      finrank ℚ (⨆ f ∈ s, f.fieldRange : snocLast) ≤ finrank ℚ k ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [show (⨆ f ∈ (∅ : Finset (k →ₐ[ℚ] AlgebraicNumbersImpl)), f.fieldRange : snocLast) = ⊥ by simp]
      simp
    | insert f s hf ih =>
      rw [Finset.iSup_insert, Finset.card_insert_of_notMem hf, pow_succ']
      refine (finrank_sup_le _ _).trans (Nat.mul_le_mul (le_of_eq ?_) ih)
      exact (AlgEquiv.ofInjectiveField f).toLinearEquiv.finrank_eq.symm
  have := key Finset.univ
  rw [Finset.card_univ, AlgHom.card] at this
  rwa [show normalClosure ℚ k AlgebraicNumbersImpl = ⨆ f ∈ (Finset.univ : Finset (k →ₐ[ℚ] AlgebraicNumbersImpl)), f.fieldRange by
    simp [normalClosure_def]]

theorem discrLePow_3 {k : Type} [Field k] [NumberField k] {n p : ℕ} [hp : Fact p.Prime]
    (hn : finrank ℚ k ≤ n) (hpn : p ≤ n) :
    p ^ (discr k).natAbs.factorization p ≤ (n ^ n * n) ^ (2 * (n ^ n) ^ 2) := by
  have : IsAlgClosure ℚ AlgebraicNumbersImpl := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgebraicNumbersImpl := IsAlgClosure.isGalois ℚ AlgebraicNumbersImpl
  let _ : Algebra k AlgebraicNumbersImpl := (IsAlgClosed.lift : k →ₐ[ℚ] AlgebraicNumbersImpl).toRingHom.toAlgebra
  have : IsScalarTower ℚ k AlgebraicNumbersImpl := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let L := normalClosure ℚ k AlgebraicNumbersImpl
  have : NumberField L := ⟨⟩
  have : Normal ℚ L := normalClosure.normal ℚ k AlgebraicNumbersImpl
  have : IsGalois ℚ L := ⟨⟩
  have h0 : 0 < n := finrank_pos.trans_le hn
  have h1 : finrank ℚ L ≤ n ^ n := (finrankBound_40 k).trans
    ((Nat.pow_le_pow_left hn _).trans (Nat.pow_le_pow_right h0 hn))
  have h2 : 0 < finrank ℚ L * p := Nat.mul_pos finrank_pos hp.out.pos
  have h3 := oneLeFinrank_2 (p := p) (K := L) (R := (finrank ℚ L * p : ℕ)) (by exact_mod_cast h2)
    oneLeFinrank_3
  obtain ⟨c, hc⟩ := discr_dvd_discr k L
  have h4 : ‖(discr L : PadicAlgCl p)‖ ≤ ‖((discr k).natAbs : PadicAlgCl p)‖ := by
    rw [hc, Int.cast_mul, norm_mul, norm_natAbs]
    exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)
  have h5 := padicAlgClEqOne_3 (p := p) (Int.natAbs_ne_zero.2 (discr_ne_zero k))
  have h6Impl : ((p ^ (discr k).natAbs.factorization p : ℕ) : ℝ) ≤
      ((finrank ℚ L * p : ℕ) : ℝ) ^ (2 * finrank ℚ L ^ 2) := by
    calc _ ≤ ((finrank ℚ L * p : ℕ) : ℝ) ^ (2 * finrank ℚ L ^ 2) *
          ‖((discr k).natAbs : PadicAlgCl p)‖ * (p ^ (discr k).natAbs.factorization p : ℕ) :=
          le_mul_of_one_le_left (by positivity) (h3.trans (by gcongr))
      _ = _ := by rw [mul_assoc, h5, mul_one]
  refine (Nat.cast_le (α := ℝ)).1 (h6Impl.trans ?_)
  norm_cast
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul h1 hpn) _).trans
    (Nat.pow_le_pow_right (by positivity) (by gcongr))

theorem discrLePow_5 {k : Type} [Field k] [NumberField k] {n : ℕ} (hn : finrank ℚ k ≤ n)
    (h1 : ∀ p ∈ (discr k).natAbs.primeFactors, p ≤ n) :
    (discr k).natAbs ≤ ((n ^ n * n) ^ (2 * (n ^ n) ^ 2)) ^ (n + 1) := by
  have h0 : 0 < n := finrank_pos.trans_le hn
  rw [← Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.2 (discr_ne_zero k)), Finsupp.prod,
    Nat.support_factorization]
  refine (Finset.prod_le_pow_card _ _ _ fun p hp => ?_).trans
    (Nat.pow_le_pow_right (by positivity) ?_)
  · have := Fact.mk (Nat.prime_of_mem_primeFactors hp)
    exact discrLePow_3 hn (h1 p hp)
  · rw [← Finset.card_range (n + 1)]
    exact Finset.card_le_card fun p hp => Finset.mem_range.2 (Nat.lt_succ_of_le (h1 p hp))

theorem discrDivisibility_7 {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (hu : PadicAlgClCondition_2 k p) :
    ¬ (p : ℤ) ∣ discr k := fun h => by
  have h2 := oneLeFinrank_2 le_rfl (oneLeNorm_3 hu)
  rw [one_pow, one_mul, ← norm_natAbs] at h2
  exact absurd (padicAlgClIff.2 (Int.natCast_dvd.1 h)) (not_lt.2 h2)

end ComputableAlgebraicNumbers.PadicAlgClNormedFieldTheory

namespace ComputableAlgebraicNumbers

open NumberField Module

theorem discrBound_6 : ∃ Φ, MvPolynomialValuationCondition Φ ∧ ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), finrank ℚ K ≤ n →
    (∀ p : ℕ, p.Prime → n < p → ¬ (p : ℤ) ∣ discr K) → (discr K).natAbs ≤ Φ n := by
  obtain ⟨Φ, a, b⟩ := existsRecMonotone (Φ := fun n => ((n ^ n * n) ^ (2 * (n ^ n) ^ 2)) ^ (n + 1)) (by fun_prop)
  refine ⟨Φ, a, fun K _ _ n d h => (PadicAlgClNormedFieldTheory.discrLePow_5 d fun p m => ?_).trans (b n n le_rfl)⟩
  by_contra o
  exact h p (Nat.prime_of_mem_primeFactors m) (not_le.1 o)
    (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors m))

theorem discrIff {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] :
    PadicAlgClCondition_2 K p ↔ ¬ (p : ℤ) ∣ discr K := ⟨PadicAlgClNormedFieldTheory.discrDivisibility_7, PadicAlgClNormedFieldTheory.asIdealIdeal⟩

theorem normLeOneInProof_18 {Ω : Type} [NormedField Ω] [IsUltrametricDist Ω] {z : Ω} {m : ℕ}
    (h : IsIntegral ℤ (m * z)) : ‖(m : Ω)‖ * ‖z‖ ≤ 1 := by
  rw [← norm_mul]
  exact PadicAlgClNormedFieldTheory.normLeOneInProof_2 h

end ComputableAlgebraicNumbers
