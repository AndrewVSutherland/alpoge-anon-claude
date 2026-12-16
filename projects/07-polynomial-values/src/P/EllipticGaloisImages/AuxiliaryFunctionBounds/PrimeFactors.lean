module
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.PrimeNotMemNorm
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.IsMaximalMembership
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.IdealEqL
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.RingOfIntegersPos
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.SqrtNumberField

@[expose] public section

open scoped NumberField IntermediateField

open Module NumberField

variable {K : Type*} [Field K] [NumberField K]

noncomputable def primeFactorsInProof_4 (d : ℕ) (S₀ B : ℝ) : ℕ := ⌈1000 * d * S₀ ^ 2 + 2 * B⌉₊

noncomputable def primeFactorsInProof_2 (d : ℕ) (S₀ B : ℝ) : ℕ := (3 * primeFactorsInProof_4 d S₀ B) ^ d

theorem primeEqSub_2 (θ : 𝓞 K) {B : ℝ} (houseInProof_12 : house (θ : K) ≤ B)
    {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime)
    (hexpImpl : ∀ l, l.Prime → l ∣ RingOfIntegers.exponent θ → l ∈ S) {S₀ : ℝ} (hCardIdentity_4 : 1 ≤ S₀)
    (hsum : ∑ l ∈ S, Real.log l ≤ S₀) :
    ∃ l : ℕ, l.Prime ∧ l ∉ S ∧ l ≤ primeFactorsInProof_2 (finrank ℚ K) S₀ B ∧
      ∃ q : Ideal (𝓞 K), q.IsMaximal ∧ (l : 𝓞 K) ∈ q ∧ Ideal.absNorm q = l ∧
        ∃ n : ℤ, (n : 𝓞 K) - θ ∈ q := by
  classical
  set d := finrank ℚ K with hd
  set N := primeFactorsInProof_4 d S₀ B with hXIdentity_2
  have hceil : 1000 * (d : ℝ) * S₀ ^ 2 + 2 * B ≤ N := Nat.le_ceil _
  have hB0 : 0 ≤ B := (house_nonneg _).trans houseInProof_12
  have hd1Impl : (1 : ℝ) ≤ d := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ K)
  have hdSImpl : (1 : ℝ) ≤ d * S₀ ^ 2 := by nlinarith
  have h1 : 2 * B ≤ (N : ℝ) := by nlinarith
  have h2 : 1000 * (d : ℝ) * S₀ ^ 2 ≤ N := by linarith
  have inlInr : (0 : ℝ) < N := by nlinarith
  obtain ⟨n, hn, l, hl, hLogBound_44, hdvd⟩ := primeNotMemNorm θ houseInProof_12 hS hCardIdentity_4 hsum h1 h2
  have hb := finrankLeNorm_3 θ houseInProof_12 h1 hn
  have habs : ((Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs : ℝ) =
      |(Algebra.norm ℤ ((n : 𝓞 K) - θ) : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hpos : 0 < (Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs := by
    have : (0 : ℝ) < ((Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs : ℝ) := by
      rw [habs]
      exact lt_of_lt_of_le (by positivity) hb.1
    exact_mod_cast this
  have hle : (Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs ≤ (3 * N) ^ d := by
    have : ((Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs : ℝ) ≤ ((3 * N : ℕ) : ℝ) ^ d := by
      rw [habs]
      push_cast
      exact hb.2
    exact_mod_cast this
  obtain ⟨q, hq, hlq, hxq⟩ := isMaximalMembership hl hdvd
  have hRingOfIntegersIdentity : ¬ l ∣ RingOfIntegers.exponent θ := fun h => hLogBound_44 (hexpImpl l hl h)
  exact ⟨l, hl, hLogBound_44, (Nat.le_of_dvd hpos hdvd).trans hle, q, hq, hlq,
    idealEqL θ hl hlq hRingOfIntegersIdentity hxq, n, hxq⟩

theorem primeEqSub (θ : 𝓞 K) (hθ : ℚ⟮(θ : K)⟯ = ⊤) {B : ℝ} (hB : 1 ≤ B)
    (houseInProof_12 : house (θ : K) ≤ B) {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime) {S₀ : ℝ} (hCardIdentity_4 : 1 ≤ S₀)
    (hsum : ∑ l ∈ S, Real.log l ≤ S₀) :
    ∃ l : ℕ, l.Prime ∧ l ∉ S ∧ ¬ l ∣ RingOfIntegers.exponent θ ∧
      l ≤ primeFactorsInProof_2 (finrank ℚ K) (S₀ + finrank ℚ K ^ 2 * Real.log (2 * B)) B ∧
      ∃ q : Ideal (𝓞 K), q.IsMaximal ∧ (l : 𝓞 K) ∈ q ∧ Ideal.absNorm q = l ∧
        ∃ n : ℤ, (n : 𝓞 K) - θ ∈ q := by
  classical
  set d := finrank ℚ K with hd
  set m := RingOfIntegers.exponent θ with hm
  obtain ⟨hm0, hLogBound_54⟩ := ringOfIntegersPos θ hθ hB houseInProof_12
  set S' := S ∪ m.primeFactors with vecMulVecInProof_3
  have hS' : ∀ l ∈ S', l.Prime := by
    intro l hl
    rcases Finset.mem_union.mp hl with h | h
    · exact hS l h
    · exact Nat.prime_of_mem_primeFactors h
  have hexpImpl : ∀ l, l.Prime → l ∣ m → l ∈ S' := fun l hl h =>
    Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hl, h, hm0.ne'⟩)
  have hfac : ∑ p ∈ m.primeFactors, Real.log p ≤ Real.log m := by
    have hprodImpl : ∑ p ∈ m.primeFactors, Real.log p =
        Real.log ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [hprodImpl]
    have hpp : 0 < ∏ p ∈ m.primeFactors, p :=
      Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    exact Real.log_le_log (by exact_mod_cast hpp)
      (by exact_mod_cast Nat.le_of_dvd hm0 (Nat.prod_primeFactors_dvd m))
  have hsum' : ∑ l ∈ S', Real.log l ≤ S₀ + d ^ 2 * Real.log (2 * B) := by
    have hui := Finset.sum_union_inter (s₁ := S) (s₂ := m.primeFactors)
      (f := fun l : ℕ => Real.log l)
    have hinterImpl : 0 ≤ ∑ l ∈ S ∩ m.primeFactors, Real.log (l : ℝ) :=
      Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg l
    linarith
  have hLogEqBy_251 : 1 ≤ S₀ + d ^ 2 * Real.log (2 * B) := by
    have : 0 ≤ Real.log (2 * B) := Real.log_nonneg (by linarith)
    have : (0 : ℝ) ≤ d ^ 2 * Real.log (2 * B) := by positivity
    linarith
  obtain ⟨l, hl, hLogHeightEqBy_4, hlb, hrestImpl⟩ :=
    primeEqSub_2 θ houseInProof_12 hS' hexpImpl hLogEqBy_251 hsum'
  refine ⟨l, hl, fun h => hLogHeightEqBy_4 (Finset.mem_union_left _ h), fun h => hLogHeightEqBy_4 (hexpImpl l hl h), hlb, hrestImpl⟩

theorem houseIdentity_8 {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime) {S₀ : ℝ}
    (hCardIdentity_4 : 1 ≤ S₀) (hsum : ∑ l ∈ S, Real.log l ≤ S₀) :
    ∃ θ : 𝓞 K, ℚ⟮(θ : K)⟯ = ⊤ ∧ house (θ : K) ≤ sqrtNumberField (discr K).natAbs ∧
      ∃ l : ℕ, l.Prime ∧ l ∉ S ∧ ¬ l ∣ RingOfIntegers.exponent θ ∧
        l ≤ primeFactorsInProof_2 (finrank ℚ K)
          (S₀ + finrank ℚ K ^ 2 * Real.log (2 * sqrtNumberField (discr K).natAbs))
          (sqrtNumberField (discr K).natAbs) ∧
        ∃ q : Ideal (𝓞 K), q.IsMaximal ∧ (l : 𝓞 K) ∈ q ∧ Ideal.absNorm q = l ∧
          ∃ n : ℤ, (n : 𝓞 K) - θ ∈ q := by
  obtain ⟨θ, hθ, houseInProof_12⟩ := houseIdentity_7 (K := K)
  have hB : 1 ≤ sqrtNumberField (discr K).natAbs := by
    rw [sqrtNumberField, Real.one_le_sqrt]
    nlinarith [sq_nonneg (NumberField.hermiteTheorem.boundOfDiscBdd (discr K).natAbs : ℝ)]
  exact ⟨θ, hθ, houseInProof_12, primeEqSub θ hθ hB houseInProof_12 hS hCardIdentity_4 hsum⟩
