module
public import P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc

@[expose] public section

namespace Corollaries

open NumberField IsDedekindDomain Module Polynomial AbcStatement

def rangeCoeff {R : Type} [CommRing R] (n : ℕ) (f : R[X]) (x z : R) : R :=
  ∑ i ∈ Finset.range (n + 1), f.coeff i * x ^ i * z ^ (n - i)

noncomputable def rootSetNcard {R : Type} [CommRing R] (K : Type) [Field K] [Algebra R K]
    (n : ℕ) (f : R[X]) : ℕ :=
  (f.rootSet K).ncard + if f.natDegree < n then 1 else 0

def LogMaxCondition_2 : Prop :=
  ∃ c : ℝ, ∀ A B x y : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    ∀ H : ℝ, |(A : ℝ)| ≤ H → |(B : ℝ)| ≤ H →
      Real.log (max |(x : ℝ)| 1) ≤ c * Real.log (max H 2)

def NatDegreeCoeffCondition_6 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ c : ℝ, ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ rootSetNcard ℂ n f →
    ∀ (H : ℝ) (m x y : ℤ), (∀ i, |(f.coeff i : ℝ)| ≤ H) → m ≠ 0 → rangeCoeff n f x y = m →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤ c * Real.log (max (max H |(m : ℝ)|) 2)

def NatDegreePrimeCondition_2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ c : ℝ, ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ rootSetNcard ℂ n f →
    ∀ (H : ℝ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ m u x y : ℤ, (∀ i, |(f.coeff i : ℝ)| ≤ H) →
      m ≠ 0 → u ≠ 0 → (∀ p ∈ u.natAbs.primeFactors, p ∈ S) → IsCoprime x y →
      rangeCoeff n f x y = m * u →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
        c * (Real.log (max (max H |(m : ℝ)|) 2) + ∑ p ∈ S, Real.log p)

def RootSetNcardCondition : Prop :=
  ∀ f : ℤ[X], 2 ≤ (f.rootSet ℂ).ncard →
    ∃ c : ℕ, ∀ (x y : ℤ) (m : ℕ), 2 ≤ |y| → f.eval x = y ^ m → m ≤ c

def UniformCondition_11 : Prop := UniformImpl → LogMaxCondition_2

def UniformCondition_2 : Prop := UniformImpl → NatDegreeCoeffCondition_6

def UniformCondition_9 : Prop := UniformImpl → NatDegreePrimeCondition_2

def UniformCondition_10 : Prop := UniformImpl → RootSetNcardCondition

section Field

variable {F : Type} [Field F] [NumberField F]

noncomputable def logIdeal_2 (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F

def ValuationCondition_5 (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) : Prop :=
  ∀ v ∉ S, v.valuation F x ≤ 1

def ValuationCondition_11 (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) : Prop :=
  x ≠ 0 ∧ ∀ v ∉ S, v.valuation F x = 1

def ValuationCondition_10 (S : Finset (HeightOneSpectrum (𝓞 F))) (r : ℕ) (z : F) : Prop :=
  ∀ v ∉ S, ∃ w : F, w ≠ 0 ∧ v.valuation F (z / w ^ r) = 1

def ValuationCondition_40 (S : Finset (HeightOneSpectrum (𝓞 F))) (x y z : F) : Prop :=
  ∀ v ∉ S, v.valuation F x = 1 ∨ v.valuation F y = 1 ∨ v.valuation F z = 1

noncomputable def rangeNatDegree_4 (f : F[X]) : ℝ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), ht (f.coeff i)

end Field

def NumberFieldFinrankCondition_279 (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a b u v : F), a ≠ 0 → b ≠ 0 →
      ValuationCondition_11 S u → ValuationCondition_11 S v → a * u + b * v = 1 →
      ht u ≤ c * (1 + ht a + ht b + Real.log |(discr F : ℝ)| + logIdeal_2 S)

def CorollariesCondition_557 : Prop := ∀ d, ∃ c, NumberFieldFinrankCondition_279 d c

def RelativeInequalityAllDegreesAt_2 : Prop := RelativeInequalityAllDegreesAt 1 → CorollariesCondition_557

def NumberFieldFinrankCondition_109 (d k : ℕ) (M : Set ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], f.Monic → f.natDegree = k → Squarefree f → (∀ i, IsIntegral ℤ (f.coeff i)) →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) (x y : F), m ∈ M →
      ValuationCondition_5 S x → ValuationCondition_5 S y → y ^ m = f.eval x →
      ht x ≤ c * (1 + rangeNatDegree_4 f + Real.log |(discr F : ℝ)| + logIdeal_2 S)

def SuperellipticImpl : Prop :=
  (∀ d k, 2 ≤ k → ∃ c, NumberFieldFinrankCondition_109 d k {m | 3 ≤ m} c) ∧
    (∀ d k, 3 ≤ k → ∃ c, NumberFieldFinrankCondition_109 d k {2} c)

def UniformSuperellipticCondition : Prop := UniformImpl → SuperellipticImpl

def NumberFieldFinrankCondition_92 (d n : ℕ) (ε c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], f.natDegree ≤ n → 3 ≤ rootSetNcard (AlgebraicClosure F) n f →
      (∀ i, IsIntegral ℤ (f.coeff i)) →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (μ w x z : F), μ ≠ 0 → ValuationCondition_11 S w → z ≠ 0 →
      ValuationCondition_5 S x → ValuationCondition_5 S z → rangeCoeff n f x z = μ * w →
      ht (x / z) ≤ (1 + ε) * (logIdeal_2 S + ht μ) +
        c * (1 + rangeNatDegree_4 f + Real.log |(discr F : ℝ)|)

def CorollariesCondition_548 : Prop := ∀ d n : ℕ, ∀ ε : ℝ, 3 ≤ n → 0 < ε → ∃ c, NumberFieldFinrankCondition_92 d n ε c

def UniformCondition_7 : Prop := UniformImpl → CorollariesCondition_548

def NumberFieldFinrankCondition_226 (d : ℕ) (K : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a b c x y z : F) (p q r : ℕ),
      a ≠ 0 → b ≠ 0 → c ≠ 0 → x ≠ 0 → y ≠ 0 → z ≠ 0 → 0 < p → 0 < q → 0 < r →
      (1 : ℝ) / p + 1 / q + 1 / r < 1 →
      ValuationCondition_5 S x → ValuationCondition_5 S y → ValuationCondition_5 S z → ValuationCondition_40 S x y z →
      a * x ^ p + b * y ^ q = c * z ^ r →
      ht (a * x ^ p / (c * z ^ r)) ≤
        K * (1 + ht a + ht b + ht c + Real.log |(discr F : ℝ)| + logIdeal_2 S)

def CorollariesCondition_600 : Prop := ∀ d, ∃ K, NumberFieldFinrankCondition_226 d K

def RelativeInequalityAllDegreesAt_3 : Prop := RelativeInequalityAllDegreesAt (1 / 50) → CorollariesCondition_600

def NumberFieldHeightOneSpectrum_99 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (r : ℕ) (z : F),
    1 ≤ r → z ≠ 0 → ValuationCondition_10 S r z →
    ∃ k e : F, e ≠ 0 ∧ z = k * e ^ r ∧ IsIntegral ℤ k ∧
      ht k ≤ ((r : ℝ) - 1) * logIdeal_2 S + 2 * r * (1 + Real.log |(discr F : ℝ)|)

def NumberFieldIntermediateField_2 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (ρ : L),
    IntermediateField.adjoin F ({ρ} : Set L) = ⊤ →
    Real.log |(discr L : ℝ)| ≤ finrank F L * Real.log |(discr F : ℝ)| +
      2 * finrank ℚ F * (finrank F L : ℝ) ^ 2 * ((finrank ℚ F * finrank F L + 1) * ht ρ + 1)

def RelativeInequalityAtCondition_8 : Prop := ∀ (d : ℕ) (A : ℝ), RelativeInequalityAt d 1 A → NumberFieldFinrankCondition_279 d (|A| + 5)

def NumberFieldFinrankCondition_240 (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a e₁ e₂ e₃ x y : F), a ≠ 0 →
      IsIntegral ℤ e₁ → IsIntegral ℤ e₂ → IsIntegral ℤ e₃ → e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      ValuationCondition_5 S x → ValuationCondition_5 S y → y ^ 2 = a * ((x - e₁) * (x - e₂) * (x - e₃)) →
      ht x ≤ c * (1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + logIdeal_2 S)

def NumberFieldFinrankCondition_188 (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (e₁ e₂ e₃ x α₁ α₂ α₃ : F),
      IsIntegral ℤ e₁ → IsIntegral ℤ e₂ → IsIntegral ℤ e₃ → e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      ValuationCondition_5 S α₁ → ValuationCondition_5 S α₂ → ValuationCondition_5 S α₃ →
      α₁ ^ 2 = x - e₁ → α₂ ^ 2 = x - e₂ → α₃ ^ 2 = x - e₃ →
      ht x ≤ c * (1 + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + logIdeal_2 S)

def CorollariesCondition_302 : Prop := CorollariesCondition_557 → ∀ d, ∃ c, NumberFieldFinrankCondition_188 d c

def CorollariesCondition_469 : Prop :=
  NumberFieldHeightOneSpectrum_99 → NumberFieldIntermediateField_2 → (∀ d, ∃ c, NumberFieldFinrankCondition_188 d c) → ∀ d, ∃ c, NumberFieldFinrankCondition_240 d c

def CorollariesCondition_590 : Prop :=
  NumberFieldHeightOneSpectrum_99 → NumberFieldIntermediateField_2 → (∀ d, ∃ c, NumberFieldFinrankCondition_240 d c) →
    ∀ d k, 3 ≤ k → ∃ c, NumberFieldFinrankCondition_109 d k {2} c

def NumberFieldFinrankCondition_106 (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) (e₁ e₂ x : F), 3 ≤ m →
      IsIntegral ℤ e₁ → IsIntegral ℤ e₂ → e₁ ≠ e₂ → ValuationCondition_5 S x → x ≠ e₁ → x ≠ e₂ →
      ValuationCondition_10 S m (x - e₁) → ValuationCondition_10 S m (x - e₂) →
      ht x ≤ c * (1 + ht e₁ + ht e₂ + Real.log |(discr F : ℝ)| + logIdeal_2 S)

def RelativeInequalityAtCondition_9 : Prop := ∀ (d : ℕ) (A : ℝ), RelativeInequalityAt d (1 / 4) A → NumberFieldFinrankCondition_106 d (20 * |A| + 100)

def CorollariesCondition_444 : Prop :=
  NumberFieldIntermediateField_2 → (∀ d, ∃ c, NumberFieldFinrankCondition_106 d c) →
    ∀ d k, 2 ≤ k → ∃ c, NumberFieldFinrankCondition_109 d k {m | 3 ≤ m} c

def UniformConditionCondition_5 : Prop := NumberFieldIntermediateField_2 → UniformCondition_7

def RelativeInequalityAtCondition_10 : Prop := ∀ (d : ℕ) (A : ℝ), RelativeInequalityAt d (1 / 50) A → NumberFieldFinrankCondition_226 d (1000 * |A| + 5000)

def CorollariesCondition_370 : Prop := (∃ c, NumberFieldFinrankCondition_109 1 3 {2} c) → LogMaxCondition_2

def CorollariesCondition_319 : Prop := (∀ n : ℕ, 3 ≤ n → ∃ c, NumberFieldFinrankCondition_92 1 n 1 c) → NatDegreeCoeffCondition_6

def CorollariesCondition_340 : Prop := (∀ n : ℕ, 3 ≤ n → ∃ c, NumberFieldFinrankCondition_92 1 n 1 c) → NatDegreePrimeCondition_2

def CorollariesCondition_424 : Prop := NumberFieldIntermediateField_2 → (∀ d, ∃ c, NumberFieldFinrankCondition_106 d c) → RootSetNcardCondition

theorem corollariesInProof_458 (h : RelativeInequalityAtCondition_8) : RelativeInequalityAllDegreesAt_2 := fun hU d => by
  obtain ⟨A, hA⟩ := hU d
  exact ⟨_, h d A hA⟩

theorem onePos_9 (h1 : NumberFieldHeightOneSpectrum_99) (h2 : NumberFieldIntermediateField_2) (h3 : RelativeInequalityAtCondition_8)
    (h3a : CorollariesCondition_302) (h4 : CorollariesCondition_469) (h5 : CorollariesCondition_590)
    (h6Impl : RelativeInequalityAtCondition_9) (h7 : CorollariesCondition_444) : UniformSuperellipticCondition := fun hU =>
  ⟨h7 h2 (fun d => by
      obtain ⟨A, hA⟩ := hU (1 / 4) (by norm_num) d
      exact ⟨_, h6Impl d A hA⟩),
    h5 h1 h2 (h4 h1 h2 (h3a (corollariesInProof_458 h3 (hU 1 one_pos))))⟩

theorem uniformCondition_15 (h1 : NumberFieldHeightOneSpectrum_99) (h2 : NumberFieldIntermediateField_2) (h3 : RelativeInequalityAtCondition_8)
    (h3a : CorollariesCondition_302) (h4 : CorollariesCondition_469) (h5 : CorollariesCondition_590)
    (h6Impl : RelativeInequalityAtCondition_9) (h7 : CorollariesCondition_444) (h8Impl : CorollariesCondition_370) :
    UniformCondition_11 := fun hU =>
  h8Impl ((onePos_9 h1 h2 h3 h3a h4 h5 h6Impl h7 hU).2 1 3 le_rfl)

theorem uniformCondition_13 (h2 : NumberFieldIntermediateField_2) (h : UniformConditionCondition_5) :
    UniformCondition_7 := h h2

theorem uniformCondition_10 (h2 : NumberFieldIntermediateField_2) (h : UniformConditionCondition_5) (hd : CorollariesCondition_319) :
    UniformCondition_2 := fun hU => hd (fun n hn => h h2 hU 1 n 1 hn one_pos)

theorem uniformCondition_11 (h2 : NumberFieldIntermediateField_2) (h : UniformConditionCondition_5)
    (hd : CorollariesCondition_340) : UniformCondition_9 := fun hU => hd (fun n hn => h h2 hU 1 n 1 hn one_pos)

theorem uniformCondition_21 (h2 : NumberFieldIntermediateField_2) (h6Impl : RelativeInequalityAtCondition_9)
    (hd : CorollariesCondition_424) : UniformCondition_10 := fun hU => hd h2 (fun d => by
  obtain ⟨A, hA⟩ := hU (1 / 4) (by norm_num) d
  exact ⟨_, h6Impl d A hA⟩)

theorem corollariesInProof_472 (h : RelativeInequalityAtCondition_10) : RelativeInequalityAllDegreesAt_3 := fun hU d => by
  obtain ⟨A, hA⟩ := hU d
  exact ⟨_, h d A hA⟩

end Corollaries
