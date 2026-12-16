import P.AbcPolynomialMethod.AbcStatements.FoundationsLemmas

namespace Arithmetic.GoodReductionImpl

open NumberField IsDedekindDomain Module Polynomial Real AbcStatement

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  {S : Finset (HeightOneSpectrum (𝓞 F))} {ε : ℝ} {A m n : ℕ} {f : F[X]}

noncomputable def normFinrank (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def RelativeInequalityAtCondition_13 (D : ℕ) (ε : ℝ) (A : ℕ) : Prop := 0 ≤ ε ∧ ε ≤ A ∧ ∀ d ≤ D, RelativeInequalityAt d ε A

def arithmeticGoodReduction (N : ℕ) : ℕ := 2 * (N ^ N) ^ 2 * (N ^ N + 1)

noncomputable def logDiscr_16 (F : Type) [Field F] [NumberField F] (D : ℕ) (ε : ℝ) (A : ℕ) (N : ℝ) : ℝ :=
  (1 + ε) * N + A * (1 + arithmeticGoodReduction D * (log |(discr F : ℝ)| + finrank ℚ F * N))

def arithmeticGoodReduction_2 (m n D A : ℕ) : ℕ :=
  (2 * n + 2 * m * D) * (2 + A + A * arithmeticGoodReduction D * D) + m * D ^ 2 * (D + 2 + 2 * D * arithmeticGoodReduction D)

def factorialInProof_174 (m n d A : ℕ) : ℕ := 2 ^ n * (n * arithmeticGoodReduction_2 m n (m * n.factorial * d) A + 1)

def ValuationValuationSubringCondition_3 (n : ℕ) (f : F[X]) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ (a b c d u : F) (g : (v.valuation F).valuationSubring[X]), a * d - b * c ≠ 0 ∧
    g.map (ValuationSubring.subtype _) =
      C u * ∑ i ∈ Finset.range (n + 1), C (f.coeff i) * (C a * X + C b) ^ i * (C c * X + C d) ^ (n - i) ∧
    (g.map (IsLocalRing.residue _)).Separable ∧ n ≤ (g.map (IsLocalRing.residue _)).natDegree + 1

noncomputable def tendstoDistinct (m : ℕ) (f : F[X]) (t c : F) : F[X] :=
  C (t ^ (m * f.natDegree))⁻¹ * f.comp (C (t ^ m) * X + C c)

def ValuationTendstoDistinctCondition (m : ℕ) (f : F[X]) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ t c, t ≠ 0 ∧ (∀ i, v.valuation F ((tendstoDistinct m f t c).coeff i) ≤ 1) ∧
    v.valuation F (tendstoDistinct m f t c).discr = 1

def WeierstrassCurveVariableChange_7 (W : WeierstrassCurve F) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange F, (∀ a ∈ [(C • W).a₁, (C • W).a₂, (C • W).a₃, (C • W).a₄, (C • W).a₆],
    v.valuation F a ≤ 1) ∧ v.valuation F (C • W).Δ = 1

def NumberFieldHeightOneSpectrum_123 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) (f : F[X]) (ε : ℝ) (A : ℕ) (x : Fin 4 → K),
  RelativeInequalityAtCondition_13 (n ^ 4 * finrank ℚ F) ε A → f.natDegree ≤ n → (∀ v ∉ S, ValuationValuationSubringCondition_3 n f v) → Function.Injective x →
  (∀ i, aeval (x i) f = 0) → ht ((x 0 - x 2) * (x 1 - x 3) / ((x 0 - x 3) * (x 1 - x 2))) ≤
    logDiscr_16 F (n ^ 4 * finrank ℚ F) ε A (normFinrank S)

def NumberFieldHeightOneSpectrum_106 (B : ℕ → ℕ → ℕ → ℕ) (P : ℕ → Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (S : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) (f : F[X]), P (f.natDegree.factorial * finrank ℚ F) → m ≠ 0 →
  f.Monic → (∀ v ∉ S, ValuationTendstoDistinctCondition m f v) → ∃ t c, t ≠ 0 ∧ ∀ i, ht ((tendstoDistinct m f t c).coeff i) ≤
    B m f.natDegree (finrank ℚ F) * (1 + normFinrank S + log |(discr F : ℝ)|)

def NumberFieldHeightOneSpectrum_107 (B : ℕ → ℕ) (P : ℕ → Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (S : Finset (HeightOneSpectrum (𝓞 F))) (W : WeierstrassCurve F), P (6 * finrank ℚ F) →
  (∀ v ∉ S, WeierstrassCurveVariableChange_7 W v) → ∃ C : WeierstrassCurve.VariableChange F, (C • W).a₁ = 0 ∧ (C • W).a₃ = 0 ∧
    ∀ a ∈ [(C • W).a₂, (C • W).a₄, (C • W).a₆],
      ht a ≤ B (finrank ℚ F) * (1 + normFinrank S + log |(discr F : ℝ)|)

def NumberFieldHeightOneSpectrum_101 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
  (W : WeierstrassCurve F) [W.IsElliptic] (ε : ℝ) (A : ℕ),
  (RelativeInequalityAtCondition_13 (6 * finrank ℚ F) ε A → (∀ v ∉ S, WeierstrassCurveVariableChange_7 W v) →
    ht W.j ≤ 6 * logDiscr_16 F (6 * finrank ℚ F) ε A (normFinrank S + log 2) + 10) ∧
  (RelativeInequalityAtCondition_13 (finrank ℚ F) ε A → W.twoTorsionPolynomial.toPoly.Splits → (∀ v ∉ S, v.valuation F W.j ≤ 1) →
    ht W.j ≤ 6 * ((1 + ε) * (normFinrank S + log 2) + A * (1 + log |(discr F : ℝ)|)) + 10)

def CMFieldPropertiesRangeSumCondition : Prop := NumberFieldHeightOneSpectrum_123 ∧ NumberFieldHeightOneSpectrum_101 ∧
  (∀ ε A, NumberFieldHeightOneSpectrum_106 (factorialInProof_174 · · · A) (RelativeInequalityAtCondition_13 · ε A) ∧
    NumberFieldHeightOneSpectrum_107 (2 * factorialInProof_174 2 3 · A) (RelativeInequalityAtCondition_13 · ε A)) ∧
  (ComputableRelativeAbcFixedExponent → ∃ B : ℕ → ℕ, Computable B ∧ NumberFieldHeightOneSpectrum_106 (fun m n d => B (m + n + d)) (fun _ => True) ∧
    NumberFieldHeightOneSpectrum_107 B fun _ => True)

end Arithmetic.GoodReductionImpl
