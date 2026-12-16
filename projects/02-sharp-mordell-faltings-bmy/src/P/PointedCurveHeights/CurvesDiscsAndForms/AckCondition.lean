import P.PointedCurveHeights.RootDifferenceHeights.MvPolynomialIsHomogeneousCondition

noncomputable section

open NumberField Height Module Polynomial

namespace Arithmetic.MilnorWood

def BasisDerivationCondition : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n d : ℕ)
  (D : Basis (Fin n) K (Derivation k K K)) (y : Fin (d + 2) → K), Function.Injective y → y 0 = 0 → y 1 = 1 →
  FiniteDimensional (IntermediateField.adjoin k (Set.range y)) K → ∀ j : ℕ, ∃ f : K, f ≠ 0 ∧
    ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → ∃ u : Fin n → K,
      ((∀ a b, a ≠ b → O.valuation (y a - y b) = 1) → ∀ i, O.valuation (u i) = 1) ∧
        ∀ a, O.valuation (y a ^ j * f) ≤ O.valuation (eNNReal_2 D u) ^ (j + n + 3)

variable (d m r : ℕ) (ε B : ℝ)

def NumberFieldFinrankCondition_157 : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ y : Fin d → F, Function.Injective y →
    diffHeight y ≤ (1 + ε) * (primeSum (finitePlace y) + Real.log |(NumberField.discr F : ℝ)|) + B

def NumberFieldFinrankCondition_190 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E], finrank ℚ F ≤ r → ∀ (f : F[X]) (α : Fin d → E), Function.Injective α →
    f.map (algebraMap F E) = ∏ i, (X - C (α i)) →
      diffHeight α / finrank F E ≤ (1 + ε) * (primeSum {w | ¬ MvPolynomialSubtypeCondition f w} + Real.log |(NumberField.discr F : ℝ)|) + B

def InjectiveUnivCondition_2 : Prop := ∀ y : Fin d → ℤ, Function.Injective y →
  (Finset.univ.gcd fun p : Fin d × Fin d => y p.1 - y p.2) = 1 →
    ∀ a b, |(y a - y b : ℝ)| ≤ B * idealMembership (∏ i, ∏ j ∈ Finset.Ioi i, (y i - y j)) ^ (1 + ε)

def NatDegreeDiscrCondition : Prop := ∀ f : ℤ[X], f.natDegree = d → f.discr ≠ 0 →
  ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ, ‖α - β‖ ≤ B * minDiscr f * idealMembership (f.leadingCoeff * f.discr) ^ ε ∧
    |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ B * idealMembership f.leadingCoeff * min |(f.discr : ℝ)| (idealMembership f.discr * √|(f.discr : ℝ)|) *
      idealMembership (f.leadingCoeff * f.discr) ^ ε

def MonicNatDegreeCondition_14 : Prop := ∀ f : ℤ[X], f.Monic → f.natDegree = d → f.discr ≠ 0 →
  ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ, ‖α - β‖ ≤ B * minDiscr f ^ (1 + ε)

def NatDegreeDiscrCondition_6 : Prop := ∀ f : ℤ[X], f.natDegree = d → f.discr ≠ 0 →
  ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ, ∀ q : ℚ, aeval q f ≠ 0 → ‖α - q‖ ≤ ‖α - β‖ →
    B / (minDiscr f * (q.den : ℝ) ^ 2 * (size f * q.den) ^ ε) ≤ ‖α - q‖

def NatDegreeDiscrCondition_3 : Prop := ∀ f : ℤ[X], f.natDegree = d → f.discr ≠ 0 →
  ∀ x y V : ℤ, IsCoprime x y → V = MvPolynomial.eval ![x, y] (f.homogenize d) → V ≠ 0 →
    max |(x : ℝ)| |(y : ℝ)| ^ (d - 2) ≤
      B * idealMembership V * min (idealMembership f.discr) √|(f.discr : ℝ)| * size f ^ (d - 2) * idealMembership (V * f.discr) ^ ε

def MvPolynomialIsHomogeneousCondition_31 : Prop := ∀ (G : MvPolynomial (Fin 2) ℤ) (L : ℝ), G.IsHomogeneous d →
  Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
  ∀ (x y : ℤ) (H : ℝ), IsCoprime x y → MvPolynomial.eval ![x, y] G ≠ 0 → H = max |(x : ℝ)| |(y : ℝ)| →
    H ^ (d - 2) ≤ B * idealMembership (MvPolynomial.eval ![x, y] G) * L ^ (2 * d - 3) * (H * L) ^ ε

def NumberFieldFinrankCondition_246 : Prop := ∀ (F E : Type) [Field F]
  [NumberField F] [Field E] [NumberField E] [Algebra F E], finrank ℚ F ≤ r → ∀ (f : F[X]) (α : Fin d → E),
    Function.Injective α → f.map (algebraMap F E) = ∏ i, (X - C (α i)) →
      (diffHeight α - stepBoundInProof_2 α / m) / finrank F E ≤
        (1 + ε) * (primeSum {w | ¬ MvPolynomialAevalCondition_14 m f w} + Real.log |(NumberField.discr F : ℝ)|) + B

def MvPolynomialIsHomogeneousCondition_58 : Prop := ∀ (G : MvPolynomial (Fin 2) ℤ) (L : ℝ),
  G.IsHomogeneous d → Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
  ∀ (x z y : ℤ) (H : ℝ), IsCoprime x z → y ≠ 0 → y ^ m = MvPolynomial.eval ![x, z] G → H = max |(x : ℝ)| |(z : ℝ)| →
    H ^ (d - 2 - d / m : ℝ) ≤ B * L ^ (2 * d - 3 + 1 / m : ℝ) * (H * L) ^ ε

def NumberFieldInjectiveCondition_5 : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : Fin d → F), Function.Injective y →
  diffHeight y / finrank ℚ F ≤ (1 + ε) * (primeSum (finitePlace y) / finrank ℚ F) +
    B * (Real.log |(NumberField.discr F : ℝ)| / finrank ℚ F + (1 + Real.log (finrank ℚ F)) ^ B)

def ArithmeticCondition_179 : Prop := NumberFieldFinrankCondition_157 d r ε B ∧ NumberFieldFinrankCondition_190 d r ε B ∧ InjectiveUnivCondition_2 d ε B ∧ NatDegreeDiscrCondition d ε B ∧
  MonicNatDegreeCondition_14 d ε B ∧ NatDegreeDiscrCondition_6 d ε B⁻¹ ∧ (∀ m, m ∣ d → d < m * (d - 2) → NumberFieldFinrankCondition_246 d m r ε B) ∧
    (3 ≤ d → NatDegreeDiscrCondition_3 d ε B ∧ MvPolynomialIsHomogeneousCondition_31 d ε B ∧ ∀ m, 0 < m → MvPolynomialIsHomogeneousCondition_58 d m ε B)

def AckCondition : Prop := ∀ g d : ℕ, d ≤ g → ArithmeticCondition_179 d g (1 / (g + 1)) (ack 16 (g + 5))

def AckCondition_12 : Prop := ∀ g d : ℕ, d ≤ g → NumberFieldInjectiveCondition_5 d (1 / (g + 1)) (ack 16 (g + 5))

theorem mvPolynomialNeAeval_3 : (PointsImpl ↔ ∀ d r, ∀ ε > 0, ∃ B, NumberFieldFinrankCondition_157 d r ε B) ∧
    (NumberFieldFinrankCondition_112 ↔ ∀ d r, ∀ ε > 0, ∃ B, NumberFieldFinrankCondition_190 d r ε B) ∧ (InjectiveUnivCondition ↔ ∀ d, ∀ ε > 0, ∃ B, InjectiveUnivCondition_2 d ε B) ∧
    (NatDegreeDiscrCondition_4 ↔ ∀ d, ∀ ε > 0, ∃ B, NatDegreeDiscrCondition d ε B) ∧ (MonicNatDegreeCondition_6 ↔ ∀ d, ∀ ε > 0, ∃ B, MonicNatDegreeCondition_14 d ε B) ∧
    (RothImpl ↔ ∀ d, ∀ ε > 0, ∃ c > 0, NatDegreeDiscrCondition_6 d ε c) ∧ (NatDegreeDiscrCondition_2 ↔ ∀ d, 3 ≤ d → ∀ ε > 0, ∃ B, NatDegreeDiscrCondition_3 d ε B) ∧
    (NatDegreeCoeffCondition_6 ↔ ∀ d, 3 ≤ d → ∀ ε > 0, ∃ B, MvPolynomialIsHomogeneousCondition_31 d ε B) ∧
    (NumberFieldFinrankCondition_144 ↔ ∀ d m r, m ∣ d → d < m * (d - 2) → ∀ ε > 0, ∃ B, NumberFieldFinrankCondition_246 d m r ε B) ∧
    (MvPolynomialIsHomogeneousCondition_45 ↔ ∀ d m, 3 ≤ d → 0 < m → ∀ ε > 0, ∃ B, MvPolynomialIsHomogeneousCondition_58 d m ε B) :=
  ⟨.rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl⟩

end Arithmetic.MilnorWood
