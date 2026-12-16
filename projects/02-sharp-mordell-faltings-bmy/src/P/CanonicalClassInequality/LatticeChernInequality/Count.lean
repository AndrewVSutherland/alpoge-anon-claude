import P.CanonicalClassInequality.LatticeChernInequality.FixedDegree

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def ContainsSpecialLinearImpl : Prop := IsFormCondition fun L Ω K _ _ _ _ _ t _ B => ∀ P, 0 < B P P → 0 < B (ringHomBound K t) P → EffectiveFormImpl L Ω P

def ConeFintypeDecEqLabelData : Prop := IsFormCondition fun _ _ K _ _ _ _ _ t _ B => ∀ D, B (ringHomBound K t) D = 0 → B D D ≤ 0

def SubmoduleSpanCondition_38 : Prop := ArithmeticCondition_27 fun L Ω K _ _ _ _ _ _ _ => ∀ (W W' : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] [AddCommGroup W'] [Module K W'] (G : Finset W) (A' : Submodule K W) (π : W →ₗ[K] W'),
  ∃ (G' : Finset W') (E : IsPrimeTrdegCondition K), (Submodule.span K (G : Set W) = ⊤ → Submodule.span K (G' : Set W') = A'.map π) ∧
    ∀ A, ∀ w ∈ A', ∀ M, A' ⊓ LinearMap.ker π ≤ A → A ≤ A' →
      (MatrixTranslateIsSymmPhaseCases L Ω G A w M ↔ MatrixTranslateIsSymmPhaseCases L Ω G' (A.map π) (π w) (M + E))

def TopologicalSpaceLinearIndependent : Prop := IsFormCondition fun L Ω K _ _ _ _ _ _ _ B => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W) (A : Submodule K W) (w w' : W) (M₁ M₂ N₁ N₂ : IsPrimeTrdegCondition K), MatrixTranslateIsSymmPhaseCases L Ω G A w M₁ →
  MatrixTranslateIsSymmPhaseCases L Ω G (A ⊔ K ∙ w) w' M₂ → MatrixTranslateIsSymmPhaseCases L Ω G A w' N₁ → MatrixTranslateIsSymmPhaseCases L Ω G (A ⊔ K ∙ w') w N₂ →
    ReadCondition L Ω (M₁ + M₂) (N₁ + N₂) ∧ B M₁ M₁ + B M₂ M₂ = B N₁ N₁ + B N₂ N₂

def SubmoduleSpanCondition_40 : Prop := IsFormCondition fun L Ω K _ _ _ _ _ _ _ B => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W) (D : IsPrimeTrdegCondition K), Submodule.span K (G : Set W) = ⊤ → ∃ c ch, submoduleResidueField L Ω B G D c ch

def ArithmeticCondition_674 (p : ∀ (L Ω K W : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [AddCommGroup W]
    [Module K W], Ω → K → (IsPrimeTrdegCondition K →ₗ[ℚ] IsPrimeTrdegCondition K →ₗ[ℚ] ℝ) → Finset W → IsPrimeTrdegCondition K → (Submodule K W → IsPrimeTrdegCondition K) →
    (Submodule K W → ℝ) → Prop) : Prop := IsFormCondition fun L Ω K _ _ _ _ _ t x B => ∀ (W : Type) [AddCommGroup W]
  [Module K W] [Module.Finite K W] (G : Finset W) D c ch, submoduleResidueField L Ω B G D c ch → p L Ω K W t x B G D c ch

def SubringMatrixCondition_2 : Prop := ArithmeticCondition_674 fun L Ω K W _ _ _ _ _ _ _ _ _ B _ _ c ch => ∀ A A' : Submodule K W, A ≤ A' →
  ∃ (r : ℕ) (G' : Finset (Fin r → K)) (D' : IsPrimeTrdegCondition K) (j : Submodule K (Fin r → K) → Submodule K W),
    submoduleResidueField L Ω B G' D' (fun C => c (j C) - c A) (fun C => ch (j C) - ch A) ∧ j ⊤ = A' ∧
    ∀ C, A ≤ j C ∧ j C ≤ A' ∧ finrank K (j C) = finrank K A + finrank K C

def MonomialOrderBasisCondition_3 : Prop := ArithmeticCondition_674 fun L Ω K W _ _ _ _ _ _ _ _ _ B G D c ch => ∀ (ρ : ℕ) (o : monomialOrder (Fin ρ))
  (e : Basis (Fin ρ) K W) M, (∀ i j, FinsuppSingleCondition o i j ↔ i < j) → MvPolynomialReflMoveIntegerCases L Ω o G e M →
    ProjectiveVarietiesCondition_3 L Ω (c ⊤) (∑ i, (M i - D)) ∧ ch ⊤ = ∑ i, B (M i - D) (M i - D)

def MatrixInProof_2 : Prop := ∀ (K W : Type) [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
  (p : Submodule K W → W → Prop), (∀ A, A ≠ ⊤ → ∃ w, w ∉ A ∧ p A w) → ∀ ρ, finrank K W = ρ →
    ∃ e : Basis (Fin ρ) K W, ∀ i, p (.span K (e '' {j | j < i})) (e i)

def ValuationSubringValuationCondition_7 : Prop := IsFormCondition fun _ Ω K _ _ _ _ _ t x B => ∀ (D : IsPrimeTrdegCondition K) (l : FieldPointAbsoluteValueStrictData Ω x → ℝ≥0),
  (∀ (p : FieldPointAbsoluteValueStrictData Ω x) u, p.1.valuationSubring.valuation u = logHeightLeFinrank_2 D p.1.valuationSubring → p.1 u = l p) →
    B (ringHomBound K t) D = -eNNRealLeBall fun p => logLeNatAbs (l p)

def FilterCondition : Prop := ArithmeticCondition_674 fun _ Ω K W _ _ _ _ _ _ _ t x B G D c _ => ∀ A : Submodule K W,
  B (ringHomBound K t) (c A) + finrank K A * B (ringHomBound K t) D = integralIdentity_2 (fun p : FieldPointAbsoluteValueStrictData Ω x => expLen p.1 (G : Set W)) A

def MatrixDerivationCondition : Prop := ArithmeticCondition_674 fun _ _ K W _ _ _ _ _ _ _ t _ B _ _ c _ => (∃ C : ℝ, ∀ A, B (ringHomBound K t) (c A) ≤ C) ∧
  ∀ A : Submodule K W, A ≠ ⊤ → ∀ ε : ℝ, 0 < ε → ∃ w, w ∉ A ∧
    B (ringHomBound K t) (c ⊤ - c A) ≤ finrankLeMinpoly A ⊤ * (B (ringHomBound K t) (c (A ⊔ K ∙ w) - c A) + ε)

def CardCondition_66 : Prop := IsFormCondition fun L Ω K _ _ _ _ _ t x B => MonomialOrderBasisCondition_2 L Ω K fun _ σ _ _ _ _ G e M => ∀ (μ : IsPrimeTrdegCondition K)
  (δ T : ℚ), ∑ i, M i = (Fintype.card σ : ℚ) • μ → (∀ i, 0 < B (ringHomBound K t) (M i - μ) + δ) → 0 ≤ δ → 0 ≤ T →
    2 * Fintype.card σ * (Fintype.card σ + 1) * δ * T < ∑ i, B (M i - μ) (M i - μ) → ∃ m : ℕ, 0 < m ∧ ∃ φ, φ ≠ 0 ∧
      ∀ V, Over L Ω V → SubmoduleFinrankBoundCondition_2 G e m ((m : ℚ) • (δ • isAlgClosedIsLocalRing K ({1, x} : Finset K) - T • ringHomBound K t - μ)) V φ

def SubmoduleFinrankCondition_10 : Prop := ArithmeticCondition_674 fun _ _ K W _ _ _ _ _ _ _ t _ B _ _ c ch => (∀ A : Submodule K W,
  finrank K W * B (ringHomBound K t) (c A) ≤ finrank K A * B (ringHomBound K t) (c ⊤)) → finrank K W * ch ⊤ ≤ B (c ⊤) (c ⊤)

def CountImpl : Prop := ∀ a b c u v C : ℝ, 0 < 3 * a + c → 0 < u → v < u → ∃ m k : ℕ, 0 < m ∧ k ≤ m ∧ ∃ s : ℝ,
  (s = 1 ∨ s = -1) ∧ (∀ j : ℕ, j ≤ k → C ≤ s * m * u + (2 * j - m) * v) ∧ C * (m + 1) * (k + 1) <
    ∑ j ∈ Finset.range (k + 1), (m ^ 2 * a + 2 * s * m * (2 * j - m) * b + (2 * j - m) ^ 2 * c)

def MonomialOrderBasisCondition_4 : Prop := IsFormCondition fun L Ω K _ _ _ _ _ t _ B => ∀ (W : Type) [AddCommGroup W] [Module K W]
  (o : monomialOrder (Fin 2)) (G : Finset W) (e : Basis (Fin 2) K W) M, FinsuppSingleCondition o 0 1 → MvPolynomialReflMoveIntegerCases L Ω o G e M → ∀ X,
  0 < B (ringHomBound K t) X → B (ringHomBound K t) (M 1 - M 0) < 2 * B (ringHomBound K t) X → 0 < 12 * B X X + B (M 1 - M 0) (M 1 - M 0) →
    ∃ m : ℕ, 0 < m ∧ ∃ X', (X' = X ∨ X' = -X) ∧ ∃ φ, φ ≠ 0 ∧
      ∀ V, Over L Ω V → SubmoduleFinrankBoundCondition_2 G e m ((m : ℚ) • (X' - (1 / 2 : ℚ) • (M 0 + M 1))) V φ

def FinrankSubmoduleCondition_3 : Prop := ArithmeticCondition_674 fun L Ω K W _ _ _ _ _ _ _ t _ B _ _ c ch => ∀ X, finrank K W = 2 → 0 < B (ringHomBound K t) X →
  B (c ⊤) (c ⊤) - 2 * ch ⊤ < 12 * B X X → ∃ m : ℕ, 0 < m ∧ ∃ l : Fin m → Submodule K W, (∀ i, finrank K (l i) = 1) ∧
    (EffectiveFormImpl L Ω (∑ i, c (l i) - (m : ℚ) • ((1 / 2 : ℚ) • c ⊤ - X)) ∨
      EffectiveFormImpl L Ω (∑ i, c (l i) - (m : ℚ) • ((1 / 2 : ℚ) • c ⊤ + X)))

def SubmoduleFinrankCondition_9 : Prop := ArithmeticCondition_674 fun L Ω K W _ _ _ _ _ _ _ t x B G D c _ => ValFrameCondition L t x G D → ∀ (l : Submodule K W) P,
  finrank K l = 1 → EffectiveFormImpl L Ω (c l - P) → 0 < B (ringHomBound K t) P → B P P ≤ 0

def BasisEffectiveFormCondition : Prop := ArithmeticCondition_674 fun L Ω K W _ _ _ _ _ _ _ _ _ B G D c _ => ∀ (ρ : ℕ) (e : Basis (Fin ρ) K W) M H,
  HermiteCondition L Ω G e M → (∀ i, 0 ≤ B H (M i - D)) → (∀ E, EffectiveFormImpl L Ω E → 0 ≤ B H E) → ∀ A, B H (c A) ≤ B H (c ⊤)

def BasisMonomialOrderCondition : Prop := ArithmeticCondition_27 fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W] (ρ : ℕ)
  (G : Finset W) (e : Basis (Fin ρ) K W) (o : monomialOrder (Fin ρ)) M, (∀ i j, FinsuppSingleCondition o i j ↔ i < j) →
    (BoundCondition L Ω G e M ↔ MvPolynomialReflMoveIntegerCases L Ω o G e M) ∧ (MvPolynomialReflMoveIntegerCases L Ω o G e M → Submodule.span K (G : Set W) = ⊤)

def ContainsSpecialLinearCondition_6 : Prop := FiniteDimensionalSubalgebraCondition → PrimeSubfieldCondition_3 → ContainsSpecialLinearImpl
def ContainsSpecialLinearSubCondition_5 : Prop := SubfieldWittVectorCondition → ContainsSpecialLinearImpl → ConeFintypeDecEqLabelData
def SubMatrixCondition_3 : Prop := Sub → SubmoduleSpanCondition_38
def GeneratorsConditionCondition : Prop := FiniteDimensionalSubalgebraCondition → SubmoduleSpanCondition_38 → ImpCongrRightData → AddSubgroupSubmoduleCondition → TopologicalSpaceLinearIndependent
def MatrixBaseCondition_3 : Prop := SubmoduleSpanCondition_35 → TopologicalSpaceLinearIndependent → SubmoduleSpanCondition_40
def ArithmeticCondition_58 : Prop := SubmoduleSpanCondition_38 → SubringMatrixCondition_2
def MatrixBaseCondition_2 : Prop := MonomialOrderBasisCondition_3
def MatrixBaseCondition : Prop := MatrixInProof_2
def BaseFilterConditionCondition : Prop := Base → ProjectiveVarietiesCondition_8 → ArithmeticCondition → ValuationSubringValuationCondition_7
def FilterConditionCondition_3 : Prop := Base → ProjectiveVarietiesCondition_2 → SubmoduleSpanCondition_35 → ValuationSubringValuationCondition_7 → FilterCondition
def CharZeroValuationSubringCondition_6 : Prop := Base → ProjectiveVarietiesCondition_2 → FilterCondition → MatrixDerivationCondition
def CardConditionMatrixCondition : Prop := SubfieldWittVectorCondition → CardCondition_30 → PrimeSubfieldCondition_3 → CardCondition_66
def MatrixCardConditionCondition : Prop := SubfieldWittVectorCondition → FiniteDimensionalSubalgebraCondition → SubmoduleSpanCondition_35 → MatrixInProof_2 → MonomialOrderBasisCondition_3 → MatrixDerivationCondition → BasisOverCondition → CardCondition_66 → SubmoduleFinrankCondition_10
def LiftCountCondition : Prop := CountImpl
def CountMatrixCondition : Prop := CountImpl → PrimeSubfieldCondition_3 → MonomialOrderBasisCondition_4
def MatrixContainsSpecialLinearCondition_5 : Prop := FiniteDimensionalSubalgebraCondition → SubmoduleSpanCondition_35 → MatrixInProof_2 → MonomialOrderBasisCondition_3 → MatrixDerivationCondition → MonomialOrderBasisCondition → MonomialOrderBasisCondition_4 → FinrankSubmoduleCondition_3
def ContainsSpecialLinearCondition_12 : Prop := SubmoduleSpanCondition_35 → ContainsSpecialLinearImpl → SubmoduleFinrankCondition_9
def ArithmeticCondition_240 : Prop := SubmoduleSpanCondition_35 → BasisEffectiveFormCondition
def ArithmeticCondition_291 : Prop := BasisMonomialOrderCondition
def ArithmeticCondition_206 : Prop := FiniteDimensionalSubalgebraCondition → SubmoduleSpanCondition_35 → BasisMonomialOrderCondition → BasisSubmoduleCondition
def ArithmeticCondition_271 : Prop := ModelConditionCondition_5 → SubfieldWittVectorCondition → ConeFintypeDecEqLabelData → FiniteDimensionalSubalgebraCondition → SubmoduleSpanCondition_35 → BasisMonomialOrderCondition → SubmoduleSpanCondition_40 → SubringMatrixCondition_2 → MonomialOrderBasisCondition_3 → MatrixDerivationCondition →
  SubmoduleFinrankCondition_10 → FinrankSubmoduleCondition_3 → SubmoduleFinrankCondition_9 → BasisEffectiveFormCondition → BasisBoundConditionCondition

end Arithmetic.Parshin.LatticeChernInequality
