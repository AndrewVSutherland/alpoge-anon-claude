import P.PureShimuraVarieties.LieLattices.UY

set_option autoImplicit false
noncomputable section
namespace PureShimura.H
open Matrix Complex MvPolynomial PureShimura.Dt NumberField
abbrev snocLast := IntermediateField ℚ ℂ
variable (D : Dt) {κ : Type} [Fintype κ]

def castSubsemiringDep (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ)) (y : MatrixMvPolynomialCondition D.n ℝ) : ℝ := ∑ T ∈ 𝒯, ∏ i ∈ T, ‖θ y i‖ / ‖θ y‖
def valuationStrictBound (α : FlipCondition D.n ℚ) (y : MatrixMvPolynomialCondition D.n ℝ) : MatrixMvPolynomialCondition D.n ℝ := α.map (Rat.cast : ℚ → ℝ) *ᵥ y
def SubalgebraEndFilterRelData (q : ℕ) (α : FlipCondition D.n ℚ) : Prop := D.subsemiringDep D α ∧ ∀ i j, (α i j).den ∣ q

def kroneckerMapTraceEnd (S : EvenAevalIdentityValuationData) : Prop := ∀ D : Dt, ∃ (k : ℕ) (B₀ : FrameMatrix D.L D.y₀), 0 < k ∧ IsFrame D.L D.y₀ D.y₀ B₀ ∧ ∀ γ ∈ D.subMembership 3, ∀ y ∈ D.X,
  ∀ g : FlipCondition (complexDimension D.L D.y₀) ℂ, γ.1.map (Int.cast : ℤ → ℂ) * (D.e2 (D.co D.y₀ y) * of B₀) =
    D.e2 (D.co D.y₀ (arithmeticAction γ y)) * of B₀ * g → (S.C D).θ 3 (arithmeticAction γ y) = g.det ^ k • (S.C D).θ 3 y
def TotalDegreeIdealCondition : Prop := ∀ (D : Dt) (κ : Type) [Fintype κ] (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 → ∀ m : ℕ,
  ∃ (q : ℕ) (c : ℝ), 0 < q ∧ 0 < c ∧ ∀ y ∈ D.X, ∃ α, SubalgebraEndFilterRelData D q α ∧ c * castSubsemiringDep D θ 𝒯 y ≤ castSubsemiringDep D θ 𝒯 (valuationStrictBound D α y) ^ m
def BaseConditionClosedCondition_2 : Prop := BaseCondition fun D _ _ _ θ => ∀ W, SiegelModularVarieties.F.Subvariety D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) W → ∃ U y, ∃ B ⊆ W, y ∈ B ∧ D.valuationPrimes U y ∧
  B ⊆ D.submoduleSubmodule U y ∧ (∀ f ∈ SiegelModularVarieties.F.isHomogeneousIdentity θ, (∀ x ∈ B, f x = 0) → ∀ x ∈ W, f x = 0) ∧ ∀ P : MvPolynomial (Fin D.n) ℂ,
    (∀ x ∈ B, eval (D.co D.y₀ x) P = 0) → ∀ x ∈ D.submoduleSubmodule U y, eval (D.co D.y₀ x) P = 0

def PolynomialMonicCondition_5 : Prop := ∀ f : Polynomial ℤ, f.Monic → 0 < f.natDegree → (f.map (Int.castRingHom ℚ)).Separable → ∃ c : ℕ,
  ∀ (Z : ℕ) (N : ℤ), 2 ≤ Z → N ≠ 0 → |N| ≤ 2 ^ Z → ∃ (l : ℕ) (a : ℤ), l.Prime ∧ Z ≤ l ∧ ¬ (l : ℤ) ∣ N ∧
    |a| ≤ Z ^ c ∧ f.eval a ≠ 0 ∧ (l : ℤ) ∣ f.eval a
def OverRelativeInequalityAtCondition : Prop := ∀ (σ A : Type) [Fintype σ] [DecidableEq σ] [CommRing A] (T : σ → A) (d : σ → Derivation ℤ A A) (𝔞 : Ideal A)
  (P : MvPolynomial σ ℤ) (ν : σ →₀ ℕ), (∀ i j, d i (T j) = if i = j then 1 else 0) → (∀ i, ∀ a ∈ 𝔞, d i a ∈ 𝔞) →
  aeval T P ∈ 𝔞 → ν.degree = P.totalDegree → (((∏ i, (ν i).factorial : ℕ) * P.coeff ν : ℤ) : A) ∈ 𝔞
def CardNcardCondition_2 : Prop := ∀ (h : ℕ → ℝ) (H a b C : ℝ) (i J : ℕ), 0 < J → 0 ≤ C → -a ≤ h 0 → h (J * i) ≤ b →
  (∀ j < J, H ≤ C * (h ((j + 1) * i) - h (j * i))) → H ≤ C * (a + b) / J

variable {D} (C : D.BaseBaseIsAlgebraicYData)
def MatrixCondition_3 (S : EvenAevalIdentityValuationData) : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ (Z : ℕ) (N : ℤ), 2 ≤ Z → N ≠ 0 → |N| ≤ 2 ^ Z → ∃ (l q : ℕ) (𝒜 : Set (FlipCondition D.n ℚ)),
  l.Prime ∧ Z ≤ l ∧ ¬ (l : ℤ) ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧ (∀ α ∈ 𝒜, SubalgebraEndFilterRelData D q α ∧ ∀ γ ∈ D.subMembership 3, α * γ.1.map Int.cast ∈ 𝒜) ∧
  (∀ γ ∈ D.subMembership 3, (∀ α ∈ 𝒜, ∃ δ ∈ D.subMembership 3, α * γ.1.map Int.cast = δ.1.map Int.cast * α) → expSym l γ.1 1) ∧
  ∀ y ∈ D.X, ∀ i, ∃ (w : Fin ((S.C D).r 3) → ℕ) (e : ℕ) (P : Fin (e + 1) → MvPolynomial (Fin ((S.C D).r 3)) ℤ),
    (∀ j, w j ≤ Z ^ c) ∧ e ≤ Z ^ c ∧ (∀ j, (P j).IsHomogeneous (Z ^ c) ∧ ∀ ν, |(P j).coeff ν| ≤ 2 ^ Z ^ c) ∧
    aeval ((S.C D).θ 3 y) (P (Fin.last e)) ≠ 0 ∧ ∀ α ∈ 𝒜, ∀ x ∈ D.X, ∑ j : Fin (e + 1), aeval ((S.C D).θ 3 x) (P j) *
      (S.C D).θ 3 (valuationStrictBound D α x) i ^ (j : ℕ) * (∑ a, w a * (S.C D).θ 3 (valuationStrictBound D α x) a) ^ (e - j) = 0
def notInPrime (y : MatrixMvPolynomialCondition D.n ℝ) (O : ValuationSubring ℂ) : Prop := ∃ c₀, (∀ i, C.θ 3 y i / C.θ 3 y c₀ ∈ O) ∧ C.θ 3 y c₀ ≠ 0 ∧
  ∀ T ∈ C.𝒯 3, O.valuation (∏ i ∈ T, C.θ 3 y i / C.θ 3 y c₀) < 1
def ToMultisetCondition (k : snocLast) [NumberField k] (y : MatrixMvPolynomialCondition D.n ℝ) (R : ℝ) : Prop := ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧
  ((p : ℤ) ∣ discr k ∨ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ notInPrime C y O)) → ∑ p ∈ s, Real.log p ≤ R
def GeneralPositionImpl (k : snocLast) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := C.subalgebraInProof k y ∧ ∀ k', C.subalgebraInProof k' y → k ≤ k'
def NumberFieldSubalgebraCondition (S : EvenAevalIdentityValuationData) : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ y (k : snocLast) [NumberField k] (R : ℝ), (S.C D).subalgebraInProof k y → ToMultisetCondition (S.C D) k y R →
  (S.C D).DerivationMvPolynomialCondition k y ((Module.finrank ℚ k + 2) ^ c * (R + 1))
def SubringNumberFieldCondition_3 (S : EvenAevalIdentityValuationData) : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ y (k : snocLast) [NumberField k] (N : ℕ) (η A : ℝ), GeneralPositionImpl (S.C D) k y → D.EncArrTopEncData y N →
  (S.C D).DerivationMvPolynomialCondition k y η → Module.finrank ℚ k + Real.log (3 * N) + 2 ≤ A → ToMultisetCondition (S.C D) k y (η / A + A ^ c) ∨
    ∃ (U : CoeffConstantZeroCondition D.n) (X : ℕ), U ≠ ⊥ ∧ D.valuationPrimes U y ∧ U ≤ D.subDep y ∧ D.MatrixSubmoduleCondition U X ∧ (X : ℝ) ≤ A ^ c
def DetConditionSubIffCondition : Prop := SubmoduleIsHomogeneousCondition → AnalyticAtFderivCondition → CharZeroFamCondition_2 → YUCondition → BaseConditionClosedCondition_2 → PolynomialMonicCondition_5 → ∀ S, kroneckerMapTraceEnd S → MatrixCondition_3 S
def YUConditionMatrixConditionCondition : Prop := SubmoduleIsHomogeneousCondition → AnalyticAtFderivCondition → CharZeroFamCondition_2 → CharZeroFamCondition → YUCondition → BaseConditionClosedCondition_2 → TotalDegreeIdealCondition → OverRelativeInequalityAtCondition → CardNcardCondition_2 → ∀ S, kroneckerMapTraceEnd S → NumberFieldSubalgebraCondition S
def PowerSeriesSubIffCondition : Prop := SubmoduleIsHomogeneousCondition → AnalyticAtFderivCondition → LieDerivationCondition → CharZeroFamCondition_2 → TorCondition → BaseConditionClosedCondition_2 → YUCondition → LieValuationPrimesCondition_2 → OverRelativeInequalityAtCondition → ∀ S, MatrixCondition_3 S → ContainsSpecialLinearCondition S → SubringNumberFieldCondition_3 S
def SubIffHscalarCondition : Prop := ∀ S, NumberFieldSubalgebraCondition S → SubringNumberFieldCondition_3 S → AffineHeightInlIdentityCondition S
end PureShimura.H
