import P.IntegralShimuraModels.IntegralExpansions.MvPowerSeriesValuation
import P.IntegralShimuraModels.AutomorphicGradedModel.ArithmeticAction
import P.SiegelModularVarieties.ThetaCharacteristicMaps.CanonicalHeights

set_option autoImplicit false
noncomputable section
namespace PureShimura.MBImpl
open Matrix PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions PureShimura.matrixInProof_3
open SiegelModularVarieties.GaloisOrbitLemmas (IsAlgebraicValuationCondition)

def IdealMvPolynomialCondition_7 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) a b (R : Set κ), P.IsPrime → b ∉ P →
  (∀ B : ℝ, ∃ C : ℝ, ∀ y ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval y b ≠ 0 → (∀ j ∈ R, ‖y j‖ ≤ B) →
    ‖MvPolynomial.eval y a / MvPolynomial.eval y b‖ ≤ C) →
  ∃ Q : Polynomial (MvPolynomial R ℂ), Q.Monic ∧ ∀ y ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval y b ≠ 0 →
    Q.eval₂ (MvPolynomial.eval fun j : R => y j) (MvPolynomial.eval y a / MvPolynomial.eval y b) = 0
def IsDomainIsIntegrallyClosedCondition : Prop := ∀ (D : Dt) q, 0 < q → ∃ (a M₀ : ℕ) (𝒜 : Fin (a + 1) → FlipCondition D.n ℚ), 0 < M₀ ∧ 𝒜 0 = 1 ∧
  (∀ M, 0 < M → M₀ ∣ M → 0 < M ∧ (∃ q, 3 * q ^ 2 ∣ M ∧ ∀ i, H.SubalgebraEndFilterRelData D q (𝒜 i) ∧ H.SubalgebraEndFilterRelData D q (𝒜 i)⁻¹) ∧
    ∀ i, ∀ γ ∈ D.subMembership M, ∃ δ ∈ D.subMembership 3, 𝒜 i * algebraMapIffMul γ = algebraMapIffMul δ * 𝒜 i) ∧ ∀ α, H.SubalgebraEndFilterRelData D q α → ∃ i, ∃ δ ∈ D.subMembership 3, α = algebraMapIffMul δ * 𝒜 i
def RangeGenCondition : Prop := SubmoduleCharZeroCondition fun T m V _ => ∀ A, (A ∈ T.Op → A ≤ m.Γ → m.Et V A → ∀ g ∈ m.Γ, ∀ x, m.expSym V A (g • x) x → g ∈ A) ∧
  (m.subringInProof A → ∀ x x', m.expSym V m.Γ x x' → ∃ g ∈ m.Γ, m.expSym V A (g • x) x')
def ForAllDataIsLocalRingCondition : Prop := SubmoduleCharZeroCondition fun _ m V p => ∀ A, m.subringInProof A → ¬ p ∣ A.relIndex m.Γ → m.Et V A
def CharZeroIsAlgClosedCondition_4 : Prop := SubmoduleCharZeroCondition fun T m V _ => ∀ A σ Φ c, m.subringInProof A → m.Et V A → T.AlgebraicNumbersAlgebraMapCondition σ Φ → IsAlgebraicValuationCondition V σ → (∀ i, Φ (m.z i) = m.z i) →
  (∀ f ∈ T.aevalEqU A, ∀ g ∈ m.Γ, Φ (T.ρ g f) = T.ρ g (Φ f)) → m.Pt V c → m.RationalPointInProof AlgebraicNumbersImpl c → T.SubgroupEquivSubmoduleCondition σ Φ A c c → ∀ f ∈ m.B V A, Φ f ∈ m.B V A ∧
    (∀ w, m.valuationInProof V w → w.valuation (T.ι (Φ f - f)) < 1) ∧ ∀ x, m.Pt V x → V.valuation (T.ev x (Φ f - f)) < 1
def SubgroupRationalPointCondition : Prop := ∀ (T : subgroupInProof) (m m' : T.AlgebraicNumbersMatrixIntermediate) V p (g : T.G), TwoFamGenSymData m V p → (∀ x, m.RationalPointInProof AlgebraicNumbersImpl x → m.Pt V x → ∃ s : ℂˣ, m'.Pt V (s • g • x)) →
  (∀ x, m.Pt V x → ∃ s : ℂˣ, m'.Pt V (s • g • x)) ∧ ∀ w, m.valuationInProof V w → ∃ c ∈ m'.χ, ∀ i ∈ c.support, ∀ j,
    w.valuation (T.ι (T.ρ g⁻¹ (m'.z j))) ≤ w.valuation (T.ι (T.ρ g⁻¹ (m'.z i)))
def SubgroupSubsemiringDepCondition : Prop := ∀ (T : subgroupInProof) (m m' : T.AlgebraicNumbersMatrixIntermediate) V p (g : T.G) A A', T.EvalIsCompactCondition → TwoFamGenSymData m V p → TwoFamGenSymData m' V p → A ≤ m.Γ → A' ≤ m'.Γ → m.Et V A →
  m'.Et V A' → (∀ a ∈ A, g * a * g⁻¹ ∈ m'.Γ) → (∀ a ∈ A', g⁻¹ * a * g ∈ m.Γ) →
  (∀ x, (∃ s : ℂˣ, m.Pt V (s • x)) ↔ ∃ s : ℂˣ, m'.Pt V (s • g • x)) → m.subsemiringDep V m' g
def FullCondition_2 : Prop := ∀ (T : subgroupInProof) (m m' : T.AlgebraicNumbersMatrixIntermediate), (∀ g, PrimeValuationSubringCondition fun _ V => m.subsemiringDep V m' g) ∧ ∀ x, m.RationalPointInProof AlgebraicNumbersImpl x → PrimeValuationSubringCondition fun _ V => m.Pt V x
def IsAlgClosedMvPolynomialCondition : Prop := ∀ (T : subgroupInProof) (_ : T.AlgebraicNumbersMatrixIntermediate) (ι : Type) [Fintype ι] [Nonempty ι] (j : ℕ) (f : T.R) (u : ι → T.R) (C : ℝ), 0 < j → T.matrixInProof_16 j f →
  (∀ i, T.matrixInProof_16 j (u i)) → (∀ x, ‖T.ev x f‖ ≤ C * ‖fun i => T.ev x (u i)‖) →
    PrimeValuationSubringCondition fun _ V => ∀ x, ∃ i, V.valuation (T.ev x f) ≤ V.valuation (T.ev x (u i))

section
variable {T : subgroupInProof} {D D' : Dt} (o : SubgroupMatRangeMatData T D) (α : Matrix (Fin D'.n) (Fin D.n) ℚ)
def MatrixZModCondition (N : ℕ) (A : Subgroup T.G) : Prop := ∀ g, g ∈ A ↔ ∃ γ ∈ D'.subMembership N, α * o.mat g = isAlgebraicIff γ.1 * α
def mvPolynomialEqAeval (x : T.X) : MatrixMvPolynomialCondition D'.n ℝ := algebraicIndependentEqZero α (o.pr x)
end
def SubmoduleCompletionCondition_8 (P : ∀ (T : subgroupInProof) (D D' : Dt) (_ : SubgroupMatRangeMatData T D) (_ : Matrix (Fin D'.n) (Fin D.n) ℚ) (_ : D'.BaseBaseIsAlgebraicYData), T.AlgebraicNumbersMatrixIntermediate → Prop) : Prop :=
  ∀ T D D' o α C m, (∃ d, DenEqvCondition D D' d α) → Is o α C 3 m → P T D D' o α C m
def AlgImpl {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := y ∈ D.X ∧ ∀ i j, IsAlgebraic ℚ (C.θ 3 y i / C.θ 3 y j)
def AlgRationalPointCondition : Prop := SubmoduleCompletionCondition_8 fun T _ D' o α C m => (∀ y ∈ D'.X, ∃ x, mvPolynomialEqAeval o α x = y ∧ (AlgImpl C y → m.RationalPointInProof AlgebraicNumbersImpl x)) ∧ (∀ x, mvPolynomialEqAeval o α x ∈ D'.X ∧
    (m.RationalPointInProof AlgebraicNumbersImpl x → AlgImpl C (mvPolynomialEqAeval o α x)) ∧ (∀ x', mvPolynomialEqAeval o α x = mvPolynomialEqAeval o α x' ↔ ∃ s : ℂˣ, x' = s • x) ∧
    ∀ p (v : valuationSubringInProof p), (∃ s : ℂˣ, m.Pt v.V (s • x)) ↔ MvPolynomialIsHomogeneousCondition_4 v C (mvPolynomialEqAeval o α x)) ∧
  (∀ d δ, DenEqvCondition D' D' d δ → ∃ g, α * o.mat g = δ * α) ∧ (∀ g δ x, α * o.mat g = δ * α → mvPolynomialEqAeval o α (g • x) = algebraicIndependentEqZero δ (mvPolynomialEqAeval o α x)) ∧
  ∀ N, 0 < N → 3 ∣ N → ∃ A, MatrixZModCondition o α N A ∧ m.subringInProof A ∧ ∀ p, p.Prime → N ∈ ActValidCondition D'.n p → ¬ p ∣ A.relIndex m.Γ
def ValuationSubringExpSymCondition : Prop := SubmoduleCompletionCondition_8 fun _ _ _ o α C m => ∀ p (v : valuationSubringInProof p) N A, TwoFamGenSymData m v.V p → 0 < N → 3 ∣ N → MatrixZModCondition o α N A → m.Et v.V A →
  ∀ x x', submoduleAddSubmonoid v C N 0 (mvPolynomialEqAeval o α x) (mvPolynomialEqAeval o α x') ↔ ∃ s s' : ℂˣ, m.expSym v.V A (s • x) (s' • x')
def ExistsSingleSubringCondition : Prop := SubmoduleCompletionCondition_8 fun T _ _ o α C m => ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ y y' u N A, σ ζ = ζ → C.SrcTgtCoreConditionToRData σ y y' u → 0 < N → MatrixZModCondition o α N A →
  m.subringInProof A → expSym (3 * N) (u (3 * N)) 1 → ∃ Φ, T.AlgebraicNumbersAlgebraMapCondition σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧ (∀ f ∈ T.aevalEqU A, ∀ g ∈ m.Γ, Φ (T.ρ g f) = T.ρ g (Φ f)) ∧
    ∀ x x' v, C.SrcTgtCoreConditionToRData σ (mvPolynomialEqAeval o α x) (mvPolynomialEqAeval o α x') v → expSym (3 * N) (v (3 * N)) 1 → (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) → T.SubgroupEquivSubmoduleCondition σ Φ A x x'
def IsAlgClosedCharZeroCondition_3 : Prop := ∀ (D D' : Dt) (C : D.BaseBaseIsAlgebraicYData) (C' : D'.BaseBaseIsAlgebraicYData) σ d α y y' u, DenEqvCondition D D' d α → σ (C'.ζ 3) = C'.ζ 3 → C.SrcTgtCoreConditionToRData σ y y' u →
  expSym (3 * d ^ 2) (u (3 * d ^ 2)) 1 → ∃ v, C'.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero α y) (algebraicIndependentEqZero α y') v ∧ SrcSubMembershipConstSrcData u v α α ∧
    ∀ Q : ℕ, 0 < Q → (∀ j, expSym (Q ^ j) (u (Q ^ j)) 1) → ∀ j, expSym (Q ^ j) (v (Q ^ j)) 1
def PolynomialDifferentiableCondition : Prop := ∀ (D : Dt) y, D.FiniteDimensionalStarCondition y → ∀ A B : FlipCondition D.n ℚ, (∀ a, AdelicGaloisAction.HdImpl D y a → A *ᵥ a = 0 ∧ B *ᵥ a = 0 ∧
  Commute A (ad D.L ℚ a) ∧ Commute B (ad D.L ℚ a)) → Commute A B
def subfieldInProof_2 (V : ValuationSubring ℂ) {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (Q : ℕ) (s : Finset ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := AlgImpl C y ∧
  ∀ σ, IsAlgebraicValuationCondition V σ → (∀ a ∈ s, IsAlgebraic ℚ a → σ a = a) → ∃ u, C.SrcTgtCoreConditionToRData σ y y u ∧ ∀ j, expSym (Q ^ j) (u (Q ^ j)) 1
def ValuationSubringPrimeCondition_5 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) y p (v : valuationSubringInProof p), D.FiniteDimensionalStarCondition y → p.Prime → ∃ s, ∀ Q ∈ ActValidCondition D.n p, subfieldInProof_2 v.V C Q s y
def AlgSubfieldCondition_2 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData), PrimeValuationSubringCondition fun p V => ∀ h y, AlgImpl C y → MvPolynomialIsHomogeneousCondition_4 (p := p) ⟨V, h⟩ C y →
  ∃ s, ∀ Q ∈ ActValidCondition D.n p, subfieldInProof_2 V C Q s y
def polynomialInProof_4 {p : ℕ} (v : valuationSubringInProof p) {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (y : MatrixMvPolynomialCondition D.n ℝ) (a : ℂ) : Prop := ∃ i, C.θ 3 y i ≠ 0 ∧
  (∀ j, C.θ 3 y j / C.θ 3 y i ∈ v.V) ∧ ∃ A ∈ C.𝒯 3, a = ∏ j ∈ A, C.θ 3 y j / C.θ 3 y i
def PolynomialValuationCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData), ∃ q, 0 < q ∧ PrimeValuationSubringCondition fun p V => ∀ h, ∀ y ∈ D.X, ∀ a, polynomialInProof_4 (p := p) ⟨V, h⟩ C y a →
  ∃ α b, DenEqvCondition D D q α ∧ polynomialInProof_4 ⟨V, h⟩ C (algebraicIndependentEqZero α y) b ∧ V.valuation a ≤ V.valuation b ^ 2 ∧ (MvPolynomialIsHomogeneousCondition_4 ⟨V, h⟩ C (algebraicIndependentEqZero α y) → MvPolynomialIsHomogeneousCondition_4 ⟨V, h⟩ C y)
def SubfieldExistsSingleCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData), ∃ Q, 0 < Q ∧ PrimeValuationSubringCondition fun p V => ∀ h s y, subfieldInProof_2 V C Q s y → MvPolynomialIsHomogeneousCondition_4 (p := p) ⟨V, h⟩ C y
def AlgSubfieldCondition : Prop := ∀ (T : subgroupInProof) (m : T.AlgebraicNumbersMatrixIntermediate), T.EvalIsCompactCondition → PrimeValuationSubringCondition fun p V => TwoFamGenSymData m V p
def SubMembershipArithmeticAction_3 : Prop := ∀ (D : Dt), ∀ γ ∈ D.subMembership 3, ∀ y ∈ D.X, arithmeticAction γ y = y → γ = 1
def FullConditionCondition_2 : Prop := SiegelModularVarieties.F.SubfieldCountableCondition_2 → F.LieClosureCondition → F.CardMvPolynomialCondition → SubMembershipArithmeticAction_3 → CoreConditionSpanInsertCondition → PolynomialDifferentiableCondition → ValuationSubringPrimeCondition_5
def FullConditionCondition : Prop := SiegelModularVarieties.F.SubfieldCountableCondition_2 → F.CardMvPolynomialCondition → F.LieClosureCondition → MatrixMatrixCondition_3 → AlgSubfieldCondition → RangeGenCondition → ForAllDataIsLocalRingCondition → CharZeroIsAlgClosedCondition_4 → FullCondition_2 → AlgRationalPointCondition → ExistsSingleSubringCondition → ValuationSubringPrimeCondition_5 → AlgSubfieldCondition_2
def SubmoduleCompletionExplicitCondition_3 : Prop := H.TotalDegreeIdealCondition → IsDomainIsIntegrallyClosedCondition → MatrixMatrixCondition_3 → FullCondition_2 → IsAlgClosedMvPolynomialCondition → AlgRationalPointCondition → PolynomialValuationCondition
def MatCondition_2 : Prop := SiegelModularVarieties.F.SubfieldCountableCondition_2 → IsAlgClosedCharZeroCondition_3 → PolynomialValuationCondition → SubfieldExistsSingleCondition
def MatCondition : Prop := SiegelModularVarieties.F.SubfieldCountableCondition_2 → F.LieClosureCondition → SubMembershipArithmeticAction_3 → MatrixMatrixCondition_3 → AlgSubfieldCondition → RangeGenCondition → ForAllDataIsLocalRingCondition → SubgroupRationalPointCondition → SubgroupSubsemiringDepCondition → AlgRationalPointCondition → ValuationSubringExpSymCondition → IsAlgClosedCharZeroCondition_3 → ValuationSubringPrimeCondition_5 → AlgSubfieldCondition_2 → SubfieldExistsSingleCondition → ∀ S, PrimeValuationSubringCondition_2 S

end PureShimura.MBImpl
