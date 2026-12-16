import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PowerSeriesSubring
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.TopCanonicalHeightsCondition
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SubgroupZModModelCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicPlaces
open Matrix MvPolynomial
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction)

def ValuationSubringPrimeCondition_7 (Q : ∀ {p : ℕ} [Fact p.Prime], mvPolynomialInProof_6 p → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : mvPolynomialInProof_6 p), Q u
def IsAlgebraicPrimeCondition {O : Subring ℂ} (s : O →+* ℂ) : Prop := ∀ a : O, IsAlgebraic ℚ a.1 → s a = a
variable {p : ℕ} [Fact p.Prime]
def submoduleInProof_12 (u : mvPolynomialInProof_6 p) (w : matrixInProof_3.valuationSubringInProof p) : Prop := ∀ x, x ∈ w.V ↔ u.v.ν x ≤ 1
def subsemiringDep (u u' : mvPolynomialInProof_6 p) (τ : valuationSubringArithmeticAction) : Prop := (∀ a, u'.v.ν (τ a) = u.v.ν a) ∧ ∀ a, τ a ∈ u'.K ↔ a ∈ u.K
def MatrixRangeCondition : Prop := (∀ (p : ℕ) [Fact p.Prime] (e : PadicFrobenius.Loc p), ∃ u : mvPolynomialInProof_6 p, u.v = e.v ∧ u.K = e.K) ∧
  (ValuationSubringPrimeCondition_7 fun {p _} u => (∀ τ : valuationSubringArithmeticAction, ∃ u', subsemiringDep u' u τ) ∧ ∃ w, submoduleInProof_12 u w ∧ IsAdicComplete (Ideal.span {(p : w.V)}) w.V) ∧
  (∀ s : ℂ →+* ℂ, ∃ τ : valuationSubringArithmeticAction, ∀ a, IsAlgebraic ℚ a → τ a = s a) ∧ ∀ V : ValuationSubring ℂ, (∀ q : ℚ, (q : ℂ) ∈ V) →
    ∃ s : V.toSubring →+* ℂ, IsAlgebraicPrimeCondition s ∧ ∀ a, s a = 0 ↔ V.valuation a.1 < 1
def PowerSeriesSubringCondition : Prop := ValuationSubringPrimeCondition_7 fun u => ∃ (e : PowerSeries u.W →+* ℂ) (O : Subring ℂ) (V : ValuationSubring ℂ) (l : O ≤ V.toSubring)
  (s : V.toSubring →+* ℂ), MetricBallCondition u e O ∧ IsAlgebraicPrimeCondition s ∧ (∀ f (a : V.toSubring), a.1 = e f → s a = (PowerSeries.constantCoeff f : u.W).1) ∧
    ∀ a, a ∈ V ↔ ∃ b c : O, s (Subring.inclusion l c) ≠ 0 ∧ a * c = b
def UMvPolynomialCondition : Prop := ValuationSubringPrimeCondition_7 fun {p _} u => ∀ e (u' u'' : mvPolynomialInProof_6 p) s' s'' (κ : Type) [Fintype κ] (a b : κ → ℂ), MvPolynomialAevalCondition_7 u e u' s' → MvPolynomialAevalCondition_7 u e u'' s'' →
  (∀ i, u'.v.ν (a i) ≤ 1 ∧ u''.v.ν (b i) ≤ 1) → (∀ h : MvPolynomial κ ℤ, u'.v.ν (aeval a h) < 1 ↔ u''.v.ν (aeval b h) < 1) →
  ∃ τ, subsemiringDep u' u'' τ ∧ ∀ i, u''.v.ν (τ (a i) - b i) < 1
def SubmoduleIsDomainCondition : Prop := ValuationSubringPrimeCondition_7 fun {p _} u => ∀ w, submoduleInProof_12 u w → ∀ m (R : Type) [CommRing R] (t : Fin m → R), PadicFrobenius.IsRegularIsAdicCompleteCondition p R →
  IsDomain (R ⧸ Ideal.span {(p : R)}) → (∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧
    ∀ i, f (X i) = Ideal.Quotient.mk _ (t i)) →
  (∀ x : R →+* IsLocalRing.ResidueField w.V, ∃ x' : R →+* w.V, (∀ f, (x' f).1 ∈ u.K) ∧ (IsLocalRing.residue w.V).comp x' = x) ∧
  ∀ x : R →+* u.W, ∃ F : R →+* PowerSeries u.W, PowerSeries.constantCoeff.comp F = x ∧
    ∀ f, (p : PowerSeries u.W) ∣ F f → (p : R) ∣ f

variable {D : Dt} (C : D.BaseBaseIsAlgebraicYData)
def NonunitsCondition (D : Dt) {F : Type} [Field F] [CharZero F] (g : FlipCondition D.n F) : Prop := ∀ Q, IsAlgebraicInlIdentityCondition D Q → ∀ (A : Type) [CommRing A] [Algebra ℚ A]
  (f : F →+* A) (x : MatrixMvPolynomialCondition D.n A), aeval (g.map f *ᵥ x) Q = aeval x Q
def RationalPointInProof (F : Subfield ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := y ∈ D.X ∧ C.ζ 3 ∈ F ∧ ∀ i j, C.θ 3 y i / C.θ 3 y j ∈ F
def SubmonoidEndCondition_3 (Q : ∀ {D : Dt}, D.BaseBaseIsAlgebraicYData → ∀ (p : ℕ) [Fact p.Prime], Prop) : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) (p : ℕ) [Fact p.Prime], Q C p
def PrimrecSubringCondition : Prop := SubmonoidEndCondition_3 fun {D} C p _ => (∀ σ y y' w, C.SrcTgtCoreConditionToRData σ y y' w → ∃! a : FlipCondition D.n ℤ_[p], intermediateFieldMatrix C σ y y' a) ∧
  (∀ σ y y' (a : FlipCondition D.n ℤ_[p]), intermediateFieldMatrix C σ y y' a → Lie.IsUnitCondition D.L a) ∧ ∀ F y, RationalPointInProof C F y → ∃ ρ : valuationSubringArithmeticAction → FlipCondition D.n ℤ_[p],
    (∀ σ, (∀ z ∈ F, σ z = z) → intermediateFieldMatrix C σ y y (ρ σ)) ∧ subsemiringMvPolynomial {σ | ∀ z ∈ F, σ z = z} (fun b => ∀ a ∈ b, IsAlgebraic F a) ρ
def SubmonoidInrGtCondition : Prop := SubmonoidEndCondition_3 fun {D} C p _ => (∀ γ ∈ D.subMembership 3, NonunitsCondition D (matrixInProof_3.isAlgebraicIff γ.1)) ∧ ∀ 𝔱 c, D.IntegralIdentityLogCondition 𝔱 c →
  (∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) → (∀ δ, D.subsemiringDep D δ → (∀ a ∈ 𝔱, δ *ᵥ a = a) → NonunitsCondition D δ) ∧
    ∀ σ w y y' (a : FlipCondition D.n ℤ_[p]), C.SrcTgtCoreConditionToRData σ c c w → intermediateFieldMatrix C σ y y' a → NonunitsCondition D (evalEqFderivGt a)
def SubmoduleSubalgebraCondition_3 : Prop := SubmonoidEndCondition_3 fun {D} C p _ => ∀ (V : ValuationSubring ℂ) (s : V.toSubring →+* ℂ) y y' i (r : Fin (C.r 3) → V.toSubring),
  IsAlgebraicPrimeCondition s → (∀ q : ℚ, (q : ℂ) ∈ V) → y ∈ D.X → y' ∈ D.X → (∀ j, C.θ 3 y j = r j * C.θ 3 y i ∧ C.θ 3 y' j = s (r j) * C.θ 3 y' i) →
  ∃ g : FlipCondition D.n ℤ_[p], (∀ j, ∃ γ ∈ D.subMembership 3, ∀ k k', (p : ℤ_[p]) ^ j ∣ g k k' - (γ.1 k k' : ℤ_[p])) ∧ ∀ (σ σ' : valuationSubringArithmeticAction) a a',
    (∀ z, σ z ∈ V ↔ z ∈ V) → (∀ z z' : V.toSubring, σ z = z' → σ' (s z) = s z') → intermediateFieldMatrix C σ y y a → intermediateFieldMatrix C σ' y' y' a' → a' * g = g * a
def SubMembershipArithmeticAction_10 : Prop := SubmonoidEndCondition_3 fun {D} C p _ => ∀ (v : MatrixSubmoduleArithmeticAction p) y i (η : ℝ), y ∈ D.X → C.θ 3 y i ≠ 0 → 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ y' ∈ D.X,
  (∀ j, v.ν (C.θ 3 y' j / C.θ 3 y' i - C.θ 3 y j / C.θ 3 y i) < ε) → ∃ γ ∈ D.subMembership 3, ∀ (σ : valuationSubringArithmeticAction) (a a' : FlipCondition D.n ℤ_[p]),
    (∀ z, v.ν (σ z) = v.ν z) → intermediateFieldMatrix C σ y y a → intermediateFieldMatrix C σ (arithmeticAction γ y') (arithmeticAction γ y') a' → ∀ k k', ‖(a' - a) k k'‖ < η
variable (S : mvPolynomialInProof_6 p → (valuationSubringArithmeticAction → FlipCondition D.n ℤ_[p]) → FlipCondition D.n ℂ)
def Val (u : mvPolynomialInProof_6 p) (y : MatrixMvPolynomialCondition D.n ℝ) (θ : MatrixMvPolynomialCondition D.n ℂ) : Prop := RationalPointInProof C u.K y ∧ ∃ ρ, (∀ σ ∈ u.G ∅, intermediateFieldMatrix C σ y y (ρ σ)) ∧ u.InlCondition ∅ ρ ∧
  S u ρ = ad D.L ℂ θ
def PtsCardCarrierCondition : Prop := SubmonoidEndCondition_3 fun {D} C p _ => ∀ S, MatrixMatrixCondition_2 S → (∀ (u : mvPolynomialInProof_6 p) y, RationalPointInProof C u.K y → ∃! θ, Val C S u y θ) ∧ ∀ Q, IsAlgebraicInlIdentityCondition D Q →
  (∀ (u u' : mvPolynomialInProof_6 p) τ y y' θ θ' (a : FlipCondition D.n ℤ_[p]), subsemiringDep u u' τ → intermediateFieldMatrix C τ y y' a → NonunitsCondition D (evalEqFderivGt a) → Val C S u y θ → Val C S u' y' θ' →
    aeval θ' Q = τ (aeval θ Q)) ∧
  (∀ (u : mvPolynomialInProof_6 p) j α y θ θ', matrixInProof_3.DenEqvCondition D D (p ^ j) α → NonunitsCondition D α → Val C S u y θ → Val C S u (matrixInProof_3.algebraicIndependentEqZero α y) θ' → aeval θ' Q = aeval θ Q) ∧
  ∀ (u : mvPolynomialInProof_6 p) y θ i (η : ℝ), Val C S u y θ → C.θ 3 y i ≠ 0 → 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ y' θ', Val C S u y' θ' →
    (∀ j, u.v.ν (C.θ 3 y' j / C.θ 3 y' i - C.θ 3 y j / C.θ 3 y i) < ε) → u.v.ν (aeval θ' Q - aeval θ Q) < η
def YUConditionSubgroupZModCondition_3 : Prop := YUCondition → AdelicGaloisAction.modelInProof_2 → PrimrecSubringCondition → SubmonoidInrGtCondition → SubMembershipArithmeticAction_10 → PtsCardCarrierCondition

variable {C} in
def Sub (u : mvPolynomialInProof_6 p) (g : PadicFrobenius.subgroupInProof_12 D C) : Prop := (∀ a ∈ g.K₁, a ∈ u.j.range) ∧ ∀ i j, g.P₀ i j ∈ u.j.range
def SubgroupPrimeCondition_5 (Q : ∀ {D : Dt} (C : D.BaseBaseIsAlgebraicYData) {p : ℕ} [Fact p.Prime] (_ : mvPolynomialInProof_6 p) (w : matrixInProof_3.valuationSubringInProof p) {s : matrixInProof_3.DepTauCardDepData}
    (_ : ∀ M, Set (matrixInProof_3.EtaleCoordinates w C s M)) (_ : ∀ {M} (a : matrixInProof_3.EtaleCoordinates w C s M), (a.R →+* a.R) → FlipCondition s.N a.R), Prop) : Prop :=
  ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) (g : PadicFrobenius.subgroupInProof_12 D C), ∃ c, ∀ (p : ℕ) [Fact p.Prime] (u : mvPolynomialInProof_6 p) w δ 𝒜 Φ, c < p → submoduleInProof_12 u w → Sub u g →
    matrixInProof_3.SubMembershipCoprimeRedUData w C g.r 3 D.y₀ g.𝔱 δ → matrixInProof_3.IntermediateFieldLiftCoprimeData w C g.s g.H 𝒜 Φ g.𝒢 D.y₀ δ → Q C u w 𝒜 Φ
def MatrixSubfieldCondition_3 (w : matrixInProof_3.valuationSubringInProof p) (h : MvPolynomial (Fin (C.r 3)) ℤ) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := matrixInProof_3.subfieldInProof_2 w C (h.map (Int.castRingHom _)) y
def ContainsSpecialLinearCardCondition : Prop := SubgroupPrimeCondition_5 fun C p _ _ w _ 𝒜 _ => ∀ a ∈ 𝒜 3, ∀ i f, matrixInProof_3.OverSpecOpensData a i f → ∀ k h, h.IsHomogeneous k →
  ((p : a.R) ∣ aeval f h ↔ ¬ ∃ y, MatrixSubfieldCondition_3 C w h y)
def MatrixLiftCondition_6 : Prop := SubgroupPrimeCondition_5 fun {D} _ _ _ _ _ _ 𝒜 Φ => ∃ a ∈ 𝒜 3, ∃ φ x E, matrixInProof_3.Lift a φ ∧ matrixInProof_3.AddSubgroupMonoEqZeroOfNegEqZeroOf (Φ a φ) ∧ a.subringInProof_3 x D.y₀ E
def subgroupInProof_3 (w : matrixInProof_3.valuationSubringInProof p) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := matrixInProof_3.MvPolynomialIsHomogeneousCondition_4 w C y ∧ ∀ k h, h.IsHomogeneous k → (∃ y', MatrixSubfieldCondition_3 C w h y') → MatrixSubfieldCondition_3 C w h y
def HeightCanonCondition : Prop := SubgroupPrimeCondition_5 fun {D} C _ _ u w _ _ _ => ∀ S, MatrixMatrixCondition_2 S → ∀ Q y y' θ θ', IsAlgebraicInlIdentityCondition D Q → subgroupInProof_3 C w y → matrixInProof_3.submoduleAddSubmonoid w C 3 0 y y' →
  Val C S u y θ → Val C S u y' θ' → aeval θ' Q = aeval θ Q ∧ aeval θ Q ∈ u.j.range
def SubgroupZModModelCondition_9 : Prop := AdelicGaloisAction.modelInProof_2 → PrimeMvPolynomialCondition_5 → SubmoduleIsDomainCondition → PrimrecSubringCondition → SubmonoidInrGtCondition → PtsCardCarrierCondition → ContainsSpecialLinearCardCondition → MatrixLiftCondition_6 → HeightCanonCondition
def NumberFieldGeneralPositionCondition_2 : Prop := PadicFrobenius.SubgroupTopCondition_2 fun {D C p _} e _ => ∃ ε : ℤˣ, ∀ (u : mvPolynomialInProof_6 p), u.v = e.v → u.K = e.K → ∀ σ ∈ u.G ∅, ∀ (z : ℤ_[p]ˣ) (a : FlipCondition D.n ℤ_[p]),
  ApprSubringCondition σ z → intermediateFieldMatrix C σ D.y₀ D.y₀ a → (evalEqFderivGt a).map u.j =
    1 + (u.j z.1.1 ^ ε.1 - 1) • D.natDegreeNeEval_2 D.y₀ + (u.j z.1.1 ^ (-ε.1) - 1) • D.pm D.y₀
def TopSubgroupCondition_2 (S : EvenAevalIdentityValuationData) : Prop := ∀ D, Top.CastAddCondition D → ∃ (g : PadicFrobenius.subgroupInProof_12 D (S.C D)) (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ (p : ℕ) [Fact p.Prime], c < p →
  (∀ v : MatrixSubmoduleArithmeticAction p, ToMonoidHomUnderTheory.affineHeightIdeal v → v.σ ζ = ζ → ∃ e : PadicFrobenius.padicAlgCl D (S.C D) p, e.v = v ∧ e.tosubgroupInProof_12 = g) ∧ ∀ (u : mvPolynomialInProof_6 p) w, submoduleInProof_12 u w → ζ ∈ u.j.range →
    Sub u g ∧ ∃ δ 𝒜 Φ, matrixInProof_3.SubMembershipCoprimeRedUData w (S.C D) g.r 3 D.y₀ g.𝔱 δ ∧ matrixInProof_3.IntermediateFieldLiftCoprimeData w (S.C D) g.s g.H 𝒜 Φ g.𝒢 D.y₀ δ
def UniformBoundsGeneralPosition (S : EvenAevalIdentityValuationData) : Prop := ∀ D, Top.CastAddCondition D → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ (p : ℕ) [Fact p.Prime] (u : mvPolynomialInProof_6 p) w AevalIffMatrixCondition Q y y' θ θ',
  c < p → ToMonoidHomUnderTheory.affineHeightIdeal u.v → ζ ∈ u.j.range → submoduleInProof_12 u w → MatrixMatrixCondition_2 AevalIffMatrixCondition → IsAlgebraicInlIdentityCondition D Q → matrixInProof_3.MvPolynomialIsHomogeneousCondition_4 w (S.C D) y → matrixInProof_3.MvPolynomialIsHomogeneousCondition_4 w (S.C D) y' →
    Val (S.C D) AevalIffMatrixCondition u y θ → Val (S.C D) AevalIffMatrixCondition u y' θ' → aeval θ' Q = aeval θ Q
def CanonicalHeightsBaseCondition : Prop := AdelicGaloisAction.modelInProof_2 → PrimeMvPolynomialCondition_5 → MatrixRangeCondition → PowerSeriesSubringCondition → UMvPolynomialCondition → SubmoduleIsDomainCondition → PrimrecSubringCondition → SubmonoidInrGtCondition → SubmoduleSubalgebraCondition_3 → PtsCardCarrierCondition → ContainsSpecialLinearCardCondition → HeightCanonCondition → ∀ S, TopSubgroupCondition_2 S → UniformBoundsGeneralPosition S
def SubalgebraCondition_20 : Prop := SpecialPointFrobenius.FiniteDimensionalSubmoduleMatrix → SpecialPointFrobenius.SubMembershipValuationCondition → PrimeMvPolynomialCondition_10 → MatrixRangeCondition → PrimrecSubringCondition → PtsCardCarrierCondition → NumberFieldGeneralPositionCondition_2 → ∀ S, TopSubgroupCondition_2 S → UniformBoundsGeneralPosition S → IsAlgClosedCharZeroCondition_7 S

end PureShimura.PadicPlaces
