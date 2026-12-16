import P.PadicFrobeniusMethod.FrobeniusEigenvalues.TopCanonicalHeightsCondition
import P.PadicFrobeniusMethod.LocalFrobeniusData.MatrixCoprimeCondition
import P.PureShimuraVarieties.LieLattices.Ext

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix
open Lie (IsUnitCondition)

def CoprimeSubalgebraConditionCondition : Prop := ∀ (p m : ℕ) (R : Type) [CommRing R] (t : Fin m → R), IsRegularIsAdicCompleteCondition p R →
  (∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧
    ∀ i, f (MvPolynomial.X i) = Ideal.Quotient.mk _ (t i)) → ∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B →
  (p : B) ∈ I → ∀ (x : R →+* B ⧸ I) (τ : Fin m → B), (∀ i, Ideal.Quotient.mk I (τ i) = x (t i)) →
    ∃! x' : R →+* B, (Ideal.Quotient.mk I).comp x' = x ∧ ∀ i, x' (t i) = τ i
def IntegralBoundCenCondition : Prop := ∀ n l (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l), ChevalleyGroups.Std H → ∃ N : ℕ, 0 < N ∧ (∀ g : FlipCondition n ℂ, IsUnitCondition H.L g → g ^ N ∈ ChevalleyGroups.G H ⊤ ⊤ ∧
  ∀ k ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring ℂ), g * k * g⁻¹ ∈ ChevalleyGroups.G H ⊤ ⊤) ∧
  ∃ cl : FlipCondition n ℂ → Fin N, ∀ g g', IsUnitCondition H.L g → IsUnitCondition H.L g' → cl g = cl g' → g * g'⁻¹ ∈ ChevalleyGroups.G H ⊤ ⊤
def PrimeAddSubmonoidCondition : Prop := ∀ n (L : LieLattice n) (α : FlipCondition n ℚ) (N : ℕ), (isKillingDistinct L ℚ).det ≠ 0 → IsUnitCondition L α → 0 < N →
  (∀ i j, ((α - 1) i j / 3).den.Coprime 3) → ∃ s u : FlipCondition n ℂ, IsUnitCondition L s ∧ IsUnitCondition L u ∧ matrixInProof_3.idealEqFinrank α = s ^ N * u ^ N ∧
    ∀ W : Submodule ℂ (MatrixMvPolynomialCondition n ℂ), (∀ x, ∀ y ∈ W, ad L ℂ x *ᵥ y ∈ W) → (∀ y ∈ W, matrixInProof_3.idealEqFinrank α *ᵥ y ∈ W) → ∀ y ∈ W, s *ᵥ y ∈ W ∧ u *ᵥ y ∈ W
def SubLieCondition : Prop := ∀ n (L : LieLattice n), (isKillingDistinct L ℚ).det ≠ 0 → ∃ c : ℕ, 0 < c ∧ ∀ (K : Type) [Field K] [CharZero K] (h : MatrixMvPolynomialCondition n K) (z : K),
  z ≠ 0 → (∃ s : Finset ℤ, Polynomial.aeval (ad L K h) (∏ i ∈ s, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0) →
  ∃ τ ∈ Submonoid.closure {u | ∃ x, IsNilpotent (ad L K x) ∧ u = IsNilpotent.exp (ad L K x)},
    ∀ (x : MatrixMvPolynomialCondition n K) (i : ℤ), ad L K h *ᵥ x = (i : K) • x → τ *ᵥ x = z ^ (c * i) • x
def MemPtsSubMembershipCondition_2 : Prop := DerivationCondition_11 fun p _ _ _ H μ Λ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : HasDerivAtCondition _ m' R') (η : R' →+* R) Γ,
  a'.SubringLamCondition p H μ Λ → DerivationSubmoduleDiagonalCondition H Λ Γ → AddSubgroupMonoEqZeroOfNegEqZeroOf H μ Γ → (∀ i, MvPowerSeriesLiftCondition H a a' (a.d i) (RingHom.id R) η Γ) → ∀ I (π : A) (x : R →+* A) y,
    RangeIsAlgClosedCondition p I π → distLeAdd (Ideal.span {π}) (x.comp η) y → ∃ x', distLeAdd (Ideal.span {π}) x x' ∧ x'.comp η = y
def AlgebraicNumbersIsAlgebraicCondition : Prop := ∀ (D : Dt) 𝔱, Top.CastAddCondition D → matrixInProof_3.ContainsSpecialLinearImpl D D.y₀ 𝔱 → E.SubfieldExplicitInequalities D ∧ ∃ (l : ℕ) (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData D.n l) (P : FlipCondition D.n ℂ), ChevalleyGroups.Std H ∧
  IsUnit P ∧ (∀ i j, IsAlgebraic ℚ (P i j)) ∧ (∀ x, P * ad H.L ℂ x = ad D.L ℂ (P *ᵥ x) * P) ∧
    ∀ x, ChevalleyGroups.AddSubgroupIsOpenDifferentiableOn H x → P *ᵥ x ∈ Submodule.span ℂ (comapIdentity '' (submoduleInProof_2 𝔱 : Set (MatrixMvPolynomialCondition D.n ℝ)))
def TopMatrixCondition_4 : Prop := ∀ (D : Dt) 𝔱, Top.CastAddCondition D → matrixInProof_3.ContainsSpecialLinearImpl D D.y₀ 𝔱 → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ p (e : Loc p), c < p →
  e.v.σ ζ = ζ → (∀ h ∈ Submodule.span ℂ (comapIdentity '' (submoduleInProof_2 𝔱 : Set (MatrixMvPolynomialCondition D.n ℝ))), (∀ (x : MatrixMvPolynomialCondition D.n ℂ) (l : ℂ), x ≠ 0 →
    ad D.L ℂ h *ᵥ x = l • x → ∃ k : ℤ, l = k) → ∃ δ', matrixInProof_3.DimFinrankCondition e.w 𝔱 3 h δ') → MatrixCoprimeCondition D p
def PrimeSubmonoidCondition : Prop := ChevalleyGroups.MvPolynomialCardCondition → ChevalleyGroups.SubfieldCountableCondition → IntegralBoundCenCondition
def SubalgebraDerivationCondition_8 : Prop := ChevalleyGroups.MorGtSubringCondition → PrimeAddSubmonoidCondition
def SubalgebraDerivationCondition_7 : Prop := ChevalleyGroups.MorGtSubringCondition → SubLieCondition
def SubalgebraDerivationCondition_4 : Prop := ChevalleyGroups.MvPolynomialCardCondition → ChevalleyGroups.NumberFieldFinrankCondition_2 → PointsUniformCondition → MatrixConditionMatrixCondition → ValuationConditionInlCondition → MemPtsSubMembershipCondition_2
def SubalgebraDerivationCondition_6 : Prop := ChevalleyGroups.MvPolynomialCardCondition → ChevalleyGroups.SubfieldCountableCondition → ChevalleyGroups.ForAllDataValuationSubringCondition_2 → E.DerivationCondition → AdelicGaloisAction.SubsemiringDepMatrixCondition_4 → SubringCountableCondition → AlgebraicNumbersIsAlgebraicCondition → TopMatrixCondition_4
end PureShimura.PadicFrobenius
