import P.PureShimuraBounds.PolydiscPointCounting.ContainsSpecialLinear
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.IsNilpotentMinpoly

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.EffectiveWitnesses
open Matrix PureShimura PureShimura.PadicFrobenius NumberField
open PureShimura.SubgroupZModCondition (MatrixSubmoduleArithmeticAction MvPolynomialIsHomogeneousCondition_2 natDegreeBound isAlgebraicIff)
open PureShimura.MulFinTwoEtaFinTwoTheory (SubmoduleParSubalgebraMatrixBindData ValuationCondition CoeffEvalCondition)
def AdjoinIsIntegralCondition {D : Dt} (p E : ℕ) (δ : FlipCondition D.n ℚ) : Prop :=
  (NumberFieldDifferentiableOnCondition → ∃ η ∈ Algebra.adjoin ℚ {δ}, δ ∈ Algebra.adjoin ℚ {η} ∧ D.Hom D η ∧ (∃ N ≤ E, ∃ j, MvPolynomialIsHomogeneousCondition_2 (N * p ^ j) η) ∧
    ∃ N ≤ E, 0 < N ∧ IsIntegral ℤ ((N : ℚ) • η)) ∧ True
def SubringEncardCondition {D : Dt} (m p E : ℕ) (t : MatrixMvPolynomialCondition D.n ℤ) (γ : ℕ → FlipCondition D.n ℤ) (w : ℕ → memPts D.n) (𝔱 : CoeffConstantZeroCondition D.n) : Prop := 0 < m ∧
  ∀ (N : ℕ) (g : FlipCondition D.n ℚ), SubgroupZModCondition.subringInProof p N → D.Hom D g → g *ᵥ zeroLocusGt t = zeroLocusGt t → MvPolynomialIsHomogeneousCondition_2 N g → (∃ A, isAlgebraicIff (γ (N ^ 2)) * g = g * isAlgebraicIff A) →
    Set.encard {Λ : Set (FlipCondition D.n ℚ) | ∃ (s : FlipCondition D.n ℚ) (d : ℕ), D.Hom D s ∧ (∀ a ∈ 𝔱, s *ᵥ a = a) ∧ d.Coprime N ∧ MvPolynomialIsHomogeneousCondition_2 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : FlipCondition D.n ℤ), d'.Coprime N ∧ (d' : ℚ) • B = s ^ m * isAlgebraicIff (w (N ^ 2))⁻¹.1 * g * isAlgebraicIff A}} ≤ E
def SubmoduleSubmoduleSubringCondition_2 {D : Dt} (m p E : ℕ) (U : CoeffConstantZeroCondition D.n) (t : MatrixMvPolynomialCondition D.n ℤ) (y x : MatrixMvPolynomialCondition D.n ℝ) (γ : ℕ → FlipCondition D.n ℤ) (w : ℕ → memPts D.n) (𝔱 : CoeffConstantZeroCondition D.n) : Prop :=
  SubringEncardCondition m p E t γ w 𝔱 ∧ x ∈ D.submoduleSubmodule U y ∧ 𝔱 ≤ U ∧ (∀ M, SubgroupZModCondition.subringInProof p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, isAlgebraicIff (w M).1 *ᵥ a ∈ U) ∧ True
def ofRealIdentity_4 (n : ℕ) : ℕ := ((n + 1) ^ n).factorial * n.factorial
variable (S : EvenAevalIdentityValuationData) (D : Dt) (R : ℕ)
section
variable (r₀ : ℕ) [Fact r₀.Prime]
def IsAlgebraicSubringCondition_3 (c c' : ℕ) (ζ : ℂ) : Prop := 0 < c ∧
  IsAlgebraic ℚ ζ ∧ ∀ p (v : MatrixSubmoduleArithmeticAction p) y γ, ToMonoidHomUnderTheory.affineHeightIdeal v → MulFinTwoEtaFinTwoTheory.subringInProof_5 D r₀ y → expSym r₀ (γ r₀) 1 → c' < p → v.σ ζ = ζ → ValuationCondition (S.C D) v y →
    (S.C D).SrcTgtCoreConditionToRData v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, SubmoduleParSubalgebraMatrixBindData (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ natDegreeBound c p ∧ AdjoinIsIntegralCondition p (p ^ c') δ
def SubringSubalgebraCondition_8 (c c' m : ℕ) : Prop := 0 < c ∧
  ∀ y k η U (t : MatrixMvPolynomialCondition D.n ℤ) (B : ℕ), MulFinTwoEtaFinTwoTheory.subringInProof_5 D r₀ y → (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η → GeneralPositionImpl D U t y → D.MatrixSubmoduleCondition U B →
  (∀ i, |t i| ≤ B) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧ (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : MatrixSubmoduleArithmeticAction p) γ, ToMonoidHomUnderTheory.affineHeightIdeal v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).SrcTgtCoreConditionToRData v.σ y y γ → expSym r₀ (γ r₀) 1 → CoeffEvalCondition r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, SubmoduleParSubalgebraMatrixBindData (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ natDegreeBound c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        SubmoduleSubmoduleSubringCondition_2 m p E U t y x γ w 𝔱
def PostCarrier : Prop := (∃ c, ∃ c' ≤ R, ∃ ζ, IsAlgebraicSubringCondition R ζ ∧ IsAlgebraicSubringCondition_3 S D r₀ c c' ζ) ∧
  (Lie.SubmoduleColIdentityCondition D.L → ∃ c, ∃ c' ≤ R, SubringSubalgebraCondition_8 S D r₀ c c' (ofRealIdentity_4 D.n))
end

end PureShimuraBounds.EffectiveWitnesses
