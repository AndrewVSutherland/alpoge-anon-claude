import P.EffectiveAbelianVarieties.AnalyticCones.AddMonoidCont
import P.EffectiveAbelianVarieties.AnalyticCones.ValuationSubring

open AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Module
noncomputable section
namespace ThetaConstants.repEqZero

variable {K M L : snocLast} [NumberField K] [NumberField M] [NumberField L] {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ}
  {ε : ℚ → AlgebraicNumbers} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier (Fin g)}

structure subfieldInProof_2 (X : Ab M e ε (Fin g)) (π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A) (W : Matrix n n ℂ)
    (φ : ι → ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier (Fin g)) (l : ℕ) : Prop where
  factorialBoundIdentity : KerIsOfFinAddOrderRangeKerData A X π
  sg : subringMvPolynomial W
  iso : subsemiringDep W X.Ω φ l
  gEqInl : ∀ x : ι → ZmultiplesCarrier (Fin g), ∃ a, ∀ i, φ i a = x i
  low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ ChartsAndUniformization.submoduleInProof_19 n
  up : ∀ a ∈ ChartsAndUniformization.submoduleInProof_19 n, ∀ i, π (l • φ i a) = 0

def KInProof (ε : ℚ → AlgebraicNumbers) (π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A) (φ : ι → ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier (Fin g)) (γ : DualCondition K) :
    Prop :=
  subgroupRingAut A ε γ ∧ ∃ c : ℕ, c ≠ 0 ∧ ∀ (N : ℕ) (U : ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin g)), c ∣ N →
    (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (subIsSymm a b)) = ε (subIsSymm (U a) (U b))) →
    ∃ U' : ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier n, (∀ i a, φ i (U' a) = U (φ i a)) ∧
      ∀ a, 8 • a ∈ ChartsAndUniformization.submoduleInProof_19 n → U' a - a ∈ ChartsAndUniformization.submoduleInProof_19 n

def PrimeAlgebraicNumbersCondition {C : Type} [AddCommGroup C] (w : DualCondition K → C → C) (m : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (i : AlgebraicNumbers →+* PadicAlgCl p) (γ : DualCondition K), m < p → SubalgebraMatrixCondition i 1 γ.1 →
    ∀ (N : ℕ) y, ¬ p ∣ N → N • y = 0 → w γ y = y

end ThetaConstants.repEqZero

end
