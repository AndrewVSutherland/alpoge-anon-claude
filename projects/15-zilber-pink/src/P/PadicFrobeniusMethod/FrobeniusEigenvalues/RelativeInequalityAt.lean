import P.PadicFrobeniusMethod.FrobeniusEigenvalues.CoprimeMulRightRightDivisibleHull
import P.PadicFrobeniusMethod.TorusFrobeniusComparison.Module
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SubSmulEqNegOfAddEqZeroRight
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PostCarrier

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.EvalNodalAtNodeSpectralNormEqNormTheory
open Matrix PureShimura PureShimura.PadicFrobenius PureShimura.PadicFrobenius.hMap_11 PureShimura.Dt
open PureShimura.L (MvPolynomialIsHomogeneousCondition)
open PureShimura.SubgroupZModCondition (subringInProof isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
def ofRealIdentity_4 (n : ℕ) : ℕ := ((n + 1) ^ n).factorial * n.factorial
def PrimeDetCondition : Prop := ∀ n (L : LieLattice n) (q : ℕ) [Fact q.Prime] (x : (FlipCondition n ℚ_[q])ˣ), (isKillingDistinct L ℚ).det ≠ 0 → MvPolynomialIsHomogeneousCondition L x.1 →
  (∃ f : Polynomial ℚ_[q], f.Separable ∧ Polynomial.aeval x.1 f = 0) → ∃ τ : (FlipCondition n ℚ_[q])ˣ, τ.1 ∈ B.U L ℚ_[q] ∧
    (∀ η, Commute η x → Commute η τ) ∧ ∃ j : ℕ, ∀ (k : ℕ) a b, ‖((x ^ ofRealIdentity_4 n * τ) ^ k).1 a b‖ ≤ q ^ j ∧ ‖((x ^ ofRealIdentity_4 n * τ) ^ k)⁻¹.1 a b‖ ≤ q ^ j
section
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime]
def LargePrimeConstPredAt {X : Prop} {Q : ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime], padicAlgCl D C p → ℕ → Prop} (_ : X = SubgroupTopCondition_2 Q) (e : padicAlgCl D C p)
    (c : ℕ) : Prop := Q e c
def addSubgroupLam (e : padicAlgCl D C p) (c : ℕ) : Prop := ∀ P γ θ g N N₁ N₂ (T : Subgroup (U D.n p)), CardSubMembershipCondition e P γ θ g N N₁ → g.1 ∈ subgroupZMod D p →
  (∀ t ∈ T, AddSubgroupCondition N₂ t ∧ ∀ η, η = θ ∨ ZsImpl e γ θ η → Commute η t) → ∀ (ι : Type) (s : Finset ι) (t : ι → U D.n p),
    (∀ i ∈ s, t i ∈ T ∧ (t i).1 ∈ subgroupZMod D p) → (N * p) ^ c < s.card → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ AddSubgroupCondition 1 (g⁻¹ * ((t i)⁻¹ * t j) * g)
end
def subringInProof_3 (Q : ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime], padicAlgCl D C p → Prop) : Prop :=
  ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) (p : ℕ) [Fact p.Prime] (e : padicAlgCl D C p), 3 < p → Q e
def BinaryPolynomialTopCondition : Prop := subringInProof_3 fun e => ∀ c₁ c₂ c₃ c₄ diagonalInProof_6, LargePrimeConstPredAt (rfl : AddSubgroupMatrixCondition = SubgroupTopCondition_2 _) e c₁ → LargePrimeConstPredAt (rfl : PadicFrobenius.SubmoduleIsHomogeneousCondition = SubgroupTopCondition_2 _) e c₂ → LargePrimeConstPredAt (rfl : MvPolynomialAnalyticOnNhdCondition = SubgroupTopCondition_2 _) e c₃ →
  LargePrimeConstPredAt (rfl : CardNcardCondition_2 = SubgroupTopCondition_2 _) e c₄ → LargePrimeConstPredAt (rfl : AtTopSubmonoidCondition = SubgroupTopCondition_2 _) e diagonalInProof_6 → addSubgroupLam e (2 * c₄ + diagonalInProof_6 + 1)
def SubringRelativeInequalityAtCondition : Prop := subringInProof_3 fun {D C p _} e => ∀ c c₁ c₂ c₃, E.SubfieldExplicitInequalities D → addSubgroupLam e c → LargePrimeConstPredAt (rfl : AddSubgroupMatrixCondition = SubgroupTopCondition_2 _) e c₁ → LargePrimeConstPredAt (rfl : PadicFrobenius.SubmoduleIsHomogeneousCondition = SubgroupTopCondition_2 _) e c₂ →
  0 < c₃ → LargePrimeConstPredAt (rfl : SubsemiringDepCoprimeCondition = SubgroupTopCondition_2 _) e c₃ → ∀ (P : Pt e) b γ u t θ N (w : ℕ → memPts D.n) w' 𝔱 U x, BsImpl P b γ → C.SrcTgtCoreConditionToRData e.v.σ P.y P.y u → subfieldInProof_3 u γ →
    Nat.Coprime N p → PadicFrobenius.intermediateFieldInProof D t θ N → ad D.L ℝ P.y *ᵥ isAdicCompleteIdeal (zeroLocusGt t) = 0 → subfieldInProof_3 (fun M => (w M).1) w' → submoduleInProof_49 e γ θ w'⁻¹ 𝔱 →
    x ∈ D.submoduleSubmodule U P.y → (∀ z ∈ 𝔱, w' *ᵥ isAdicCompleteIdeal_2 p z ∈ submoduleInProof_120 p U) → (∀ M, subringInProof p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, isAlgebraicIff (w M).1 *ᵥ a ∈ U) →
    ∀ c', c ≤ c' → EffectiveWitnesses.SubmoduleSubmoduleSubringCondition_2 (ofRealIdentity_4 D.n) p ((N * p) ^ c') U t P.y x u w 𝔱
def subringInProof_20 (n : ℕ) : ℕ := (4 * EvalMatrixSingleCondition.K n + 1) ^ n
def polynomialInProof_5 (n k : ℕ) : ℕ := (n * (subringInProof_20 n * (4 * EvalMatrixSingleCondition.K n) + 1) ^ (4 * EvalMatrixSingleCondition.K n) + 1 + 1) * (4 * EvalMatrixSingleCondition.K n) * subringInProof_20 n + n * (n * (k * (subringInProof_20 n * (4 * EvalMatrixSingleCondition.K n))))
def subringMvPowerSeries_2 (n k : ℕ) : ℕ := ((2 * polynomialInProof_5 n k + 3) * polynomialInProof_5 n k * 2 * k + 1) * (n * n + 1)
def SubringRelativeInequalityAtCondition_2 : Prop := subringInProof_3 fun {D C p _} e => ∀ c c₂ c₃ r₀ c₁ c', E.SubfieldExplicitInequalities D → addSubgroupLam e c → LargePrimeConstPredAt (rfl : PadicFrobenius.SubmoduleIsHomogeneousCondition = SubgroupTopCondition_2 _) e c₂ → LargePrimeConstPredAt (rfl : SubsemiringDepCoprimeCondition = SubgroupTopCondition_2 _) e c₃ →
  0 < r₀ → c₁ + (1 + c + c₁) * (subringMvPowerSeries_2 D.n (ofRealIdentity_4 D.n) + (subringMvPowerSeries_2 D.n (ofRealIdentity_4 D.n) + 1) * subringMvPowerSeries_2 D.n (ofRealIdentity_4 D.n)) ≤ c' →
  ∀ (P : Pt e) b γ u E f x w 𝔱 δ₀ δ, BsImpl P b γ → C.SrcTgtCoreConditionToRData e.v.σ P.y P.y u → subfieldInProof_3 u γ → MulFinTwoEtaFinTwoTheory.SubmoduleParSubalgebraMatrixBindData C e.v r₀ P.y u c₁ E f x w 𝔱 δ₀ δ →
    EffectiveWitnesses.AdjoinIsIntegralCondition p (p ^ c') δ

end PureShimuraBounds.EvalNodalAtNodeSpectralNormEqNormTheory
