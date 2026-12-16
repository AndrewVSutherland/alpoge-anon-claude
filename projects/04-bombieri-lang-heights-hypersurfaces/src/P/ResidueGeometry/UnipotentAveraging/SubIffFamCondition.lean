module
public import P.ResidueGeometry.ResidueFamilies.IncLift
public import P.ResidueGeometry.ScaleRegimes.SitesLam
public import P.ResidueGeometry.ScaleRegimes.SubIffFamCondition

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
variable [Arithmetic.AbsoluteValueCastCondition.subringInProof]
open RadialMetricAction
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (n C₀ : ℕ)
def _root_.Arithmetic.AbsoluteValueCastCondition.SubIffFamCondition_3 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (V : MixedSampleSpace → ℤ), MatrixPosCardBitsData s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.logHeightLeFinrank_2 n C₀ (ex n j)) →
  ∃ y, IsRat d y (s.t + 1) (s.lam ^ c) ∧ RedAlgebraMapMapAlgebraMapOnFunData 𝒮 (s.erImpl a) (s.erImpl a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
variable (n C₀)
def _root_.Arithmetic.AbsoluteValueCastCondition.KeepKeepData (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ 𝒮 : FamImpl A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ EvalGtNcardCondition (s.erImpl a) fun p => ∃ yo, submoduleInProof_7 (𝒮 p).T j (s.erImpl a * s.lam) yo ∧
    PderivGtCondition (𝒮 p).T s j (s.erImpl a * s.lam) (s.logHeightLeFinrank_2 n C₀ (ex n j)) yo ∧
    dist (A.reduceFiltration p.1 y) ((𝒮 p).evalEqZero_2 (yo (coordVar (s.logHeightLeFinrank_2 n C₀ (ex n j + 1)) l))) ≤ s.erImpl a * s.lam
def _root_.Arithmetic.AbsoluteValueCastCondition.SubIffFamCondition_2 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ 𝒮 : FamImpl A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ EvalGtNcardCondition (s.erImpl a) fun p => ∃ yh, SubmoduleSubmoduleConditionCondition (𝒮 p).T j (s.erImpl a * s.lam) yh ∧
    ∀ E, FilterPrimesPrimesCondition s E (lieLeNorm (coordVar (s.logHeightLeFinrank_2 n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.reduceFiltration p.1 y) ((𝒮 p).evalEqZero_2 (yh E)) ≤ s.erImpl a * s.lam
def _root_.Arithmetic.AbsoluteValueCastCondition.SubIffFamCondition (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ 𝒮 : FamImpl A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧
    RedAlgebraMapMapAlgebraMapOnFunData 𝒮 (s.erImpl a) (s.erImpl a * s.lam) y (fun p => (𝒮 p).T.q j) (lieLeNorm (coordVar (s.logHeightLeFinrank_2 n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
variable (n C₀)
def _root_.Arithmetic.AbsoluteValueCastCondition.SubIffFamCondition_4 (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (z : ℝ), 10 * s.logSubIff n C₀ ≤ z →
  z ≤ C₁ * s.J → IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.G j) z (s.erImpl a) (s.valuationIdentity_5 * j * z + s.lam ^ c)
end ArithmeticProofFramework.ResidueGeometry
