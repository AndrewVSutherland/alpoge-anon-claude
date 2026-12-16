import P.GaussianGeometryMethod.LiftsAndGenerators.LiftGenerators

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction
open ArithmeticProofFramework.ResidueGeometry (pairVariables submoduleSize)
open Arithmetic.E (submoduleInProof_16 ZModCondition)

def DifferentiableOnIccCondition (I₀ : Finset MixedAlphabetIndex) (g : subgroupEquiv) : Prop := moveVar g (submoduleSize I₀) = submoduleSize I₀

namespace SubReadSurjReadData
variable {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
def SubmoduleFinrankBoundCondition_3 (I₀ I : Finset MixedAlphabetIndex) (y : A.M.F) (δ e m : ℝ) : Prop :=
  S.EvalGtNcardCondition m fun P => ∃ (Γ : Type) (E : MixedSampleSpace → Γ) (x : (A.finrankBound P).M.F), Indep E (submoduleSize I) ∧
    (∀ h : subgroupEquiv, DifferentiableOnIccCondition I₀ h → moveVar h E = E → h • x = x) ∧
    (∀ g : subgroupEquiv, DifferentiableOnIccCondition I₀ g → Indep (moveVar g E) (pairVariables E (submoduleSize I₀)) → dist x (g • x) ≤ δ) ∧ dist (A.resInProof P y) x ≤ e
def ZModConditionSubmoduleCondition (I₀ I : Finset MixedAlphabetIndex) (F : 𝒜 → submoduleInProof_16) (g : subgroupEquiv) (p m : ℝ) : Prop :=
  S.EvalGtNcardCondition m fun P => ∃ E : FilterPrimesPrimesCondition A n P 𝒜, ZModCondition ((P.1 : ℕ) ^ n) F E p ∧ ∃ (Γ : Type) (V : MixedSampleSpace → Γ), Indep V (submoduleSize I) ∧
    ∀ h : subgroupEquiv, DifferentiableOnIccCondition I₀ h → moveVar h V = V → ∀ α, moveVar h (moveVar g (E α)) = moveVar g (E α)
end SubReadSurjReadData

def inlElim {R 𝒮 𝒜 σ : Type} [Zero R] (w : σ → 𝒮 ⊕ 𝒜 → R) : σ ⊕ σ → 𝒮 ⊕ 𝒜 ⊕ 𝒜 → R
  | .inl α => Sum.elim (w α ∘ .inl) (Sum.elim (w α ∘ .inr) 0)
  | .inr α => Sum.elim (w α ∘ .inl) (Sum.elim 0 (w α ∘ .inr))

def SubmoduleSubgroupEquivCondition_10 : Prop := ∀ {Γ : Type} (E : MixedSampleSpace → Γ) (I K K' : Finset MixedAlphabetIndex) (g : subgroupEquiv), Disjoint I (K ∪ K') → Disjoint K' K →
  DependsOn E ((I ∪ K : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) → ResidueGeometry.EquivPermCondition g K K' → Indep E (submoduleSize I) →
  DifferentiableOnIccCondition I g ∧ Indep (moveVar g E) (submoduleSize (I ∪ K))
def NeZeroSubmoduleCondition_13 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → submoduleInProof_16) (I I' : Finset MixedAlphabetIndex)
  (E₀ : σ → MixedSampleSpace → ZMod q) (p : ℝ), (∀ α, DependsOn (V α) (I' : Set MixedAlphabetIndex)) → Disjoint I I' → ZModCondition q V E₀ p →
  ∃ (E : σ → MixedSampleSpace → ZMod q) (J : Finset MixedAlphabetIndex), ZModCondition q V E p ∧ Disjoint I J ∧ ∀ α, DependsOn (E α) (J : Set MixedAlphabetIndex)
def SubmoduleSubgroupEquivCondition_11 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (F : 𝒜 → submoduleInProof_16)
  (I₀ I : Finset MixedAlphabetIndex) (g : subgroupEquiv) (y : A.M.F) (e p m m' : ℝ), S.NatDegreeBoundedDegreeCondition_2 F y e p m → S.ZModConditionSubmoduleCondition I₀ I F g p m' →
  S.SubmoduleFinrankBoundCondition_3 I₀ I (g • y) (2 * (radius y.shiftByNegFirstMoment + e)) e (m + m')
def SubmoduleIndepCondition_3 : Prop := ∀ {K : Type} [Field K] (W : GaussianGeometry K) {Γ : Type} (E : MixedSampleSpace → Γ) (I₀ : Finset MixedAlphabetIndex) (x : W.M.F)
  (δ : ℝ), Indep E (submoduleSize I₀) → (∀ h : subgroupEquiv, DifferentiableOnIccCondition I₀ h → moveVar h E = E → h • x = x) →
  (∀ g : subgroupEquiv, DifferentiableOnIccCondition I₀ g → Indep (moveVar g E) (pairVariables E (submoduleSize I₀)) → dist x (g • x) ≤ δ) →
  (∀ h : subgroupEquiv, DifferentiableOnIccCondition I₀ h → dist x (h • x) ≤ 2 * δ) ∧ ∀ g g' : subgroupEquiv, DifferentiableOnIccCondition I₀ g → DifferentiableOnIccCondition I₀ g' →
    Indep (moveVar g E) (pairVariables E (submoduleSize I₀)) → Indep (moveVar g' (pairVariables (moveVar g E) E)) (pairVariables (pairVariables (moveVar g E) E) (submoduleSize I₀)) →
    dist (x ⊞₂ g • x) (g' • (x ⊞₂ g • x)) ≤ √2 * δ
def SubgroupEquivCardCondition_3 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) (I₀ I : Finset MixedAlphabetIndex) (y : A.M.F) (δ e m : ℝ), I₀ ⊆ I →
  S.SubmoduleCondition y → S.SubmoduleFinrankBoundCondition_3 I₀ I y δ e m →
  (∃ g : subgroupEquiv, E.UnivFilterCondition.DisjointRenamingCondition I g ∧ S.SubmoduleFinrankBoundCondition_3 I₀ I (y ⊞₂ g • y) (√2 * δ) (2 * e + S.algebraicIndependentEqZero) (m + S.lamBinEntropy_2)) ∧
  (m + S.lamBinEntropy_2 < S.card → ∀ h : subgroupEquiv, DifferentiableOnIccCondition I₀ h → dist y (h • y) ≤ 2 * δ + 2 * e + S.algebraicIndependentEqZero)
def SubgroupEquivCondition_2 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) (I₀ I : Finset MixedAlphabetIndex) (Φ : A.M.F → ℝ) {j₀ : ℕ}
  (h : Fin j₀ → subgroupEquiv) (a₀ a₁ a' μ : ℝ), I₀ ⊆ I → (∀ l, DifferentiableOnIccCondition I₀ (h l)) → S.SubgroupEquivBoxPminData I Φ h a₀ a₁ a' μ → 0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a' →
  0 ≤ μ → ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D δ e m : ℝ), A.FamIsClosedIInterData ρ D y → 2 ^ j * ρ ≤ S.ratFuncSubmodule → 2 ^ j * (D + S.lamBinEntropy) ≤ S.TrdegOverCondition →
  S.SubmoduleFinrankBoundCondition_3 I₀ I y δ e m → 0 ≤ δ → 0 ≤ e → m + (j + 1) * S.lamBinEntropy_2 < S.card →
  Φ y ≤ (a₀ + j * a') * radius y.shiftByNegFirstMoment + a₁ * (2 * δ / √2 ^ j + 2 * (e + S.algebraicIndependentEqZero)) + μ

def HeightTransferCondition_56 : Prop := NumberFieldCondition_3 → SubmoduleSubgroupEquivCondition_11
def HeightTransferCondition_53 : Prop := SubmoduleSubgroupEquivCondition_10 → SubmoduleIndepCondition_3
def HeightTransferCondition_55 : Prop := NumberFieldCondition_3 → HeightTransferImpl → SubmoduleSubgroupEquivCondition_10 → SubmoduleIndepCondition_3 → SubgroupEquivCardCondition_3
def HeightTransferCondition_54 : Prop := HeightTransferImpl → SubgroupEquivCardCondition_3 → SubgroupEquivCondition_2

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
