import P.GaussianGeometryMethod.UltralimitSequences.ResPrimes

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ}

def DisjointRenamingCondition (I : Finset MixedAlphabetIndex) (g : subgroupEquiv) : Prop := ∃ K : Finset MixedAlphabetIndex, Disjoint I K ∧ Renaming g.1 K

def SubmoduleFinrankBoundCondition_2 (S : PrimesPminLogPminData d n) (I : Finset MixedAlphabetIndex) (y : A.M.F) (e m : ℝ) : Prop :=
  S.EvalGtNcardCondition m fun P => ∃ (Γ : Type) (E : MixedSampleSpace → Γ) (w : (A.res P).M.F), Indep E (ResidueGeometry.submoduleSize I) ∧
    (∀ h : subgroupEquiv, moveVar h E = E → h • w = w) ∧ dist (A.reduceFiltration P y) w ≤ e

def NatDegreeBoundedDegreeCondition_2 (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → submoduleInProof_16) (y : A.M.F)
    (e p m : ℝ) : Prop :=
  S.EvalGtNcardCondition m fun P => ∀ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), ZModCondition ((P : ℕ) ^ n) F E p →
    ∃ w : (A.res P).M.F, (∀ h : subgroupEquiv, (∀ α, moveVar h (E α) = E α) → h • w = w) ∧ dist (A.reduceFiltration P y) w ≤ e

def LeadInlCarrier (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ] (I : Finset MixedAlphabetIndex) (F : σ → submoduleInProof_16)
    (g : subgroupEquiv) (p m : ℝ) : Prop :=
  S.EvalGtNcardCondition m fun P => ∃ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), ZModCondition ((P : ℕ) ^ n) F E p ∧
    Indep (fun ω α => moveVar g⁻¹ (E α) ω) (ResidueGeometry.submoduleSize I)

structure SubgroupEquivBoxPminData (S : PrimesPminLogPminData d n) (I : Finset MixedAlphabetIndex) (Φ : A.M.F → ℝ) (a a' μ : ℝ) : Prop where
  box : ∀ y z : A.M.F, S.SubmoduleCondition y → S.SubmoduleCondition z → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ (g : subgroupEquiv) (y : A.M.F), DisjointRenamingCondition I g → S.SubmoduleCondition y → Φ y - a' * radius y.shiftByNegFirstMoment ≤ Φ (g • y)
  le : ∀ y : A.M.F, S.SubmoduleCondition y → Φ y ≤ a * radius y.shiftByNegFirstMoment

end Arithmetic.E.UnivFilterCondition
