import P.GaussianGeometryMethod.RandomIntegerVariables.Sized
import P.Framework.PrimePowerFiltrations.EquivariantRules.Box

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits

def SubmoduleCondition_46 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → submoduleInProof_16) (z : σ → ℝ) (π : ℝ),
  LocMeasureCondition Z z π → ∀ e : τ ↪ σ, LocMeasureCondition (Z ∘ e) (z ∘ e) π

def SubmoduleSizedCondition_3 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → submoduleInProof_16) (z : σ → ℝ) (π : ℝ),
  LocMeasureCondition Z z π → ∀ α, SizedImpl (Z α) (z α) π

def SubmoduleSubgroupEquivCondition_9 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → submoduleInProof_16) (z : σ → ℝ) (π : ℝ),
  LocMeasureCondition Z z π → ∀ g : subgroupEquiv, LocMeasureCondition (submoduleInProof_21 g Z) z π

def SubmoduleLocCondition_6 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → submoduleInProof_16) (z : σ → ℝ) (π π' : ℝ),
  LocMeasureCondition Z z π → (∀ α, Loc (Z' α)) → subalgebraMvPolynomial Z Z' π' → LocMeasureCondition Z' z (π + π')

def SubmoduleCondition_30 : Prop := ∀ {σ τ : Type} [Fintype σ] (Z Z' : σ → submoduleInProof_16) (π : ℝ), subalgebraMvPolynomial Z Z' π →
  ∀ f : τ → (σ → ℤ) → ℤ, subalgebraMvPolynomial (fun β ω => f β fun α => Z α ω) (fun β ω => f β fun α => Z' α ω) π

def SubmoduleSizedCondition_2 : Prop := ∀ (X : submoduleInProof_16) (x π : ℝ), SizedImpl X x π → eventProbability (fun ω => Real.exp x < |(X ω : ℝ)|) ≤ π

def SubmoduleDependsOnCondition_2 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → submoduleInProof_16) (z : σ → ℝ) (π : ℝ), LocMeasureCondition Z z π →
  ∀ (α : σ) (f : (σ → ℤ) → ℤ), DependsOn f ({α}ᶜ : Set σ) → ∀ N : ℝ,
    (∀ v : σ → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → |(f v : ℝ)| ≤ N) →
    LocMeasureCondition (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) z (π + 2 * N / Real.exp (z α))

def SubmoduleDisjointCondition : Prop := ∀ {τ : Type} [Fintype τ] (I : Finset MixedAlphabetIndex) (w : τ → ℝ),
  ∃ (V : τ → submoduleInProof_16) (I' : Finset MixedAlphabetIndex), Disjoint I I' ∧ DependsOnMeasureCondition V w I'

def SubmoduleDisjointCondition_2 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → submoduleInProof_16) (z : σ → ℝ) (π π' : ℝ)
  (V Y : τ → submoduleInProof_16) (w N : τ → ℝ) (I I' : Finset MixedAlphabetIndex),
  DependsOnMeasureCondition V w I' → Disjoint I I' → (∀ β, DependsOn (Y β) (I : Set MixedAlphabetIndex)) → (∀ α, DependsOn (Z α) (I : Set MixedAlphabetIndex)) →
  LocMeasureCondition Z z π → (∀ β, 0 ≤ N β) → eventProbability (fun ω => ∃ β, N β < |(Y β ω : ℝ)|) ≤ π' →
  LocMeasureCondition (Sum.elim Z fun β ω => V β ω + Y β ω) (Sum.elim z w) (π + π' + ∑ β, 2 * N β / Real.exp (w β))

def SubmoduleDisjointCondition_4 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z Z' : σ → submoduleInProof_16) (V V' : τ → submoduleInProof_16) (w : τ → ℝ)
  (I I' K K' : Finset MixedAlphabetIndex),
  DependsOnMeasureCondition V w I' → DependsOnMeasureCondition V' w K' → Disjoint I I' → Disjoint K K' → (∀ α, DependsOn (Z α) (I : Set MixedAlphabetIndex)) →
  (∀ α, DependsOn (Z' α) (K : Set MixedAlphabetIndex)) → castGtNeSec Z = castGtNeSec Z' → castGtNeSec (Sum.elim Z V) = castGtNeSec (Sum.elim Z' V')

def SubmoduleDependsOnCondition_4 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → submoduleInProof_16) (I : Finset MixedAlphabetIndex) (π : ℝ),
  (∀ α, DependsOn (Z α) (I : Set MixedAlphabetIndex)) → (∀ α, DependsOn (Z' α) (I : Set MixedAlphabetIndex)) → fderivEqAdd (castGtNeSec Z) (castGtNeSec Z') ≤ π →
  ∃ g : subgroupEquiv, Renaming g.1 I ∧ subalgebraMvPolynomial (submoduleInProof_21 g Z) Z' π

def SubmoduleLocCondition_5 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → submoduleInProof_16) (π : ℝ),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → fderivEqAdd (castGtNeSec Z) (castGtNeSec Z') ≤ π → ∃ g : subgroupEquiv, subalgebraMvPolynomial (submoduleInProof_21 g Z) Z' π

def SubmoduleSizedCondition : Prop := ∀ (X : submoduleInProof_16) (x π : ℝ), SizedImpl X x π → 0 ≤ x →
  ∃ g : subgroupEquiv, eventProbability (fun ω => moveVar g (ResidueGeometry.submoduleInProof_60 x 0) ω ≠ X ω) ≤ π

def SubmoduleExpCondition : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → submoduleInProof_16) (z : σ → ℝ) (π : ℝ), LocMeasureCondition Z z π →
  ∀ Q : σ → ℕ, (∀ α, 1 ≤ Q α) → MeasureSubgroupEquivCondition Z Q (π + ∑ α, if Q α = 1 then 0 else 2 * (Q α : ℝ) / Real.exp (z α))

def NeZeroSubmoduleCondition_6 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → submoduleInProof_16) (π : ℝ),
  (∀ α, Loc (Z α)) → MeasureSubgroupEquivCondition Z (fun _ => q) π → ∃ E, ZModCondition q Z E π

def NeZeroSubmoduleCondition_12 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → submoduleInProof_16) (I K : Finset MixedAlphabetIndex) (π : ℝ),
  (∀ α, DependsOn (Z α) (I : Set MixedAlphabetIndex)) → MeasureSubgroupEquivCondition Z (fun _ => q) π →
  ∃ (E : σ → MixedSampleSpace → ZMod q) (I' : Finset MixedAlphabetIndex), Disjoint K I' ∧ (∀ α, DependsOn (E α) ((I : Set MixedAlphabetIndex) ∪ I')) ∧ ZModCondition q Z E π

def NeZeroSubmoduleCondition_4 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z Z' : σ → submoduleInProof_16) (E : σ → MixedSampleSpace → ZMod q)
  (p π : ℝ), ZModCondition q Z E p → subalgebraMvPolynomial Z Z' π → ZModCondition q Z' E (p + π)

def NeZeroSubmoduleCondition_7 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → submoduleInProof_16) (E : σ → MixedSampleSpace → ZMod q) (p : ℝ),
  ZModCondition q Z E p → (∀ α, Loc (Z α)) → ∀ g : subgroupEquiv, ZModCondition q (submoduleInProof_21 g Z) (fun α => moveVar g (E α)) p

def NeZeroSubmoduleCondition_8 : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (q : ℕ) [NeZero q]
  (Z : σ → submoduleInProof_16) (E : σ → MixedSampleSpace → ZMod q) (p : ℝ) (Y : τ → submoduleInProof_16) (Φ : (σ → ZMod q) →+ (τ → ZMod q)),
  ZModCondition q Z E p → Function.Surjective Φ → (∀ ω, Φ (fun α => (Z α ω : ZMod q)) = fun β => (Y β ω : ZMod q)) →
  ZModCondition q Y (fun β ω => Φ (fun α => E α ω) β) p

def NeZeroSubmoduleCondition_5 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → submoduleInProof_16) (E : σ → MixedSampleSpace → ZMod q) (p : ℝ)
  (α γ : σ) (β χ : ℤ), ZModCondition q Z E p → α ≠ γ → IsUnit (β : ZMod q) →
  ZModCondition q (submoduleInProof_42 Z α γ β χ) (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) p

def NeZeroSubmoduleCondition_10 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → submoduleInProof_16) (E' : σ → MixedSampleSpace → ZMod q) (p : ℝ)
  (α γ : σ) (β χ : ℤ), α ≠ γ → IsUnit (β : ZMod q) → ZModCondition q (submoduleInProof_42 Z α γ β χ) E' p →
  ∃ E, ZModCondition q Z E p ∧ E' = Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω

def NeZeroSubmoduleCondition_9 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → submoduleInProof_16) (E E' : σ → MixedSampleSpace → ZMod q)
  (p p' : ℝ), ZModCondition q Z E p → ZModCondition q Z E' p' → p + p' ≤ 1 / 2 → ∀ α,
  ResidueGeometry.H (fun ω => E α ω - E' α ω) ≤ Real.binEntropy (p + p') + (p + p') * Real.log q

def SubmoduleCondition_29 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → submoduleInProof_16) (π : ℝ), subalgebraMvPolynomial Z Z' π → subalgebraMvPolynomial Z' Z π

def ZSubmoduleCondition : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' Z'' : σ → submoduleInProof_16) (π π' : ℝ), subalgebraMvPolynomial Z Z' π → subalgebraMvPolynomial Z' Z'' π' → subalgebraMvPolynomial Z Z'' (π + π')

def NeZeroSubmoduleCondition_2 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → submoduleInProof_16) (E : σ → MixedSampleSpace → ZMod q) (p p' : ℝ),
  ZModCondition q Z E p → p ≤ p' → ZModCondition q Z E p'

def NeZeroSubmoduleCondition_11 : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (q : ℕ) [NeZero q]
  (Z : σ → submoduleInProof_16) (E : σ → MixedSampleSpace → ZMod q) (p : ℝ), ZModCondition q Z E p → ∀ e : τ ↪ σ, ZModCondition q (Z ∘ e) (E ∘ e) p

def SubmoduleSubgroupEquivCondition_8 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → submoduleInProof_16) (π : ℝ) (g : subgroupEquiv),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → subalgebraMvPolynomial Z Z' π → subalgebraMvPolynomial (submoduleInProof_21 g Z) (submoduleInProof_21 g Z') π

def SubgroupEquivSubmoduleCondition_2 : Prop := ∀ {σ : Type} (g g' : subgroupEquiv) (Z : σ → submoduleInProof_16), submoduleInProof_21 (g * g') Z = submoduleInProof_21 g (submoduleInProof_21 g' Z)

def SubmoduleCondition_55 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → submoduleInProof_16) (z : σ → ℝ) (π π' : ℝ), LocMeasureCondition Z z π → π ≤ π' → LocMeasureCondition Z z π'

def SubmoduleExpCondition_3 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → submoduleInProof_16) (z : σ → ℝ) (π : ℝ), LocMeasureCondition Z z π →
  ∀ (α γ : σ), α ≠ γ → ∀ χ : ℤ, LocMeasureCondition (submoduleInProof_42 Z α γ 1 χ) z (π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α))

def SubmoduleSubgroupEquivCondition_5 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → submoduleInProof_16) (z : σ → ℝ) (π π' : ℝ),
  LocMeasureCondition Z z π → LocMeasureCondition Z' z π' → ∃ g : subgroupEquiv, subalgebraMvPolynomial (submoduleInProof_21 g Z) Z' (π + π')

def SubmoduleConditionZSubmodule : Prop :=
  SubmoduleCondition_46 ∧ SubmoduleSizedCondition_3 ∧ SubmoduleSubgroupEquivCondition_9 ∧ SubmoduleLocCondition_6 ∧ SubmoduleCondition_30 ∧ SubmoduleSizedCondition_2 ∧ SubmoduleDependsOnCondition_2 ∧ SubmoduleDisjointCondition ∧ SubmoduleDisjointCondition_2 ∧ SubmoduleSubgroupEquivCondition_8 ∧ SubgroupEquivSubmoduleCondition_2 ∧
  SubmoduleDependsOnCondition_4 ∧ SubmoduleLocCondition_5 ∧ SubmoduleSizedCondition ∧ SubmoduleExpCondition ∧ NeZeroSubmoduleCondition_6 ∧ NeZeroSubmoduleCondition_12 ∧ NeZeroSubmoduleCondition_4 ∧ NeZeroSubmoduleCondition_7 ∧ NeZeroSubmoduleCondition_8 ∧ NeZeroSubmoduleCondition_5 ∧
  NeZeroSubmoduleCondition_10 ∧ NeZeroSubmoduleCondition_9 ∧ SubmoduleCondition_29 ∧ ZSubmoduleCondition ∧ NeZeroSubmoduleCondition_2 ∧ NeZeroSubmoduleCondition_11 ∧ SubmoduleCondition_55 ∧ SubmoduleExpCondition_3 ∧ SubmoduleSubgroupEquivCondition_5

end Arithmetic.E
