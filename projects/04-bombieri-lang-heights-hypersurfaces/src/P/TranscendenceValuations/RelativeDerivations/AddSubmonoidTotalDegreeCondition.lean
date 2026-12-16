import P.TranscendenceValuations.UncountableBaseFields.UncountableOver
import P.TranscendenceValuations.TrdegIntermediateFields.SubfieldCountableCondition
import P.TranscendenceValuations.AlgebraicIndependenceCount.MvPolynomialElimCondition
import P.TranscendenceValuations.ResidueMaps.SubmoduleConditionUniformBounds

set_option autoImplicit false
noncomputable section
namespace UniformPoints.V
open IntermediateField GT ValuationHeightToolkit Submodule Set Filter Module
open UniformBounds hiding subringInProof_10
open UniformPoints.W (TrdegOverCondition ackIterateSuccApply)
open UniformBoundedness.ReductionModP (filterInProof ValuationSubringOverCondition submoduleInProof_2 subringMvPolynomial_3)
open UniformBoundedness.RelativeReductionModP (Wf KillingFormToSubmoduleCondition)
open Fintype (card)
open DynamicalSetting (AlgebraicClosureCarrier)
def submoduleInProof_53 (d : ℕ) (p : ℕ → ℕ → Prop) : Prop := ∃ C : ℕ → ℕ, (∀ s, C s ≤ ackIterateSuccApply 6 (100 ^ d) s) ∧ ∀ s, p s (C s)
abbrev instMulIdentityCard {τ α : Type} [Fintype τ] (t : τ → α) : Fin (card τ) → α := t ∘ (Fintype.equivFin τ).symm
section
variable {Ω R τ κ : Type} [Field Ω] [Field R] [Algebra AlgebraicClosureCarrier Ω] [Algebra Ω R] [Algebra AlgebraicClosureCarrier R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (W : Wf AlgebraicClosureCarrier) (t : τ → Ω) (y : κ → R) (D : κ → Derivation Ω R R)
def subgroupInProof_8 (s m : ℕ) (F : ℕ → Set R) : Prop := (∀ p, ∀ g ∈ F p, g ∈ ratFuncSubmodule D m ∧ g ∈ W R p) ∧ ∀ (I : Type) [Fintype I] [DecidableEq I], CharZeroCondition_3 AlgebraicClosureCarrier Ω R I fun L _ _ _ _ ι => ∃ M : Submodule AlgebraicClosureCarrier L, M.FG ∧
  (∀ g ∈ M, ValuationCondition AlgebraicClosureCarrier t y ι m ((card τ + 1) * m) (instMulIdentityCard t) g ∧ g ∈ ∏ i, (ratFuncSubmodule D m).map (ι i).toLinearMap) ∧ ∀ᶠ p in filterInProof, p % s = 1 → SubmoduleSpanCondition W ι p (F p) M
end
def GeneralTypeInsertCondition : Prop := FrameElimCondition_2 fun Ω R _ _ _ _ _ _ y D => ∀ (ι : Type) [Fintype ι] (z : ι → R), ∀ l > 0, ∀ g ≠ (0 : R), GeneralType Ω R → (∀ a ∈ insert 1 (range z), g * a ∈ ratFuncSubmodule D l) → ∃ e, ∀ J, ∃ (M : ℕ) (x : Fin M → R) (θ : R) (N : ℕ),
  AlgebraicNumbersMatrixIntermediate Ω y (D ·) x θ (e + l * J) N ∧ span Ω (insert 1 (range z)) ^ J ≤ aevalIdentity_2 Ω x
def ValuationConditionLieCondition : Prop := UniformBounds.IsAlgClosedIsTranscendenceBasis AlgebraicClosureCarrier fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, KillingFormToSubmoduleCondition W → ∀ M (x : Fin M → R) θ e N, AlgebraicNumbersMatrixIntermediate Ω y (D ·) x θ e N → let m := e * (card κ + 2) + 1
  ∃ F, subgroupInProof_8 W t y D m m F ∧ ∀ p, ∀ g ∈ span Ω {θ ^ (card κ + 2)} * aevalIdentity_2 Ω x, g ∈ W R p → g ∈ F p
def UniformBoundsIsTranscendenceBasis : Prop := UniformBounds.IsAlgClosedIsTranscendenceBasis AlgebraicClosureCarrier fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, KillingFormToSubmoduleCondition W → ∀ (z : Option κ → R), ∀ l > 0, ∀ g ≠ (0 : R), IsTranscendenceBasis AlgebraicClosureCarrier (Sum.elim (algebraMap Ω R ∘ t) (z ∘ some)) →
  (∀ a ∈ insert 1 (range z), g * a ∈ ratFuncSubmodule D l) → ∃ s > 1, ∃ F, subgroupInProof_8 W t y D s ((card κ + 2) ^ 2 * (l + 1) + 1) F ∧
    ∀ᶠ p in filterInProof, p % s = 1 → ∃ h ∈ F p, submoduleInProof_2 (W R p) h ≠ 0 ∧ ∀ i, ∃ g ∈ F p, submoduleInProof_2 (W R p) g = submoduleInProof_2 _ h * submoduleInProof_2 _ (z i)
def endInProof (k : Type) [Field k] (Q : ℕ) : Prop := UniformBounds.IsAlgClosedIsTranscendenceBasis k fun Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D => ∃ m > 0, m ≤ 2 ^ 2 ^ (card κ + 14) ∧ ∃ (r : ℕ) (ψ : Fin r → R), IsHomogeneousBindCondition Ω ψ ∧ (∀ i, ψ i ∈ ratFuncSubmodule D m) ∧
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), CharZeroCondition_3 k Ω R (Λ × Fin r) fun _ _ _ _ _ ι => ValuationCondition k t y ι m ((Q + card τ + 1) * m) (instMulIdentityCard t) (g • colIdentity ψ ι)
def TrdegCardCondition_2 : Prop := IsTranscendenceBasisAtTopTheory.GeneralTypeAdjoinCondition → endInProof AlgebraicClosureCarrier 0
def UniformBoundsSubringCondition : Prop := endInProof AlgebraicClosureCarrier 0 → ∀ (k : Type) [Field k] [Algebra AlgebraicClosureCarrier k] (Q : ℕ), IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k → Algebra.trdeg AlgebraicClosureCarrier k ≤ Q → endInProof k Q
def TotalDegreeCondition (k : Type) {K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] (s : ℕ) (z : σ → K) : Prop := card σ ≤ s ∧ IsTranscendenceBasis k z ∧ finrank (adjoin k (range z)) K ≤ s ∧
  ∃ θ : K, adjoin k (insert θ (range z)) = ⊤ ∧ TrdegOverCondition k z s ![θ]
def SubmoduleFinrankCondition_2 : Prop := submoduleInProof_53 1 fun s C => FrameElimCondition_2 fun k K _ _ _ _ _ _ z D => TotalDegreeCondition k s z → ∀ m ≤ s, finrank k (ratFuncSubmodule D m) ≤ C ∧ ∀ g g', TwoFamGenSymData D m (fun O => ht z O ^ s) g → TwoFamGenSymData D m (fun O => ht z O ^ s) g' → TrdegOverCondition k z C ![g / g']
def SubmoduleIsTranscendenceBasis : Prop := submoduleInProof_53 1 fun s C => CharZeroCondition_5 fun k K _ _ _ => ∀ (σ : Type) [Fintype σ] (z u : σ → K), TotalDegreeCondition k s z → IsTranscendenceBasis k u → TrdegOverCondition k z s u → ∃ (p : MvPolynomial σ k) (θ : K) (χ : Polynomial (adjoin k (range u))),
  p ≠ 0 ∧ p.totalDegree ≤ C ∧ adjoin (adjoin k (range u)) {θ} = ⊤ ∧ TrdegOverCondition k u C z ∧ ∀ O : ValuationSubring K, Over k O → (∀ i, u i ∈ O) → O.valuation (MvPolynomial.aeval u p) = 1 → Et O θ χ
def AddSubgroupMatrixCondition_6 : Prop := submoduleInProof_53 1 fun s C => CharZeroCondition_7 fun k _ => UniformBounds.IsAlgClosedIsTranscendenceBasis k fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ => TotalDegreeCondition k s (Sum.elim (algebraMap Ω R ∘ t) y) → TotalDegreeCondition Ω s y ∧ ∀ (I : Type) [Fintype I] [Nonempty I], card I ≤ s →
  ∀ (A : Set τ) [Fintype ↥Aᶜ], CharZeroCondition_3 (adjoin k (t '' A)) Ω R I fun _ _ _ _ _ ι => TotalDegreeCondition (adjoin k (t '' A)) C (Z (fun i : ↥Aᶜ => t i) y ι)
def matrixMvPolynomial_3 (k : Type) [Field k] (s : ℕ) : Prop := UniformBounds.IsAlgClosedIsTranscendenceBasis k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => TotalDegreeCondition k s (Sum.elim (algebraMap Ω R ∘ t) y) → ∃ n > 0, n ≤ ackIterateSuccApply 6 (100 ^ 3 * (s + 1)) s ∧
  CharZeroCondition_3 k Ω R (Fin n) fun L _ _ _ _ _ => ∃ W : IntermediateField k L, GeneralType k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L
def SubfieldAddSubmonoidCondition : Prop := CharZeroCondition_7 fun k _ => ∀ s, endInProof k s → matrixMvPolynomial_3 k s
def AddSubmonoidTotalDegreeCondition_2 : Prop := IsTranscendenceBasisAtTopTheory.GeneralTypeAdjoinCondition → TrdegCardCondition_2 → UniformBoundsSubringCondition → SubfieldAddSubmonoidCondition → MvPolynomialElimCondition_2
end UniformPoints.V
