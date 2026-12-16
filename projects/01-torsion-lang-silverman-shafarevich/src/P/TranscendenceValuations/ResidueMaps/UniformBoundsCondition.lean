import P.TranscendenceValuations.ResidueMaps.SubalgebraAckMembershipCondition
import P.TranscendenceValuations.ResidueMaps.SubmoduleConditionUniformBounds

set_option autoImplicit false
noncomputable section
namespace UniformBounds
open IntermediateField GT ValuationHeightToolkit Submodule Set Filter
open UniformBoundedness.ReductionModP (frameInProof GenLinMonPerfectFieldData filterInProof ValuationSubringOverCondition submoduleInProof_2 subringMvPolynomial_3 grpOver)
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition)
open DynamicalSetting (AlgebraicClosureCarrier)
def InrAevalIdentityCondition : Prop := CharPPerfectFieldCondition fun p _ Ω R _ κ _ _ _ _ _ _ _ _ _ _ _ y D C => ∀ M n b l N (x : Fin M → R) (s : Fin n → R) (X : Fin b → R) (e : Fin b → Fin l → R) h (θ d : R) (m c a q j J : ℕ),
  InsertRangeCondition_2 (k := Ω) y (D <| .inr ·) x m s X e h N → (∀ i, θ * x i ∈ aevalIdentity_2 Ω s ^ c) → d ≠ 0 → 0 < m → a = l + 2 + N → p = m * (c * a + 1) * j + 1 →
  J + m * c * q = (m * (c * a + 1) - 1) * j + 1 → m * q ≤ a * j → (∀ i, ∃ (P : MvPolynomial κ Ω) (γ : κ →₀ ℕ) (A B : ℕ), γ ∈ P.support ∧ P.totalDegree < p ∧ B ≤ j ∧
    A + m * (c * a + 1) * q ≤ p ∧ X i ^ A * (∏ j, e i j) ^ B * (X i ^ (m * (c * a + 1) * q) * MvPolynomial.aeval (h i) P / (d * ∏ a, h i a ^ γ a)) ∈ aevalIdentity_2 Ω x ^ A) →
  TotalDegreeCondition_2 p y C ((span Ω {θ ^ a} * aevalIdentity_2 Ω s * aevalIdentity_2 Ω x ^ a) ^ J * span Ω {θ ^ (m * (c * a + 1) * q) * d}) (span Ω {θ ^ a} * aevalIdentity_2 Ω s * aevalIdentity_2 Ω x ^ a)
def RangeInsertCondition_2 : Prop := IsTranscendenceBasisSubringCondition AlgebraicClosureCarrier fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D _ => ∀ W, KillingFormToSubmoduleCondition W → ∀ m > 0, ∀ n (s : Fin n → R), s ≠ 0 → (∀ i, SubalgebraDerivationCondition D m (s i)) → AdjoinDerivationCondition Ω (range s) →
  ∃ (M a c : ℕ) (x : Fin M → R) (θ : R), insert 1 (range y) ⊆ range x ∧ adjoin Ω (range x) = ⊤ ∧ θ ≠ 0 ∧ 0 < a ∧ 0 < c ∧ (∀ i, θ * x i ∈ aevalIdentity_2 Ω s ^ c) ∧
    ∀ q, ∀ d ≠ (0 : R), ∀ K : Submodule Ω R, θ ^ (m * (c * a + 1) * q) * d ∈ K → subInProof_13 W t y (m * (c * a + 1)) (m * c * q) (span Ω {θ ^ a} * aevalIdentity_2 Ω s * aevalIdentity_2 Ω x ^ a) K
def SubmoduleSubalgebraCondition_4 : Prop := IsTranscendenceBasisSubringCondition AlgebraicClosureCarrier fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D μ => ∀ W, KillingFormToSubmoduleCondition W → ∀ m > 1, ∀ N ρ (V : Submodule Ω R) (K : ℕ → Submodule Ω R), V.FG → (∀ g, g ∈ V ↔ subalgebraInProof_8 D μ.ackMembership m (fun _ => 1) g) →
  (∀ i ≤ ρ, (K i).FG ∧ ∀ g ∈ K i, subalgebraInProof_8 D μ.ackMembership (m * (N + i)) (fun _ => 1) g) → IsAlgebraicSubfieldCondition W t y m N ρ V K
def SubmoduleSubringCondition : Prop := IsTranscendenceBasisSubringCondition AlgebraicClosureCarrier fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ _ => ∀ W, KillingFormToSubmoduleCondition W → ∀ m > 1, ∀ N ρ (E V : Submodule Ω R) K D', subringInProof_4 (k := AlgebraicClosureCarrier) (Sum.elim (algebraMap Ω R ∘ t) y) D' →
  V.FG → Module.finrank Ω V < ρ → E ≤ V → MvPolynomialReflMoveIntegerCases (D' <| .inl ·) V K ρ → IsAlgebraicSubfieldCondition W t y m N ρ V K → subInProof_13 W t y m N E (K 0) →
  subringInProof_10 W t y m N fun p _ C J => ∃ (F : ℕ → Submodule (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W R p))) (n : ℕ → ℕ), F 0 = grpOver _ _ E ∧ ∀ a, n a ≤ ρ ∧ grpOver _ _ E ≤ F a ∧ F a ≤ grpOver _ _ V ∧
    ValuationSubringFintyCondition p (submoduleInProof_2 _ ∘ y) C (F a ^ (J - n a) * grpOver _ _ (K (n a))) (F (a + 1)) ∧ (ρ ≤ a → F a = F ρ)
def SubmoduleSpanCondition_42 : Prop := IsTranscendenceBasisSubringCondition AlgebraicClosureCarrier fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ μ => ∀ W, KillingFormToSubmoduleCondition W → ∀ (I : Type) [Fintype I] [DecidableEq I], CharZeroCondition_3 AlgebraicClosureCarrier Ω R I fun L _ _ _ _ ι =>
  ∀ (V : Submodule Ω R) (M : Submodule AlgebraicClosureCarrier L), V.FG → M.FG → (∀ E ≤ V, span Ω M = ∏ i, E.map (ι i).toLinearMap →
    ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W Ω p) (W R p)], SubmoduleSpanCondition W ι p (finrankEqGenus W V p (grpOver (W Ω p) (W R p) E)) M) ∧
  ∀ m > 1, ∀ N ρ c l (b : Fin l → Ω) K (𝒦 : ℕ → Submodule AlgebraicClosureCarrier L), range t ⊆ range b → IsAlgebraicSubfieldCondition W t y m N ρ V K →
    (∀ i ≤ ρ, (K i).FG ∧ (𝒦 i).FG ∧ span Ω (𝒦 i) = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ 𝒦 i, SubringSubalgebraCondition_4 AlgebraicClosureCarrier μ t y ι (m * (N + i)) c' b g) →
    (∀ g ∈ M, SubringSubalgebraCondition_4 AlgebraicClosureCarrier μ t y ι m c b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) → ∃ M' : Submodule AlgebraicClosureCarrier L, M'.FG ∧
      (∀ g ∈ M', SubringSubalgebraCondition_4 AlgebraicClosureCarrier μ t y ι m (max (c - 1) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      subringInProof_10 W t y m N fun p _ C J => ∀ i ≤ ρ, ∀ F ≤ grpOver (W Ω p) (W R p) V, ∀ F' ≤ grpOver (W Ω p) (W R p) V, ValuationSubringFintyCondition p (submoduleInProof_2 _ ∘ y) C (F ^ (J - i) * grpOver _ _ (K i)) F' →
        SubmoduleSpanCondition W ι p (finrankEqGenus W V p F) M → SubmoduleSpanCondition W ι p (finrankEqGenus W V p F') M'
def SubmoduleSubalgebraCondition_3 : Prop := IsTranscendenceBasisSubringCondition AlgebraicClosureCarrier fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D μ => ∀ W : Wf AlgebraicClosureCarrier, KillingFormToSubmoduleCondition W → ∃ m > 1, ∃ (c l : ℕ) (b : Fin l → Ω) (E V : Submodule Ω R) (F : ℕ → Set R),
  V.FG ∧ E ≠ ⊥ ∧ E ≤ V ∧ AdjoinDerivationCondition Ω (E : Set R) ∧ (∀ g ∈ V, subalgebraInProof_8 D μ.ackMembership m (fun _ => 1) g) ∧ (∀ p g, (g ∈ E → g ∈ W R p → g ∈ F p) ∧ (g ∈ F p → g ∈ V ∧ g ∈ W R p)) ∧
  ∀ (I : Type) [Fintype I] [DecidableEq I], CharZeroCondition_3 AlgebraicClosureCarrier Ω R I fun L _ _ _ _ ι => ∃ M : Submodule AlgebraicClosureCarrier L, M.FG ∧
    (∀ g ∈ M, SubringSubalgebraCondition_4 AlgebraicClosureCarrier μ t y ι m c b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧ ∀ᶠ p in filterInProof, p % m = 1 → SubmoduleSpanCondition W ι p (F p) M
def UniformBoundsCondition_6 : Prop := MatrixIsHomogeneousCondition → RelativeInequalityAtCardCondition → MvPolynomialEvalCondition_4 → SubmoduleSubalgebraCondition → RangeAdjoinCondition → RangeInsertCondition_2 → SubmoduleSubalgebraCondition_4 → SubmoduleSubringCondition → SubmoduleSpanCondition_42 → SubmoduleSubalgebraCondition_3
def UniformBoundsCondition_7 : Prop := MatrixIsHomogeneousCondition → RelativeInequalityAtCardCondition → NumberFieldSubfieldCondition → SubmoduleSubalgebraCondition → CharZeroIsAlgClosedCondition_3 → SubmoduleSubalgebraCondition_3 → SubalgebraAckMembershipCondition_2 ∧ SubalgebraAckMembershipCondition_3
end UniformBounds
