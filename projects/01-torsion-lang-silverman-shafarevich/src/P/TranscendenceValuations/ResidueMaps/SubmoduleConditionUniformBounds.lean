import P.TranscendenceValuations.PrimeReductionFilters.HImageDisjoint

set_option autoImplicit false
noncomputable section
namespace UniformBounds
open IntermediateField GT ValuationHeightToolkit Submodule Set Filter
open UniformBoundedness.ReductionModP (frameInProof GenLinMonPerfectFieldData filterInProof ValuationSubringOverCondition submoduleInProof_2 subringMvPolynomial_3 grpOver)
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition)
open DynamicalSetting (AlgebraicClosureCarrier)
section
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra AlgebraicClosureCarrier Ω] [Algebra Ω R] [Algebra AlgebraicClosureCarrier R] [Algebra Ω L] [Algebra AlgebraicClosureCarrier L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] (W : Wf AlgebraicClosureCarrier)
def subringInProof_10 (t : τ → Ω) (y : κ → R) (m N : ℕ) (P : ∀ p [subringMvPolynomial_3 (W Ω p) (W R p)], (ValuationSubringOverCondition (W R p) →+ ValuationSubringOverCondition (W R p)) → ℕ → Prop) : Prop :=
  ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W Ω p) (W R p)] C j J, GenLinMonPerfectFieldData p (submoduleInProof_2 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = m * j + 1 → J + N = (m - 1) * j + 1 → P p C J
def finrankEqGenus (V : Submodule Ω R) (p : ℕ) (F : Set (ValuationSubringOverCondition (W R p))) : Set R := {g | g ∈ V ∧ g ∈ W R p ∧ submoduleInProof_2 _ g ∈ F}
def SubmoduleSpanCondition (ι : I → R →ₐ[Ω] L) (p : ℕ) (F : Set R) (M : Set L) : Prop := ∀ [subringMvPolynomial_3 (W Ω p) (W L p)] (T : Submodule (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W L p))),
  T = span _ {a | ∃ g : I → R, (∀ i, g i ∈ F) ∧ a = submoduleInProof_2 _ (∏ i, ι i (g i))} → T ≤ span _ {a | a ∈ T ∧ a ∈ submoduleInProof_2 (W L p) '' M}
def IsAlgebraicSubfieldCondition (t : τ → Ω) (y : κ → R) (m N ρ : ℕ) (V : Submodule Ω R) (K : ℕ → Submodule Ω R) : Prop :=
  subringInProof_10 W t y m N fun p _ C J => ∀ i ≤ ρ, ∀ g ∈ grpOver (W Ω p) (W R p) V ^ (J - i) * grpOver _ _ (K i), C g ∈ grpOver (W Ω p) (W R p) V
def subInProof_13 (t : τ → Ω) (y : κ → R) (m N : ℕ) (E K : Submodule Ω R) : Prop :=
  subringInProof_10 W t y m N fun p _ C J => TotalDegreeCondition_2 p (submoduleInProof_2 _ ∘ y) C (grpOver (W Ω p) (W R p) E ^ J * grpOver _ _ K) (grpOver _ _ E)
end
def SubmoduleCardCondition_12 : Prop := IsAlgClosedIsTranscendenceBasis AlgebraicClosureCarrier fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, KillingFormToSubmoduleCondition W → ∀ M (x : Fin M → R) θ e N l (K : Submodule Ω R), AlgebraicNumbersMatrixIntermediate Ω y (D ·) x θ e N →
  ∀ m, m = e * (Fintype.card κ + 2) + 1 → ∀ d ∈ aevalIdentity_2 Ω x ^ (m * l), d ≠ 0 → θ ^ (m * l) * d ∈ K → subInProof_13 W t y m (e * l) (submoduleAddSubmonoid Ω (D ·) x θ (Fintype.card κ + 2) 1) K
def SubmoduleCondition_13 : Prop := IsAlgClosedIsTranscendenceBasis AlgebraicClosureCarrier fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, KillingFormToSubmoduleCondition W → ∀ m > 1, ∀ N ρ (V : Submodule Ω R) (K : ℕ → Submodule Ω R), V.FG → (∀ g, g ∈ V ↔ TwoFamGenSymData D m (fun _ => 1) g) →
  (∀ i ≤ ρ, (K i).FG ∧ ∀ g ∈ K i, TwoFamGenSymData D (m * (N + i)) (fun _ => 1) g) → IsAlgebraicSubfieldCondition W t y m N ρ V K
def SubmoduleSubringCondition_3 : Prop := IsAlgClosedIsTranscendenceBasis AlgebraicClosureCarrier fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ W, KillingFormToSubmoduleCondition W → ∀ m > 1, ∀ N ρ (E V : Submodule Ω R) K D', subringInProof_4 (k := AlgebraicClosureCarrier) (Sum.elim (algebraMap Ω R ∘ t) y) D' →
  V.FG → Module.finrank Ω V < ρ → E ≤ V → MvPolynomialReflMoveIntegerCases (D' <| .inl ·) V K ρ → IsAlgebraicSubfieldCondition W t y m N ρ V K → subInProof_13 W t y m N E (K 0) →
  subringInProof_10 W t y m N fun p _ C J => ∃ (F : ℕ → Submodule (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W R p))) (n : ℕ → ℕ), F 0 = grpOver _ _ E ∧ ∀ a, n a ≤ ρ ∧ grpOver _ _ E ≤ F a ∧ F a ≤ grpOver _ _ V ∧
    ValuationSubringFintyCondition p (submoduleInProof_2 _ ∘ y) C (F a ^ (J - n a) * grpOver _ _ (K (n a))) (F (a + 1)) ∧ (ρ ≤ a → F a = F ρ)
def SubmoduleSpanCondition_28 : Prop := IsAlgClosedIsTranscendenceBasis AlgebraicClosureCarrier fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ W, KillingFormToSubmoduleCondition W → ∀ (I : Type) [Fintype I] [DecidableEq I], CharZeroCondition_3 AlgebraicClosureCarrier Ω R I fun L _ _ _ _ ι =>
  ∀ (V : Submodule Ω R) (M : Submodule AlgebraicClosureCarrier L), V.FG → M.FG → (∀ E ≤ V, span Ω M = ∏ i, E.map (ι i).toLinearMap →
    ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W Ω p) (W R p)], SubmoduleSpanCondition W ι p (finrankEqGenus W V p (grpOver (W Ω p) (W R p) E)) M) ∧
  ∀ m > 1, ∀ N ρ c l (b : Fin l → Ω) K (𝒦 : ℕ → Submodule AlgebraicClosureCarrier L), range t ⊆ range b → IsAlgebraicSubfieldCondition W t y m N ρ V K →
    (∀ i ≤ ρ, (K i).FG ∧ (𝒦 i).FG ∧ span Ω (𝒦 i) = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ 𝒦 i, ValuationCondition AlgebraicClosureCarrier t y ι (m * (N + i)) c' b g) →
    (∀ g ∈ M, ValuationCondition AlgebraicClosureCarrier t y ι m c b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) → ∃ M' : Submodule AlgebraicClosureCarrier L, M'.FG ∧
      (∀ g ∈ M', ValuationCondition AlgebraicClosureCarrier t y ι m (max (c - 1) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      subringInProof_10 W t y m N fun p _ C J => ∀ i ≤ ρ, ∀ F ≤ grpOver (W Ω p) (W R p) V, ∀ F' ≤ grpOver (W Ω p) (W R p) V, ValuationSubringFintyCondition p (submoduleInProof_2 _ ∘ y) C (F ^ (J - i) * grpOver _ _ (K i)) F' →
        SubmoduleSpanCondition W ι p (finrankEqGenus W V p F) M → SubmoduleSpanCondition W ι p (finrankEqGenus W V p F') M'
def SubmoduleConditionUniformBounds_3 : Prop := MatrixIsHomogeneousCondition → RelativeInequalityAtCardCondition → NumberFieldSubfieldCondition → GeneralTypeCardCondition → GeneralTypeCardCondition_2 → CardAevalIdentityCondition → MvPolynomialEvalCondition_4 → SubmoduleFiniteDimensionalCondition → SubmoduleCardCondition_12 → SubmoduleCondition_13 → SubmoduleSubringCondition_3 → SubmoduleSpanCondition_28 → SubmoduleAdjoinCondition
end UniformBounds
