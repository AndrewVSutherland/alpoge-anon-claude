module

public import P.ResidueBoxFamilies.ProductApproximation.FamZMod3
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.NeZeroZModTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

theorem submoduleInProof_456 {w : PairMemDomUpperData} (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ)
    (q q' submoduleInProof_35 : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (submoduleInProof_35 α)]
    (y : FamImpl w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) {S Λ e : ℝ} (h : distLeAdd y S Λ e)
    (hS : Real.log (Fintype.card (ZModSubmoduleCarrier N ch q submoduleInProof_35)) ≤ S) :
    distLeAdd (famZMod_13 N ch q q' submoduleInProof_35 y ρ) S (Λ + 2 * ρ) e := by
  classical
  have hcomap : ∀ {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] (ξ : FamImpl w Γ) (f : Γ' → Γ)
      (hf : ∀ X : MixedSampleSpace → Γ', IsUniformLocal X → IsUniformLocal fun o => f (X o)) {Λ' e' : ℝ},
      distLeAdd ξ S Λ' e' → distLeAdd (ξ.comapSubmodule f hf) S Λ' e' := by
    intro Γ Γ' _ _ ξ f hf Λ' e' hξ X X' hX hX' τ h0 h1 hτ
    refine hξ _ _ (hf X hX) (hf X' hX') τ h0 h1 (le_trans ?_ hτ)
    unfold eventProbability
    refine MeasureTheory.measureReal_mono ?_
    intro o ho heq
    exact ho (congrArg f heq)
  let F : (∀ k : σ × Fin N, ZMod (isClosedLe N ch q q' k)) × ZModSubmoduleCarrier N ch q submoduleInProof_35 → ∀ k : σ × Fin N, ZMod (q k.1) :=
    fun p => zMod_74 N ch q q' submoduleInProof_35 (p.2, zModCarrier_2 N ch q q' p.1)
  have hF : ∀ V : MixedSampleSpace → (∀ k : σ × Fin N, ZMod (isClosedLe N ch q q' k)) × ZModSubmoduleCarrier N ch q submoduleInProof_35, IsUniformLocal V →
      IsUniformLocal fun o => F (V o) := by
    intro V hV
    have hV' : IsUniformLocal (pairVariables (fun o => (V o).1) (fun o => (V o).2)) := hV
    obtain ⟨h1, h2, h3⟩ := indepIff.mp hV'
    have hK := bijectiveGt_2 N ch q q' _ h1
    have hI : Indep (fun o => (V o).2) (fun o => zModCarrier_2 N ch q q' (V o).1) :=
      Indep.symm (Indep.mono (Y := fun o => zModCarrier_2 N ch q q' (V o).1) (Y' := fun o => (V o).2) h3
        (fun _ _ e => congrArg (zModCarrier_2 N ch q q') e) (fun _ _ e => e))
    have hP : IsUniformLocal (pairVariables (fun o => (V o).2) (fun o => zModCarrier_2 N ch q q' (V o).1)) :=
      indepIff.mpr ⟨h2, hK, hI⟩
    exact zModGt_28 N ch q q' submoduleInProof_35 _ hP
  have hG : distLeAdd (FamilyOperations.push (FamilyOperations.distDistBound ρ Prod.snd (y.comapSubmodule F hF))) S (Λ + 2 * ρ) e :=
    FamilyOperations.pushInProof_5 (FamilyOperations.hXDist ρ Prod.snd hS (hcomap y F hF h))
  have key : ∀ Z : MixedSampleSpace → ∀ k : σ × Fin N, ZMod (isClosedLe N ch q q' k), IsUniformLocal Z →
      (famZMod_13 N ch q q' submoduleInProof_35 y ρ).Y Z = (FamilyOperations.push (FamilyOperations.distDistBound ρ Prod.snd (y.comapSubmodule F hF))).Y Z := by
    intro Z hZImpl
    obtain ⟨U, hU, hCardEqCardLeUniv_2⟩ := isRatLeSqrt (ZModSubmoduleCarrier N ch q submoduleInProof_35) hZImpl.1
    have hZU : IsUniformLocal (pairVariables Z U) := indepIff.mpr ⟨hZImpl, hU, hCardEqCardLeUniv_2.symm⟩
    have hIndepIffIdentity_39 : IsUniformLocal (pairVariables U Z) := indepIff.mpr ⟨hU, hZImpl, hCardEqCardLeUniv_2⟩
    rw [famZModEqZMod N ch q q' submoduleInProof_35 y ρ U Z hIndepIffIdentity_39, FamilyOperations.pushIdentity _ Z U hZU]
    rfl
  intro X X' hX hX' τ h0 h1 hτ
  rw [key X hX, key X' hX']
  exact hG X X' hX hX' τ h0 h1 hτ

end ArtinLSeries.CutOutInWeightImpl.NeZeroZModTheory
