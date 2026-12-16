module
public import P.ResidueConePoints.PrimewiseSpans.MeasurableConditionCardCondition
public import P.ResidueConePoints.PrimewiseSpans.InstNeZeroElim
public import P.GaloisReductionEstimates.UniformModularVariables.DistLeAdd
public import P.GaloisReductionEstimates.UniformModularVariables.DistLeCard
public import P.ResidueConePoints.PrimewiseSpans.InlIdentity
public import P.ResidueConePoints.PrimewiseSpans.DistEqCone
public import P.ResidueConePoints.TransvectionCones.AppIncGt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem PairMemDomUpperData.distLeCard_7 (w : PairMemDomUpperData) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, MeasurableCondition n (A α)) {θ T : ℝ≥0} (hT : ∀ α μ, A α 0 μ ≤ T) {ϱ : ℝ≥0} (hLamBound_3 : ∀ α i μ, A α i μ ≤ ϱ)
    {I I' : Finset MixedAlphabetIndex} (hd : Disjoint I I') {Γ Γ' : Type} {Z : MixedSampleSpace → Γ} {X' : MixedSampleSpace → Γ'} (locInProof_66 : Loc Z)
    (hExpLeMul_4 : Loc X') (hZImpl : IsDeterminedBy Z (submoduleSize I)) (hZ' : IsDeterminedBy (submoduleSize I) Z) (hX : IsDeterminedBy X' (submoduleSize I')) (hX' : IsDeterminedBy (submoduleSize I') X')
    {Θ carrierInProof : Type} [Fintype Θ] [Fintype carrierInProof] {F F' : MixedSampleSpace → σ → ZMod ((P : ℕ) ^ n)} {Q : MixedSampleSpace → Θ} {Q' : MixedSampleSpace → carrierInProof}
    (hU : IsUniformLocal (pairVariables (pairVariables F Q) (pairVariables F' Q'))) {η₁ : ℝ}
    (h₁ : dist (entropyFiltration (w.core P).W' Z) (entropyFiltration (w.core P).W' (pairVariables F Q)) ≤ η₁)
    (h₁' : dist (entropyFiltration (w.core P).W' X') (entropyFiltration (w.core P).W' (pairVariables F' Q')) ≤ η₁)
    {f : σ → Γ → ZMod ((P : ℕ) ^ n)} {f' : σ → Γ' → ZMod ((P : ℕ) ^ n)} {τ' : ℝ} (isSymmInProof_32 : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4)
    (hf : ∀ α, eventProbability (fun o => F o α ≠ f α (Z o)) ≤ τ') (hf' : ∀ α, eventProbability (fun o => F' o α ≠ f' α (X' o)) ≤ τ') :
    dist ((((w.lNeCard P n A (fun α o => F o α + F' o α) ⊞₂ θ • entropyFiltration (w.A.res P) X') ⊞₂ T • entropyFiltration (w.A.res P) Z) ⊞₂
        T • negCoordinateFiltration (w.A.res P) I) ⊞₂ θ • negCoordinateFiltration (w.A.res P) I')
      (w.lNeCard P n (fun α i μ => min (A α i μ) θ) (fun α o => F o α) ⊞₂
        w.lNeCard P n (fun α i μ => A α i μ - θ) (fun α o => F' o α)) ≤
      (2 * θ + 2 * T) * η₁ + 4 * (4 * ϱ * Fintype.card σ * toFunToLex (2 * τ') (n * Real.log P)) := by
  have independentInProof_3 : IsUniformLocal F := (indepIff.1 (indepIff.1 hU).1).1
  have hIndepIffIdentity_12 : IsUniformLocal F' := (indepIff.1 (indepIff.1 hU).2.1).1
  have isCoprimeAlgebraMap_2 : ∀ α, MeasurableCondition n (fun i μ => min (A α i μ) θ) := fun α =>
    ⟨fun m => (hA α).1 m |>.min measurable_const, ⟨θ, fun _ _ => min_le_right _ _⟩,
      fun m μ => min_le_min_right θ ((hA α).2.2.1 m μ),
      fun m hm => funext fun μ => by simp [(hA α).2.2.2 m hm]⟩
  have hAs : ∀ α, MeasurableCondition n (fun i μ => A α i μ - θ) := fun α =>
    ⟨fun m => ((continuous_sub_right θ).measurable).comp ((hA α).1 m),
      ⟨ϱ, fun m μ => tsub_le_self.trans (hLamBound_3 α m μ)⟩,
      fun m μ => tsub_le_tsub_right ((hA α).2.2.1 m μ) θ,
      fun m hm => funext fun μ => by simp [(hA α).2.2.2 m hm]⟩
  have h₂ := distLeCard_3 (w.sys P hP) isCoprimeAlgebraMap_2 (ϱ := ϱ)
    (fun α i μ => (min_le_left _ _).trans (hLamBound_3 α i μ)) independentInProof_3 locInProof_66 isSymmInProof_32 hτ₁ hf
  have h₂' := distLeCard_3 (w.sys P hP) hAs (ϱ := ϱ)
    (fun α i μ => tsub_le_self.trans (hLamBound_3 α i μ)) hIndepIffIdentity_12 hExpLeMul_4 isSymmInProof_32 hτ₁ hf'
  have key := distLeAdd_18 (w.sys P hP) hA (θ := θ) (fun α μ _ => hT α μ) hd hZImpl hZ' hX hX' hU h₁ h₁' h₂ h₂'
  rw [PairMemDomUpperData.coreIdentity w P hP, PairMemDomUpperData.coreIdentity w P hP, PairMemDomUpperData.coreIdentity w P hP,
    ← (w.core P).rangeStepEq hExpLeMul_4, ← (w.core P).rangeStepEq locInProof_66, ← submoduleIdentity_10 (w.core P) I, ← submoduleIdentity_10 (w.core P) I',
    ← (w.core P).isometryDistEqEq, ← (w.core P).isometryDistEqEq, ← (w.core P).isometryDistEqEq, ← (w.core P).isometryDistEqEq,
    ← (w.core P).coneIdentityMatrixEq, ← (w.core P).coneIdentityMatrixEq, ← (w.core P).coneIdentityMatrixEq, ← (w.core P).coneIdentityMatrixEq,
    ← (w.core P).coneIdentityMatrixEq, (w.core P).isometryInProof.dist_eq]
  exact key

end ZeroFreeHalfPlane
