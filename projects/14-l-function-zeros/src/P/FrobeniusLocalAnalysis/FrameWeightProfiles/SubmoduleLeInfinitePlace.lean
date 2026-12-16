module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardInfinitePlaceCondition

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.ToExtPushNegTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem submoduleLeInfinitePlace (E : LocalResolutionData L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (detEqFromCols : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → MixedSampleSpace → expIdentity E.w.D q)
    (Xb : ι → MixedSampleSpace → expIdentity E.w.D q') (infinitePlaceInProof : ℕ) (hF : E.CardInfinitePlaceCondition infinitePlaceInProof detEqFromCols m q q' X Xb) (r N : ℕ)
    (hq : q' = N * E.P ^ r) : radius (E.submoduleInProof_159 detEqFromCols N X Xb) ≤ 2 * E.Z ^ infinitePlaceInProof := by
  obtain ⟨hm1, realInProof_34, hU, -, -, hPowerSeries_11, hLoc_4, -⟩ := hF
  have hcard : ∀ (n : ℕ) [NeZero n], Fintype.card (expIdentity E.w.D n) = n ^ Fintype.card E.w.D := by
    intro n _
    simp only [expIdentity, Fintype.card_fun, ZMod.card]
  have eqnsInProof_3 : IsUniformLocal (fun o => fun b => Xb b o) :=
    submoduleHASubmodule (E := fun o => fun k => X k o) (E' := fun o => fun b => Xb b o) hU
  have eA : (fun o => fun k => E.submoduleExpIdentity_10 detEqFromCols X Xb k o) =
      (fun u : (κ → expIdentity E.w.D q) × (ι → expIdentity E.w.D q') =>
        fun k => expIdentity_3 (E.w.linearIndependentMemSubmodule 1) (u.1 k) (-lieLeNorm (E.w.linearIndependentMemSubmodule 1) (u.2 (detEqFromCols k)))) ∘
        (fun o => ((fun k => X k o), fun b => Xb b o)) := rfl
  have matrixInProof_52 : (fun o => fun b => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) N (E.w.submoduleInProof_5 1 (Xb b) o)) =
      (fun t : ι → expIdentity E.w.D q' => fun b => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) N (lieLeNorm (E.w.linearIndependentMemSubmodule 1) (t b))) ∘
        (fun o => fun b => Xb b o) := rfl
  have hA : Loc (fun o => fun k => E.submoduleExpIdentity_10 detEqFromCols X Xb k o) := by
    rw [eA]; exact Loc.comp hU.1 _
  have hN : Loc (fun o => fun b => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) N (E.w.submoduleInProof_5 1 (Xb b) o)) := by
    rw [matrixInProof_52]; exact Loc.comp eqnsInProof_3.1 _
  have expInProof_149 : H (fun o => fun b => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) N (E.w.submoduleInProof_5 1 (Xb b) o)) ≤ E.cardLog ι q' := by
    have hf : IsDeterminedBy (fun o => fun b => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) N (E.w.submoduleInProof_5 1 (Xb b) o)) (fun o => fun b => Xb b o) := by
      rw [matrixInProof_52]
      exact fun ω ω' h =>
        congrArg (fun t : ι → expIdentity E.w.D q' => fun b => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) N (lieLeNorm (E.w.linearIndependentMemSubmodule 1) (t b))) h
    refine (logIdentityCardBoundLe eqnsInProof_3.1 hf).trans (le_of_eq ?_)
    rw [eqnsInProof_3.H, LocalResolutionData.cardLog, Fintype.card_fun, hcard]
    push_cast
    rw [Real.log_pow, Real.log_pow]; ring
  have hH2 : H (fun o => fun k => E.submoduleExpIdentity_10 detEqFromCols X Xb k o) ≤ E.cardLog κ q := by
    obtain ⟨I, hI⟩ := id hA
    rw [sizeCarrierIdentity hI]
    refine (ContinuousDifferentiableCondition.logBound_3 _).trans (le_of_eq ?_)
    rw [LocalResolutionData.cardLog, Fintype.card_fun, hcard]
    push_cast
    rw [Real.log_pow, Real.log_pow]; ring
  have hsq : radius (E.submoduleInProof_159 detEqFromCols N X Xb) ^ 2 ≤ 2 * E.Z ^ infinitePlaceInProof := by
    have e : E.submoduleInProof_159 detEqFromCols N X Xb = entropyFiltration E.w.W (pairVariables (fun o => fun b => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) N (E.w.submoduleInProof_5 1 (Xb b) o))
        (fun o => fun k => E.submoduleExpIdentity_10 detEqFromCols X Xb k o)) := rfl
    rw [e, radius_sq_entropyFiltration_eq_entropy (Loc.evalEqZero hN hA)]
    linarith [addBound_24 hN hA]
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by exact_mod_cast hm1) realInProof_34
  have hPowEqPowAdd : (1 : ℝ) ≤ E.Z ^ infinitePlaceInProof := one_le_pow₀ hZ1
  by_contra hc
  push_neg at hc
  have h2 := mul_self_lt_mul_self (by positivity : (0 : ℝ) ≤ 2 * E.Z ^ infinitePlaceInProof) hc
  nlinarith

end ArtinLSeries.ToExtPushNegTheory

end
