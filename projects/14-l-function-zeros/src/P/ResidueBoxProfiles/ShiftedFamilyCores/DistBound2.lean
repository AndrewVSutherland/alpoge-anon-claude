module

public import P.ResidueBoxProfiles.ShiftedFamilyCores.CorePrimes

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.DependsOnDisjointTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies ArtinLSeries.ShiftedCoefficientFamilies.SysCoreTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem distBound_227 (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0) (Y : FamImpl w (∀ α, ZMod (Q α))) (X : MixedSampleSpace → ∀ α, ZMod (Q' α))
    (A₁ A₂ : MixedSampleSpace → ∀ α, ZMod (Q α)) (h₁ : IsUniformLocal (pairVariables X A₁)) (h₂ : IsUniformLocal (pairVariables X A₂)) {I I₁ : Finset MixedAlphabetIndex}
    (hd : Disjoint I I₁) (hI : DependsOn (pairVariables X A₁) (I : Set MixedAlphabetIndex)) (hI₁ : DependsOn A₂ (I₁ : Set MixedAlphabetIndex)) :
    dist (zModLift v ρ₀ Y (pairVariables X A₁)) ((evalIdentity_2 Q' v ρ₀ Y).Y X) ^ 2 ≤
      dist (zModLift v ρ₀ Y (pairVariables X A₁)) (zModLift v ρ₀ Y (pairVariables X A₂)) ^ 2 / 2 := by
  have hX : DependsOn X (I : Set MixedAlphabetIndex) := fun x y h => congrArg Prod.fst (hI h)
  set y₁ := zModLift v ρ₀ Y (pairVariables X A₁) with hy₁
  set y₂ := zModLift v ρ₀ Y (pairVariables X A₂) with hy₂
  have hz₁ : (evalIdentity_2 Q' v ρ₀ Y).Y X = projFixedByStabilizer X y₁ := pushIdentity (famZMod_10 v ρ₀ Y) X A₁ h₁
  have hz₂ : (evalIdentity_2 Q' v ρ₀ Y).Y X = projFixedByStabilizer X y₂ := pushIdentity (famZMod_10 v ρ₀ Y) X A₂ h₂
  set z := (evalIdentity_2 Q' v ρ₀ Y).Y X with hz
  have hb : projMatrix I y₂ = z := by
    rw [hz₂]; exact projMatrixIdentity hd hX hI₁ (submoduleMatrix_96 v ρ₀ Y (pairVariables X A₂) h₂)
  have hL : RenamingDisjointCondition I y₁ := IsFixedByStabilizer.renamingZIdentity (submoduleMatrix_96 v ρ₀ Y (pairVariables X A₁) h₁) hI
  have hK₁ := projIdentity (isClosedInProof (X := w.A.M.F) I).1 (isClosedInProof (X := w.A.M.F) I).2 y₂
  have hK := projIdentity (submoduleMatrixIsClosed (X := w.A.M.F) X).1 (submoduleMatrixIsClosed (X := w.A.M.F) X).2 y₁
  have e1 : conePairing y₂ y₁ ≤ conePairing z y₁ := by
    have : conePairing y₂ y₁ ≤ conePairing (projMatrix I y₂) y₁ := hK₁.2.2.1 y₁ hL
    rwa [hb] at this
  have e2 : conePairing y₁ z = radius z ^ 2 := by
    have : conePairing y₁ (projFixedByStabilizer X y₁) = radius (projFixedByStabilizer X y₁) ^ 2 := hK.2.1
    rwa [← hz₁] at this
  have hn : radius y₁ = radius y₂ := hXEqvEq (famZMod_10 v ρ₀ Y) (pairVariables X A₁) (pairVariables X A₂) h₁ h₂
  have hs : ∀ a b : w.A.M.F, conePairing a b = conePairing b a := by
    intro a b; unfold conePairing; rw [dist_comm]; ring
  have d1 : dist y₁ z ^ 2 = radius y₁ ^ 2 + radius z ^ 2 - 2 * conePairing y₁ z := by unfold conePairing; ring
  have d2 : dist y₁ y₂ ^ 2 = radius y₁ ^ 2 + radius y₂ ^ 2 - 2 * conePairing y₁ y₂ := by unfold conePairing; ring
  rw [d1, d2, e2, ← hn]
  have := hs y₁ y₂
  have := hs z y₁
  nlinarith [e1, e2]

end ArtinLSeries.ShiftedCoefficientFamilies.DependsOnDisjointTheory
