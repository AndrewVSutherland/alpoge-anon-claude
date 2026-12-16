module
public import P.GaloisPrimeEstimates.GaloisConjugateShifts.ArtinLSeries
public import P.GaloisPrimeEstimates.ProfileRealization.Reindex3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.IsGaloisNatCastZmodValTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem hXConj_2 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hst : MeasurableConditionCardCondition ω S n a) (hω : w.subalgebraInProof ω) {q : σ → ℕ}
    [∀ α, NeZero (q α)] {X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)} (hX : IsUniformLocal fun o α => X α o) {B e : ℝ}
    (h : w.FamilyCondition ω S n a (eqvInProof_8 w X) B e) : SubmoduleExpIdentityCondition w ω S n a q B e := by
  intro X' hX'
  have hExpBoundIdentity : IsUniformLocal fun o α => X' α o := by convert hX'
  obtain ⟨g, hg⟩ := IsUniformLocal.conj hX hExpBoundIdentity
  have hV : ∀ α : σ × (L ≃ₐ[ℚ] L), Loc (eqvInProof_8 w X α) := fun α => by
    obtain ⟨I, hI⟩ := Loc.comp hX.1 fun v => v α.1
    exact ⟨I, fun o o' ho => by
      have h' : X α.1 o = X α.1 o' := hI ho
      show α.2 • lieLeNorm (w.linearIndependentMemSubmodule 1) (X α.1 o) = α.2 • lieLeNorm (w.linearIndependentMemSubmodule 1) (X α.1 o')
      rw [h']⟩
  have key := PairMemDomUpperData.FamilyCondition.move hst hω hV h g
  have e : eqvInProof_8 w X' = fun α => moveVar g (eqvInProof_8 w X α) := by
    funext α
    have hx : X' α.1 = fun o => (moveVar g fun o α => X α o) o α.1 := by rw [hg]
    unfold eqvInProof_8
    rw [hx]
    rfl
  rw [e]
  convert key

end ArtinLSeries.GaloisConjugateShifts.IsGaloisNatCastZmodValTheory
