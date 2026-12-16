module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
import P.ResidueConePoints.ProfileSpans.SqrtBound
import P.ResidueConePoints.ProjectiveLinePoints.RangeIoi
import P.ResidueConePoints.CoordinateUpdates.RealUpdateOfNe
import P.ResidueConePoints.CoordinateUpdates.UpdateHconv

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.UpdateApplySysTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L)

def submoduleZMod_88 {P : Nat.Primes} {n : ℕ} (σ : ZMod ((P : ℕ) ^ n))
    (E : Fin 2 × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) : Fin 2 × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n) :=
  fun i o => if i.1 = 0 then E i o + σ * E (1, i.2) o else E i o

theorem spanIdentity_123 {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) {n : ℕ} {A : Fin 2 × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hA : ∀ i, MeasurableCondition n (A i)) (hle : ∀ τ k μ, A (0, τ) k μ ≤ A (1, τ) k μ)
    {ε : ℝ} {E : Fin 2 × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} {V : Fin 2 → MixedSampleSpace → 𝓞 L}
    (hE : w.ScCondition P n ε E V)
    (σ : ZMod ((P : ℕ) ^ n)) :
    (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P n (A i) (submoduleZMod_88 σ E i)) =
      boxSum Finset.univ fun i => w.derivationInProof.coneImpl P n (A i) (E i) := by
  classical
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hU : IsUniformLocal fun o i => E i o := by convert hE.1
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · simp only [PairMemDomUpperData.coneImpl, dif_neg h7]
  change w.derivationInProof.lNeCard P n A (submoduleZMod_88 σ E) = w.derivationInProof.lNeCard P n A E
  rw [PairMemDomUpperData.coreIdentity_2 _ P h7, PairMemDomUpperData.coreIdentity_2 _ P h7]
  congr 1
  have hNeInProof : ∀ τ : L ≃ₐ[ℚ] L, ((0, τ) : Fin 2 × (L ≃ₐ[ℚ] L)) ≠ (1, τ) := fun τ h => by simp at h
  let H : Finset (L ≃ₐ[ℚ] L) → Fin 2 × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n) :=
    fun T i o => if i.1 = 0 ∧ i.2 ∈ T then E i o + σ * E (1, i.2) o else E i o
  have step : ∀ (T : Finset (L ≃ₐ[ℚ] L)) (a : L ≃ₐ[ℚ] L), a ∉ T →
      H (insert a T) = submoduleZMod_3 (H T) (0, a) (1, a) σ := by
    intro T a haTImpl
    funext i o
    rcases i with ⟨k, τ⟩
    fin_cases k
    · by_cases h : τ = a
      · subst h; simp [H, submoduleZMod_3, haTImpl]
      · simp [H, submoduleZMod_3, Function.update_apply, h]
    · simp [H, submoduleZMod_3, Function.update_apply]
  have key : ∀ T : Finset (L ≃ₐ[ℚ] L), (IsUniformLocal fun o i => H T i o) ∧
      Cone.lNeCard (w.derivationInProof.sys P h7) n A (fun o i => H T i o) = Cone.lNeCard (w.derivationInProof.sys P h7) n A fun o i => E i o := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have h0 : H ∅ = E := by funext i o; simp [H]
      rw [h0]
      exact ⟨hU, rfl⟩
    | @insert a T haTImpl ih =>
      rw [step T a haTImpl]
      refine ⟨ZeroFreeHalfPlane.MeasurableIndicatorConstIffMemMapTheory.updateGt ih.1 (hNeInProof a) σ, ?_⟩
      rw [← ih.2]
      have hcondImpl : ∀ m, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ), A (0, a) (m + ((0 : Fin 2) : ℕ)) μ ≤ A (1, a) m μ :=
        fun m μ _ => by simpa using hle a m μ
      have hsh := Cone.updateIdentity (w.derivationInProof.sys P h7) hA (hNeInProof a) (0 : Fin 2) hcondImpl 1 σ ih.1
      rw [← hsh]
      congr 1
      funext o i
      by_cases hi : i = (0, a)
      · subst hi; simp [submoduleZMod_3]
      · simp [submoduleZMod_3, Function.update_apply, hi]
  have hallImpl : submoduleZMod_88 σ E = H Finset.univ := by funext i o; simp [H, submoduleZMod_88]
  rw [hallImpl]
  exact (key Finset.univ).2

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.UpdateApplySysTheory
