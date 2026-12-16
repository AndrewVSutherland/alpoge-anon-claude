module
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleExpIdentity
import P.FrobeniusLocalAnalysis.IntegralBasisDigits.FinrankBoundEqElim
import P.FrobeniusLocalAnalysis.IntegralBasisDigits.LeOfNotLtEvalAddMonoidHom
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MLeNEvalAddMonoidHomTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace DivMulLeSelfEvalAddMonoidHomTheory

theorem finrankBoundIdentity_54 (E : LocalResolutionData L) {μ : Type} [Fintype μ] [DecidableEq μ] (r : ℕ) {q : Option μ → ℕ}
    (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (ω : MixedSampleSpace) :
    E.submoduleExpIdentity_6 (matrixInProof_183 μ) r X none ω = E.finrankBound r (X none) ω := by
  simp [LocalResolutionData.submoduleExpIdentity_6, matrixInProof_183, Fintype.sum_option]

theorem finrankBoundIdentity_49 (E : LocalResolutionData L) {μ : Type} [Fintype μ] [DecidableEq μ] (r : ℕ) {q : Option μ → ℕ}
    (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (k : μ) (ω : MixedSampleSpace) :
    E.submoduleExpIdentity_6 (matrixInProof_183 μ) r X (some k) ω = E.finrankBound r (X none) ω + E.finrankBound r (X (some k)) ω := by
  simp [LocalResolutionData.submoduleExpIdentity_6, matrixInProof_183, Fintype.sum_option]

end DivMulLeSelfEvalAddMonoidHomTheory

open DivMulLeSelfEvalAddMonoidHomTheory

theorem top : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData,
    ∃ W : Option (Fin F.M) → MixedSampleSpace → expIdentity E.w.D E.top, E.LocalResolutionDataCondition W ∧
      (∀ i, eventProbability (fun ω => E.finrankBound (2 * F.r) (W i) ω ≠ E.submoduleExpIdentity_6 (matrixInProof_183 (Fin F.M)) (2 * F.r) F.submoduleExpIdentity_2 i ω) ≤
        E.sc.τ / 16) ∧
      ∀ j, eventProbability (fun ω => E.finrankBound (2 * F.r) (E.coeffIdentity F.X (F.elimInProof_4 j)) ω ≠ E.finrankBound (2 * F.r) (W (some j)) ω) ≤
        E.sc.τ / 8 := by
  classical
  obtain ⟨c₁, h₁⟩ := IsGaloisNeZeroTheory_2.liftEqCastSucc (L := L)
  obtain ⟨c₂, h₂⟩ := residueIdentityLeTop (L := L)
  obtain ⟨c₃, h₃⟩ := mulLeSubmodule_3 (L := L)
  refine ⟨c₁ + c₂ + c₃, fun E hE F => ?_⟩
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := hE.mono (by omega)
  have monicInProof_35 : E.SubringLamCondition c₂ := hE.mono (by omega)
  have hMonoIdentity : E.SubringLamCondition c₃ := hE.mono (by omega)
  obtain ⟨-, hCardBound_12, -, -⟩ := h₂ E monicInProof_35 F
  have hElimEqBy_6 : ∀ i, E.NumberFieldCloseLogHeightSetupData F.m (2 * F.r) (F.elimInProof_9 i) := by
    intro i
    cases i with
    | none => exact hCardBound_12 F.q (by simp)
    | some _ => exact hCardBound_12 F.q₁ (by simp)
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hr : ((2 * F.r : ℕ) : ℝ) ≤ E.Z ^ 3 := by
    have h1 : (F.r : ℝ) ≤ F.m := by exact_mod_cast F.r_le
    have h2 := F.realInProof_10
    have hZ2 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have h3 : (2 : ℝ) * E.Z ≤ E.Z ^ 3 := by
      have e : E.Z ^ 3 = E.Z ^ 2 * E.Z := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hZ2 (by linarith)
    push_cast
    linarith
  obtain ⟨-, -, -, hAnalyticOrderAtIdentity⟩ := elimCoeffIdentity F
  obtain ⟨elimInProof_4, hXs, hElim_10⟩ := h₁ E hCoeffMemExpBound F.m (2 * F.r) F.elimInProof_9 F.submoduleExpIdentity_2 hr hElimEqBy_6 hAnalyticOrderAtIdentity
  obtain ⟨hW, hWr⟩ := IsGaloisNeZeroTheory_2.finrankBoundEqElim E (matrixInProof_183 (Fin F.M)) elimInProof_4 (Or.inr rfl) hXs
  have key : ∀ i ω, E.finrankBound (2 * F.r) (fun ω => ∑ j, matrixInProof_183 (Fin F.M) i j • elimInProof_4 j ω) ω =
      E.submoduleExpIdentity_6 (matrixInProof_183 (Fin F.M)) (2 * F.r) elimInProof_4 i ω := fun i ω => congrFun (hWr (2 * F.r) hr i) ω
  have hτ : 0 ≤ E.sc.τ / 32 := (AbsSubLeExpectEqSumDivCardTheory.valueNonneg_6 _).trans (hElim_10 none)
  refine ⟨fun i ω => ∑ j, matrixInProof_183 (Fin F.M) i j • elimInProof_4 j ω, hW, fun i => ?_, fun j => ?_⟩
  · beta_reduce
    simp only [key]
    cases i with
    | none =>
      simp only [finrankBoundIdentity_54]
      linarith [hElim_10 none]
    | some k =>
      simp only [finrankBoundIdentity_49]
      refine (AbsSubLeExpectEqSumDivCardTheory.addBound_5 (B := fun ω => E.finrankBound (2 * F.r) (elimInProof_4 none) ω ≠ E.finrankBound (2 * F.r) (F.submoduleExpIdentity_2 none) ω)
        (C := fun ω => E.finrankBound (2 * F.r) (elimInProof_4 (some k)) ω ≠ E.finrankBound (2 * F.r) (F.submoduleExpIdentity_2 (some k)) ω) ?_).trans ?_
      · intro ω h1 h2 h3
        push_neg at h1 h2
        exact h3 (by rw [h1, h2])
      · linarith [hElim_10 none, hElim_10 (some k)]
  · beta_reduce
    simp only [key, finrankBoundIdentity_49]
    have hq₁ : F.q₁ * E.Υ ≤ F.q := by
      rw [F.q₁_eq]
      exact Nat.div_mul_le_self _ _
    have hU : IsUniformLocal (fun o => (F.X o, F.elimInProof_4 j o)) := by
      let f : (expIdentity E.w.D F.q × (Fin F.M → expIdentity E.w.D F.q₁)) →+ (expIdentity E.w.D F.q × expIdentity E.w.D F.q₁) :=
        AddMonoidHom.prodMap (AddMonoidHom.id _) (Pi.evalAddMonoidHom (fun _ => expIdentity E.w.D F.q₁) j)
      have hs : Function.Surjective f := fun x => ⟨(x.1, fun _ => x.2), rfl⟩
      exact IsUniformLocal.comp F.valuationIdentity_2 (cardEqFintypeCardCardSubtype f hs)
    have hInrGt_2 := (h₃ E hMonoIdentity (2 * F.r) F.q F.q₁ F.X (F.elimInProof_4 j) hU hq₁).2
    have hB2 : eventProbability (fun ω => E.finrankBound (2 * F.r) (elimInProof_4 none) ω ≠ E.finrankBound (2 * F.r) F.X ω) ≤ E.sc.τ / 32 := hElim_10 none
    have frameInProof_3 : eventProbability (fun ω => E.finrankBound (2 * F.r) (elimInProof_4 (some j)) ω ≠ E.finrankBound (2 * F.r) (F.elimInProof_4 j) ω) ≤ E.sc.τ / 32 :=
      hElim_10 (some j)
    have hC : eventProbability (fun ω => E.finrankBound (2 * F.r) (elimInProof_4 none) ω ≠ E.finrankBound (2 * F.r) F.X ω ∨
        E.finrankBound (2 * F.r) (elimInProof_4 (some j)) ω ≠ E.finrankBound (2 * F.r) (F.elimInProof_4 j) ω) ≤ E.sc.τ / 32 + E.sc.τ / 32 := by
      refine (AbsSubLeExpectEqSumDivCardTheory.addBound_5 (B := fun ω => E.finrankBound (2 * F.r) (elimInProof_4 none) ω ≠ E.finrankBound (2 * F.r) F.X ω)
        (C := fun ω => E.finrankBound (2 * F.r) (elimInProof_4 (some j)) ω ≠ E.finrankBound (2 * F.r) (F.elimInProof_4 j) ω) ?_).trans ?_
      · intro ω h1 h2 h3
        rcases h3 with h3 | h3
        · exact h1 h3
        · exact h2 h3
      · linarith
    refine (AbsSubLeExpectEqSumDivCardTheory.addBound_5 (B := fun ω => E.finrankBound (2 * F.r) (E.coeffIdentity F.X (F.elimInProof_4 j)) ω ≠
        E.finrankBound (2 * F.r) F.X ω + E.finrankBound (2 * F.r) (F.elimInProof_4 j) ω)
        (C := fun ω => E.finrankBound (2 * F.r) (elimInProof_4 none) ω ≠ E.finrankBound (2 * F.r) F.X ω ∨
          E.finrankBound (2 * F.r) (elimInProof_4 (some j)) ω ≠ E.finrankBound (2 * F.r) (F.elimInProof_4 j) ω) ?_).trans ?_
    · intro ω h1 h2 h3
      push_neg at h1 h2
      apply h3
      rw [h1, h2.1, h2.2]
    · linarith

end ArtinLSeries.LocalResolutionData.MLeNEvalAddMonoidHomTheory

end
