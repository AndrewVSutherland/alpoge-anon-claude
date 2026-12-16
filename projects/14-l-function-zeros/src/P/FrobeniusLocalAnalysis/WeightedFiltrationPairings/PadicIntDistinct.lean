module
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.CastCharZeroIntegerData
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ValuationPrimesBound
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.Subring
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleExpIdentity2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.DivAddModMLeNTheory.PUnitSumMapToListTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem addBound_19 {E : LocalResolutionData L} (x y : E.w.W.M.F) : radius (x ⊞₂ y) ≤ radius x + radius y := by
  have h1 : dist (x ⊞₂ y) x = radius y := by
    rw [dist_comm]
    exact RadialMetricAction.distIdentity_4 x y
  have h2 := dist_triangle (x ⊞₂ y) x 0
  change dist (x ⊞₂ y) 0 ≤ dist x 0 + radius y
  linarith

theorem spanLeSum_4 {E : LocalResolutionData L} {ι : Type} (s : Finset ι) (u : ι → E.w.W.M.F) :
    radius (boxSum s u) ≤ ∑ i ∈ s, radius (u i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (addBound_19 _ _).trans (by linarith)

theorem spanEqZero {E : LocalResolutionData L} (u : Empty → E.w.W.M.F) : boxSum Finset.univ u = 0 := by
  simp [boxSum]

theorem spanIdentity_121 {E : LocalResolutionData L} (u : Unit → E.w.W.M.F) : boxSum Finset.univ u = u () := by
  simp [boxSum]

theorem padicIntDistinct : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 → E.valuationPrimes (F.CastCharZeroIntegerData w) ∧ (F.CastCharZeroIntegerData w).firstMoment = 0 ∧ radius (F.CastCharZeroIntegerData w) ≤ E.Z ^ (κ + 1) := by
  intro κ
  obtain ⟨c₁, h₁⟩ := ArtinLSeries.ToExtSuffixConsTheory.valuationPrimesBound (L := L) κ
  obtain ⟨c₂, h₂⟩ := MLeNToNNRealOneTheory.residueIdentityLeTop_2 (L := L)
  obtain ⟨c₃, h₃⟩ := ArtinLSeries.LocalResolutionData.powBoundInProof_42 (L := L) 0
  refine ⟨max c₁ (max c₂ c₃), fun E hE F hM w hw => ?_⟩
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := hE.mono (le_max_left _ _)
  have monicInProof_35 : E.SubringLamCondition c₂ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hMonoIdentity : E.SubringLamCondition c₃ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have hZImpl : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have elimSym_2 : E.MatrixPosCardBitsData F.m F.c F.q := (h₂ E monicInProof_35 F).1 F.c (by simp) F.q (by simp)
  have hU : ∀ k, IsUniformLocal (E.coeffIdentity F.X (F.elimInProof_4 k)) := (PowLeftInjMotiveTheory.elimCoeffIdentity_2 F).2.2.1
  have hT : E.valuationPrimes (F.CastCharZeroIntegerData w) := by
    have h := h₁ E hCoeffMemExpBound (ν := Fin F.M) (μ := Empty) F.m (fun _ => F.c) (fun _ => F.q)
      (fun k => E.coeffIdentity F.X (F.elimInProof_4 k)) (fun _ => PUnit) (fun j => j.elim) w (fun _ => 0)
      (by simpa using hM) (by simp; positivity) (fun _ => elimSym_2) hU (fun j => j.elim) (fun j => j.elim)
      (fun k => hw k) (fun j => j.elim)
    rw [spanEqZero, boxEqTop] at h
    exact h
  refine ⟨hT, hT.1.1, ?_⟩
  have hTotalDegreeLePow : ∀ k, radius (F.matrixInProof_23 k) ≤ E.Z := by
    intro k
    have h := h₃ E hMonoIdentity (ν := Unit) F.m (fun _ => F.c) (fun _ => F.q) (fun _ => E.coeffIdentity F.X (F.elimInProof_4 k))
      (by simp) (fun _ => elimSym_2) (fun _ => hU k)
    simpa [LocalResolutionData.spanUniv, spanIdentity_121, NeZeroSubmoduleExpIdentityMLeNData.matrixInProof_23] using h
  calc radius (F.CastCharZeroIntegerData w) ≤ ∑ k, radius (w k • F.matrixInProof_23 k) := spanLeSum_4 _ _
    _ ≤ ∑ _k : Fin F.M, E.Z := by
        gcongr with k
        rw [valuationIdentity_3]
        have hwk : (w k : ℝ) ≤ 1 := by exact_mod_cast hw k
        have hn := valueNonneg (F.matrixInProof_23 k)
        nlinarith [hTotalDegreeLePow k, (w k).2]
    _ = F.M * E.Z := by simp
    _ ≤ E.Z ^ κ * E.Z := by gcongr
    _ = E.Z ^ (κ + 1) := by ring

end ArtinLSeries.LocalResolutionData.DivAddModMLeNTheory.PUnitSumMapToListTheory

end
