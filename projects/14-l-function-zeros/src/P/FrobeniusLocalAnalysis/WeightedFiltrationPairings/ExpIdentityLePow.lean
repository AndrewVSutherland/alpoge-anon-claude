module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ResidueField
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.Subring2
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ExistsLocalResolutionDataArtin
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory.IsGaloisMeasureTheoryTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem distIdentity_186 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (x : X) :
    radius x = dist x 0 := by
  have h := distIdentity_4 (0 : X) x
  rw [xIdentity] at h
  rw [← h, dist_comm]

private theorem addBound_515 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (x y : X) :
    radius (x ⊞₂ y) ≤ radius x + radius y := by
  have h := distBound x y (0 : X) 0
  rw [boxEqTop] at h
  simpa only [distIdentity_186] using h

private theorem spanEqZero_20 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {ι : Type} (s : Finset ι) :
    boxSum s (fun _ => (0 : X)) = 0 := by
  unfold boxSum
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, ih, boxEqTop]

private theorem spanLeSum_5 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {ι : Type}
    (s : Finset ι) (u : ι → X) : radius (boxSum s u) ≤ ∑ i ∈ s, radius (u i) := by
  have h := distBound_7 s u (fun _ => (0 : X))
  rw [spanEqZero_20] at h
  simpa only [distIdentity_186] using h

theorem expIdentityLePow_5 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ X₀ : MixedSampleSpace → expIdentity E.w.D F.q, IsUniformLocal (fun ω => (X₀ ω, fun k => F.elimInProof_4 k ω)) →
      radius (spanUniv_25 F X₀) ≤ 2 * E.Z ^ κ * E.sc.T := by
  intro κ
  obtain ⟨c₁, hc₁⟩ := IsGaloisMeasureTheoryTheory.existsLocalResolutionDataArtin (L := L)
  obtain ⟨c₂, hc₂⟩ := ArtinLSeries.LocalResolutionData.valuationPrimesBound (L := L) κ
  refine ⟨c₁ + c₂, ?_⟩
  intro E hE F hM X₀ hU
  classical
  have hq₁ : ArtinLSeries.IntegralIdentityLogCondition E.w E.sc F.m F.q₁ := hc₁ E (hE.mono (by omega)) F
  have hValuationIdentity_3 : IsUniformLocal X₀ := ExportDependsOnTheory.submoduleSubmoduleHA (E := X₀) (E' := fun ω k => F.elimInProof_4 k ω) hU
  have hXs : IsUniformLocal (fun ω k => F.elimInProof_4 k ω) := ExportDependsOnTheory.submoduleHASubmodule (E := X₀) (E' := fun ω k => F.elimInProof_4 k ω) hU
  have hBoundedDegreeIdentity : ∀ k, IsUniformLocal (F.elimInProof_4 k) := ((iffCardSubmoduleIndep (E := F.elimInProof_4)).mp hXs).1
  have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.addBound_30
  have hZ1 : (1 : ℝ) ≤ E.Z ^ κ := hM1.trans hM
  have hrd : ∀ (q : ℕ) [NeZero q] (X : MixedSampleSpace → expIdentity E.w.D q), ArtinLSeries.IntegralIdentityLogCondition E.w E.sc F.m q → IsUniformLocal X →
      radius (E.ℛ.fractionRingAlgebraMap F.y q X) ≤ E.sc.T := by
    intro q _ X hq hX
    have h := hc₂ E (hE.mono (by omega)) (ν := Unit) (μ := Empty) F.m (fun _ => F.y) (fun _ => q)
      (fun _ => X) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun j => j.elim)
      (by simpa using hZ1) (by simpa using zero_le_one.trans hZ1)
      (fun _ => ⟨F.hOneLeM, F.m_le_n, F.realInProof_10, IsGaloisMeasureTheoryTheory.subringInProof_81 F, hq⟩)
      (fun _ => hX) (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    have h' : E.valuationPrimes (E.ℛ.fractionRingAlgebraMap F.y q X) := by
      simpa [boxSum] using h
    exact h'.1.2
  have hy₀ : radius (E.ℛ.fractionRingAlgebraMap F.y F.q X₀) ≤ E.sc.T := hrd F.q X₀ F.adm hValuationIdentity_3
  have hysImpl : radius F.spanUniv_3 ≤ F.M * E.sc.T := by
    show radius (boxSum Finset.univ fun k => E.ℛ.fractionRingAlgebraMap F.y F.q₁ (F.elimInProof_4 k)) ≤ F.M * E.sc.T
    refine (spanLeSum_5 _ _).trans ?_
    calc ∑ k : Fin F.M, radius (E.ℛ.fractionRingAlgebraMap F.y F.q₁ (F.elimInProof_4 k)) ≤ ∑ _k : Fin F.M, E.sc.T :=
          Finset.sum_le_sum fun k _ => hrd F.q₁ (F.elimInProof_4 k) hq₁ (hBoundedDegreeIdentity k)
      _ = F.M * E.sc.T := by simp
  have hT0Impl : 0 ≤ E.sc.T :=
    (show 0 ≤ radius (E.ℛ.fractionRingAlgebraMap F.y F.q X₀) by rw [distIdentity_186]; exact dist_nonneg).trans hy₀
  calc radius (spanUniv_25 F X₀) ≤ radius (E.ℛ.fractionRingAlgebraMap F.y F.q X₀) + radius F.spanUniv_3 := addBound_515 _ _
    _ ≤ E.sc.T + F.M * E.sc.T := add_le_add hy₀ hysImpl
    _ = (F.M + 1) * E.sc.T := by ring
    _ ≤ 2 * E.Z ^ κ * E.sc.T := mul_le_mul_of_nonneg_right (by linarith) hT0Impl

end ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory.IsGaloisMeasureTheoryTheory

end
