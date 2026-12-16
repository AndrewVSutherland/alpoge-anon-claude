module

public import P.GaloisReductionEstimates.LocalResidueTowers.ToNNReal
public import P.GaloisReductionEstimates.LocalResidueTowers.ToNNRealSumIcoSuccTop
public import P.GaloisReductionEstimates.LocalResidueTowers.AddEqSpan

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisBigOperatorsTheory_2.REqRangeEqIcoTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : LocalResolutionData L}

def artinLSeriesLocalResolutionData_16 (F : E.LocalLogConditionRLeTopLeData) {m : ℕ} (C : MixedSampleSpace → Fin m) (j : ℕ) :=
  fun ω => ((fun i : Fin (j + 1) => F.X.δ i ω), ((fun i : Fin F.S.r => F.X.H i ω), C ω))

def finrankBound_103 (F : E.LocalLogConditionRLeTopLeData) (j : ℕ) := fun ω => (F.X.finrankBound (j + 1) ω, F.X.V ω, F.X.A ω)

theorem finrankBoundIdentity_35 (F : E.LocalLogConditionRLeTopLeData) {m : ℕ} (C : MixedSampleSpace → Fin m)
    (hC : IsDeterminedBy C (fun ω => (F.X.V ω, F.X.A ω)))
    (hAlgebraMapMemA : IsDeterminedBy (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    {j : ℕ} (hj : j < F.S.r) : entropyFiltration E.w.W (artinLSeriesLocalResolutionData_16 F C j) = entropyFiltration E.w.W (finrankBound_103 F j) := by
  have h1 := LocalImpl.ZeroEmodSubEmodTheory.RedData.finrankBoundGt_2 F.X j hj
  have h2 := LocalImpl.ZeroEmodSubEmodTheory.RedData.finrankBoundGt F.X j hj
  have hH := LocalImpl.ZeroEmodSubEmodTheory.RedData.redDataGt F.X
  apply leAntisymmSetoidBoundEq
  · intro ω ω' h
    simp only [finrankBound_103, Prod.mk.injEq] at h
    have e2 := h2 ω ω' (by simp only [Prod.mk.injEq]; exact h)
    simp only [Prod.mk.injEq] at e2
    have logInProof_5 := hH ω ω' (by simp only [Prod.mk.injEq]; exact ⟨h.2.1, h.2.2⟩)
    have eCImpl := hC ω ω' (by simp only [Prod.mk.injEq]; exact ⟨h.2.1, h.2.2⟩)
    simp only [artinLSeriesLocalResolutionData_16, Prod.mk.injEq]
    exact ⟨e2.1, logInProof_5, eCImpl⟩
  · intro ω ω' h
    simp only [artinLSeriesLocalResolutionData_16, Prod.mk.injEq] at h
    have hInjEqIdentity_2 := hAlgebraMapMemA ω ω' (by simp only [Prod.mk.injEq]; exact h.2)
    simp only [Prod.mk.injEq] at hInjEqIdentity_2
    have e1 := h1 ω ω' (by simp only [Prod.mk.injEq]; exact ⟨h.1, hInjEqIdentity_2⟩)
    simp only [Prod.mk.injEq] at e1
    simp only [finrankBound_103, Prod.mk.injEq]
    exact e1

theorem spanIdentity_166 (F : E.LocalLogConditionRLeTopLeData) {m : ℕ} (C : MixedSampleSpace → Fin m)
    (hU : IsUniformLocal (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : IsDeterminedBy C (fun ω => (F.X.V ω, F.X.A ω)))
    (hAlgebraMapMemA : IsDeterminedBy (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))) :
    ∃ 𝒦 : Set E.w.W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ (∀ i < F.S.r, entropyFiltration E.w.W (F.X.δ i) ∈ 𝒦) ∧
      (∀ i < F.S.r, entropyFiltration E.w.W (F.X.H i) ∈ 𝒦) ∧ entropyFiltration E.w.W C ∈ 𝒦 ∧
      (∀ j < F.S.r, entropyFiltration E.w.W (fun ω => (F.X.δ j ω, F.X.H j ω)) = entropyFiltration E.w.W (F.X.δ j) ⊞₂ entropyFiltration E.w.W (F.X.H j)) ∧
      ∀ j < F.S.r, entropyFiltration E.w.W (artinLSeriesLocalResolutionData_16 F C j) = boxSum (Finset.range (j + 1)) (fun i => entropyFiltration E.w.W (F.X.δ i)) ⊞₂
        (boxSum (Finset.range F.S.r) (fun i => entropyFiltration E.w.W (F.X.H i)) ⊞₂ entropyFiltration E.w.W C) :=
  NotMemRangeSelfInvInjTheory.addEqSpan_2 F C hU hC hAlgebraMapMemA

theorem spanUnivEqSpan_2 (F : E.LocalLogConditionRLeTopLeData) {m : ℕ} (C : MixedSampleSpace → Fin m)
    (hU : IsUniformLocal (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : IsDeterminedBy C (fun ω => (F.X.V ω, F.X.A ω)))
    (hAlgebraMapMemA : IsDeterminedBy (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))) :
    spanUniv_19 F ⊞₂ spanUniv_20 F C =
      boxSum (Finset.range F.S.r) fun j => (F.σ j - F.σ (j + 1)).toNNReal • entropyFiltration E.w.W (artinLSeriesLocalResolutionData_16 F C j) := by
  classical
  obtain ⟨𝒦, h, hδ, hH, hCm, pairInProof_27, hImageEqBy_2⟩ := spanIdentity_166 F C hU hC hAlgebraMapMemA
  have h0 : ∀ j, F.S.r ≤ j → F.σ j = 0 := fun j hj => F.hEqInProof_4 j (F.r_eq ▸ hj)
  let d : ℕ → E.w.W.M.F := fun i => if i < F.S.r then entropyFiltration E.w.W (F.X.δ i) else 0
  let e : ℕ → E.w.W.M.F := fun i => if i < F.S.r then entropyFiltration E.w.W (F.X.H i) else 0
  have hd : ∀ i, d i ∈ 𝒦 := fun i => by
    by_cases hi : i < F.S.r
    · simp only [d, hi, ↓reduceIte]; exact hδ i hi
    · simp only [d, hi, ↓reduceIte]; exact h.zero
  have he : ∀ i, e i ∈ 𝒦 := fun i => by
    by_cases hi : i < F.S.r
    · simp only [e, hi, ↓reduceIte]; exact hH i hi
    · simp only [e, hi, ↓reduceIte]; exact h.zero
  have key := ToNNRealSumOfNonnegToNNRealAddTheory.spanIdentity_103 h hd he hCm F.σ F.antitoneInProof h0
  have eT : spanUniv_19 F = boxSum (Finset.range F.S.r) fun j => (F.σ j).toNNReal • (d j ⊞₂ e j) := by
    rw [IndepIsDenseTheory.spanIdentity_31 h fun i _ => h.smul _ _ (h.box _ (hd i) _ (he i))]
    unfold spanUniv_19
    refine IndepIsDenseTheory.spanIdentity fun j _ => ?_
    simp only [d, e, j.isLt, ↓reduceIte]
    rw [pairInProof_27 j j.isLt]
  have eA : spanUniv_20 F C = (boxSum (Finset.range F.S.r) fun j => (F.σ 0 - F.σ j).toNNReal • e j) ⊞₂
      (F.σ 0).toNNReal • entropyFiltration E.w.W C := by
    rw [IndepIsDenseTheory.spanIdentity_31 h fun i _ => h.smul _ _ (he i)]
    unfold spanUniv_20
    congr 1
    refine IndepIsDenseTheory.spanIdentity fun j _ => ?_
    simp only [e, j.isLt, ↓reduceIte]
  rw [eT, eA, key]
  refine IndepIsDenseTheory.spanIdentity fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [hImageEqBy_2 j hj']
  congr 2
  · exact IndepIsDenseTheory.spanIdentity fun i hi => by
      simp only [d, lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.1 hi)) hj', ↓reduceIte]
  · congr 1
    exact IndepIsDenseTheory.spanIdentity fun i hi => by simp only [e, Finset.mem_range.1 hi, ↓reduceIte]

theorem finrankBoundIdentity_58 (F : E.LocalLogConditionRLeTopLeData) :
    ∃ 𝒦 : Set E.w.W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ (∀ j < F.S.r, entropyFiltration E.w.W (E.finrankBound (j + 1) F.X.submoduleExpIdentity_2) ∈ 𝒦) ∧
      entropyFiltration E.w.W F.X.V ∈ 𝒦 ∧ entropyFiltration E.w.W F.X.A ∈ 𝒦 ∧
      ∀ j < F.S.r, entropyFiltration E.w.W (finrankBound_103 F j) = entropyFiltration E.w.W (E.finrankBound (j + 1) F.X.submoduleExpIdentity_2) ⊞₂ (entropyFiltration E.w.W F.X.V ⊞₂ entropyFiltration E.w.W F.X.A) := by
  obtain ⟨𝒦, h, hr, hvImpl, ha⟩ := ModOneModMulRightDivSelfTheory.finrankBoundMembership F
  refine ⟨𝒦, h, fun j hj => ?_, hvImpl, ha, fun j _ => NatCastEqNatCastIffHITheory.finrankBoundIdentity_22 F j⟩
  rw [NatCastEqNatCastIffHITheory.finrankBoundIdentity_24]
  exact hr j hj

theorem toNNRealEqSpan (F : E.LocalLogConditionRLeTopLeData) :
    toNNRealInProof_17 F = boxSum (Finset.range F.S.r) fun j => (F.σ j - F.σ (j + 1)).toNNReal • entropyFiltration E.w.W (finrankBound_103 F j) := by
  obtain ⟨𝒦, h, hg, hvImpl, ha, hsplit⟩ := finrankBoundIdentity_58 F
  have h0 : ∀ j, F.S.r ≤ j → F.σ j = 0 := fun j hj => F.hEqInProof_4 j (F.r_eq ▸ hj)
  have hva : entropyFiltration E.w.W F.X.V ⊞₂ entropyFiltration E.w.W F.X.A ∈ 𝒦 := h.box _ hvImpl _ ha
  have hG : (boxSum (Finset.range F.S.r) fun j => (F.σ j - F.σ (j + 1)).toNNReal • entropyFiltration E.w.W (E.finrankBound (j + 1) F.X.submoduleExpIdentity_2))
      ∈ 𝒦 := ToNNRealSumOfNonnegToNNRealAddTheory.spanMembership h fun j hj => h.smul _ _ (hg j (Finset.mem_range.1 hj))
  rw [IndepIsDenseTheory.spanIdentity (v := fun j => (F.σ j - F.σ (j + 1)).toNNReal • entropyFiltration E.w.W (E.finrankBound (j + 1) F.X.submoduleExpIdentity_2) ⊞₂
      (F.σ j - F.σ (j + 1)).toNNReal • (entropyFiltration E.w.W F.X.V ⊞₂ entropyFiltration E.w.W F.X.A)) fun j hj => by
        rw [hsplit j (Finset.mem_range.1 hj), boxIdentity],
    IndepIsDenseTheory.spanIdentity_5 h (fun j hj => h.smul _ _ (hg j (Finset.mem_range.1 hj))) (fun j _ => h.smul _ _ hva),
    ToNNRealSumOfNonnegToNNRealAddTheory.spanEqSum_6 h hva, Finset.range_eq_Ico, ToNNRealSumOfNonnegToNNRealAddTheory.rangeIdentity_28 F.σ F.antitoneInProof h0 (Nat.zero_le _),
    ← Finset.range_eq_Ico]
  unfold toNNRealInProof_17 LocalLogConditionRLeTopLeData.univErase_2 LocalResolutionData.icoInProof
  rw [← F.r_eq, boxIdentity]
  exact h.elimInProof hG (h.smul _ _ hvImpl) (h.smul _ _ ha)

end ArtinLSeries.LocalResolutionData.IsGaloisBigOperatorsTheory_2.REqRangeEqIcoTheory

end
