module

public import P.ResidueBoxFamilies.CoefficientNets.IcoRowLeIcoIndicator
public import P.ResidueBoxFamilies.CoefficientNets.NumberFieldFinrankCondition
public import P.ResidueBoxFamilies.CoefficientNets.LogLeCard
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound2
public import P.ResidueBoxFamilies.FamilyOperations.LamFix
public import P.ResidueBoxFamilies.CoefficientNets.LeTransLeSelfPow
public import P.ResidueBoxFamilies.CoefficientNets.LogLeQ
public import P.ResidueBoxFamilies.CoefficientNets.MeasurableConditionRow
public import P.ResidueBoxFamilies.CoefficientNets.PowBound3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem famGe {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {κ m k d Q q' i₀ kl hMap : ℕ} [NeZero Q]
    [NeZero q'] (factorialInProof_2 : k + (d + 1) = m) (hmn : m ≤ sc.n) (hK : i₀ + hMap ≤ g.K) (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc)
    (hAddLeFoldl : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hcard : ((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hSMemQ : NumberFieldFinrankCondition_9 w sc g i₀ kl hMap m Q) (hsq : NumberFieldFinrankCondition_9 w sc g i₀ kl hMap m q')
    (hq : (q' : ℝ) * sc.T ^ 10 ≤ Q) (hQ : Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ))
    (ζ₁ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc Q (icoRow g i₀ kl hMap m d α.2))
    (ζ₂ : ∀ β : matrixInProof_2 κ k, NeZeroFamZModCellData w sc q' (icoIndicator_2 g i₀ kl hMap β))
    (ζ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc Q (icoRow g i₀ kl hMap m (d + 1) α.2))
    (h₁ : ∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ₁ α)) (h₂ : ∀ β, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ₂ β)) (h : ∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) :
    FamilyOperations.CondSuccCondition (famMatrix_3 (FamImpl.smul (5 * m : ℝ≥0) (FamImpl.productSubmodules fun α => (ζ₁ α).toFamImpl))
        (FamilyOperations.add (FamImpl.filterLocal ((m - k : ℕ) : ℝ≥0)) (FamImpl.smul ((4 * m + k : ℕ) : ℝ≥0) (FamImpl.productSubmodules fun β => (ζ₂ β).toFamImpl))))
      (FamImpl.smul (5 * m : ℝ≥0) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl))
      (5 * m * (ResidueFamilyEstimates.oneInProof sc 6 * √((κ * (m + 1) : ℕ) : ℝ))) := by
  have injRingHom : k ≤ m := by omega
  obtain ⟨hLamLeOne, ha, hb⟩ := RowMeasureTheoryTheory.subEqAdd_6 factorialInProof_2
  obtain ⟨hLeTransIdentity_69, hEBound, he0⟩ := RowMeasureTheoryTheory.powBoundInProof_221 hT
  have key := RowMeasureTheoryTheory.famMatrixFam (w := w) (Q := Q) (q' := q') injRingHom (5 * m : ℝ≥0)
    ((m - k : ℕ) : ℝ≥0) ((4 * m + k : ℕ) : ℝ≥0) (artinLSeries_30 m k) (1 - artinLSeries_30 m k) ha hb
    (F := fun α => (ζ₁ α).toFamImpl) (H := fun α => (ζ α).toFamImpl) (G := fun β => (ζ₂ β).toFamImpl)
    (e := fun _ => ResidueFamilyEstimates.oneInProof sc 6) (fun _ => he0) ?_ ?_
  · intro X hX
    refine le_trans (key X hX) (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card (matrixInProof_2 κ m) : ℝ) = ((κ * (m + 1) : ℕ) : ℝ) := by
      simp [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]
    rw [hc, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he0]
    push_cast
    ring
  · intro β Z X' setoidInProof_19
    have mulLeAdd : ((RowMeasureTheoryTheory.up injRingHom β).2 : ℕ) ≤ k := Nat.le_of_lt_succ β.2.isLt
    obtain ⟨hs1, hs2Impl, hle, hbase, honeImpl⟩ := rowIdentity_8 (g := g) (i₀ := i₀) (kl := kl) (hMap := hMap) factorialInProof_2 mulLeAdd
    obtain ⟨hHbase, hMeasurableConditionIdentity_2, htBImpl, hOMembership_3⟩ := RowMeasureTheoryTheory.measurableConditionRow (g := g) (i₀ := i₀) (kl := kl) (hMap := hMap)
      (n := sc.n) hK hmn factorialInProof_2 mulLeAdd
    obtain ⟨hHbase_3, htS, hHbase_6⟩ := measurableConditionEqIcoRow (g := g) (i₀ := i₀) (kl := kl) (hMap := hMap) hK (n := sc.n) (k := k)
      (row := (RowMeasureTheoryTheory.up injRingHom β).2) (by omega)
    obtain ⟨hOfApplyEqMin, htMImpl, hHbase_5⟩ := measurableConditionEqIcoRow (g := g) (i₀ := i₀) (kl := kl) (hMap := hMap) hK (n := sc.n) (k := m)
      (row := (RowMeasureTheoryTheory.up injRingHom β).2) hmn
    obtain ⟨-, -, factorialInProof_189⟩ := measurableConditionLeIcoRow (g := g) (i₀ := i₀) (kl := kl) (hMap := hMap) hK hmn d (RowMeasureTheoryTheory.up injRingHom β).2
    have htop : ∀ j μ, rowInProof_4 m k (icoRow g i₀ kl hMap m d) (RowMeasureTheoryTheory.up injRingHom β).2 j μ +
        (1 - artinLSeries_30 m k) * oneGt_2 (icoRow g i₀ kl hMap m d) (RowMeasureTheoryTheory.up injRingHom β).2 j μ ≤
        icoRow_2 g i₀ kl hMap m (RowMeasureTheoryTheory.up injRingHom β).2 j μ := fun j μ => by
      have h := factorialInProof_189 j μ
      rw [hs1] at h
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
    have hOneGtIdentity : ∀ j μ, oneGt_2 (icoRow g i₀ kl hMap m d) (RowMeasureTheoryTheory.up injRingHom β).2 j μ = 0 ∨
        oneGt_2 (icoRow g i₀ kl hMap m d) (RowMeasureTheoryTheory.up injRingHom β).2 j μ = 1 := fun j μ => by
      unfold oneGt_2
      split_ifs <;> simp
    have gen : ∀ (a₁ a₀ : ℕ → ℝ → ℝ≥0), a₁ = icoRow g i₀ kl hMap m d (RowMeasureTheoryTheory.up injRingHom β).2 →
        a₀ = icoRow g i₀ kl hMap m (d + 1) (RowMeasureTheoryTheory.up injRingHom β).2 →
        ∀ (z₁ : NeZeroFamZModCellData w sc Q a₁) (z : NeZeroFamZModCellData w sc Q a₀), ResidueFamilyEstimates.NeZeroSubmoduleZModData z₁ → ResidueFamilyEstimates.NeZeroSubmoduleZModData z →
        dist (projFixedByStabilizer Z ((z₁.Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂ (1 - artinLSeries_30 m k) • (ζ₂ β).Y X') ⊞₂
          artinLSeries_30 m k • entropyFiltration w.A.toGaussianGeometry X')) (z.Y Z) ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
      intro a₁ a₀ h1 h0 z₁ z hz₁ hz
      rw [hs1] at h1
      rw [hs2Impl] at h0
      subst h1 h0
      exact CoefficientNets.TilesHXTheory.distBound_172 hLamLeOne hT hAddLeFoldl ⟨hHbase, hHbase_3, hMeasurableConditionIdentity_2, hOfApplyEqMin⟩ ⟨htBImpl, htS, hOMembership_3, htMImpl⟩ hHbase_6 hOneGtIdentity
        hHbase_5 hle hbase honeImpl htop (RowMeasureTheoryTheory.logLeQ hmn hK hSMemQ hsq _) hq hQ hz₁ (h₂ β) hz setoidInProof_19
    exact le_trans (gen _ _ rfl rfl (ζ₁ _) (ζ _) (h₁ _) (h _)) hLeTransIdentity_69
  · intro α hα X hX
    exact le_trans (RowMeasureTheoryTheory.leTransLeSelfPow_3 hT hAddLeFoldl hmn hK hSMemQ hQ d α.2 rfl
      (icoRowIdentity_2 (g := g) (i₀ := i₀) (kl := kl) (hMap := hMap) factorialInProof_2 hα) (ζ₁ α) (ζ α) X hX) hEBound

end ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2
