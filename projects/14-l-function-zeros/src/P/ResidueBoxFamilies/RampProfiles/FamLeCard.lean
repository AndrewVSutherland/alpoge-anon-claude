module

public import P.ResidueBoxFamilies.GaloisShiftParameters.AntitoneIco
public import P.ResidueBoxFamilies.OrderReduction.MatrixInProofShift
public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData
public import P.GaloisReductionEstimates.EquivariantFamilies.ComapSubmodule
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.BoxPlaceSplittings.Small
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoiLeMul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.CeilToNatSelfLeToNatTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem rangeIoiLeM {P : MatrixInProof} {m n : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (hOneBound_22 : η ≤ 1 / 50)
    (hmn : m ≤ n) (hP : P.SubringLamCondition m 0 (FilterExpCondition.logInProof_3 η)) : rangeIoi n (P.of_applyInProof h η) (P.of_applyInProof h η) ≤ m := by
  have htrImpl : rangeIoi n (P.of_applyInProof h η) (P.of_applyInProof h η) = rangeIoi m (P.of_applyInProof h η) (P.of_applyInProof h η) := by
    unfold rangeIoi
    symm
    refine Finset.sum_subset (Finset.range_mono hmn) fun j _ hj => ?_
    have hj' : m ≤ j := by simpa using hj
    have hz : ∀ μ, P.of_applyInProof h η j μ = 0 := by
      intro μ
      unfold MatrixInProof.of_applyInProof
      split_ifs
      · exact hP.2.2.1 j _ hj'
      · rfl
    simp [hz]
  rw [htrImpl]
  let g : ZeroFreeHalfPlane.TendstoFinsetSumCondition := ⟨h, η, (FilterExpCondition.logInProof_3 η).toNat, hh, hη, hOneBound_22⟩
  have hSubmoduleGtSubmoduleCard : g.LamCondition (P.of_applyInProof h η) := MatrixInProof.ofApply_2 hP g le_rfl (Int.self_le_toNat _)
  have h1 : ∀ j μ, P.of_applyInProof h η j μ ≤ 1 := by
    intro j μ
    unfold MatrixInProof.of_applyInProof
    split_ifs
    · exact hP.2.1 _ _
    · exact zero_le_one
  have hmeas := (MatrixInProof.measurableConditionOfApply hP h η).1
  refine (rangeIoiLeMul_2 hSubmoduleGtSubmoduleCard h1 hmeas).trans ?_
  have h0 : 0 ≤ Real.log 1.8 / η := div_nonneg (Real.log_nonneg (by norm_num)) hη.le
  have hK : ((FilterExpCondition.logInProof_3 η).toNat : ℝ) < Real.log 1.8 / η + 1 := by
    unfold FilterExpCondition.logInProof_3
    rw [Int.ceil_toNat]
    exact Nat.ceil_lt_add_one h0
  have hl : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have expInProof_150 : ((FilterExpCondition.logInProof_3 η).toNat : ℝ) * η ≤ 1 := by
    have e1 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by
      field_simp
    have := mul_lt_mul_of_pos_right hK hη
    rw [e1] at this
    linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  show (m : ℝ) * (((FilterExpCondition.logInProof_3 η).toNat : ℝ) * η) ≤ m
  nlinarith

theorem famLeCard {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q]
    {a : σ → MatrixInProof} {m : ℕ} (hT : 1 ≤ sc.T) (hh : 0 < h) (hη : 0 < η) (hOneBound_22 : η ≤ 1 / 50) (hmn : m ≤ sc.n)
    (ha : ∀ α, (a α).SubringLamCondition m 0 (FilterExpCondition.logInProof_3 η)) (ζ : ∀ α, NeZeroFamZModCellData w sc q ((a α).of_applyInProof h η))
    (hζ : ∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) (X : MixedSampleSpace → ∀ _ : σ, ZMod q) (hX : IsUniformLocal X) :
    radius ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y X) ^ 2 ≤ (m + 1) * Fintype.card σ := by
  have hBc := (iffCardSubmoduleIndep (E := fun α ω => X ω α)).1 hX
  have prodApply : ∀ α, (ζ α).Y (fun o => X o α) ∈ submoduleMatrix_14 w.A (fun o => X o α) :=
    fun α => ⟨(ζ α).fix _ (hBc.1 α), (ζ α).mean _ (hBc.1 α)⟩
  have P : radius ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y X) ^ 2 = ∑ α, radius ((ζ α).Y fun o => X o α) ^ 2 := by
    rw [← matrixEqPow]
    simp only [← matrixEqPow]
    exact ResidueFamilyEstimates.InvLeInvMulLtMulTheory.matrixIdentity_82 hBc.2 prodApply prodApply
  have coefficientNormInProof : 1 / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hT
  have powNeZero : ∀ α, radius ((ζ α).Y fun o => X o α) ^ 2 ≤ m + 1 := by
    intro α
    have e1 := (abs_le.1 ((hζ α).powEqFinrank _ (hBc.1 α))).2
    have e2 := rangeIoiLeM (n := sc.n) hh hη hOneBound_22 hmn (ha α)
    linarith
  rw [P]
  calc ∑ α, radius ((ζ α).Y fun o => X o α) ^ 2 ≤ ∑ _α : σ, ((m : ℝ) + 1) :=
        Finset.sum_le_sum fun α _ => powNeZero α
    _ = (m + 1) * Fintype.card σ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end ArtinLSeries.RampProfiles.CeilToNatSelfLeToNatTheory
