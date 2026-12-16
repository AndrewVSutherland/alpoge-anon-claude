module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RampProfileBounds.ExistsNeZeroLogCondition
public import P.ResidueBoxProfiles.RampProfileBounds.MatrixBound
public import P.ResidueBoxProfiles.SqrtDistanceBounds.ExistsElimNeZero
public import P.ResidueBoxFamilies.BoxPlaceSplittings.Small
public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.ArrowProdEquivProdArrowCardPiTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones

theorem powIdentity_257 {T : ℝ} (hT : 0 ≤ T) (a : ℝ) : (T ^ a) ^ 2 = T ^ (2 * a) := by
  rw [← Real.rpow_natCast (T ^ a) 2, ← Real.rpow_mul hT]
  congr 1
  push_cast
  ring

theorem powBoundInProof_1130 {T L : ℝ} (hT : 1 ≤ T) (hL0Impl : 0 ≤ L) (hL : 2 * L ≤ T ^ (1 / 1000 : ℝ)) :
    (T ^ (-((1 / 3 : ℝ) ^ 6))) ^ 2 * L ≤ (T ^ (-((1 / 3 : ℝ) ^ 7))) ^ 2 := by
  have hT0Impl : 0 < T := lt_of_lt_of_le one_pos hT
  rw [powIdentity_257 hT0Impl.le, powIdentity_257 hT0Impl.le]
  have hL' : L ≤ T ^ (1 / 1000 : ℝ) := by
    have := Real.rpow_nonneg hT0Impl.le (1 / 1000 : ℝ)
    linarith
  calc T ^ (2 * -((1 / 3 : ℝ) ^ 6)) * L ≤ T ^ (2 * -((1 / 3 : ℝ) ^ 6)) * T ^ (1 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_left hL' (Real.rpow_nonneg hT0Impl.le _)
    _ = T ^ (2 * -((1 / 3 : ℝ) ^ 6) + 1 / 1000) := (Real.rpow_add hT0Impl _ _).symm
    _ ≤ T ^ (2 * -((1 / 3 : ℝ) ^ 7)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

def ElimNeZeroCondition_7 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U envInProof US zc : ℝ} {FixMemMvPolynomialSymplecticGroup Q elimInProof_9 : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup] [NeZero Q] [NeZero elimInProof_9] {R₀ : ℕ},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q ≤ FixMemMvPolynomialSymplecticGroup → sc.T ^ C * elimInProof_9 ≤ Q → zc ≤ Real.log elimInProof_9 →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → envInProof ≤ Real.log FixMemMvPolynomialSymplecticGroup → Real.log FixMemMvPolynomialSymplecticGroup ≤ US → 2 * Real.log FixMemMvPolynomialSymplecticGroup ≤ sc.T ^ (1 / 1000 : ℝ) → envInProof ≤ Real.log Q →
    artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η),
      ∀ (B' : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q) (Z : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9),
        IsUniformLocal (fun o => (B' o, Z o)) →
          conePairing ((famBox_3 h Q R₀ (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => zMod_2 (B' o) (Z o)))
                   (entropyFiltration w.A.toGaussianGeometry B') ≤
            C * ResidueFamilyEstimates.oneInProof sc 7 * (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ)

theorem maxElim_3 : ElimNeZeroCondition_7 := by
  classical
  obtain ⟨c₁, hK1⟩ := matrixInProof_102.logBound_118
  obtain ⟨c₂, hK2⟩ := matrixInProof_102.matrixBound_112
  obtain ⟨c₃, C₃, subgroupInProof_124⟩ := matrixInProof_102.existsElimNeZero
  refine ⟨max c₁ (max c₂ c₃), max C₃ 2, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc FixMemMvPolynomialSymplecticGroup Q elimInProof_9 _ _ _ R₀ hN hR hOneLeMul_3 hValueNonneg_47 hzcImpl hY hClog hLogEqLogLeLog_3 xleInProof hLogEqLeTrans_3
    hR₁ hR₂ J B' Z hu
  have hR1 := hR.mono (le_max_left c₁ (max c₂ c₃))
  have hR2Impl := hR.mono ((le_max_left c₂ c₃).trans (le_max_right c₁ (max c₂ c₃)))
  have hR3 := hR.mono ((le_max_right c₂ c₃).trans (le_max_right c₁ (max c₂ c₃)))
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hS : matrixInProof_102.LogCondition_3 β r sc envInProof US FixMemMvPolynomialSymplecticGroup Q := ⟨hOneLeMul_3, hClog, hLogEqLogLeLog_3, xleInProof, hY⟩
  have hElimIdentity_41 : sc.T ^ C₃ * elimInProof_9 ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (le_max_left _ _))
      (Nat.cast_nonneg _)) hValueNonneg_47
  obtain ⟨labOfApply, hMatrixConditionGt⟩ := hK1 hN hR1 hClog hLogEqLogLeLog_3 J
  have hB := hK2 hN hR2Impl hS hR₁ hR₂ J labOfApply hMatrixConditionGt
  set sQ := matrixInProof_102.boxInProof_5 β r Φ Q with hSMemQ
  set sq := matrixInProof_102.boxInProof_5 β r Φ elimInProof_9 with hsq
  have hpi : IsUniformLocal (fun o (α : Φ × Fin (r + 1)) => (sQ (B' o) α, sq (Z o) α)) :=
    FamilyOperations.comapGt (FamilyOperations.uniqueApplySymmApply ((sQ.prodCongr sq).trans
      (Equiv.arrowProdEquivProdArrow (Φ × Fin (r + 1)) (fun _ => BoxShearEstimates.Box fun _ : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) => Q)
        (fun _ => BoxShearEstimates.Box fun _ : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) => elimInProof_9)).symm)) _ hu
  obtain ⟨hunImpl, hind⟩ := (iffCardSubmoduleIndep (E := fun α o => (sQ (B' o) α, sq (Z o) α))).1 hpi
  obtain ⟨hB', -, -⟩ := indepIff.1 hu
  have hsB : IsUniformLocal fun o => sQ (B' o) := FamilyOperations.comapGt (FamilyOperations.uniqueApplySymmApply sQ) _ hB'
  obtain ⟨hBox_29, hBox_33⟩ := (iffCardSubmoduleIndep (E := fun α o => sQ (B' o) α)).1 hsB
  have hX : IsUniformLocal fun o => zMod_2 (B' o) (Z o) := FamilyOperations.comapGt BoxTileEstimates.boxGtZMod _ hu
  set F := entropyFiltration w.A.toGaussianGeometry B' with hF
  have hSubIdentity_3 : entropyFiltration w.A.toGaussianGeometry (fun o => sQ (B' o)) = F := by
    have hk : Setoid.ker (fun o => sQ (B' o)) = Setoid.ker B' :=
      Setoid.ext fun a b => by
        show sQ (B' a) = sQ (B' b) ↔ B' a = B' b
        exact sQ.injective.eq_iff
    rw [hF]
    unfold entropyFiltration
    rw [hk]
  have hFf : boxSum Finset.univ (fun α => entropyFiltration w.A.toGaussianGeometry (fun o => sQ (B' o) α)) = F := by
    rw [ZeroFreeHalfPlane.spanIdentity_11 w.A hBox_33 fun α => (hBox_29 α).1]
    exact hSubIdentity_3
  set x : Φ × Fin (r + 1) → w.A.M.F := fun α =>
    (matrixInProof_102.detEqFromCols h η β r k₀ Q labOfApply α).Y fun o => zMod_2 (sQ (B' o) α) (sq (Z o) α) with hx
  set f : Φ × Fin (r + 1) → w.A.M.F := fun α => entropyFiltration w.A.toGaussianGeometry (fun o => sQ (B' o) α) with hf
  have hxc : ∀ α, x α ∈ submoduleMatrix_14 w.A (fun o => (sQ (B' o) α, sq (Z o) α)) := fun α => by
    have hPowLeQ_3 : IsUniformLocal fun o => zMod_2 (sQ (B' o) α) (sq (Z o) α) :=
      FamilyOperations.comapGt BoxTileEstimates.boxGtZMod _ (hunImpl α)
    exact ⟨((matrixInProof_102.detEqFromCols h η β r k₀ Q labOfApply α).fix _ hPowLeQ_3).mono
        (ExportDependsOnTheory.dependsOnGt (fun o => (sQ (B' o) α, sq (Z o) α)) fun p => zMod_2 p.1 p.2),
      (matrixInProof_102.detEqFromCols h η β r k₀ Q labOfApply α).mean _ hPowLeQ_3⟩
  have hfc : ∀ α, f α ∈ submoduleMatrix_14 w.A (fun o => (sQ (B' o) α, sq (Z o) α)) := fun α =>
    ⟨(submoduleMatrix_3 (hBox_29 α).1).mono (ExportDependsOnTheory.dependsOnGt (fun o => (sQ (B' o) α, sq (Z o) α)) Prod.fst),
      FamilyOperations.valueEqZero_63 _ (hBox_29 α).1⟩
  have hsplit : conePairing (boxSum Finset.univ x) F = ∑ α, conePairing (x α) (f α) := by
    rw [← hFf]
    exact ResidueFamilyEstimates.InvLeInvMulLtMulTheory.matrixIdentity_82 hind hxc hfc
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hN'
  set M : ℕ := Fintype.card (SubringOrderExponentTestData Φ β r) with hM
  have hValueNonneg_56 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 7 := Real.rpow_nonneg (by linarith) _
  have hValueNonneg_40 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 6 := Real.rpow_nonneg (by linarith) _
  have hAddBound_18 : conePairing (boxSum Finset.univ x) F ≤ N * ResidueFamilyEstimates.oneInProof sc 7 := by
    rw [hsplit]
    calc ∑ α, conePairing (x α) (f α) ≤ ∑ _α : Φ × Fin (r + 1), ResidueFamilyEstimates.oneInProof sc 7 :=
          Finset.sum_le_sum fun α _ => subgroupInProof_124 hN hR3 hS hLogEqLeTrans_3 hElimIdentity_41 hzcImpl labOfApply α (fun o => sQ (B' o) α)
            (fun o => sq (Z o) α) (hunImpl α)
      _ = N * ResidueFamilyEstimates.oneInProof sc 7 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hG : (FamilyOperations.comapSubmodule (matrixInProof_102.boxInProof_5 β r Φ Q) (FamilyOperations.uniqueApplySymmApply (matrixInProof_102.boxInProof_5 β r Φ Q))
      (FamImpl.productSubmodules fun α => matrixInProof_102.detEqFromCols h η β r k₀ Q labOfApply α)).Y (fun o => zMod_2 (B' o) (Z o)) = boxSum Finset.univ x := rfl
  have hd := hB _ hX
  rw [hG] at hd
  have habs := abs_le.1 (RadialMetricAction.matrixLeDist_2 F
    ((famBox_3 h Q R₀ (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => zMod_2 (B' o) (Z o)))
    (boxSum Finset.univ x))
  rw [matrixIdentity F, matrixIdentity F] at habs
  have hQPos : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hPowLeMul_4 : radius F ^ 2 = (M : ℝ) * Real.log Q := by
    rw [hF, radius_sq_entropyFiltration_eq_entropy (W := w.A.toGaussianGeometry) hB'.1, IsUniformLocal.H hB', Fintype.card_pi]
    simp only [ZMod.card, Finset.prod_const, Finset.card_univ]
    rw [Nat.cast_pow, Real.log_pow]
  have hLeTransIdentity_37 : (Q : ℝ) ≤ FixMemMvPolynomialSymplecticGroup := by
    have a := one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num) (n := artinLSeriesCutOutInWeight β r)
    have b : (1 : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) + 1 := by linarith [(Nat.cast_nonneg (artinLSeriesCutOutInWeight β r) : (0 : ℝ) ≤ _)]
    have c := one_le_pow₀ coefficientNormInProof (n := 10)
    exact le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a b) c)) hOneLeMul_3
  have hL0Impl : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q))
  have hL : 2 * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans (by linarith [Real.log_le_log hQPos hLeTransIdentity_37]) xleInProof
  have hnum := powBoundInProof_1130 coefficientNormInProof hL0Impl hL
  have hM2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ M := by exact_mod_cast h0
      nlinarith
  have sqrtLog_7 : ResidueFamilyEstimates.oneInProof sc 6 * radius F ≤ ResidueFamilyEstimates.oneInProof sc 7 * M := by
    have ha : 0 ≤ ResidueFamilyEstimates.oneInProof sc 6 * radius F := mul_nonneg hValueNonneg_40 (valueNonneg _)
    have hb : 0 ≤ ResidueFamilyEstimates.oneInProof sc 7 * M := mul_nonneg hValueNonneg_56 (Nat.cast_nonneg _)
    refine (pow_le_pow_iff_left₀ ha hb two_ne_zero).1 ?_
    rw [mul_pow, hPowLeMul_4, mul_pow]
    have h7 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 7 ^ 2 := sq_nonneg _
    calc ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * ((M : ℝ) * Real.log Q) = (M : ℝ) * (ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * Real.log Q) := by ring
      _ ≤ (M : ℝ) * ResidueFamilyEstimates.oneInProof sc 7 ^ 2 := mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg _)
      _ ≤ ResidueFamilyEstimates.oneInProof sc 7 ^ 2 * (M : ℝ) ^ 2 := by nlinarith
  have hNM : (N : ℝ) ≤ M := by
    have : N ≤ M := by
      simp only [hN', hM, Fintype.card_prod, Fintype.card_fin]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact_mod_cast this
  have hdn : radius F * dist ((famBox_3 h Q R₀ (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => zMod_2 (B' o) (Z o)))
      (boxSum Finset.univ x) ≤ ResidueFamilyEstimates.oneInProof sc 6 * radius F := by
    rw [mul_comm (ResidueFamilyEstimates.oneInProof sc 6)]
    exact mul_le_mul_of_nonneg_left hd (valueNonneg _)
  have hC : 2 * (ResidueFamilyEstimates.oneInProof sc 7 * M) ≤ max C₃ 2 * ResidueFamilyEstimates.oneInProof sc 7 * M := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hValueNonneg_56 (Nat.cast_nonneg _))
  have hNe : (N : ℝ) * ResidueFamilyEstimates.oneInProof sc 7 ≤ ResidueFamilyEstimates.oneInProof sc 7 * M := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hNM hValueNonneg_56
  linarith [habs.2]

end ArtinLSeries.CutOutInWeightImpl.ArrowProdEquivProdArrowCardPiTheory
