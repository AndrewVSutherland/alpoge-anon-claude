module
public import P.GaloisPrimeEstimates.TentProfiles.NeZeroLogCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.LogMeasureWeights.LatticeResidueCounting.ToNNRealValuationCondition
public import P.LogMeasureWeights.LatticeResidueCounting.GeneralPositionCore
public import P.LogMeasureWeights.LatticeResidueCounting.CardAlgebraMap
public import P.LogMeasureWeights.LatticeResidueCounting.LocNIdentity
public import P.LogMeasureWeights.LatticeResidueCounting.Submodule
public import P.LogMeasureWeights.LatticeResidueCounting.ReprExpectEqSumDivCard
public import P.LogMeasureWeights.LatticeResidueCounting.AtTopLift
public import P.LogMeasureWeights.LatticeResidueCounting.DistLePow
public import P.LogMeasureWeights.LatticeResidueCounting.AddBound
public import P.LogMeasureWeights.LatticeResidueCounting.IdealSubring
public import P.LogMeasureWeights.LatticeResidueCounting.SubmoduleSizeLeSqrt
public import P.LogMeasureWeights.LatticeResidueCounting.IffCoordGt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.ToNNRealZeroKPosTheory

set_option maxHeartbeats 800000 in
theorem notNonemptyIffEqEmptySumEmpty (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : NeZeroLogCondition_2 L := by
  refine ⟨300 * Module.finrank ℚ L, ?_⟩
  intro w β ω S G hR Y n N' _ consValFinOne hq hlq hSYImpl
  have hdc : Fintype.card w.D = Module.finrank ℚ L := w.cardEqFinrank
  rw [← hdc] at consValFinOne hSYImpl ⊢
  set d := Fintype.card w.D with hSubEqD
  have hS : (100 : ℝ) ≤ S := hR.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hc : w.algebraMapInProof ^ 10 ≤ S := hR.2.2
  have hIn : w.subalgebraInProof ω := hR.2.1
  have hc1 : 100 ≤ w.algebraMapInProof := w.algebraMapInProof_5.hundred
  have hd1Impl : 1 ≤ d := w.oneLeCard
  have algebraMapInProof_150 : (d : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have hD : 0 < d := hd1Impl
  have frameInProof_12 : S ^ 5 ≤ (Y : ℝ) := by
    refine le_trans (pow_le_pow_right₀ hS1 ?_) hSYImpl
    omega
  have hOneIdentity_12 : 2 ≤ Y := by
    have h1 : (2 : ℝ) ≤ Y := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
    exact_mod_cast h1
  have hq' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := by exact_mod_cast hq
  have hLogIdentity_15 : (d : ℝ) * Real.log ((Y : ℝ) * N') ≤ S / 2 := by exact_mod_cast hlq
  have hN2 : 2 ≤ N' := by
    have hY0Impl : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
    have hHahnSeriesIdentity : (1 : ℝ) ≤ 2 * Y := by
      have : (2 : ℝ) ≤ Y := by exact_mod_cast hOneIdentity_12
      linarith
    have h1 : 2 * (Y : ℝ) ≤ (2 * (Y : ℝ)) ^ (n + 6) := le_self_pow₀ hHahnSeriesIdentity (by omega)
    have h2 : (2 : ℝ) ≤ N' := by nlinarith
    exact_mod_cast h2
  haveI : NeZero Y := ⟨by omega⟩
  haveI : NeZero N' := ⟨by omega⟩
  set T := consValFinOne.valuationLePow_3 with hT
  have hPowEqMono := consValFinOne.1
  refine ⟨T.V β N', T.locNIdentity β hOneIdentity_12 hN2 hS1 frameInProof_12 hIn hPowEqMono (inv_le_one_of_one_le₀ (one_le_pow₀ hS1)) hq, ?_⟩
  intro t k B i₀ ht hk zeroLeCardDistinct hB2 hBS hn om hom hle hstepImpl _
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := ω.expLeAdd
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have num := fun P (hP : P ∈ ω.S) =>
    w.logBound_162 hS hc hc1 hd1Impl algebraMapInProof_150 ht hk zeroLeCardDistinct (hPowEqMono P hP).1 (hPowEqMono P hP).2 hq' hLogIdentity_15
  obtain ⟨-, ⟨expInProof_149, hkH, -, h3, -, hExpEqLogLeIffLeExp, hζ⟩, -, -, -, -, -⟩ := num P₀ hP₀
  set e : ℝ := 1 / (2 * (B : ℝ)) with he
  have hB : (2 : ℝ) ≤ B := by exact_mod_cast hB2
  have he0 : 0 < e := by positivity
  have hBijectiveKerEqSpanEq : e ≤ 1 / 4 := by
    rw [he]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hn1 : 1 ≤ n := by omega
  have hyps : LamValuePosKPosLamData t ((k : ℝ) * t) e S k i₀ n om :=
    { valuePos_5 := by nlinarith [one_le_pow₀ (n := 300 * d) hS1]
      k_pos := by
        have : (1 :  ℝ) ≤ k := le_trans (one_le_pow₀ hS1) hk
        exact_mod_cast this
      univIdentity := rfl
      valuePos := he0
      addLeLog := hBijectiveKerEqSpanEq
      hNBound := by
        have h1 : (1 : ℝ) / (2 * e) = B := by rw [he]; field_simp
        rw [h1]; exact_mod_cast hn
      of_applyInProof := hom
      subringIdentityLeLam := hle
      hMaxBound := hstepImpl }
  have h7 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := fun P hP => by
    have h1 : (7 : ℝ) < Y := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
    have h2 := (hPowEqMono P hP).1
    have h3 : 7 < Y := by exact_mod_cast h1
    omega
  have hM2 : 2 ≤ w.cardInProof_5 Y N' := by
    unfold PairMemDomUpperData.cardInProof_5
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc 2 * Y ≤ Y * N' := by nlinarith
      _ ≤ (Y * N') ^ d := Nat.le_self_pow (by omega) _
  have hex : ∀ P (hP : P ∈ ω.S), ∃ E : Fin 2 → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      IsUniformLocal (pairVariables (E 0) (E 1)) ∧ w.SubmoduleCondition_2 P n (rankLeMinpoly S) E (T.V β N') ∧
      ∀ᶠ I in atTop, ∀ [Fintype (Lift.subgroupInProof_23 (submoduleSize (w.cardInProof_6 Y N')) I)],
        Nonempty (GeneralPositionImpl.SubmoduleZModLamOnePointData (w.sys P (h7 P hP)) n (E 0) (T.submoduleZMod_23 P n (E 1)) t ((k : ℝ) * t) e S k i₀ om
          (w.cardInProof_6 Y N') (Lift.subgroupInProof_23 (submoduleSize (w.cardInProof_6 Y N')) I) (T.zMod_49 β P n (w.cardInProof_9 Y S) k)
          (w.subfieldInProof_6 β (H' := w.cardInProof_9 Y S)) (w.reprInProof β (H' := w.cardInProof_9 Y S)) (T.reprInProof_3 β P (H' := w.cardInProof_9 Y S))
          (T.idealInProof P n) (T.subringInProof β N') (PowLeNamesEtaSideData.sqrtLeOne S k) (1 / k) (S⁻¹ ^ 30) S (w.rangeCardLog S P n Y N')
          ((S⁻¹ ^ 30) ^ 2 / 4) (w.cardAlgebraMap Y S) (1 / (w.cardInProof_9 Y S : ℝ))) := by
    intro P hP
    obtain ⟨⟨hnS, hnp, ht1Impl, hk3, hH3, -, differentiableOnEqExp⟩, ⟨hByIdentity_9, -, hAddBound_18, h3Impl, algebraMapInProof_158, -, hζ'⟩, -,
      ⟨coprimeCard, hQ, -, hPowEqBy_26, hSMembership_3, -, hCardLeG_2, -⟩, ⟨hValueNonneg_4, hSumMemPowerset, hδ1, -⟩, ⟨hz0Impl, hz1Impl⟩, -⟩ := num P hP
    have hYBound := (hPowEqMono P hP).1
    have hDerivative : (P : ℕ) ≤ 2 * Y := by
      have h1 := (hPowEqMono P hP).2
      have hz : (S ^ (300 * d))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
      have hY0Impl : (0 : ℝ) ≤ Y := by positivity
      have h2 : (P : ℝ) ≤ 2 * Y := by nlinarith
      exact_mod_cast h2
    obtain ⟨E, squarefreeInProof_10, -, hValuePos_60⟩ := T.zModLePow β hOneIdentity_12 hN2 (hIn hP) hYBound coprimeCard
    have hScIdentity_7 : IsUniformLocal (fun o α => E α o) := by
      have h1 : (fun o α => E α o) = fun o α => ![E 0, E 1] α o := by
        funext o α; fin_cases α <;> rfl
      rw [h1]; exact iffCoordGt.2 squarefreeInProof_10
    have hE0 : w.SubmoduleCondition_2 P n (PowLeNamesEtaSideData.rangeInProof_2 P n N') E (T.V β N') :=
      ⟨hScIdentity_7, fun α => by unfold PowLeNamesEtaSideData.rangeInProof_2; exact_mod_cast hValuePos_60 α⟩
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
    have expIdentityBound := T.submoduleZModSubmodule β hIn hP hn1 hE0
    have hτ1 : w.rangeCard_2 S P n Y N' ≤ 1 :=
      hCardLeG_2.trans (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1))
    have sqrtLog_7 : Real.sqrt (2 * Real.log ((Y : ℝ) * w.cardInProof_5 Y N')) ≤ S :=
      le_trans (le_add_of_nonneg_right zero_le_one) differentiableOnEqExp
    have hL := T.generalPositionCore β (k := k) hIn hP hn1 hOneIdentity_12 hN2 hYBound hDerivative hQ hS hc hc1 algebraMapInProof_150 hζ' hE0 hτ1 hByIdentity_9 h3Impl algebraMapInProof_158
      (by omega) sqrtLog_7
    obtain ⟨hcard, -⟩ := T.idealNotMemZMod β P n (w.cardInProof_9 Y S) k (by omega)
    have onePointZMod_41 : radius (entropyFiltration (w.core P).W' (submoduleSize (w.cardInProof_6 Y N'))) + 1 ≤ S := by
      have h1 := (submoduleSizeLeSqrt (w.core P).W' hOneIdentity_12 hM2).1
      change radius (entropyFiltration (w.core P).W' (submoduleSize (ZeroFreeHalfPlane.zMod_20 Y (w.cardInProof_5 Y N')))) + 1 ≤ S
      exact le_trans (by linarith only [h1]) differentiableOnEqExp
    refine ⟨E, squarefreeInProof_10, ⟨hScIdentity_7, fun α => (hE0.2 α).trans hSMembership_3⟩, ?_⟩
    exact GeneralPositionImpl.atTopLift_2 (w.sys P (h7 P hP)) w.fueterPolyaConjectureStatement hyps (iffCoordGt.1 expIdentityBound.1)
      (fun i => T.dependsOnSubmodule_2 β hOneIdentity_12 hN2 i) expIdentityBound hL hcard hS1 hnS hnp onePointZMod_41 ht1Impl (hz1Impl.trans
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1))) hz0Impl hk3 hH3 hPowEqBy_26 hValueNonneg_4 (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hSumMemPowerset hδ1
      (by positivity)
  choose E squarefreeInProof_10 hMonoIdentity_2 hI using hex
  have logHeightLeFinrank : ∀ᶠ I in atTop, ∀ P ∈ ω.S, ∀ hP : P ∈ ω.S,
      ∀ [Fintype (Lift.subgroupInProof_23 (submoduleSize (w.cardInProof_6 Y N')) I)],
        Nonempty (GeneralPositionImpl.SubmoduleZModLamOnePointData (w.sys P (h7 P hP)) n (E P hP 0) (T.submoduleZMod_23 P n (E P hP 1)) t ((k : ℝ) * t) e S k i₀
          om (w.cardInProof_6 Y N') (Lift.subgroupInProof_23 (submoduleSize (w.cardInProof_6 Y N')) I) (T.zMod_49 β P n (w.cardInProof_9 Y S) k)
          (w.subfieldInProof_6 β (H' := w.cardInProof_9 Y S)) (w.reprInProof β (H' := w.cardInProof_9 Y S)) (T.reprInProof_3 β P (H' := w.cardInProof_9 Y S))
          (T.idealInProof P n) (T.subringInProof β N') (PowLeNamesEtaSideData.sqrtLeOne S k) (1 / k) (S⁻¹ ^ 30) S (w.rangeCardLog S P n Y N')
          ((S⁻¹ ^ 30) ^ 2 / 4) (w.cardAlgebraMap Y S) (1 / (w.cardInProof_9 Y S : ℝ))) :=
    (eventually_all_finset ω.S).2 fun P hP => (hI P hP).mono fun I hx _ _ => hx
  obtain ⟨I, hIall⟩ := logHeightLeFinrank.exists
  haveI : Finite (Lift.subgroupInProof_23 (submoduleSize (w.cardInProof_6 Y N')) I) := Lift.subgroupInProof_26 _ _
  letI : Fintype (Lift.subgroupInProof_23 (submoduleSize (w.cardInProof_6 Y N')) I) := Fintype.ofFinite _
  have hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0) := by positivity
  have hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ he0.le]
    linarith
  have logMax_18 := T.numberFieldLePow_2 β hc1 algebraMapInProof_150 hζ hS h3 hExpEqLogLeIffLeExp
  have flagInProof := T.subfieldNeZero_2 β hc1 algebraMapInProof_150 hS hc h3
  refine ⟨Fin k → (Bool × (w.D → Fin (w.cardInProof_9 Y S))) × Lift.subgroupInProof_23 (submoduleSize (w.cardInProof_6 Y N')) I, inferInstance,
    ⟨w.nInProof hkH⟩, T.sqrtCard β N' t (1 / 2 + e.toNNReal) hOneIdentity_12 hN2 hD hkH hθ hθ₁ logMax_18 flagInProof, ?_⟩
  intro P hP
  obtain ⟨F⟩ := hIall P hP hP
  obtain ⟨-, -, -, -, -, -, ⟨sqrtInProof_26, realInProof_122⟩⟩ := num P hP
  have hs := SqSumLeCardMulSumSqExpectEqSumDivTheory.idealSubring T β (h7 P hP) hIn hP hn1 (squarefreeInProof_10 P hP) F hOneIdentity_12 hN2 hD hkH hθ hθ₁ logMax_18 flagInProof
    sqrtInProof_26 realInProof_122 hS1
  exact ⟨hs.1, E P hP, hMonoIdentity_2 P hP, hs.2⟩

end ZeroFreeHalfPlane.Field.QuantitativeImpl
