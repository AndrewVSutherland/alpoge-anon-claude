module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.UniformVariables.ActMemRange
public import P.ResidueBoxFamilies.UniformVariables.FamGtCard2
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.EntropyEstimates.ScaleWindowEstimates.UnivFilter

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.LeOfPowLePowLeftRpowLeRpowTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

private theorem actInProof_25 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ finiteIndexInProof : FamImpl w Γ} {y y' : FamImpl w Δ} {δ : ℝ} (hξ : ∀ X, ξ.Y X = finiteIndexInProof.Y X) (hy : ∀ X, y.Y X = y'.Y X)
    (h : Le act ξ y δ) : Le act finiteIndexInProof y' δ := by
  refine ⟨h.1, fun A X modInProof => ?_⟩
  simp only [← hξ, ← hy]
  exact h.2 A X modInProof

private theorem pushEqFam_2 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (y : FamImpl w (Γ × Δ))
    (X : MixedSampleSpace → Δ) :
    (FamilyOperations.push (FamilyOperations.comapSubmodule (Equiv.prodComm Δ Γ) (FamilyOperations.uniqueApplySymmApply _) y)).Y X = (FamImpl.proj y).Y X := by
  classical
  by_cases h : ∃ U : MixedSampleSpace → Γ, IsUniformLocal (pairVariables X U)
  · obtain ⟨U, hU⟩ := h
    have hU' : IsUniformLocal (pairVariables U X) := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hU (Equiv.prodComm Δ Γ)
    rw [FamilyOperations.pushIdentity _ X U hU, FamImpl.projIdentity_3 y U X hU']
    rfl
  · have h' : ¬ ∃ C : MixedSampleSpace → Γ, IsUniformLocal (pairVariables C X) := by
      rintro ⟨C, hC⟩
      exact h ⟨C, ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hC (Equiv.prodComm Γ Δ)⟩
    show FamilyOperations.submoduleInProof_145 _ X = FamImpl.submoduleInProof_179 y X
    unfold FamilyOperations.submoduleInProof_145 FamImpl.submoduleInProof_179
    simp [h, h']

private theorem submoduleGt_16 {κ m N N₁ : ℕ} {𝓔 : Finset (matrixInProof_2 κ m → ℤ)} (D : matrixInProof_2 κ m → ZMod N₁) :
    Function.Bijective fun x : CoeffEvalCondition 𝓔 N => zMod_15 x D := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun x => (x.1, fun α => x.2 α - ((D α).val : ZMod N)), fun x => ?_, fun x => ?_⟩
  · refine Prod.ext rfl (funext fun α => ?_)
    simp [zMod_15, zMod_2]
  · refine Prod.ext rfl (funext fun α => ?_)
    simp [zMod_15, zMod_2]


private theorem powLeMul_18 {sc : UltrafilterTendstoAtTopRepData} {Θ x S τ : ℝ} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) (hΘ : 100 ≤ Θ)
    (hPowBound_3 : Θ ^ 3000 ≤ sc.T) (hx0 : 0 ≤ x) (hx : x ≤ 2 * Θ ^ 2) (inlInProof_57 : 0 ≤ τ) (hτ : τ ≤ x * (sc.T ^ 10)⁻¹)
    (hS0 : 0 ≤ S) (hS : S ≤ x * sc.T ^ (1 / 1000 : ℝ)) :
    x ≤ sc.T ^ (1 / 1000 : ℝ) ∧ τ ≤ 1 ∧ ResidueFamilyEstimates.oneInProof sc 1 * √x + 8 * toFunToLex τ S ≤ ResidueFamilyEstimates.oneInProof sc 3 := by
  have coefficientNormInProof : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have hLtOfLtOfLeIdentity : 0 < sc.T := lt_of_lt_of_le (by positivity) coefficientNormInProof
  set t := sc.T ^ (1 / 27000 : ℝ) with ht
  have ht0Impl : 0 < t := Real.rpow_pos_of_pos hLtOfLtOfLeIdentity _
  have hpowImpl : ∀ r : ℝ, sc.T ^ r = t ^ (27000 * r) := by
    intro r
    rw [ht, ← Real.rpow_mul hLtOfLtOfLeIdentity.le]
    congr 1
    ring
  have hnatImpl : ∀ k : ℕ, t ^ (k : ℝ) = t ^ k := fun k => Real.rpow_natCast t k
  have tendstoFilter_6 : sc.T = t ^ 27000 := by
    have h1 := hpowImpl 1
    rw [Real.rpow_one, mul_one] at h1
    rw [h1]
    exact_mod_cast hnatImpl 27000
  have hByIdentity_569 : 3 / 2 ≤ t := by
    by_contra h
    rw [not_le] at h
    have h1 : t ^ 27000 < (3 / 2 : ℝ) ^ 27000 := pow_lt_pow_left₀ h ht0Impl.le (by norm_num)
    have h2 : (3 / 2 : ℝ) ^ 27000 ≤ 10 ^ 5000 := by
      have h3 : (3 / 2 : ℝ) ^ 27 ≤ 10 ^ 5 := by norm_num
      calc (3 / 2 : ℝ) ^ 27000 = ((3 / 2) ^ 27) ^ 1000 := by rw [← pow_mul]
        _ ≤ (10 ^ 5) ^ 1000 := pow_le_pow_left₀ (by norm_num) h3 _
        _ = 10 ^ 5000 := by rw [← pow_mul]
    rw [tendstoFilter_6] at coefficientNormInProof
    exact absurd (lt_of_lt_of_le h1 h2) (not_lt.mpr coefficientNormInProof)
  have ht1Impl : 1 ≤ t := by linarith
  have hPowIdentity_42 : Θ ≤ t ^ 9 := by
    have h1 : Θ ^ 3000 ≤ (t ^ 9) ^ 3000 := by
      calc Θ ^ 3000 ≤ sc.T := hPowBound_3
        _ = (t ^ 9) ^ 3000 := by rw [tendstoFilter_6, ← pow_mul]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
  have hPowEqPowLePowRight_4 : sc.T ^ (1 / 1000 : ℝ) = t ^ 27 := by
    rw [hpowImpl, ← hnatImpl]
    norm_num
  have hErrBound : ∀ k : ℕ, ∀ n : ℕ, (27000 : ℝ) * (1 / 3) ^ k = n → ResidueFamilyEstimates.oneInProof sc k = (t ^ n)⁻¹ := by
    intro k n hknImpl
    unfold ResidueFamilyEstimates.oneInProof
    rw [hpowImpl, mul_neg, hknImpl, Real.rpow_neg ht0Impl.le, hnatImpl]
  have hLogEqBy_7 : ResidueFamilyEstimates.oneInProof sc 1 = (t ^ 9000)⁻¹ := hErrBound 1 9000 (by norm_num)
  have hRpowNonnegIdentity : ResidueFamilyEstimates.oneInProof sc 3 = (t ^ 1000)⁻¹ := hErrBound 3 1000 (by norm_num)
  have hPowEqLeTrans_27 : 2 ≤ t ^ 9 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hByIdentity_569 9)
  have hx' : x ≤ t ^ 27 := by
    have hFrameIdentity_4 : 0 ≤ Θ := by linarith
    calc x ≤ 2 * Θ ^ 2 := hx
      _ ≤ t ^ 9 * (t ^ 9) ^ 2 := by gcongr
      _ = t ^ 27 := by ring
  have hpos : ∀ n : ℕ, 0 < t ^ n := fun n => pow_pos ht0Impl n
  have hmono : ∀ a b : ℕ, a ≤ b → t ^ a ≤ t ^ b := fun a b h => pow_le_pow_right₀ ht1Impl h
  have hτ' : τ ≤ (t ^ 4000)⁻¹ := by
    calc τ ≤ x * (sc.T ^ 10)⁻¹ := hτ
      _ ≤ t ^ 27 * (t ^ 270000)⁻¹ := by
          rw [tendstoFilter_6, ← pow_mul]
          gcongr
      _ = (t ^ 269973)⁻¹ := by
          rw [show (270000 : ℕ) = 27 + 269973 by norm_num, pow_add, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (hpos 27).ne', one_mul]
      _ ≤ (t ^ 4000)⁻¹ := (inv_le_inv₀ (hpos _) (hpos _)).mpr (hmono _ _ (by norm_num))
  refine ⟨hPowEqPowLePowRight_4 ▸ hx', le_trans hτ' (inv_le_one_of_one_le₀ (one_le_pow₀ ht1Impl)), ?_⟩
  have hS' : S ≤ t ^ 54 := by
    calc S ≤ x * sc.T ^ (1 / 1000 : ℝ) := hS
      _ ≤ t ^ 27 * t ^ 27 := by rw [hPowEqPowLePowRight_4]; gcongr
      _ = t ^ 54 := by ring
  have hCardEqBy_20 : τ ^ (3 / 4 : ℝ) ≤ (t ^ 3000)⁻¹ := by
    calc τ ^ (3 / 4 : ℝ) ≤ ((t ^ 4000)⁻¹) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow inlInProof_57 hτ' (by norm_num)
      _ = (t ^ 3000)⁻¹ := by
          rw [Real.inv_rpow (hpos _).le, ← hnatImpl, ← hnatImpl, ← Real.rpow_mul ht0Impl.le]
          norm_num
  have hSMembership_3 : τ * S ≤ (t ^ 3000)⁻¹ := by
    calc τ * S ≤ (t ^ 4000)⁻¹ * t ^ 54 := mul_le_mul hτ' hS' hS0 (by positivity)
      _ = (t ^ 3946)⁻¹ := by
          rw [show (4000 : ℕ) = 3946 + 54 by norm_num, pow_add, mul_inv, mul_assoc,
            inv_mul_cancel₀ (hpos 54).ne', mul_one]
      _ ≤ (t ^ 3000)⁻¹ := (inv_le_inv₀ (hpos _) (hpos _)).mpr (hmono _ _ (by norm_num))
  have hPowEqLeTrans_17 : 9 ≤ t ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hByIdentity_569 6)
  have hPowEqHmono_3 : 4 ≤ t ^ 800 := by linarith [hmono 6 800 (by norm_num)]
  have hk : toFunToLex τ S ≤ (t ^ 1100)⁻¹ := by
    unfold toFunToLex
    rw [Real.sqrt_le_left (by positivity)]
    calc 3 * τ ^ (3 / 4 : ℝ) + τ * S ≤ 4 * (t ^ 3000)⁻¹ := by linarith
      _ ≤ ((t ^ 1100)⁻¹) ^ 2 := by
          rw [inv_pow, ← pow_mul, show (3000 : ℕ) = 800 + 1100 * 2 by norm_num, pow_add, mul_inv,
            ← mul_assoc]
          have : 4 * (t ^ 800)⁻¹ ≤ 1 := by
            rw [mul_inv_le_iff₀ (hpos _)]
            linarith
          have h0 : 0 ≤ (t ^ (1100 * 2))⁻¹ := by positivity
          nlinarith
  have hsx : √x ≤ t ^ 27 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [hmono 0 27 (by norm_num), pow_zero t]
  have h1 : ResidueFamilyEstimates.oneInProof sc 1 * √x ≤ (t ^ 1100)⁻¹ := by
    rw [hLogEqBy_7]
    calc (t ^ 9000)⁻¹ * √x ≤ (t ^ 9000)⁻¹ * t ^ 27 := by gcongr
      _ = (t ^ 8973)⁻¹ := by
          rw [show (9000 : ℕ) = 8973 + 27 by norm_num, pow_add, mul_inv, mul_assoc,
            inv_mul_cancel₀ (hpos 27).ne', mul_one]
      _ ≤ (t ^ 1100)⁻¹ := (inv_le_inv₀ (hpos _) (hpos _)).mpr (hmono _ _ (by norm_num))
  have hmarkedImpl : 9 ≤ t ^ 100 := by linarith [hmono 6 100 (by norm_num)]
  rw [hRpowNonnegIdentity]
  have h9Impl : 9 * (t ^ 1100)⁻¹ ≤ (t ^ 1000)⁻¹ := by
    rw [show (1100 : ℕ) = 100 + 1000 by norm_num, pow_add, mul_inv, ← mul_assoc]
    have : 9 * (t ^ 100)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (hpos _)]
      linarith
    have h0 : 0 ≤ (t ^ 1000)⁻¹ := by positivity
    nlinarith
  linarith


theorem shift (hH : NeZeroMeasurableConditionCondition) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, qInProof * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q α.2) (icoIndicator_2 g i₀ kl hMap α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N →
      Le (zMod_15 (𝓔 := 𝓔) (N₁ := N₁)) (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)
        (FamilyOperations.distDistBound 1 id (FamilyOperations.aevalIff : FamImpl w (matrixInProof_2 κ m → ZMod N₁))) (ResidueFamilyEstimates.oneInProof sc 3) := by
  refine ⟨0, 3000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl hMap hS 𝓔 _ qInProof _ _ Q _ _ hLogLePow_11 J N₁ _ hN₁
  classical
  set hat : FamImpl w (AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N) :=
    FamilyOperations.comapSubmodule (fun p : AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N => zMod_19 1 p.1 p.2) zModToFun
      (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)
  let hMap_290 : AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N → (matrixInProof_2 κ m → ZMod N₁) → AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N := fun p D =>
    (fun α => p.1 α + ((matrixInProof_47 𝓔 N p.2 α - matrixInProof_47 𝓔 N (zMod_15 p.2 D) α : ℤ) : ZMod (Q α.2)), zMod_15 p.2 D)
  let act : AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N → (matrixInProof_2 κ m → ZMod N₁) → AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N := fun p D =>
    (fun α => p.1 α - (((D α).val : ℕ) : ZMod (Q α.2)), zMod_15 p.2 D)
  have hsuImpl : ∀ (x : CoeffEvalCondition 𝓔 N) (D : matrixInProof_2 κ m → ZMod N₁),
      zMod_15 (x.1, fun α => x.2 α - (((D α).val : ℕ) : ZMod N)) D = x := by
    intro x D
    refine Prod.ext rfl (funext fun α => ?_)
    simp [zMod_15, zMod_2]
  have hus : ∀ (x : CoeffEvalCondition 𝓔 N) (D : matrixInProof_2 κ m → ZMod N₁),
      ((zMod_15 x D).1, fun α => (zMod_15 x D).2 α - (((D α).val : ℕ) : ZMod N)) = x := by
    intro x D
    refine Prod.ext rfl (funext fun α => ?_)
    simp [zMod_15, zMod_2]
  have hBijectiveEqBy_2 : ∀ D, Function.Bijective fun p => hMap_290 p D := by
    intro D
    refine Function.bijective_iff_has_inverse.mpr ⟨fun q =>
      (fun α => q.1 α - ((matrixInProof_47 𝓔 N (q.2.1, fun β => q.2.2 β - (((D β).val : ℕ) : ZMod N)) α -
        matrixInProof_47 𝓔 N q.2 α : ℤ) : ZMod (Q α.2)), (q.2.1, fun β => q.2.2 β - (((D β).val : ℕ) : ZMod N))),
      fun p => ?_, fun q => ?_⟩
    · refine Prod.ext (funext fun α => ?_) (hus p.2 D)
      simp only [hMap_290, hus p.2 D]
      ring
    · refine Prod.ext (funext fun α => ?_) (hsuImpl q.2 D)
      simp only [hMap_290, hsuImpl q.2 D]
      ring
  have hbij : ∀ D, Function.Bijective fun p => act p D := by
    intro D
    refine Function.bijective_iff_has_inverse.mpr ⟨fun q =>
      (fun α => q.1 α + (((D α).val : ℕ) : ZMod (Q α.2)), (q.2.1, fun β => q.2.2 β - (((D β).val : ℕ) : ZMod N))),
      fun p => ?_, fun q => ?_⟩
    · refine Prod.ext (funext fun α => ?_) (hus p.2 D)
      simp only [act]
      ring
    · refine Prod.ext (funext fun α => ?_) (hsuImpl q.2 D)
      simp only [act]
      ring
  have hA : Le hMap_290 hat (FamilyOperations.aevalIff : FamImpl w (matrixInProof_2 κ m → ZMod N₁)) 0 := by
    refine ⟨hBijectiveEqBy_2, fun A X _ => ?_⟩
    have hg : ∀ p D, zMod_19 1 (hMap_290 p D).1 (hMap_290 p D).2 = zMod_19 (𝓔 := 𝓔) (N := N) 1 p.1 p.2 := by
      intro p D
      funext α
      simp only [zMod_19, hMap_290]
      push_cast
      ring
    have e : hat.Y (fun o => hMap_290 (A o) (X o)) = hat.Y A := by
      show (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o => zMod_19 1 (hMap_290 (A o) (X o)).1 (hMap_290 (A o) (X o)).2) =
        (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o => zMod_19 1 (A o).1 (A o).2)
      simp only [hg]
    rw [e, dist_self]
  have hoff : ∀ p : AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N, ∀ D : matrixInProof_2 κ m → ZMod N₁,
      (∀ α, (p.2.2 α).val + (D α).val < N) → act p D = hMap_290 p D := by
    intro p D hw
    refine Prod.ext (funext fun α => ?_) rfl
    have hvImpl : (p.2.2 α + (((D α).val : ℕ) : ZMod N)).val = (p.2.2 α).val + (D α).val := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) (hw α)),
        Nat.mod_eq_of_lt (hw α)]
    simp only [act, hMap_290, zMod_15, zMod_2, matrixInProof_47, hvImpl]
    push_cast
    ring
  set x : ℝ := ((κ * (m + 1) : ℕ) : ℝ) with hx
  set τ : ℝ := ((κ * (m + 1) * N₁ : ℕ) : ℝ) / N with hτ
  set S : ℝ := ∑ α : matrixInProof_2 κ m, Real.log (Q α.2) with hSdef
  have inlInr : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hLtOfLtOfLeIdentity : (0 : ℝ) < sc.T := by have := sc.tEqLeSelfPowLe; linarith
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have hXBound : x ≤ 2 * Θ ^ 2 := by
    have hκ := hS.realInProof_6
    have hMLeR_2 : (m : ℝ) ≤ r := Nat.cast_le.mpr hS.hMLeR
    have hr := hS.r_le
    have hΘ := hS.leTransLe
    have hValueNonneg_22 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    rw [hx]
    push_cast
    nlinarith
  have inlInProof_57 : 0 ≤ τ := by positivity
  have hInlEqBy : τ ≤ x * (sc.T ^ 10)⁻¹ := by
    have hExpBound_10 : (0 : ℝ) < sc.T ^ 10 := pow_pos hLtOfLtOfLeIdentity 10
    rw [hτ, div_le_iff₀ inlInr]
    have e1 : ((κ * (m + 1) * N₁ : ℕ) : ℝ) = x * N₁ := by rw [hx]; push_cast; ring
    rw [e1]
    have h2 : (N₁ : ℝ) ≤ (sc.T ^ 10)⁻¹ * N := by
      rw [inv_mul_eq_div, le_div_iff₀ hExpBound_10]; exact hN₁
    calc x * N₁ ≤ x * ((sc.T ^ 10)⁻¹ * N) := mul_le_mul_of_nonneg_left h2 hx0
      _ = x * (sc.T ^ 10)⁻¹ * N := by ring
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have hSLeStep : S ≤ x * sc.T ^ (1 / 1000 : ℝ) := by
    have hr0 : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hLtOfLtOfLeIdentity.le _
    calc S ≤ ∑ _α : matrixInProof_2 κ m, sc.T ^ (1 / 1000 : ℝ) :=
          Finset.sum_le_sum fun α _ => le_trans (hLogLePow_11 α.2) (by linarith)
      _ = x * sc.T ^ (1 / 1000 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hx]
          simp [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]
  obtain ⟨hxTImpl, hτ1, hSumMemPowerset⟩ := powLeMul_18 hE.subfieldIdentity_2 hS.leTransLe (by simpa using hS.hPowBound_7) hx0 hXBound inlInProof_57 hInlEqBy hS0 hSLeStep
  have hM : FamilyOperations.distLeAdd hat S 8 (ResidueFamilyEstimates.oneInProof sc 1 * √x) := by
    have hσ : (Fintype.card (matrixInProof_2 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      simpa [matrixInProof_2, Fintype.card_prod, Fintype.card_fin, hx] using hxTImpl
    have h := ResidueFamilyEstimates.famGtCard hE.subfieldIdentity_2 hσ (fun α => le_trans (hLogLePow_11 α.2) (by
      have := Real.rpow_nonneg hLtOfLtOfLeIdentity.le (1 / 1000 : ℝ); linarith)) J (le_refl S)
    have hcard : (Fintype.card (matrixInProof_2 κ m) : ℝ) = x := by simp [matrixInProof_2, Fintype.card_prod, Fintype.card_fin, hx]
    rw [hcard] at h
    exact FamilyOperations.comapSubmodule_4 zModToFun h
  have hcountImpl : ((Finset.univ.filter fun p : (AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N) × (matrixInProof_2 κ m → ZMod N₁) =>
      act p.1 p.2 ≠ hMap_290 p.1 p.2).card : ℝ) ≤
        τ * (Fintype.card (AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N) * Fintype.card (matrixInProof_2 κ m → ZMod N₁)) := by
    refine le_trans ?_ (ArtinLSeries.ValLtCardEquivTheory.univFilter_39 𝓔)
    refine Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    by_contra hn
    push Not at hn
    exact hp (hoff p.1 p.2 hn)
  have hB := FamilyOperations.actInProof_9 hA hbij inlInProof_57 hτ1 (by convert hcountImpl) hM
  have hC : Le act (FamilyOperations.distDistBound 1 Prod.fst (FamilyOperations.aevalIff : FamImpl w (AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N)))
      (FamilyOperations.distDistBound 1 id (FamilyOperations.aevalIff : FamImpl w (matrixInProof_2 κ m → ZMod N₁))) 0 :=
    FamilyOperations.actAevalIff hbij 1 Prod.fst id (fun D B α => B α - (((D α).val : ℕ) : ZMod (Q α.2)))
      (fun D B B' h => funext fun α => by simpa using congrFun h α) (fun _ _ => rfl)
  have hD := FamilyOperations.eNNRealBound hB hC
  have hE : Le act (FamilyOperations.distDistBound 1 Prod.fst hat) (FamilyOperations.distDistBound 1 id (FamilyOperations.aevalIff : FamImpl w (matrixInProof_2 κ m → ZMod N₁)))
      (0 + ResidueFamilyEstimates.oneInProof sc 1 * √x + 8 * toFunToLex τ S + 0) := by
    refine actInProof_25 (fun X => ?_) (fun X => ?_) hD
    · simp only [FamilyOperations.add, FamImpl.famInProof_4, FamilyOperations.distDistBound, FamilyOperations.aevalIff, RadialMetricAction.xIdentity]
    · simp only [FamilyOperations.add, FamImpl.famInProof_4, FamilyOperations.distDistBound, FamilyOperations.aevalIff, RadialMetricAction.xIdentity]
  have hF := FamilyOperations.actGt_3 hE (Equiv.prodComm (CoeffEvalCondition 𝓔 N) (AffineHeightSubfieldCondition (κ := κ) Q))
  have hG := FamilyOperations.pushInProof (hMap_290 := fun x D => zMod_15 x D) (fun D => submoduleGt_16 D) (fun p d => rfl) hF
  refine FamilyOperations.actInProof (actInProof_25 (fun X => pushEqFam_2 _ X) (fun _ => rfl) hG) ?_
  linarith
