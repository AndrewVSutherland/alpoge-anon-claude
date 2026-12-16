module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.BoxPlaceSplittings.Small
public import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {a g : ℕ → ℝ → ℝ≥0}


theorem mulIdentityLeMatrix (hT : TendstoNhdsCondition sc) {mulIdentity : ℝ} (hMulIdentityEqSqrt : 1 ≤ mulIdentity) (hMulIdentityLePow : mulIdentity ≤ sc.T ^ (1 / 1000 : ℝ))
    (hga : rangeIoi sc.n a a ≤ mulIdentity ^ 2) (hgg : rangeIoi sc.n g g ≤ mulIdentity ^ 2) {Δ : Type} [Fintype Δ]
    {q' Q : ℕ} [NeZero q'] [NeZero Q] (χ : Δ → ZMod q') (hχ : SubmoduleCondition_3 χ) (lab_2 : w.AtTopMeasureCondition sc Q a)
    (y : FamImpl w Δ)
    (hy : ∀ X : MixedSampleSpace → Δ, IsUniformLocal X → radius (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ)) {δ : ℝ} (h : Le (fun (b : ZMod Q) (d : Δ) => b + ((χ d).val : ZMod Q)) lab_2.toNeZeroSubmoduleZModDigitsData.toFamImpl y δ)
    (hQ : (q' : ℝ) * sc.T ^ 10 ≤ Q) (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (p1InProof : w.AtTopMeasureCondition sc Q g)
    {ζ : NeZeroFamZModCellData w sc q' g} (hζ : NeZeroSubmoduleZModData ζ) {X : MixedSampleSpace → Δ} (hX : IsUniformLocal X) :
    rangeIoi sc.n a g - oneInProof sc 1 - 10 * δ * mulIdentity ≤ conePairing (y.Y X) (ζ.Y fun o => χ (X o)) := by
  classical
  obtain ⟨hPowEqBy, -, hEBound⟩ := hT
  obtain ⟨hsm1, hsm2⟩ := InvLeInvMulLtMulTheory.small sc.T sc.e hPowEqBy hEBound
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hPowEqBy
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  clear hPowEqBy
  have hrtImpl : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := InvLeInvMulLtMulTheory.algLeCard hTBound_2
  have hLogLePow_19 : Real.log Q ≤ sc.T / 2 := hLogLePow_11.trans hrtImpl
  set X' : MixedSampleSpace → ZMod q' := fun o => χ (X o) with hX'
  have hfunImpl : IsDeterminedBy X' X := fun ω ω' hω => by simp only [hX', hω]
  have hIndepIffIdentity : IsUniformLocal X' := IsUniformLocal.comp hX hχ
  obtain ⟨B, hBuImpl, hBX⟩ := ResidueGeometry.isRatLeSqrt (ZMod Q) hX.1
  have hIndepIffIdentity_6 : IsUniformLocal (pairVariables B X) := indepIff.2 ⟨hBuImpl, hX, hBX⟩
  have hP1InProof : IsUniformLocal (pairVariables B X') :=
    indepIff.2 ⟨hBuImpl, hIndepIffIdentity, hBX.mono (fun _ _ hω => hω) hfunImpl⟩
  set B' : MixedSampleSpace → ZMod Q := fun o => B o + ((χ (X o)).val : ZMod Q) with hB'
  have hIndepIffIdentity_15 : IsUniformLocal (pairVariables B' X) := by
    let e : ZMod Q × Δ ≃ ZMod Q × Δ :=
      { toFun := fun p => (p.1 + ((χ p.2).val : ZMod Q), p.2)
        invFun := fun p => (p.1 - ((χ p.2).val : ZMod Q), p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact IsUniformLocal.comp hIndepIffIdentity_6 (ResidueGeometry.uniqueApplySymmApply e)
  have hZModEqBy_2 : IsUniformLocal B' := (indepIff.1 hIndepIffIdentity_15).1
  have hB'X : Indep B' X := (indepIff.1 hIndepIffIdentity_15).2.2
  have hLe : dist (lab_2.Y B ⊞₂ y.Y X) (lab_2.Y B' ⊞₂ y.Y X) ≤ δ := h.2 B X hIndepIffIdentity_6
  have hδ : 0 ≤ δ := le_trans dist_nonneg hLe
  have hsh : mvPolynomialPolynomial_2 B (lieLeNorm X') = B' := by
    funext o
    simp [mvPolynomialPolynomial_2, lieLeNorm, hB', hX']
  have hc := ζ.cell Q hQ hLogLePow_19 p1InProof B X' hP1InProof
  rw [hsh] at hc
  set F : w.A.M.F := entropyFiltration w.A.toGaussianGeometry B with hF
  have linkInProof_3 : IsPolarToInvariants F := matrixCondition hBuImpl.1
  have hSubmoduleMatrixIdentity : IsFixedByStabilizer B F := submoduleMatrix_3 hBuImpl.1
  have hMatrixConditionIdentity_37 : IsPolarToInvariants (lab_2.Y B) := matrixCondition_2 (A := w.A) (lab_2.mean B hBuImpl)
  have hMatrixConditionEqBy_15 : IsPolarToInvariants (lab_2.Y B ⊞₂ F) := by
    refine matrixCondition_2 (A := w.A) ?_
    rw [L2Filtration.addIdentity, lab_2.mean B hBuImpl, linkInProof_3.eNNRealLeBall, add_zero]
  have hSubmoduleMatrixEqFix_4 : IsFixedByStabilizer X (ζ.Y X') := InvLeInvMulLtMulTheory.submoduleMatrix_45 hfunImpl (ζ.fix X' hIndepIffIdentity)
  have colIdentityMemValuationSubring := (distIdentity_2 hBX hMatrixConditionIdentity_37 linkInProof_3 hMatrixConditionEqBy_15 (lab_2.fix B hBuImpl) hSubmoduleMatrixIdentity (y.fix X hX) hSubmoduleMatrixEqFix_4).2.1
  have BinaryPolynomialImpl := (distIdentity_2 hBX hMatrixConditionIdentity_37 linkInProof_3 hMatrixConditionEqBy_15 (lab_2.fix B hBuImpl) hSubmoduleMatrixIdentity (y.fix X hX) (InvLeInvMulLtMulTheory.submoduleMatrix_12 X)).2.1
  rw [boxEqTop, matrixEqZero, add_zero] at BinaryPolynomialImpl
  have hMatrixConditionIdentity_48 : IsPolarToInvariants (lab_2.Y B') := matrixCondition_2 (A := w.A) (lab_2.mean B' hZModEqBy_2)
  have hMatrixConditionIdentity_47 : IsPolarToInvariants (p1InProof.Y B') := matrixCondition_2 (A := w.A) (p1InProof.mean B' hZModEqBy_2)
  have hMatrixConditionEqBy_7 : IsPolarToInvariants (lab_2.Y B' ⊞₂ p1InProof.Y B') := by
    refine matrixCondition_2 (A := w.A) ?_
    rw [L2Filtration.addIdentity, lab_2.mean B' hZModEqBy_2, p1InProof.mean B' hZModEqBy_2, add_zero]
  have subIff := (distIdentity_2 hB'X hMatrixConditionIdentity_48 hMatrixConditionIdentity_47 hMatrixConditionEqBy_7 (lab_2.fix B' hZModEqBy_2) (p1InProof.fix B' hZModEqBy_2) (y.fix X hX)
    (InvLeInvMulLtMulTheory.submoduleMatrix_12 X)).2.1
  rw [boxEqTop, matrixEqZero, add_zero] at subIff
  set Y := lab_2.Y B ⊞₂ y.Y X with hY
  have i1Impl := matrixLeDist_2 Y (p1InProof.Y B' ⊞₂ F) (ζ.Y X' ⊞₂ F)
  have i2Impl := matrixBound Y (p1InProof.Y B') F
  have i3Impl := matrixLeDist_2 (p1InProof.Y B') Y (lab_2.Y B' ⊞₂ y.Y X)
  rw [matrixIdentity (p1InProof.Y B') Y, matrixIdentity (p1InProof.Y B') (lab_2.Y B' ⊞₂ y.Y X), subIff] at i3Impl
  have i4Impl := lab_2.matrixLeDist_2 w p1InProof hZModEqBy_2
  have powBoundInProof_12 := p1InProof.rangeIoiLeMul w hZModEqBy_2
  have hMulIdentityEqBy_4 : radius (p1InProof.Y B') ≤ 2 * mulIdentity := by
    have h0 := valueNonneg (p1InProof.Y B')
    have h1 := (abs_le.1 powBoundInProof_12).2
    nlinarith
  have logInProof_151 : radius Y ≤ 3 * √sc.T := by
    have h1 := InvLeInvMulLtMulTheory.spanLeCard (lab_2.Y B) (y.Y X)
    have h2 := lab_2.filterLeB w hBuImpl
    have h3 := hy X hX
    rw [← Real.sqrt_eq_rpow] at h3
    rw [hY]
    linarith
  have P1' : conePairing Y (ζ.Y X' ⊞₂ F) = conePairing (lab_2.Y B) F + conePairing (y.Y X) (ζ.Y X') := by
    rw [boxMidIdentityEq (ζ.Y X') F]
    exact colIdentityMemValuationSubring
  rw [P1'] at i1Impl
  have hd1Impl : radius Y * dist (p1InProof.Y B' ⊞₂ F) (ζ.Y X' ⊞₂ F) ≤ 3 * √sc.T / sc.T := by
    calc radius Y * dist (p1InProof.Y B' ⊞₂ F) (ζ.Y X' ⊞₂ F) ≤ 3 * √sc.T * (1 / sc.T) :=
          mul_le_mul logInProof_151 hc dist_nonneg (by positivity)
      _ = 3 * √sc.T / sc.T := by ring
  have hd2Impl : radius (p1InProof.Y B') * dist Y (lab_2.Y B' ⊞₂ y.Y X) ≤ 2 * mulIdentity * δ :=
    mul_le_mul hMulIdentityEqBy_4 hLe dist_nonneg (by linarith)
  have hErrBound : oneInProof sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  rw [hErrBound]
  have a1 := abs_le.1 i1Impl
  have a3 := abs_le.1 i3Impl
  have a4Impl := abs_le.1 i4Impl
  have hPowBound_86 : 0 ≤ δ * mulIdentity := mul_nonneg hδ (by linarith)
  linarith [a1.1, a1.2, a3.1, a3.2, a4Impl.1, a4Impl.2]

variable {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 400000 in
theorem mulIdentityLeMatrix_3 (hT : TendstoNhdsCondition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {mulIdentity : ℝ} (hMulIdentityEqSqrt : 1 ≤ mulIdentity)
    (hMulIdentityLePow : mulIdentity ≤ sc.T ^ (1 / 1000 : ℝ)) {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)]
    {as valuationLtIsAlgebraic : σ → ℕ → ℝ → ℝ≥0} (hga : ∀ α, rangeIoi sc.n (as α) (as α) ≤ mulIdentity ^ 2)
    (hgg : ∀ α, rangeIoi sc.n (valuationLtIsAlgebraic α) (valuationLtIsAlgebraic α) ≤ mulIdentity ^ 2)
    (lab_2 : ∀ α, w.AtTopMeasureCondition sc (Q α) (as α)) (y : FamImpl w (∀ α, ZMod (q α)))
    (hy : ∀ X : MixedSampleSpace → ∀ α, ZMod (q α), IsUniformLocal X → radius (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ)) {δ : ℝ}
    (h : Le zMod_2 (FamImpl.productSubmodules fun α => (lab_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl) y (δ * √(Fintype.card σ)))
    (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) (hLogLePow_11 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (p1InProof : ∀ α, w.AtTopMeasureCondition sc (Q α) (valuationLtIsAlgebraic α)) {ζ : ∀ α, NeZeroFamZModCellData w sc (q α) (valuationLtIsAlgebraic α)}
    (hζ : ∀ α, NeZeroSubmoduleZModData (ζ α)) {X : MixedSampleSpace → ∀ α, ZMod (q α)} (hX : IsUniformLocal X) :
    ∑ α, rangeIoi sc.n (as α) (valuationLtIsAlgebraic α) - (oneInProof sc 1 + 10 * δ * mulIdentity) * Fintype.card σ ≤
      conePairing (y.Y X) ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y X) := by
  classical
  obtain ⟨hPowEqBy, -, hEBound⟩ := hT
  obtain ⟨hsm1, hsm2⟩ := InvLeInvMulLtMulTheory.small sc.T sc.e hPowEqBy hEBound
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hPowEqBy
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  clear hPowEqBy
  have hrtImpl : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := InvLeInvMulLtMulTheory.algLeCard hTBound_2
  set N : ℝ := (Fintype.card σ : ℝ) with hN
  have inlInr : 0 ≤ N := Nat.cast_nonneg _
  have hsN : √N ≤ N := InvLeInvMulLtMulTheory.nBound_12 _
  have hMulEqMulSelfSqrt : √N * √N = N := Real.mul_self_sqrt inlInr
  have hSumBoundNonneg : 0 ≤ √N := Real.sqrt_nonneg N
  have hsTImpl : 0 ≤ √sc.T := Real.sqrt_nonneg _
  obtain ⟨B, hBuImpl, hBX⟩ := ResidueGeometry.isRatLeSqrt (∀ α, ZMod (Q α)) hX.1
  have hIndepIffIdentity_6 : IsUniformLocal (pairVariables B X) := indepIff.2 ⟨hBuImpl, hX, hBX⟩
  set B' : MixedSampleSpace → ∀ α, ZMod (Q α) := fun o => zMod_2 (B o) (X o) with hB'
  have hIndepIffIdentity_15 : IsUniformLocal (pairVariables B' X) := by
    let e : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
      { toFun := fun p => (zMod_2 p.1 p.2, p.2)
        invFun := fun p => (fun α => p.1 α - ((p.2 α).val : ZMod (Q α)), p.2)
        left_inv := fun p => by ext α <;> simp [zMod_2]
        right_inv := fun p => by ext α <;> simp [zMod_2] }
    exact IsUniformLocal.comp hIndepIffIdentity_6 (ResidueGeometry.uniqueApplySymmApply e)
  have hZModEqBy_2 : IsUniformLocal B' := (indepIff.1 hIndepIffIdentity_15).1
  have hB'X : Indep B' X := (indepIff.1 hIndepIffIdentity_15).2.2
  have hBc := (iffCardSubmoduleIndep (E := fun α ω => B ω α)).1 hBuImpl
  have indepInProof_48 := (iffCardSubmoduleIndep (E := fun α ω => B' ω α)).1 hZModEqBy_2
  have hOneIdentity_15 : IsUniformLocal (fun ω α => (B ω α, X ω α)) :=
    IsUniformLocal.comp hIndepIffIdentity_6 (ResidueGeometry.uniqueApplySymmApply
      ({ toFun := fun p α => (p.1 α, p.2 α)
         invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl } :
        (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ ∀ α, ZMod (Q α) × ZMod (q α)))
  obtain ⟨hByIdentity_11, hFilterIdentity⟩ := (iffCardSubmoduleIndep (E := fun α ω => (B ω α, X ω α))).1 hOneIdentity_15
  have hXc : ∀ α, IsUniformLocal fun o => X o α := fun α => (indepIff.1 (hByIdentity_11 α)).2.1
  have hLe : dist ((FamImpl.productSubmodules fun α => (lab_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B ⊞₂ y.Y X)
      ((FamImpl.productSubmodules fun α => (lab_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B' ⊞₂ y.Y X) ≤ δ * √N := h.2 B X hIndepIffIdentity_6
  have hδ : 0 ≤ δ * √N := le_trans dist_nonneg hLe
  have hPowBound_86 : 0 ≤ δ * N := by
    by_cases hN' : N = 0
    · simp [hN']
    · have hpos : 0 < √N := Real.sqrt_pos.2 (lt_of_le_of_ne inlInr (Ne.symm hN'))
      have h0 : 0 * √N ≤ δ * √N := by simpa using hδ
      exact mul_nonneg (le_of_mul_le_mul_right h0 hpos) inlInr
  set F : w.A.M.F := entropyFiltration w.A.toGaussianGeometry B with hF
  have linkInProof_3 : IsPolarToInvariants F := matrixCondition hBuImpl.1
  have hSubmoduleMatrixIdentity : IsFixedByStabilizer B F := submoduleMatrix_3 hBuImpl.1
  have hMatrixConditionIdentity_37 : IsPolarToInvariants ((FamImpl.productSubmodules fun α => (lab_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B) :=
    matrixCondition_2 (A := w.A) ((FamImpl.productSubmodules fun α => (lab_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl).mean B hBuImpl)
  have hMatrixConditionEqBy_15 : IsPolarToInvariants ((FamImpl.productSubmodules fun α => (lab_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B ⊞₂ F) := by
    refine matrixCondition_2 (A := w.A) ?_
    rw [L2Filtration.addIdentity, (FamImpl.productSubmodules fun α => (lab_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl).mean B hBuImpl, linkInProof_3.eNNRealLeBall, add_zero]
  have colIdentityMemValuationSubring := (distIdentity_2 hBX hMatrixConditionIdentity_37 linkInProof_3 hMatrixConditionEqBy_15 ((FamImpl.productSubmodules fun α => (lab_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl).fix B hBuImpl) hSubmoduleMatrixIdentity
    (y.fix X hX) ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).fix X hX)).2.1
  have BinaryPolynomialImpl := (distIdentity_2 hBX hMatrixConditionIdentity_37 linkInProof_3 hMatrixConditionEqBy_15 ((FamImpl.productSubmodules fun α => (lab_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl).fix B hBuImpl) hSubmoduleMatrixIdentity
    (y.fix X hX) (InvLeInvMulLtMulTheory.submoduleMatrix_12 X)).2.1
  rw [boxEqTop, matrixEqZero, add_zero] at BinaryPolynomialImpl
  have hMatrixConditionIdentity_48 : IsPolarToInvariants ((FamImpl.productSubmodules fun α => (lab_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B') :=
    matrixCondition_2 (A := w.A) ((FamImpl.productSubmodules fun α => (lab_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl).mean B' hZModEqBy_2)
  have hMatrixConditionIdentity_47 : IsPolarToInvariants ((FamImpl.productSubmodules fun α => (p1InProof α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B') :=
    matrixCondition_2 (A := w.A) ((FamImpl.productSubmodules fun α => (p1InProof α).toNeZeroSubmoduleZModDigitsData.toFamImpl).mean B' hZModEqBy_2)
  have hMatrixConditionEqBy_7 : IsPolarToInvariants ((FamImpl.productSubmodules fun α => (lab_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B' ⊞₂
      (FamImpl.productSubmodules fun α => (p1InProof α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B') := by
    refine matrixCondition_2 (A := w.A) ?_
    rw [L2Filtration.addIdentity, (FamImpl.productSubmodules fun α => (lab_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl).mean B' hZModEqBy_2,
      (FamImpl.productSubmodules fun α => (p1InProof α).toNeZeroSubmoduleZModDigitsData.toFamImpl).mean B' hZModEqBy_2, add_zero]
  have subIff := (distIdentity_2 hB'X hMatrixConditionIdentity_48 hMatrixConditionIdentity_47 hMatrixConditionEqBy_7 ((FamImpl.productSubmodules fun α => (lab_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl).fix B' hZModEqBy_2)
    ((FamImpl.productSubmodules fun α => (p1InProof α).toNeZeroSubmoduleZModDigitsData.toFamImpl).fix B' hZModEqBy_2) (y.fix X hX) (InvLeInvMulLtMulTheory.submoduleMatrix_12 X)).2.1
  rw [boxEqTop, matrixEqZero, add_zero] at subIff
  have hLabIdentity_4 : ∀ α, (lab_2 α).Y (fun o => B' o α) ∈ submoduleMatrix_14 w.A (fun o => B' o α) :=
    fun α => ⟨(lab_2 α).fix _ (indepInProof_48.1 α), (lab_2 α).mean _ (indepInProof_48.1 α)⟩
  have hSubmoduleMatrixIdentity_77 : ∀ α, (p1InProof α).Y (fun o => B' o α) ∈ submoduleMatrix_14 w.A (fun o => B' o α) :=
    fun α => ⟨(p1InProof α).fix _ (indepInProof_48.1 α), (p1InProof α).mean _ (indepInProof_48.1 α)⟩
  have ModelSpecCondition : conePairing ((FamImpl.productSubmodules fun α => (lab_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B') ((FamImpl.productSubmodules fun α => (p1InProof α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B') =
      ∑ α, conePairing ((lab_2 α).Y fun o => B' o α) ((p1InProof α).Y fun o => B' o α) :=
    InvLeInvMulLtMulTheory.matrixIdentity_82 indepInProof_48.2 hLabIdentity_4 hSubmoduleMatrixIdentity_77
  have ModelSpecCondition_2 : radius ((FamImpl.productSubmodules fun α => (p1InProof α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B') ^ 2 =
      ∑ α, radius ((p1InProof α).Y fun o => B' o α) ^ 2 := by
    rw [← matrixEqPow]
    simp only [← matrixEqPow]
    exact InvLeInvMulLtMulTheory.matrixIdentity_82 indepInProof_48.2 hSubmoduleMatrixIdentity_77 hSubmoduleMatrixIdentity_77
  have hLabIdentity_5 : ∀ α, (lab_2 α).Y (fun o => B o α) ∈ submoduleMatrix_14 w.A (fun o => B o α) :=
    fun α => ⟨(lab_2 α).fix _ (hBc.1 α), (lab_2 α).mean _ (hBc.1 α)⟩
  have AlgebraicNumbersSubgroupCondition : radius ((FamImpl.productSubmodules fun α => (lab_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B) ^ 2 =
      ∑ α, radius ((lab_2 α).Y fun o => B o α) ^ 2 := by
    rw [← matrixEqPow]
    simp only [← matrixEqPow]
    exact InvLeInvMulLtMulTheory.matrixIdentity_82 hBc.2 hLabIdentity_5 hLabIdentity_5
  have hcell : ∀ α, dist ((p1InProof α).Y (fun o => B' o α) ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun o => B o α))
      ((ζ α).Y (fun o => X o α) ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun o => B o α)) ≤ 1 / sc.T := by
    intro α
    have hc := (ζ α).cell (Q α) (hQ α) ((hLogLePow_11 α).trans hrtImpl) (p1InProof α) (fun o => B o α) (fun o => X o α) (hByIdentity_11 α)
    have hsh : mvPolynomialPolynomial_2 (fun o => B o α) (lieLeNorm fun o => X o α) = fun o => B' o α := by
      funext o
      simp [mvPolynomialPolynomial_2, lieLeNorm, hB', zMod_2]
    rwa [hsh] at hc
  have hByIdentity_127 : ∀ α, IsDeterminedBy (fun o => B' o α) (fun ω => (B ω α, X ω α)) := by
    intro α ω ω' hω
    simp only [Prod.mk.injEq] at hω
    simp [hB', zMod_2, hω.1, hω.2]
  have specInProof_3 : ∀ α, IsDeterminedBy (fun o => B o α) (fun ω => (B ω α, X ω α)) := by
    intro α ω ω' hω
    simp only [Prod.mk.injEq] at hω
    exact hω.1
  have xMembership_2 : ∀ α, IsDeterminedBy (fun o => X o α) (fun ω => (B ω α, X ω α)) := by
    intro α ω ω' hω
    simp only [Prod.mk.injEq] at hω
    exact hω.2
  have mu : ∀ α, (p1InProof α).Y (fun o => B' o α) ∈ submoduleMatrix_14 w.A (fun ω => (B ω α, X ω α)) :=
    fun α => ⟨InvLeInvMulLtMulTheory.submoduleMatrix_45 (hByIdentity_127 α) ((p1InProof α).fix _ (indepInProof_48.1 α)), (p1InProof α).mean _ (indepInProof_48.1 α)⟩
  have memSupportIffCoeffSum : ∀ α, entropyFiltration w.A.toGaussianGeometry (fun o => B o α) ∈ submoduleMatrix_14 w.A (fun ω => (B ω α, X ω α)) :=
    fun α => ⟨InvLeInvMulLtMulTheory.submoduleMatrix_45 (specInProof_3 α) (submoduleMatrix_3 (hBc.1 α).1), (matrixCondition (hBc.1 α).1).eNNRealLeBall⟩
  have idealMvPolynomial : ∀ α, (ζ α).Y (fun o => X o α) ∈ submoduleMatrix_14 w.A (fun ω => (B ω α, X ω α)) :=
    fun α => ⟨InvLeInvMulLtMulTheory.submoduleMatrix_45 (xMembership_2 α) ((ζ α).fix _ (hXc α)), (ζ α).mean _ (hXc α)⟩
  have modelInProof_49 : F = boxSum Finset.univ (fun α => entropyFiltration w.A.toGaussianGeometry (fun o => B o α)) :=
    (spanIdentity_11 w.A hBc.2 (fun α => (hBc.1 α).1)).symm
  have R1Impl : (FamImpl.productSubmodules fun α => (p1InProof α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B' ⊞₂ F =
      boxSum Finset.univ (fun α => (p1InProof α).Y (fun o => B' o α) ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun o => B o α)) := by
    rw [modelInProof_49]
    exact (ZeroFreeHalfPlane.distIdentity_18 w.A hFilterIdentity mu memSupportIffCoeffSum).2
  have R2Impl : (FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y X ⊞₂ F =
      boxSum Finset.univ (fun α => (ζ α).Y (fun o => X o α) ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun o => B o α)) := by
    rw [modelInProof_49]
    exact (ZeroFreeHalfPlane.distIdentity_18 w.A hFilterIdentity idealMvPolynomial memSupportIffCoeffSum).2
  have hDistLeLam := (ZeroFreeHalfPlane.distIdentity_18 w.A hFilterIdentity (fun α => (submoduleMatrix_19 w.A _).box _ (mu α) _ (memSupportIffCoeffSum α))
    (fun α => (submoduleMatrix_19 w.A _).box _ (idealMvPolynomial α) _ (memSupportIffCoeffSum α))).1
  have hMulBound_37 : dist ((FamImpl.productSubmodules fun α => (p1InProof α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B' ⊞₂ F)
      ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y X ⊞₂ F) ≤ √N / sc.T := by
    rw [R1Impl, R2Impl]
    have hs : ∑ α, dist ((p1InProof α).Y (fun o => B' o α) ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun o => B o α))
        ((ζ α).Y (fun o => X o α) ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun o => B o α)) ^ 2 ≤ N * (1 / sc.T) ^ 2 := by
      calc _ ≤ ∑ _α : σ, (1 / sc.T) ^ 2 :=
            Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (hcell α) 2
        _ = N * (1 / sc.T) ^ 2 := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    rw [← hDistLeLam] at hs
    have hc0 : 0 ≤ √N / sc.T := div_nonneg hSumBoundNonneg hT0Impl.le
    have hcs : (√N / sc.T) ^ 2 = N * (1 / sc.T) ^ 2 := by
      rw [div_pow, Real.sq_sqrt inlInr]
      ring
    have hd0Impl := dist_nonneg (x := boxSum Finset.univ (fun α => (p1InProof α).Y (fun o => B' o α) ⊞₂
      entropyFiltration w.A.toGaussianGeometry (fun o => B o α))) (y := boxSum Finset.univ (fun α => (ζ α).Y (fun o => X o α) ⊞₂
      entropyFiltration w.A.toGaussianGeometry (fun o => B o α)))
    nlinarith
  have hMulIdentityEqBy_4 : radius ((FamImpl.productSubmodules fun α => (p1InProof α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B') ≤ 2 * mulIdentity * √N := by
    have hs1 : ∑ α, radius ((p1InProof α).Y fun o => B' o α) ^ 2 ≤ N * (4 * mulIdentity ^ 2) := by
      calc _ ≤ ∑ _α : σ, 4 * mulIdentity ^ 2 := Finset.sum_le_sum fun α _ => by
            have h1 := (abs_le.1 ((p1InProof α).rangeIoiLeMul w (indepInProof_48.1 α))).2
            have h2 := hgg α
            nlinarith
        _ = N * (4 * mulIdentity ^ 2) := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    rw [← ModelSpecCondition_2] at hs1
    have h0 := valueNonneg ((FamImpl.productSubmodules fun α => (p1InProof α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B')
    have hc0 : 0 ≤ 2 * mulIdentity * √N := mul_nonneg (by linarith) hSumBoundNonneg
    nlinarith
  have hFamEqBy_8 : radius ((FamImpl.productSubmodules fun α => (lab_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B) ≤ 2 * √N * √sc.T := by
    have hs1 : ∑ α, radius ((lab_2 α).Y fun o => B o α) ^ 2 ≤ N * (4 * sc.T) := by
      calc _ ≤ ∑ _α : σ, 4 * sc.T := Finset.sum_le_sum fun α _ => by
            have h1 := (lab_2 α).filterLeB w (hBc.1 α)
            have h2 := valueNonneg ((lab_2 α).Y fun o => B o α)
            have h3 := Real.sq_sqrt hT0Impl.le
            nlinarith
        _ = N * (4 * sc.T) := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    rw [← AlgebraicNumbersSubgroupCondition] at hs1
    have h0 := valueNonneg ((FamImpl.productSubmodules fun α => (lab_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B)
    have hc0 : 0 ≤ 2 * √N * √sc.T := by positivity
    have hsq : (2 * √N * √sc.T) ^ 2 = N * (4 * sc.T) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt inlInr, Real.sq_sqrt hT0Impl.le]
      ring
    have h4 := Real.sqrt_le_sqrt hs1
    rwa [Real.sqrt_sq h0, ← hsq, Real.sqrt_sq hc0] at h4
  set Y := (FamImpl.productSubmodules fun α => (lab_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B ⊞₂ y.Y X with hY
  have logInProof_151 : radius Y ≤ 2 * √N * √sc.T + √sc.T := by
    have h1 := InvLeInvMulLtMulTheory.spanLeCard ((FamImpl.productSubmodules fun α => (lab_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B) (y.Y X)
    have h3 := hy X hX
    rw [← Real.sqrt_eq_rpow] at h3
    rw [hY]
    linarith
  have hd1Impl : radius Y * dist ((FamImpl.productSubmodules fun α => (p1InProof α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B' ⊞₂ F)
      ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y X ⊞₂ F) ≤ 3 * N * √sc.T / sc.T := by
    calc _ ≤ (2 * √N * √sc.T + √sc.T) * (√N / sc.T) := mul_le_mul logInProof_151 hMulBound_37 dist_nonneg (by positivity)
      _ = (2 * (√N * √N) + √N) * √sc.T / sc.T := by ring
      _ ≤ 3 * N * √sc.T / sc.T := by
        rw [hMulEqMulSelfSqrt]
        gcongr
        linarith
  have hd2Impl : radius ((FamImpl.productSubmodules fun α => (p1InProof α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B') *
      dist Y ((FamImpl.productSubmodules fun α => (lab_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B' ⊞₂ y.Y X) ≤ 2 * mulIdentity * δ * N := by
    calc _ ≤ 2 * mulIdentity * √N * (δ * √N) := mul_le_mul hMulIdentityEqBy_4 hLe dist_nonneg (mul_nonneg (by linarith) hSumBoundNonneg)
      _ = 2 * mulIdentity * δ * (√N * √N) := by ring
      _ = 2 * mulIdentity * δ * N := by rw [hMulEqMulSelfSqrt]
  have hsum : ∑ α, rangeIoi sc.n (as α) (valuationLtIsAlgebraic α) - N * (100 * sc.e * sc.T) ≤
      ∑ α, conePairing ((lab_2 α).Y fun o => B' o α) ((p1InProof α).Y fun o => B' o α) := by
    have h1 : ∑ α, (rangeIoi sc.n (as α) (valuationLtIsAlgebraic α) - 100 * sc.e * sc.T) ≤
        ∑ α, conePairing ((lab_2 α).Y fun o => B' o α) ((p1InProof α).Y fun o => B' o α) :=
      Finset.sum_le_sum fun α _ => by
        have := (abs_le.1 ((lab_2 α).matrixLeDist_2 w (p1InProof α) (indepInProof_48.1 α))).1
        linarith
    rw [Finset.sum_sub_distrib] at h1
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN] using h1
  have P1' : conePairing Y ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y X ⊞₂ F) =
      conePairing ((FamImpl.productSubmodules fun α => (lab_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B) F + conePairing (y.Y X) ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y X) := by
    rw [boxMidIdentityEq _ F]
    exact colIdentityMemValuationSubring
  have i1Impl := matrixLeDist_2 Y ((FamImpl.productSubmodules fun α => (p1InProof α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B' ⊞₂ F)
    ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y X ⊞₂ F)
  rw [P1'] at i1Impl
  have i2Impl := matrixBound Y ((FamImpl.productSubmodules fun α => (p1InProof α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B') F
  have i3Impl := matrixLeDist_2 ((FamImpl.productSubmodules fun α => (p1InProof α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B') Y
    ((FamImpl.productSubmodules fun α => (lab_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B' ⊞₂ y.Y X)
  rw [matrixIdentity _ Y, matrixIdentity _ ((FamImpl.productSubmodules fun α => (lab_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B' ⊞₂ y.Y X), subIff, ModelSpecCondition] at i3Impl
  have hErrBound : oneInProof sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  rw [hErrBound]
  have a1 := abs_le.1 i1Impl
  have a3 := abs_le.1 i3Impl
  have k1Impl : 0 ≤ δ * N * mulIdentity := mul_nonneg hPowBound_86 (by linarith)
  have k2Impl := mul_le_mul_of_nonneg_right hsm2 inlInr
  have t2 : conePairing Y ((FamImpl.productSubmodules fun α => (p1InProof α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B') + conePairing ((FamImpl.productSubmodules fun α => (lab_2 α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B) F ≤
      conePairing Y ((FamImpl.productSubmodules fun α => (p1InProof α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B' ⊞₂ F) := by
    rw [← BinaryPolynomialImpl]
    exact i2Impl
  have t1 := a1.2
  have t3Impl := a3.1
  have univPiFinset : ∑ α, rangeIoi sc.n (as α) (valuationLtIsAlgebraic α) - N * (100 * sc.e * sc.T) - 2 * mulIdentity * δ * N ≤
      conePairing Y ((FamImpl.productSubmodules fun α => (p1InProof α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B') := by linarith
  have ltOfLeOfNeSubAddCancel : ∑ α, rangeIoi sc.n (as α) (valuationLtIsAlgebraic α) - N * (100 * sc.e * sc.T) - 2 * mulIdentity * δ * N - 3 * N * √sc.T / sc.T ≤
      conePairing (y.Y X) ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y X) := by linarith
  linear_combination ltOfLeOfNeSubAddCancel + k2Impl + 8 * k1Impl

end ArtinLSeries.ResidueFamilyEstimates

