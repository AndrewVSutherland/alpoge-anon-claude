module

public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.BoxPlaceSplittings.ZModLeCard

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

def sqrtMulIdentity (sc : UltrafilterTendstoAtTopRepData) (G M mulIdentity δ δ' e₀ Λ S : ℝ) : ℝ :=
  (Real.sqrt G + ((δ' + ResidueFamilyEstimates.artinLSeries_4 sc) * Real.sqrt M + e₀ + Λ * toFunToLex (M * (sc.T ^ 4)⁻¹) S)) ^ 2 - G +
    20 * (δ + ResidueFamilyEstimates.artinLSeries_4 sc) * M * mulIdentity

theorem mulIdentityLePow_2 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] {P : σ → MatrixInProof} {q q₂ q'' Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q₂ α)] [∀ α, NeZero (q'' α)] [∀ α, NeZero (Q α)]
    {R D o δ δ' S Λ e₀ SubmoduleSystemMatrixCondition S₁ realInProof_39 mulIdentity s : ℝ} (v : FamImpl w (∀ α, ZMod (q α))),
    ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.e ≤ (sc.T ^ c)⁻¹ → NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).SubringLamCondition m k₀ k₁) → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ mulIdentity → mulIdentity ≤ sc.T ^ (1 / 1000 : ℝ) → (∀ α, rangeIoi sc.n (ofApply h η P α) (ofApply h η P α) ≤ mulIdentity ^ 2) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    (∀ α, (q'' α : ℝ) * sc.T ^ 4 ≤ q₂ α) → (∀ α, (q₂ α : ℝ) * sc.T ^ 4 ≤ q α) →
    (∀ α, zc ≤ Real.log (q'' α)) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 10 * Real.log sc.T) →
    RationalPointInProof v R D o → ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η P) v lo U δ →
    (∀ X : MixedSampleSpace → ∀ α, ZMod (q α), IsUniformLocal X → radius (v.Y X) ≤ sc.T ^ (1 / 2 : ℝ)) →
    (∀ ζ : ∀ α, NeZeroFamZModCellData w sc (q₂ α) (ofApply h η P α), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
      Le zMod_2 v (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) (δ' * Real.sqrt (Fintype.card σ))) →
    distLeAdd v S Λ e₀ →
    ElimBoundHRData SubmoduleSystemMatrixCondition S₁ realInProof_39 → 1 ≤ s → s ≤ S₁ → Real.log (∏ α, (q α : ℝ)) ≤ s ^ 2 →
    R + 20 * s * (1 + Real.log (s / realInProof_39)) + 2 ≤ S₁ → D ≤ SubmoduleSystemMatrixCondition / 10 ^ 9 →
    ∃ st : mvPolynomialInProof_2 w sc h η P q'' (D + 2 * S₁ ^ 6 * Real.log SubmoduleSystemMatrixCondition) (R + 20 * s * (1 + Real.log (s / realInProof_39)) + 2)
        (o + 5 * realInProof_39)
        (Real.sqrt (sqrtMulIdentity sc (∑ α, rangeIoi sc.n (ofApply h η P α) (ofApply h η P α)) (Fintype.card σ) mulIdentity δ δ'
          e₀ Λ S / Fintype.card σ)),
      st.y = restrictImpl 1 q'' v ∧
        ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η P) st.y lo (U - 10 * Real.log sc.T) (δ + ResidueFamilyEstimates.artinLSeries_4 sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc σ _ _ _ P q q₂ q'' Q _ _ _ _ R D o δ δ' S Λ e₀ SubmoduleSystemMatrixCondition S₁ realInProof_39 mulIdentity s v hT _hc hSup epInProof_3
    hσ hSqrtEqOneLeSqrt hMulIdentityLePow hgp hU hLogLeU hEIdentity_4 hLeTransIdentity_60 hzcImpl hQ hQl logHeightLeNum hMatrixGtOfApply submoduleZMod_125 hle hmodImpl hCardLeR hs1 hsS hH hRS hDS
  have coefficientNormInProof : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hcoordEach_2 : 1 ≤ sc.T ^ 4 := one_le_pow₀ coefficientNormInProof
  have hpos : ∀ (r : ℕ) [NeZero r], (0 : ℝ) < r := fun r _ => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne r))
  have hLogIdentity_62 : ∀ (a b : ℕ) [NeZero a], (a : ℝ) * sc.T ^ 4 ≤ b → Real.log a ≤ Real.log b := fun a b _ hab =>
    Real.log_le_log (hpos a) (le_trans (le_mul_of_one_le_right (hpos a).le hcoordEach_2) hab)
  have hLogIdentity_109 : ∀ α, Real.log (q₂ α) ≤ U + 30 * Real.log sc.T := fun α => by
    have := hLogIdentity_62 (q₂ α) (q α) (hLeTransIdentity_60 α)
    linarith [hLogLeU α]
  have hLogIdentity_359 : ∀ α, Real.log (q'' α) ≤ U + 30 * Real.log sc.T := fun α =>
    le_trans (hLogIdentity_62 (q'' α) (q₂ α) (hEIdentity_4 α)) (hLogIdentity_109 α)
  have hZcLeLog_3 : ∀ α, zc ≤ Real.log (q₂ α) := fun α => le_trans (hzcImpl α) (hLogIdentity_62 (q'' α) (q₂ α) (hEIdentity_4 α))
  have hcell : ∀ (α : σ) (r : ℕ) [NeZero r], zc ≤ Real.log r → Real.log r ≤ U + 30 * Real.log sc.T →
      ∃ ζ : NeZeroFamZModCellData w sc r (ofApply h η P α), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := fun α r _ h1 h2 =>
    (hSup (P α) (epInProof_3 α)).2 r h1 h2
  choose rpowLeRpowOfExponentLe_3 rpowLeRpowOfExponentLe_2 using fun α => hcell α (q₂ α) (hZcLeLog_3 α) (hLogIdentity_109 α)
  choose finiteIndexInProof_22 rpowLeRpowOfExponentLe using fun α => hcell α (q'' α) (hzcImpl α) (hLogIdentity_359 α)
  have hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AtTopMeasureCondition sc (Q α) (ofApply h η P α)) ∧ Nonempty (w.AtTopMeasureCondition sc (Q α) (ofApply h η P α)) :=
    fun Q _ _ hQ2Impl α =>
      ⟨(hSup (P α) (epInProof_3 α)).1 (Q α) (hQ2Impl α).1 (hQ2Impl α).2, (hSup (P α) (epInProof_3 α)).1 (Q α) (hQ2Impl α).1 (hQ2Impl α).2⟩
  obtain ⟨hHdistQ, hdist⟩ := ResidueFamilyEstimates.zModLeCard_5 hT hσ hSqrtEqOneLeSqrt hMulIdentityLePow (q := q) (D := q₂) (q' := q'') (Q := Q)
    (p := ofApply h η P) (p' := ofApply h η P) hgp hgp hU hLogLeU hEIdentity_4 hLeTransIdentity_60 hQ hQl hex v hMatrixGtOfApply submoduleZMod_125 rpowLeRpowOfExponentLe_2
    (hle rpowLeRpowOfExponentLe_3 rpowLeRpowOfExponentLe_2) hmodImpl rpowLeRpowOfExponentLe
  have hLtOfLtOfLeIdentity_29 : 0 < S₁ := lt_of_lt_of_le (by norm_num) hCardLeR.hPowBound_6
  have hValuationEqZeroLtIff : 0 < realInProof_39 := lt_of_lt_of_le (one_div_pos.2 hLtOfLtOfLeIdentity_29) hCardLeR.hLe_9
  have differentiableOnEqExp : 0 ≤ Real.log (s / realInProof_39) :=
    Real.log_nonneg ((one_le_div hValuationEqZeroLtIff).2 (le_trans hCardLeR.hOneBound hs1))
  have factorialInProof_189 : R ≤ S₁ := by nlinarith
  have hRationalPointUnivCard := FamilyOperations.rationalPointRestrict hCardLeR 1 (by simpa using le_trans hs1 hsS) q'' hs1 hsS hH factorialInProof_189
    (by simpa using hRS) hDS logHeightLeNum
  refine ⟨{ ζ := finiteIndexInProof_22, good := rpowLeRpowOfExponentLe, y := restrictImpl 1 q'' v, rat := ?_, isOpenMemTarget := ?_ }, rfl, hHdistQ⟩
  · convert hRationalPointUnivCard using 2 <;> first | rfl | (push_cast; ring)
  · intro X hX
    have hd := hdist X hX
    have hcR : (0 : ℝ) < Fintype.card σ := Nat.cast_pos.2 Fintype.card_pos
    have hE0 : 0 ≤ sqrtMulIdentity sc (∑ α, rangeIoi sc.n (ofApply h η P α) (ofApply h η P α)) (Fintype.card σ) mulIdentity δ δ'
        e₀ Λ S := le_trans (sq_nonneg _) hd
    rw [← Real.sqrt_mul (div_nonneg hE0 hcR.le), div_mul_cancel₀ _ hcR.ne']
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt hd)

end ArtinLSeries.CutOutInWeightImpl
