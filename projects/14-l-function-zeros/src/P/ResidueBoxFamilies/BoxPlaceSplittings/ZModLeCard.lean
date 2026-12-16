module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.UniformVariables.AlgebraMapCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.RationalPointProperty.RestrictLog
public import P.ResidueBoxFamilies.BoxPlaceSplittings.FamGtRangeIoi
public import P.ResidueBoxFamilies.BoxPlaceSplittings.Small
public import P.ResidueBoxFamilies.BoxPlaceSplittings.RestrictLeM
public import P.ResidueBoxFamilies.RationalPointProperty.RestrictLeCard

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.NeZeroMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates

theorem mulIdentityLePow_3 {sc : UltrafilterTendstoAtTopRepData} (hT : TendstoNhdsCondition sc) {mulIdentity : ℝ} (hMulIdentityEqSqrt : 1 ≤ mulIdentity) (hMulIdentityLePow : mulIdentity ≤ sc.T ^ (1 / 1000 : ℝ)) :
    1 / sc.T + 20 * oneInProof sc 2 * mulIdentity ≤ artinLSeries_4 sc ^ 2 / 4 := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have e2 : oneInProof sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by unfold oneInProof; norm_num
  have c3Impl : artinLSeries_4 sc ^ 2 = sc.T ^ (-(2 / 27 : ℝ)) := by
    unfold artinLSeries_4 oneInProof
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  set a : ℝ := -(1 / 9 : ℝ) + 1 / 1000 with ha
  have hinv : 1 / sc.T ≤ sc.T ^ a := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num [ha])
  have hmul : oneInProof sc 2 * mulIdentity ≤ sc.T ^ a := by
    rw [e2, ha, Real.rpow_add hT0Impl]
    exact mul_le_mul_of_nonneg_left hMulIdentityLePow (by positivity)
  have hPrimrecSuccEqTotalDegree : (84 : ℝ) ≤ sc.T ^ (1 / 30 : ℝ) := by
    have h5 : (84 : ℝ) ^ (30 : ℕ) ≤ sc.T :=
      le_trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10)
        (by norm_num : (60 : ℕ) ≤ 5000))) hT.1
    have h := Real.rpow_le_rpow (by positivity) h5 (by norm_num : (0 : ℝ) ≤ 1 / 30)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((30 : ℕ) : ℝ) * (1 / 30) = 1 by norm_num, Real.rpow_one] at h
  have hb : sc.T ^ (1 / 30 : ℝ) ≤ sc.T ^ (-(2 / 27 : ℝ) - a) :=
    Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num [ha])
  have hsplit : sc.T ^ (-(2 / 27 : ℝ)) = sc.T ^ a * sc.T ^ (-(2 / 27 : ℝ) - a) := by
    rw [← Real.rpow_add hT0Impl]; ring_nf
  have hEqInProof_37 : 0 ≤ sc.T ^ a := by positivity
  rw [c3Impl, hsplit]
  have hk := mul_le_mul_of_nonneg_left (hPrimrecSuccEqTotalDegree.trans hb) hEqInProof_37
  calc 1 / sc.T + 20 * oneInProof sc 2 * mulIdentity = 1 / sc.T + 20 * (oneInProof sc 2 * mulIdentity) := by ring
    _ ≤ sc.T ^ a + 20 * sc.T ^ a := add_le_add hinv (mul_le_mul_of_nonneg_left                  hmul (by norm_num))
    _ = sc.T ^ a * 84 / 4 := by ring
    _ ≤ sc.T ^ a * sc.T ^ (-(2 / 27 : ℝ) - a) / 4 := div_le_div_of_nonneg_right                 hk (by norm_num)

end ArtinLSeries.ResidueFamilyEstimates.NeZeroMeasureTheoryTheory

namespace ArtinLSeries.ResidueFamilyEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem zModLeCard_5 (hT : TendstoNhdsCondition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {mulIdentity : ℝ} (hMulIdentityEqSqrt : 1 ≤ mulIdentity)
    (hMulIdentityLePow : mulIdentity ≤ sc.T ^ (1 / 1000 : ℝ)) {q D q' Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (D α)]
    [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)] {p p' : σ → ℕ → ℝ → ℝ≥0} {lo U δ δ' S Λ e₀ : ℝ}
    (hgp : ∀ α, rangeIoi sc.n (p α) (p α) ≤ mulIdentity ^ 2) (rangeIoi_16 : ∀ α, rangeIoi sc.n (p' α) (p' α) ≤ mulIdentity ^ 2)
    (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) (hLogLeU : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U)
    (realInProof_157 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ D α) (hAdjoinMembership_3 : ∀ α, (D α : ℝ) * sc.T ^ 4 ≤ q α)
    (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQl : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 10 * Real.log sc.T)
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AtTopMeasureCondition sc (Q α) (p α)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) (p' α)))
    (v : FamImpl w (∀ α, ZMod (q α))) (hvImpl : AlgebraMapCondition_2 sc p v lo U δ)
    (submoduleZMod_125 : ∀ X : MixedSampleSpace → ∀ α, ZMod (q α), IsUniformLocal X → radius (v.Y X) ≤ sc.T ^ (1 / 2 : ℝ))
    {rpowLeRpowOfExponentLe_3 : ∀ α, NeZeroFamZModCellData w sc (D α) (p' α)} (rpowLeRpowOfExponentLe_2 : ∀ α, NeZeroSubmoduleZModData (rpowLeRpowOfExponentLe_3 α))
    (hle : Le zMod_2 v (FamImpl.productSubmodules fun α => (rpowLeRpowOfExponentLe_3 α).toFamImpl) (δ' * √(Fintype.card σ))) (hmodImpl : distLeAdd v S Λ e₀)
    {finiteIndexInProof_22 : ∀ α, NeZeroFamZModCellData w sc (q' α) (p α)} (rpowLeRpowOfExponentLe : ∀ α, NeZeroSubmoduleZModData (finiteIndexInProof_22 α)) :
    AlgebraMapCondition_2 sc p (restrictImpl 1 q' v) lo (U - 10 * Real.log sc.T) (δ + artinLSeries_4 sc) ∧
      ∀ X : MixedSampleSpace → ∀ α, ZMod (q' α), IsUniformLocal X →
        dist ((restrictImpl 1 q' v).Y X) ((FamImpl.productSubmodules fun α => (finiteIndexInProof_22 α).toFamImpl).Y X) ^ 2 ≤
          (√(∑ α, rangeIoi sc.n (p' α) (p' α)) +
              ((δ' + artinLSeries_4 sc) * √(Fintype.card σ) + e₀ +
                Λ * toFunToLex (Fintype.card σ * (sc.T ^ 4)⁻¹) S)) ^ 2 -
            ∑ α, rangeIoi sc.n (p α) (p α) + 20 * (δ + artinLSeries_4 sc) * Fintype.card σ * mulIdentity := by
  classical
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hcoordEach_2 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ coefficientNormInProof
  have realInProof_54 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α := fun α => by
    have h1 := realInProof_157 α
    have h2 := hAdjoinMembership_3 α
    have h3 : (D α : ℝ) ≤ D α * sc.T ^ 4 := le_mul_of_one_le_right (Nat.cast_nonneg _) hcoordEach_2
    linarith
  have hExpEqOneLeExp : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AtTopMeasureCondition sc (Q α) (p α)) := fun Q _ h1 h2 α => (hex Q h1 h2 α).1
  have hA1 : AlgebraMapCondition_2 sc p (restrictImpl 1 q' v) lo (U - 10 * Real.log sc.T) (δ + oneInProof sc 2) :=
    restrictLog hT hσ hU realInProof_54 hLogLeU v hExpEqOneLeExp hvImpl
  have hByIdentity_501 : oneInProof sc 2 ≤ artinLSeries_4 sc := by
    unfold artinLSeries_4 oneInProof
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hA2 : AlgebraMapCondition_2 sc p (restrictImpl 1 q' v) lo (U - 10 * Real.log sc.T) (δ + artinLSeries_4 sc) := by
    intro Q' _ h1 h2 J
    exact actInProof (hA1 Q' h1 h2 J) (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  refine ⟨hA2, fun X hX => ?_⟩
  have hn := NeZeroMeasureTheoryTheory.restrictLeCard hT hσ hMulIdentityEqSqrt hMulIdentityLePow rangeIoi_16 realInProof_157 hAdjoinMembership_3 v submoduleZMod_125 rpowLeRpowOfExponentLe_2 hle hmodImpl hX
  have finsuppSingle_53 : ∀ X : MixedSampleSpace → ∀ α, ZMod (q' α), IsUniformLocal X → radius ((restrictImpl 1 q' v).Y X) ≤ sc.T ^ (1 / 2 : ℝ) :=
    fun X hX => NeZeroMeasureTheoryTheory.restrictLeM v submoduleZMod_125 hX
  have hLeMulOfOneLeRightIdentity_2 : ∀ α, (q' α : ℝ) * sc.T ^ 10 ≤ Q α := fun α => by
    have h1 := realInProof_54 α
    have h2 := hQ α
    have h3 : (q' α : ℝ) ≤ q' α * sc.T ^ 4 := le_mul_of_one_le_right (Nat.cast_nonneg _) hcoordEach_2
    have h4 : (0 : ℝ) ≤ sc.T ^ 10 := by positivity
    nlinarith
  have hLogLePow_11 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by
    have := (hQl α).2
    linarith
  have hMaxIdentity_14 : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T :=
    fun α => ⟨(hQl α).1, by linarith [(hQl α).2]⟩
  have MatrixCenDecData : ∀ α, w.AtTopMeasureCondition sc (Q α) (p α) := fun α => Classical.choice (hex Q hQ hMaxIdentity_14 α).1
  have hip := rangeIoiLeMatrix_5 hT hσ hMulIdentityEqSqrt hMulIdentityLePow hgp hgp (restrictImpl 1 q' v) hA1 finsuppSingle_53 hLeMulOfOneLeRightIdentity_2 hQl hLogLePow_11 MatrixCenDecData MatrixCenDecData rpowLeRpowOfExponentLe hX
  have hXs := (iffCardSubmoduleIndep (E := fun α o => X o α)).1 hX
  have mZ : ∀ α, (finiteIndexInProof_22 α).Y (fun o => X o α) ∈ submoduleMatrix_14 w.A (fun o => X o α) :=
    fun α => ⟨(finiteIndexInProof_22 α).toFamImpl.fix _ (hXs.1 α), (finiteIndexInProof_22 α).toFamImpl.mean _ (hXs.1 α)⟩
  have hZ2 : radius ((FamImpl.productSubmodules fun α => (finiteIndexInProof_22 α).toFamImpl).Y X) ^ 2 = ∑ α, radius ((finiteIndexInProof_22 α).Y fun o => X o α) ^ 2 := by
    rw [← matrixEqPow]
    simp only [← matrixEqPow]
    exact InvLeInvMulLtMulTheory.matrixIdentity_82 hXs.2 mZ mZ
  have hValLt : ∀ α, radius ((finiteIndexInProof_22 α).Y fun o => X o α) ^ 2 ≤ rangeIoi sc.n (p α) (p α) + 1 / sc.T := fun α => by
    have h := (rpowLeRpowOfExponentLe α).powEqFinrank _ (hXs.1 α)
    rw [abs_le] at h
    linarith [h.2]
  have hZImpl : radius ((FamImpl.productSubmodules fun α => (finiteIndexInProof_22 α).toFamImpl).Y X) ^ 2 ≤
      ∑ α, rangeIoi sc.n (p α) (p α) + Fintype.card σ * (1 / sc.T) := by
    rw [hZ2]
    refine (Finset.sum_le_sum fun α _ => hValLt α).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSumMemPowerset := NeZeroMeasureTheoryTheory.mulIdentityLePow_3 hT hMulIdentityEqSqrt hMulIdentityLePow
  have inlInr : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hsq : √(Fintype.card σ : ℝ) ^ 2 = Fintype.card σ := Real.sq_sqrt inlInr
  have h5 : Fintype.card σ * (1 / sc.T) + 20 * oneInProof sc 2 * mulIdentity * Fintype.card σ ≤
      artinLSeries_4 sc ^ 2 / 4 * Fintype.card σ := by
    have := mul_le_mul_of_nonneg_right hSumMemPowerset inlInr
    linarith
  have hd := RadialMetricAction.integrableOnEqIoi ((restrictImpl 1 q' v).Y X) ((FamImpl.productSubmodules fun α => (finiteIndexInProof_22 α).toFamImpl).Y X)
  have ha0 := valueNonneg ((restrictImpl 1 q' v).Y X)
  set a := radius ((restrictImpl 1 q' v).Y X) with ha
  set A' := √(∑ α, rangeIoi sc.n (p' α) (p' α)) with hA'
  set d₀ := (δ' + artinLSeries_4 sc / 2) * √(Fintype.card σ : ℝ) + e₀ +
    Λ * toFunToLex (Fintype.card σ * (sc.T ^ 4)⁻¹) S with hd₀
  set s := artinLSeries_4 sc / 2 * √(Fintype.card σ : ℝ) with hs
  have hc0 : 0 ≤ artinLSeries_4 sc := by unfold artinLSeries_4 oneInProof; positivity
  have hs0 : 0 ≤ s := by positivity
  have h2 : a ^ 2 ≤ (A' + d₀) ^ 2 := pow_le_pow_left₀ ha0 hn 2
  have gam_3 : 0 ≤ A' + d₀ := ha0.trans hn
  have h6Impl : (A' + d₀) ^ 2 + s ^ 2 ≤ (A' + (d₀ + s)) ^ 2 := by nlinarith [mul_nonneg gam_3 hs0]
  have h7 : s ^ 2 = artinLSeries_4 sc ^ 2 / 4 * Fintype.card σ := by rw [hs, mul_pow, hsq]; ring
  have h8Impl : (δ' + artinLSeries_4 sc) * √(Fintype.card σ : ℝ) + e₀ + Λ * toFunToLex (Fintype.card σ * (sc.T ^ 4)⁻¹) S =
      d₀ + s := by rw [hd₀, hs]; ring
  rw [h8Impl]
  rw [hd]
  linarith [h2, hZImpl, hip, h5, h6Impl, h7]

end ArtinLSeries.ResidueFamilyEstimates
