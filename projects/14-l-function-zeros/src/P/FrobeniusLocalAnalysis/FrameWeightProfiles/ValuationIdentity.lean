module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.Hanti
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.PowLeCard
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.IcoLeCard2
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.AntitoneCoeToNNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem logIffSub (E : LocalResolutionData L) (τ : L ≃ₐ[ℚ] L) {j : ℕ} (hj : j < E.intermediateFieldAlgebraicClosure) :
    E.logInProof_8 (τ, j) = (τ, j) ↔ E.intermediateFieldAlgebraicClosure - E.m₁ ≤ j := by
  have hm := E.hOneBound_2
  have hMinpolyIdentity := E.hLe_27
  constructor
  · intro h
    have h2 : j + (E.intermediateFieldAlgebraicClosure - 1 - j) / E.m₁ * E.m₁ = j := congrArg Prod.snd h
    by_contra hc
    push_neg at hc
    have hpos : 0 < (E.intermediateFieldAlgebraicClosure - 1 - j) / E.m₁ := Nat.div_pos (by omega) (by omega)
    have h3 : 0 < (E.intermediateFieldAlgebraicClosure - 1 - j) / E.m₁ * E.m₁ := Nat.mul_pos hpos (by omega)
    omega
  · intro h
    have hk : (E.intermediateFieldAlgebraicClosure - 1 - j) / E.m₁ = 0 := Nat.div_eq_of_lt (by omega)
    show (E.frameInProof⁻¹ ^ ((E.intermediateFieldAlgebraicClosure - 1 - j) / E.m₁) * τ, j + (E.intermediateFieldAlgebraicClosure - 1 - j) / E.m₁ * E.m₁) = (τ, j)
    rw [hk, pow_zero, one_mul, zero_mul, add_zero]

theorem cardIdentity_185 (E : LocalResolutionData L) : (E.kernelInProof.card : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) * E.m₁ := by
  classical
  have hm := E.hOneBound_2
  have hMinpolyIdentity := E.hLe_27
  have ht : E.kernelInProof = Finset.univ ×ˢ Finset.Ico (E.intermediateFieldAlgebraicClosure - E.m₁) E.intermediateFieldAlgebraicClosure := by
    ext ⟨τ, j⟩
    simp only [LocalResolutionData.kernelInProof, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨τ', j'⟩, hj', he⟩
      have h2 : j' + (E.intermediateFieldAlgebraicClosure - 1 - j') / E.m₁ * E.m₁ = j := congrArg Prod.snd he
      have h1 := Nat.mod_add_div (E.intermediateFieldAlgebraicClosure - 1 - j') E.m₁
      have h3 := Nat.mod_lt (E.intermediateFieldAlgebraicClosure - 1 - j') (by omega : 0 < E.m₁)
      rw [mul_comm] at h1
      simp only at hj'
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨(τ, j), by simpa using h2, (logIffSub E τ h2).2 h1⟩
  rw [ht, Finset.card_product, Finset.card_univ, Nat.card_Ico, Nat.cast_mul,
    show E.intermediateFieldAlgebraicClosure - (E.intermediateFieldAlgebraicClosure - E.m₁) = E.m₁ by omega]

theorem cardIdentity_181 (E : LocalResolutionData L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
  have h := IsGalois.card_aut_eq_finrank ℚ L
  rw [← Module.finrank_eq_card_basis E.w.b, ← h]
  try simp [Nat.card_eq_fintype_card]

theorem cardIdentity_164 (E : LocalResolutionData L) :
    (E.N₁ : ℝ) * (E.localResolutionData_2 * (E.kernelInProof.card : ℝ)) =
      ((E.N₁ : ℝ) - 1) * (Fintype.card E.w.D * Real.log (E.P : ℝ)) := by
  have hD : (Fintype.card E.w.D : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
    exact_mod_cast (cardIdentity_181 E).symm
  have realInProof_63 : (E.N₁ : ℝ) * E.m₁ * E.g.η = Real.log (E.P : ℝ) := E.cellInProof
  rw [cardIdentity_185, hD, ← realInProof_63, LocalResolutionData.localResolutionData_2]
  ring

theorem powBoundInProof_1181 (E : LocalResolutionData L) (k : ℕ) :
    4 * (E.Z ^ (2 * k + 2))⁻¹ ≤ ((E.Z ^ k)⁻¹) ^ 2 := by
  have hZImpl := E.hZBound
  have hAlgebraMapEqBy_3 : 0 < E.Z := by linarith
  rw [inv_pow, ← pow_mul, pow_add, mul_inv, mul_comm k 2]
  have h1 : 0 ≤ (E.Z ^ (2 * k))⁻¹ := by positivity
  have h2 : 4 * (E.Z ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith
  nlinarith

end ArtinLSeries.LocalResolutionData.AntitoneCoeToNNRealTheory

namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem valuationIdentity_4 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : MixedSampleSpace → expIdentity E.w.D q),
      1 ≤ m → r ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j < r, σ j - σ (j + 1) = 0 ∨ E.g.β / E.sc.T ≤ σ j - σ (j + 1)) → (∀ j, σ j - σ (j + 1) ≤ E.expInProof_12 (E.intermediateFieldAlgebraicClosure - E.m₁)) →
      IntegralIdentityLogCondition E.w E.sc m q → E.TopCondition m (2 * r) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → IsUniformLocal X →
      dist (E.S.isUnitIffEval (E.A • E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe (E.logToNNReal (fun _ => σ) r)) q X)) (E.S.isUnitIffEval (E.icoInProof σ r X)) ≤
        (Real.sqrt E.N₁)⁻¹ * radius (E.icoInProof σ r X) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨c₁, h₁⟩ := AntitoneCoeToNNRealTheory.finitePlaceLeInfinitePlace hH (2 * k + 2)
  obtain ⟨c₂, h₂⟩ := AntitoneCoeToNNRealTheory.powLeCard_12 (L := L) (2 * k + 2)
  obtain ⟨c₃, h₃⟩ := AntitoneCoeToNNRealTheory.icoLeCard (L := L) (2 * k + 2)
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro E hE m r q _ σ X hm hrm realInProof_34 hmn hσ hMulEqSubMem hr hstepImpl hlowImpl hq hs hqe hX
  have hCoeffMemExpBound := hE.mono (le_max_left _ _)
  have monicInProof_35 := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hMonoIdentity := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have hlo := h₁ E hCoeffMemExpBound m r q σ X hm hrm realInProof_34 hmn hσ hMulEqSubMem hr hstepImpl hlowImpl hq hs hqe hX
  have hrd := h₂ E monicInProof_35 m r q σ X hm hrm realInProof_34 hmn hσ hMulEqSubMem hr hq hX
  have hpi := h₃ E hMonoIdentity m r q σ X hσ hMulEqSubMem hr hq hs hX
  have idealAbsNorm_17 := AntitoneCoeToNNRealTheory.cardIdentity_164 E
  have hzzImpl := AntitoneCoeToNNRealTheory.powBoundInProof_1181 E k
  set AevalMatrixCondition := E.A • E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe (E.logToNNReal (fun _ => σ) r)) q X with hInrEqElim
  set idealInProof_3 := E.icoInProof σ r X with hPc
  set e := E.g.β ^ 2 * (E.Z ^ (2 * k + 2))⁻¹ with he
  set S := ∑ j ∈ Finset.range r, σ j ^ 2 with hS
  set idealInProof_7 := (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) with hDL
  set Q := E.localResolutionData_2 * (E.kernelInProof.card : ℝ) with hQ
  have hvol : E.S.integralIdentity (E.S.isUnitIffEval idealInProof_3) = 0 := (E.S.surjectiveIffValuation.integralIdentityIdentity idealInProof_3 idealInProof_3).2.1
  have hsMem : dist (E.S.isUnitIffEval idealInProof_3) L2Point.o = radius idealInProof_3.shiftByNegFirstMoment := E.S.surjectiveIffValuation.distIdentity_5 idealInProof_3
  have hDistLeIdeal : dist (E.S.isUnitIffEval idealInProof_3) (E.S.isUnitIffEval AevalMatrixCondition) ^ 2 ≤ radius idealInProof_3.shiftByNegFirstMoment ^ 2 + radius AevalMatrixCondition.shiftByNegFirstMoment ^ 2 - 2 * E.S.b AevalMatrixCondition (E.S.isUnitIffEval idealInProof_3) := by
    have h := (E.S.surjectiveIffValuation.matrixEqDist AevalMatrixCondition idealInProof_3).2 (E.S.surjectiveIffValuation.isUnitIffEval idealInProof_3) hvol
    first
      | (rw [E.S.surjectiveIffValuation.distIdentity_5 idealInProof_3] at h; exact h)
      | (erw [E.S.place.distIdentity_5 idealInProof_3] at h; exact h)
      | (erw [hsMem] at h; exact h)
  have hIdealIdentity_91 : radius idealInProof_3.shiftByNegFirstMoment ^ 2 ≤ radius idealInProof_3 ^ 2 :=
    pow_le_pow_left₀ (valueNonneg _) (L2Filtration.rBound_2 E.S.surjectiveIffValuation.totalRank_eq_one idealInProof_3) 2
  have hPowIdentity_772 : radius AevalMatrixCondition.shiftByNegFirstMoment ^ 2 ≤ radius AevalMatrixCondition ^ 2 :=
    pow_le_pow_left₀ (valueNonneg _) (L2Filtration.rBound_2 E.S.surjectiveIffValuation.totalRank_eq_one AevalMatrixCondition) 2
  have hN : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.hLe_11
  have hNpos : (0 : ℝ) < E.N₁ := by linarith
  have hAlgebraMapEqBy_3 : 0 < E.Z := by linarith [E.hZBound]
  have he0 : 0 ≤ e := by
    rw [he]; exact mul_nonneg (sq_nonneg _) (inv_nonneg.2 (pow_nonneg hAlgebraMapEqBy_3.le _))
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg (σ j)
  have hd2Impl : dist (E.S.isUnitIffEval idealInProof_3) (E.S.isUnitIffEval AevalMatrixCondition) ^ 2 ≤ radius idealInProof_3 ^ 2 - Q * S + 3 * e := by linarith
  have h1 : ((E.N₁ : ℝ) - 1) * (radius idealInProof_3 ^ 2 - e) ≤ ((E.N₁ : ℝ) - 1) * (idealInProof_7 * S) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hNdImpl := mul_le_mul_of_nonneg_left hd2Impl hNpos.le
  have hMulEqIdeal_2 : (E.N₁ : ℝ) * (Q * S) = ((E.N₁ : ℝ) - 1) * (idealInProof_7 * S) := by
    rw [← mul_assoc, idealAbsNorm_17]; ring
  have key : (E.N₁ : ℝ) * dist (E.S.isUnitIffEval idealInProof_3) (E.S.isUnitIffEval AevalMatrixCondition) ^ 2 ≤ radius idealInProof_3 ^ 2 + 4 * E.N₁ * e := by
    linarith
  have key2Impl : dist (E.S.isUnitIffEval idealInProof_3) (E.S.isUnitIffEval AevalMatrixCondition) ^ 2 ≤ radius idealInProof_3 ^ 2 / E.N₁ + 4 * e := by
    rw [← sub_nonneg]
    have hx : radius idealInProof_3 ^ 2 / E.N₁ + 4 * e - dist (E.S.isUnitIffEval idealInProof_3) (E.S.isUnitIffEval AevalMatrixCondition) ^ 2 =
        (radius idealInProof_3 ^ 2 + 4 * E.N₁ * e - E.N₁ * dist (E.S.isUnitIffEval idealInProof_3) (E.S.isUnitIffEval AevalMatrixCondition) ^ 2) / E.N₁ := by
      field_simp
    rw [hx]
    exact div_nonneg (by linarith) hNpos.le
  rw [dist_comm]
  have hb0Impl : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ :=
    mul_nonneg E.g.hValuePos.le (inv_nonneg.2 (pow_nonneg hAlgebraMapEqBy_3.le _))
  have ha0 : 0 ≤ (Real.sqrt E.N₁)⁻¹ * radius idealInProof_3 := mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (valueNonneg _)
  refine (pow_le_pow_iff_left₀ dist_nonneg (add_nonneg ha0 hb0Impl) two_ne_zero).1 ?_
  have ha2Impl : ((Real.sqrt E.N₁)⁻¹ * radius idealInProof_3) ^ 2 = radius idealInProof_3 ^ 2 / E.N₁ := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hNpos.le]
    ring
  have hb2 : 4 * e ≤ (E.g.β * (E.Z ^ k)⁻¹) ^ 2 := by
    rw [he, mul_pow]
    linarith [mul_le_mul_of_nonneg_left hzzImpl (sq_nonneg E.g.β)]
  have hab := mul_nonneg ha0 hb0Impl
  rw [add_sq]
  linarith

end ArtinLSeries.LocalResolutionData

end
