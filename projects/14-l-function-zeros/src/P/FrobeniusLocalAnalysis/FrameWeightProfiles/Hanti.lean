module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LogToNNReal
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.StepBound
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.DistLeSum
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.IcoLeCard2
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.PowEqRange
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.AntitoneCoeToNNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace LtOfSuccLtMulSelfLtMulSelfTheory

open Classical in
def submoduleInProof_73 (E : LocalResolutionData L) (r : ℕ) : MvPolynomialSubringCondition L := fun τ j => if j < E.intermediateFieldAlgebraicClosure ∧ E.logInProof_8 (τ, j) = (τ, j) then r else 0

open Classical in
def hantiInProof (W : (L ≃ₐ[ℚ] L) × ℕ) (r : ℕ) : MvPolynomialSubringCondition L := fun τ j => if (τ, j) = W then r else 0

theorem logIdentity_179 (E : LocalResolutionData L) (τ : L ≃ₐ[ℚ] L) {j : ℕ} (h : E.intermediateFieldAlgebraicClosure - E.m₁ ≤ j) (hj : j < E.intermediateFieldAlgebraicClosure) :
    E.logInProof_8 (τ, j) = (τ, j) := by
  have hk : (E.intermediateFieldAlgebraicClosure - 1 - j) / E.m₁ = 0 := Nat.div_eq_of_lt (by have := E.hOneBound_2; omega)
  show (E.frameInProof⁻¹ ^ ((E.intermediateFieldAlgebraicClosure - 1 - j) / E.m₁) * τ, j + (E.intermediateFieldAlgebraicClosure - 1 - j) / E.m₁ * E.m₁) = (τ, j)
  rw [hk, pow_zero, one_mul, zero_mul, add_zero]

theorem logEqV (E : LocalResolutionData L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.kernelInProof) :
    V.2 < E.intermediateFieldAlgebraicClosure ∧ E.intermediateFieldAlgebraicClosure - E.m₁ ≤ V.2 ∧ E.logInProof_8 V = V := by
  classical
  have hm := E.hOneBound_2
  simp only [LocalResolutionData.kernelInProof, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_range] at hV
  obtain ⟨⟨τ', j'⟩, hj', rfl⟩ := hV
  simp only at hj'
  have h1 := Nat.mod_add_div (E.intermediateFieldAlgebraicClosure - 1 - j') E.m₁
  have h3 := Nat.mod_lt (E.intermediateFieldAlgebraicClosure - 1 - j') (show 0 < E.m₁ by omega)
  rw [mul_comm] at h1
  have hlt : (E.logInProof_8 (τ', j')).2 < E.intermediateFieldAlgebraicClosure := by
    show j' + (E.intermediateFieldAlgebraicClosure - 1 - j') / E.m₁ * E.m₁ < E.intermediateFieldAlgebraicClosure
    omega
  have hgeImpl : E.intermediateFieldAlgebraicClosure - E.m₁ ≤ (E.logInProof_8 (τ', j')).2 := by
    show E.intermediateFieldAlgebraicClosure - E.m₁ ≤ j' + (E.intermediateFieldAlgebraicClosure - 1 - j') / E.m₁ * E.m₁
    omega
  exact ⟨hlt, hgeImpl, logIdentity_179 E _ hgeImpl hlt⟩

theorem mulLeMulOfNonnegLeftExpLeExpLe (E : LocalResolutionData L) {a b : ℕ} (h : a ≤ b) : E.expInProof_12 a ≤ E.expInProof_12 b := by
  unfold LocalResolutionData.expInProof_12
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) E.g.hValuePos.le
  have hab : (a : ℝ) ≤ b := by exact_mod_cast h
  have hN : (0 : ℝ) ≤ E.N₁ := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hN) E.g.hValuePos_2.le

open Classical in
theorem toNNRealIdentity_9 (E : LocalResolutionData L) (σ : ℕ → ℝ) (r : ℕ) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.kernelInProof)
    (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.logInProof_41 (E.logToNNReal (fun _ => σ) r) V τ j k =
      if (τ, j) = V ∧ k < r then (σ k / (E.A : ℝ)).toNNReal else 0 := by
  obtain ⟨h1, -, h3⟩ := logEqV E hV
  simp only [LocalResolutionData.logInProof_41, LocalResolutionData.logToNNReal]
  by_cases hx : (τ, j) = V
  · subst hx
    have h1Impl : j < E.intermediateFieldAlgebraicClosure := h1
    by_cases hk : k < r
    · rw [if_pos h3, if_pos ⟨h1Impl, h3, hk⟩, if_pos ⟨rfl, hk⟩]
    · rw [if_pos h3, if_neg (fun h => hk h.2.2), if_neg (fun h => hk h.2)]
  · rw [if_neg (show ¬((τ, j) = V ∧ k < r) from fun h => hx h.1)]
    split_ifs with ha hb
    · exact (hx (hb.2.1.symm.trans ha)).elim
    · rfl
    · rfl

theorem idealInclusionBound_3 (E : LocalResolutionData L) {v : PrimesResLargeErrData L} {f : MvPolynomialSubringCondition L} (hvImpl : ∀ τ j k, v τ j k ≤ 1)
    (hf : ∀ τ j k, v τ j k ≠ 0 → k < f τ j) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    E.coneAckMembershipNe v τ k μ ≤ E.idealInclusion f τ k μ := by
  simp only [LocalResolutionData.coneAckMembershipNe, LocalResolutionData.idealInclusion]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hk : k < f τ j
  · rw [if_pos hk]
    exact mul_le_of_le_one_left zero_le (hvImpl τ j k)
  · have h0 : v τ j k = 0 := by
      by_contra h
      exact hk (hf τ j k h)
    rw [if_neg hk, h0, zero_mul]

theorem submoduleLeR (E : LocalResolutionData L) (r : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.univRange (submoduleInProof_73 E r) V ≤ r := by
  classical
  unfold LocalResolutionData.univRange
  rw [Finset.sum_eq_single V]
  · simp only [submoduleInProof_73]
    split_ifs <;> omega
  · intro b hb hbV
    simp only [Finset.mem_filter] at hb
    simp only [submoduleInProof_73]
    rw [if_neg]
    rintro ⟨_, hfix⟩
    exact hbV (hfix.symm.trans hb.2)
  · intro hV
    simp only [submoduleInProof_73]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hV (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr h1⟩, h2⟩)

theorem rBound_29 (E : LocalResolutionData L) (W : (L ≃ₐ[ℚ] L) × ℕ) (r : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) :
    E.univRange (hantiInProof W r) V ≤ r := by
  unfold LocalResolutionData.univRange
  simp only [hantiInProof, Prod.mk.eta, Finset.sum_ite_eq', Finset.sum_ite_eq]
  split_ifs <;> omega

theorem oneLeIffNeZeroNeZero_3 (E : LocalResolutionData L) {m r q : ℕ} (h : E.TopCondition m (2 * r) q) : E.NumberFieldCloseLogHeightSetupData m r q := by
  obtain ⟨h1, h2, h3⟩ := h
  have hOneLeIffNeZeroIdentity : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hP1 : 1 ≤ E.P := E.p.1.P.prop.one_lt.le
  have hPowEqPowLePowRight_11 : E.Υ ^ 2 ≤ E.Υ ^ 4 := Nat.pow_le_pow_right hOneLeIffNeZeroIdentity (by norm_num)
  refine ⟨?_, ?_, h3⟩
  · have hPowIdentity_394 : (E.Υ : ℝ) ^ 2 ≤ (E.Υ : ℝ) ^ 4 := by exact_mod_cast hPowEqPowLePowRight_11
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    by_cases hY : 0 ≤ E.sc.Y ^ m
    · exact (mul_le_mul_of_nonneg_left hPowIdentity_394 hY).trans h1
    · push_neg at hY
      nlinarith [mul_nonneg (neg_nonneg.mpr hY.le) (sq_nonneg (E.Υ : ℝ))]
  · calc E.P ^ r * E.Υ ^ 2 ≤ E.P ^ (2 * r) * E.Υ ^ 4 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hP1 (by omega)) hPowEqPowLePowRight_11
      _ ≤ q := h2

end LtOfSuccLtMulSelfLtMulSelfTheory

open LtOfSuccLtMulSelfLtMulSelfTheory in
theorem finitePlaceLeInfinitePlace (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : MixedSampleSpace → expIdentity E.w.D q),
      1 ≤ m → r ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j < r, σ j - σ (j + 1) = 0 ∨ E.g.β / E.sc.T ≤ σ j - σ (j + 1)) →
      (∀ j, σ j - σ (j + 1) ≤ E.expInProof_12 (E.intermediateFieldAlgebraicClosure - E.m₁)) →
      IntegralIdentityLogCondition E.w E.sc m q → E.TopCondition m (2 * r) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → IsUniformLocal X →
      E.localResolutionData_2 * (E.kernelInProof.card : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 - E.g.β ^ 2 * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.A • E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe (E.logToNNReal (fun _ => σ) r)) q X) (E.S.isUnitIffEval (E.icoInProof σ r X)) := by
  intro k
  obtain ⟨k', c₁, hC⟩ := stepBoundInProof_2 hH (k + 4)
  obtain ⟨c₂, hR⟩ := localResolutionDataSubring hH k'
  obtain ⟨c₃, hU⟩ := distLeSum_6 hH (k + 2)
  obtain ⟨c₄, hN⟩ := icoLeCard (L := L) 0
  refine ⟨max (max c₁ c₂) (max c₃ c₄), fun E hE m r q _ σ X hm hrm realInProof_34 hmn hanti hMulEqSubMem algebraMapInProof_146 hstepImpl hlowImpl hAdm
    mvPolynomialInProof_11 hTopIdentity_3 hX => ?_⟩
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := hE.mono (by omega)
  have monicInProof_35 : E.SubringLamCondition c₂ := hE.mono (by omega)
  have hMonoIdentity : E.SubringLamCondition c₃ := hE.mono (by omega)
  have hMonoIdentity_4 : E.SubringLamCondition c₄ := hE.mono (by omega)
  have hβ := E.g.hValuePos
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : 0 < E.Z := by linarith
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    show ((E.g.β * E.Z).toNNReal : ℝ) = _
    exact Real.coe_toNNReal _ (mul_pos hβ hZ0).le
  have hToRealEqENNReal : (0 : ℝ) < E.A := by rw [hA]; exact mul_pos hβ hZ0
  have hA0Impl : (E.A : ℝ) ≠ 0 := hToRealEqENNReal.ne'
  have hByIdentity_505 : ∀ j, 0 ≤ σ j := by
    intro j
    by_cases hj : j < r
    · have := hanti hj.le
      rw [algebraMapInProof_146 r le_rfl] at this
      exact this
    · rw [algebraMapInProof_146 j (by omega)]
  have realInProof_42 : (r : ℝ) ≤ E.Z := le_trans (by exact_mod_cast hrm) realInProof_34
  have hPowEqLeSelfPow_35 : (r : ℝ) ≤ E.Z ^ 3 := realInProof_42.trans (by nlinarith)
  have hPosIdentity : E.NumberFieldCloseLogHeightSetupData m r q := oneLeIffNeZeroNeZero_3 E mvPolynomialInProof_11
  have hRangeBound_6 : ∀ V ∈ E.kernelInProof, E.localResolutionData_2 * ((∑ j ∈ Finset.range r, σ j ^ 2) / E.A) - E.g.β * (E.Z ^ (k + 4))⁻¹ ≤
      E.S.b (E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe (E.logInProof_41 (E.logToNNReal (fun _ => σ) r) V)) q X) (E.S.isUnitIffEval (E.icoInProof σ r X)) := by
    intro V hV
    obtain ⟨τ, i⟩ := V
    obtain ⟨hi, hlo, -⟩ := logEqV E hV
    have hi' : i < E.intermediateFieldAlgebraicClosure := hi
    have hScIdentity_5 : E.intermediateFieldAlgebraicClosure - E.m₁ ≤ i := hlo
    have hv1 : ∀ τ' j k, E.logInProof_41 (E.logToNNReal (fun _ => σ) r) (τ, i) τ' j k ≤ 1 := by
      intro τ' j k
      rw [toNNRealIdentity_9 E σ r hV]
      split_ifs
      · rw [← Real.toNNReal_one]
        exact Real.toNNReal_le_toNNReal ((div_le_one hToRealEqENNReal).mpr (hMulEqSubMem k))
      · exact zero_le_one
    have hLogBound_104 : ∀ τ' j k, E.logInProof_41 (E.logToNNReal (fun _ => σ) r) (τ, i) τ' j (k + 1) ≤
        E.logInProof_41 (E.logToNNReal (fun _ => σ) r) (τ, i) τ' j k := by
      intro τ' j k
      rw [toNNRealIdentity_9 E σ r hV, toNNRealIdentity_9 E σ r hV]
      split_ifs with h1 h2 h2
      · exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (hanti (Nat.le_succ k)) hToRealEqENNReal.le)
      · exact (h2 ⟨h1.1, Nat.lt_of_succ_lt h1.2⟩).elim
      · exact zero_le
      · exact le_rfl
    have hvm : ∀ τ' j k, m ≤ k → E.logInProof_41 (E.logToNNReal (fun _ => σ) r) (τ, i) τ' j k = 0 := by
      intro τ' j k hk
      rw [toNNRealIdentity_9 E σ r hV, if_neg]
      rintro ⟨_, hk'⟩
      omega
    have hSubringIdentity_41 := ToNNRealOneIntegrableFinsetSumTheory.subringInProof_53 E hv1 hLogBound_104 hvm
    have hvf : ∀ τ' j k, E.logInProof_41 (E.logToNNReal (fun _ => σ) r) (τ, i) τ' j k ≠ 0 →
        k < hantiInProof (τ, i) r τ' j := by
      intro τ' j k h
      rw [toNNRealIdentity_9 E σ r hV] at h
      split_ifs at h with hc
      · simp only [hantiInProof]
        rw [if_pos hc.1]
        exact hc.2
      · exact (h rfl).elim
    have evalInProof_33 := hR E monicInProof_35 m r _ (hantiInProof (τ, i) r) hm realInProof_34 hmn hPowEqLeSelfPow_35
      (fun τ' j => by simp only [hantiInProof]; split_ifs <;> omega) hSubringIdentity_41
      (fun τ' j μ => idealInclusionBound_3 E hv1 hvf τ' j μ) (fun V' => rBound_29 E (τ, i) r V')
    have hst : ∀ j, σ j - σ (j + 1) = 0 ∨
        (E.g.β / E.sc.T ≤ σ j - σ (j + 1) ∧ σ j - σ (j + 1) ≤ E.expInProof_12 i) := by
      intro j
      by_cases hj : j < r
      · rcases hstepImpl j hj with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, (hlowImpl j).trans (mulLeMulOfNonnegLeftExpLeExpLe E hScIdentity_5)⟩
      · left
        rw [algebraMapInProof_146 j (by omega), algebraMapInProof_146 (j + 1) (by omega), sub_zero]
    have hc := hC E hCoeffMemExpBound m m r q σ σ τ i _ X hm le_rfl hrm realInProof_34 hmn hi' hanti
      (fun j => (hMulEqSubMem j).trans_eq hA) algebraMapInProof_146 algebraMapInProof_146 (fun _ => le_rfl) hst ⟨hm, hmn, realInProof_34, hSubringIdentity_41, hAdm⟩ evalInProof_33 hPosIdentity
      hTopIdentity_3 hX
    have hs : ∑ j ∈ Finset.range r,
        σ j * ((E.logInProof_41 (E.logToNNReal (fun _ => σ) r) (τ, i) τ i j : ℝ≥0) : ℝ) =
        (∑ j ∈ Finset.range r, σ j ^ 2) / E.A := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [toNNRealIdentity_9 E σ r hV, if_pos ⟨rfl, Finset.mem_range.mp hj⟩,
        Real.coe_toNNReal _ (div_nonneg (hByIdentity_505 j) hToRealEqENNReal.le)]
      ring
    rw [hs] at hc
    exact hc
  have hvol : E.S.integralIdentity (E.S.isUnitIffEval (E.icoInProof σ r X)) = 0 := (E.S.surjectiveIffValuation.integralIdentityIdentity (E.icoInProof σ r X) (E.icoInProof σ r X)).2.1
  have hSqrtEqPowLePowRight := hN E hMonoIdentity_4 m r q σ X hanti hMulEqSubMem algebraMapInProof_146 hAdm mvPolynomialInProof_11 hX
  have hd : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ E.Z := by
    have hP : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast (show 0 < E.P from E.p.1.P.prop.pos)
    have h1 : Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ Real.log E.Z :=
      Real.log_le_log (by positivity) E.pow_le
    rw [Real.log_pow] at h1
    have h2 := Real.log_le_sub_one_of_pos hZ0
    linarith
  have hLogLeS : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ E.P from E.p.1.P.prop.one_lt.le))
  have heightBound_8 : ∑ j ∈ Finset.range r, σ j ^ 2 ≤ E.Z * (E.A : ℝ) ^ 2 := by
    calc ∑ j ∈ Finset.range r, σ j ^ 2 ≤ ∑ j ∈ Finset.range r, (E.A : ℝ) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (hByIdentity_505 j) (hMulEqSubMem j) 2
      _ = r * (E.A : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ E.Z * (E.A : ℝ) ^ 2 := mul_le_mul_of_nonneg_right realInProof_42 (by positivity)
  have hs0 : 0 ≤ ∑ j ∈ Finset.range r, σ j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have sqrtLog_7 : radius (E.icoInProof σ r X) ≤ E.A * E.Z ^ 2 := by
    rw [pow_zero, inv_one, mul_one] at hSqrtEqPowLePowRight
    have hD0 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) := by positivity
    have h1 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 ≤
        E.Z * (E.Z * (E.A : ℝ) ^ 2) :=
      mul_le_mul hd heightBound_8 hs0 hZ0.le
    have hSubringMembership_2 : E.g.β ≤ E.A := by rw [hA]; nlinarith
    have hBBound_7 : E.g.β ^ 2 ≤ (E.A : ℝ) ^ 2 := pow_le_pow_left₀ hβ.le hSubringMembership_2 2
    have hZ2 : 2 * E.Z ^ 2 ≤ E.Z ^ 4 := by nlinarith
    have hAZ : (E.A : ℝ) ^ 2 * (2 * E.Z ^ 2) ≤ (E.A : ℝ) ^ 2 * E.Z ^ 4 :=
      mul_le_mul_of_nonneg_left hZ2 (sq_nonneg _)
    have hA1 : (E.A : ℝ) ^ 2 ≤ (E.A : ℝ) ^ 2 * E.Z ^ 2 :=
      le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
    have hn0Impl : 0 ≤ radius (E.icoInProof σ r X) := valueNonneg _
    by_contra hcon
    push_neg at hcon
    have := mul_self_lt_mul_self (by positivity) hcon
    nlinarith
  have hdist : dist (E.S.isUnitIffEval (E.icoInProof σ r X)) L2Point.o ≤ E.A * E.Z ^ 2 := by
    have h0 := E.S.surjectiveIffValuation.distIdentity_5 (E.icoInProof σ r X)
    calc dist (E.S.isUnitIffEval (E.icoInProof σ r X)) L2Point.o = radius (E.icoInProof σ r X).shiftByNegFirstMoment := h0
      _ ≤ radius (E.icoInProof σ r X) := L2Filtration.rBound_2 E.S.surjectiveIffValuation.totalRank_eq_one _
      _ ≤ E.A * E.Z ^ 2 := sqrtLog_7
  have hOneLeExp : ∀ τ j k, E.logToNNReal (fun _ => σ) r τ j k ≤ 1 :=
    fun τ j k => ToNNRealOneIntegrableFinsetSumTheory.oneBound_37 E (σ := fun _ => σ) r (fun _ _ k => hMulEqSubMem k) τ j k
  have hAddIdentity_438 : ∀ τ j k, E.logToNNReal (fun _ => σ) r τ j (k + 1) ≤ E.logToNNReal (fun _ => σ) r τ j k :=
    fun τ j k => ToNNRealOneIntegrableFinsetSumTheory.addBound_53 E (σ := fun _ => σ) r (fun _ _ => hanti) τ j k
  have hMatrixIdentity_14 : ∀ τ j k, m ≤ k → E.logToNNReal (fun _ => σ) r τ j k = 0 :=
    fun τ j k hk => ToNNRealOneIntegrableFinsetSumTheory.valueEqZero_107 E _ (by omega : r ≤ k) τ j
  have hSubringIdentity_29 := ToNNRealOneIntegrableFinsetSumTheory.subringInProof_53 E hOneLeExp hAddIdentity_438 hMatrixIdentity_14
  have hSubmoduleEqBy_52 : ∀ τ j k, E.logToNNReal (fun _ => σ) r τ j k ≠ 0 → k < submoduleInProof_73 E r τ j := by
    intro τ j k h
    simp only [LocalResolutionData.logToNNReal] at h
    split_ifs at h with hc
    · simp only [submoduleInProof_73]
      rw [if_pos ⟨hc.1, hc.2.1⟩]
      exact hc.2.2
    · exact (h rfl).elim
  have hUbImpl := hU E hMonoIdentity m r q (E.logToNNReal (fun _ => σ) r) (submoduleInProof_73 E r) X (E.S.isUnitIffEval (E.icoInProof σ r X)) hm realInProof_34 hmn hPowEqLeSelfPow_35
    (fun τ j => by simp only [submoduleInProof_73]; split_ifs <;> omega) hSubringIdentity_29
    (fun τ j μ => idealInclusionBound_3 E hOneLeExp hSubmoduleEqBy_52 τ j μ) (fun V => submoduleLeR E r V) hAdm hPosIdentity hX hvol hdist
  have hBelowMemRange := Finset.sum_le_sum hRangeBound_6
  rw [Finset.sum_const, nsmul_eq_mul] at hBelowMemRange
  have hsum : (E.kernelInProof.card : ℝ) * (E.localResolutionData_2 * ((∑ j ∈ Finset.range r, σ j ^ 2) / E.A) -
      E.g.β * (E.Z ^ (k + 4))⁻¹) - E.g.β * (E.Z ^ (k + 2))⁻¹ ≤
      E.S.b (E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe (E.logToNNReal (fun _ => σ) r)) q X) (E.S.isUnitIffEval (E.icoInProof σ r X)) := by
    linarith
  clear hC hR hU hN hRangeBound_6
  have hsmulImpl : E.S.b (E.A • E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe (E.logToNNReal (fun _ => σ) r)) q X) (E.S.isUnitIffEval (E.icoInProof σ r X)) =
      (E.A : ℝ) * E.S.b (E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe (E.logToNNReal (fun _ => σ) r)) q X) (E.S.isUnitIffEval (E.icoInProof σ r X)) := by
    have h := E.S.surjectiveIffValuation.natAbsEqMul E.A 0 (E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe (E.logToNNReal (fun _ => σ) r)) q X) (E.S.isUnitIffEval (E.icoInProof σ r X))
    rw [L2Filtration.natAbsEqX] at h
    exact h
  have ht : (E.kernelInProof.card : ℝ) ≤ E.Z ^ 2 := IsGaloisNeZeroTheory_2.cardLePow_18 E
  have key : E.Z * ((E.kernelInProof.card : ℝ) * (E.Z ^ (k + 4))⁻¹ + (E.Z ^ (k + 2))⁻¹) ≤ (E.Z ^ k)⁻¹ := by
    have hXEqDivMulCancel : E.Z * ((E.kernelInProof.card : ℝ) * (E.Z ^ (k + 4))⁻¹ + (E.Z ^ (k + 2))⁻¹) =
        (E.Z ^ k)⁻¹ * (((E.kernelInProof.card : ℝ) + E.Z ^ 2) / E.Z ^ 3) := by
      have hPowEqPowAdd : E.Z ^ k ≠ 0 := pow_ne_zero _ hZ0.ne'
      rw [pow_add, pow_add]
      field_simp
    rw [hXEqDivMulCancel]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]
    have h2 : E.Z ^ 2 * 2 ≤ E.Z ^ 2 * E.Z := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    nlinarith
  have indepInProof_49 : (E.A : ℝ) * E.g.β = E.g.β ^ 2 * E.Z := by rw [hA]; ring
  have hErrBound : (E.A : ℝ) * E.g.β * ((E.kernelInProof.card : ℝ) * (E.Z ^ (k + 4))⁻¹ + (E.Z ^ (k + 2))⁻¹) ≤
      E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
    rw [indepInProof_49, mul_assoc]
    exact mul_le_mul_of_nonneg_left key (sq_nonneg _)
  have hAs : (E.A : ℝ) * ((∑ j ∈ Finset.range r, σ j ^ 2) / E.A) = ∑ j ∈ Finset.range r, σ j ^ 2 := by
    field_simp
  have valuationEqOne_5 : (E.A : ℝ) * ((E.kernelInProof.card : ℝ) * (E.localResolutionData_2 * ((∑ j ∈ Finset.range r, σ j ^ 2) / E.A) -
      E.g.β * (E.Z ^ (k + 4))⁻¹) - E.g.β * (E.Z ^ (k + 2))⁻¹) =
      E.localResolutionData_2 * (E.kernelInProof.card : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 -
        (E.A : ℝ) * E.g.β * ((E.kernelInProof.card : ℝ) * (E.Z ^ (k + 4))⁻¹ + (E.Z ^ (k + 2))⁻¹) := by
    linear_combination (E.localResolutionData_2 * (E.kernelInProof.card : ℝ)) * hAs
  have hfin := mul_le_mul_of_nonneg_left hsum hToRealEqENNReal.le
  rw [hsmulImpl]
  linarith

end ArtinLSeries.LocalResolutionData.AntitoneCoeToNNRealTheory

end
