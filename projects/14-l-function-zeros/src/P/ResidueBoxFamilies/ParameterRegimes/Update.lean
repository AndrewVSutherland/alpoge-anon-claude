module
public import P.ResidueBoxFamilies.ParameterRegimes.IntermediateFieldMvPolynomial
public import P.ResidueBoxFamilies.ParameterRegimes.FoldlReplicate
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FilterExpCondition
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

variable {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {f : Λ → ℤ → ℕ}
  {θ : ℝ≥0} {Hn J hToNNRealEqCoeToNNReal_2 hToNNRealEqCoeToNNReal lo U intermediateFieldMvPolynomial_5 ceilInProof_4 ceilInProof_2 ceilInProof_3 intermediateFieldInProof_6 mvPolynomialInProof_23 onePoint_31 intermediateFieldMvPolynomial_4 sqrtBoundCard hFieldSimp intermediateFieldMvPolynomial_8 intermediateFieldMvPolynomial_12 intermediateFieldMvPolynomial_10 intermediateFieldMvPolynomial_11 intermediateFieldMvPolynomial_7 intermediateFieldMvPolynomial_6 intermediateFieldMvPolynomial_3 intermediateFieldMvPolynomial_9 : ℝ}

namespace SupportMonomialCondition

def updateInProof_15 (e : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => e
  | k + 1 => updateInProof_2 (updateInProof_15 e k) k

theorem updateIdentity_31 (e : ℕ → ℕ) (k : ℕ) : updateInProof_15 e (k + 1) = updateInProof_2 (updateInProof_15 e k) k := rfl

theorem addIdentity_1248 (e : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    updateInProof_15 e k j = if j = 0 then e 0 - 1 else if j = k then e k + 1 else e j := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0Impl
    · rw [updateIdentity_31]
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [updateInProof_15, updateInProof_2]
      · rcases eq_or_ne j 1 with rfl | hj1
        · simp [updateInProof_15, updateInProof_2]
        · simp [updateInProof_15, updateInProof_2, Function.update_apply, hj0, hj1]
    · have hMatrixIdentity_3 : k ≠ 0 := hk0Impl.ne'
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [updateIdentity_31, updateInProof_2, Function.update_apply, ih hk0Impl, hMatrixIdentity_3, hMatrixIdentity_3.symm]
      · rcases eq_or_ne j k with rfl | hjk
        · simp [updateIdentity_31, updateInProof_2, Function.update_apply, ih hk0Impl, hj0, hMatrixIdentity_3]
        · rcases eq_or_ne j (k + 1) with rfl | hEqOrNe
          · simp [updateIdentity_31, updateInProof_2, Function.update_apply, ih hk0Impl, hMatrixIdentity_3]
          · simp [updateIdentity_31, updateInProof_2, Function.update_apply, ih hk0Impl, hj0, hjk, hEqOrNe]

theorem unfoldMatrixLe_4 (hη : 0 ≤ η) {a b : ℕ} (hab : a ≤ b) : elimInrDep_3 η m f a ≤ elimInrDep_3 η m f b := by
  unfold elimInrDep_3 MatrixInProof.wt
  refine Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))
  simp only [MatrixInProof.matrixInProof_42]
  split_ifs <;> simp <;> omega

theorem valueNonneg_175 (hη : 0 ≤ η) (s : ℕ) : 0 ≤ elimInrDep_3 η m f s := by
  unfold elimInrDep_3 MatrixInProof.wt
  refine Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_
  exact mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))

theorem logBound {e : ℕ → ℕ} (he0 : 1 ≤ e 0) (hAddLeFoldl : ∀ α ≤ m, hToNNRealEqCoeToNNReal_2 + 1 ≤ e α ∧ (e α : ℝ) + 2 ≤ hToNNRealEqCoeToNNReal) (k : ℕ) :
    ∀ α ≤ m, hToNNRealEqCoeToNNReal_2 ≤ updateInProof_15 e k α ∧ (updateInProof_15 e k α : ℝ) + 1 ≤ hToNNRealEqCoeToNNReal := by
  intro α hα
  obtain ⟨h1, h2⟩ := hAddLeFoldl α hα
  rcases Nat.eq_zero_or_pos k with rfl | hk0Impl
  · exact ⟨by simp only [updateInProof_15]; linarith, by simp only [updateInProof_15]; linarith⟩
  · rw [addIdentity_1248 e hk0Impl α]
    split_ifs with ha0 hak
    · subst ha0
      rw [Nat.cast_sub he0]; push_cast
      exact ⟨by linarith, by linarith⟩
    · subst hak; push_cast
      exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩

theorem powBoundInProof_1682 {e : ℕ → ℕ} {S k : ℕ} (hMatrixBound : ∀ s < S, Hn * J * 2 ^ (e s + 1) ≤ (2 : ℝ) ^ e (s + 1))
    (hkS : k < S) : Hn * J * 2 ^ updateInProof_15 e k k ≤ (2 : ℝ) ^ updateInProof_15 e k (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0Impl
  · have hg := hMatrixBound 0 hkS
    show Hn * J * 2 ^ e 0 ≤ (2 : ℝ) ^ e (0 + 1)
    have hp : (0 : ℝ) < 2 ^ e 0 := by positivity
    have hq : (0 : ℝ) < 2 ^ e (0 + 1) := by positivity
    rw [pow_succ] at hg
    by_cases hHJ : 0 ≤ Hn * J
    · linarith [mul_nonneg hHJ hp.le]
    · linarith [mul_neg_of_neg_of_pos (not_le.mp hHJ) hp]
  · rw [addIdentity_1248 e hk0Impl k, addIdentity_1248 e hk0Impl (k + 1)]
    simpa [hk0Impl.ne'] using hMatrixBound k hkS

theorem bMembership {A : ℝ≥0} {S k : ℕ} (hA : 1 / 2 + 2 * S * (θ : ℝ) ≤ A) (hk : k ≤ S) :
    ((A - 2 * (k : ℝ≥0) * θ : ℝ≥0) : ℝ) = A - 2 * k * θ := by
  have hMulNonneg : (k : ℝ) ≤ S := by exact_mod_cast hk
  have hle : 2 * (k : ℝ≥0) * θ ≤ A := by
    rw [← NNReal.coe_le_coe]; push_cast
    have := mul_le_mul_of_nonneg_right hMulNonneg θ.coe_nonneg
    linarith
  rw [NNReal.coe_sub hle]; push_cast; ring

theorem expBound (hh : 0 ≤ h) (hη : 0 ≤ η) {A : ℝ≥0} (hA1 : A ≤ 1) {S k : ℕ} (hk : k ≤ S) :
    (A : ℝ) * h * (elimInrDep_3 η m f k - elimInrDep_3 η m f 0) * Real.log 2 ≤ h * elimInrDep_3 η m f S * Real.log 2 := by
  have differentiableOnEqExp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hQuadraticMap : (A : ℝ) ≤ 1 := by exact_mod_cast hA1
  have hx : 0 ≤ elimInrDep_3 η m f k - elimInrDep_3 η m f 0 := sub_nonneg.2 (unfoldMatrixLe_4 hη (Nat.zero_le k))
  have hkS := unfoldMatrixLe_4 (m := m) (f := f) hη hk
  have hAlgebraMapNeZero := valueNonneg_175 (m := m) (f := f) hη 0
  calc (A : ℝ) * h * (elimInrDep_3 η m f k - elimInrDep_3 η m f 0) * Real.log 2
      = A * (h * (elimInrDep_3 η m f k - elimInrDep_3 η m f 0) * Real.log 2) := by ring
    _ ≤ 1 * (h * (elimInrDep_3 η m f k - elimInrDep_3 η m f 0) * Real.log 2) :=
        mul_le_mul_of_nonneg_right hQuadraticMap (mul_nonneg (mul_nonneg hh hx) differentiableOnEqExp.le)
    _ ≤ h * elimInrDep_3 η m f S * Real.log 2 := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hh) differentiableOnEqExp.le

theorem mulGeSt (zetaInProof_5 : LogIntermediateFieldCondition w sc h η m f θ Hn J hToNNRealEqCoeToNNReal_2 hToNNRealEqCoeToNNReal lo U intermediateFieldMvPolynomial_5 ceilInProof_4 ceilInProof_2 ceilInProof_3 intermediateFieldInProof_6 mvPolynomialInProof_23 onePoint_31 intermediateFieldMvPolynomial_4 sqrtBoundCard hFieldSimp intermediateFieldMvPolynomial_3)
    (hh : 0 ≤ h) (hη : 0 ≤ η) {e : ℕ → ℕ} (he0 : 1 ≤ e 0) {S : ℕ} (hValuationIdentity_2 : S ≤ m)
    (hMatrixBound : ∀ s < S, Hn * J * 2 ^ (e s + 1) ≤ (2 : ℝ) ^ e (s + 1))
    (hAddLeFoldl : ∀ α ≤ m, hToNNRealEqCoeToNNReal_2 + 1 ≤ e α ∧ (e α : ℝ) + 2 ≤ hToNNRealEqCoeToNNReal) {A : ℝ≥0} (hA : 1 / 2 + 2 * S * (θ : ℝ) ≤ A)
    (hA1 : A ≤ 1) {D R o ε Uc : ℝ} (hD0 : 0 ≤ D)
    (hD : D + 2 * h * elimInrDep_3 η m f S * Real.log 2 + S * intermediateFieldInProof_6 + intermediateFieldMvPolynomial_8 ≤ intermediateFieldMvPolynomial_5) (hR : R + S * mvPolynomialInProof_23 + intermediateFieldMvPolynomial_12 ≤ ceilInProof_4)
    (hONonneg_2 : 0 ≤ o) (ho : o + S * onePoint_31 + intermediateFieldMvPolynomial_10 ≤ ceilInProof_2) (hε0 : 0 ≤ ε) (hε : ε + S * intermediateFieldMvPolynomial_4 ≤ ceilInProof_3)
    (depInProof_136 : 0 ≤ onePoint_31) (hValueNonneg_77 : 0 ≤ intermediateFieldMvPolynomial_4) (hIntermediateFieldNonneg : 0 ≤ intermediateFieldInProof_6) (hValueNonneg_138 : 0 ≤ intermediateFieldMvPolynomial_8) (hKr : 0 ≤ mvPolynomialInProof_23) (hValueNonneg_133 : 0 ≤ intermediateFieldMvPolynomial_12)
    (hValueNonneg_98 : 0 ≤ intermediateFieldMvPolynomial_10) (hUc : Uc ≤ U) (hU : hToNNRealEqCoeToNNReal * Real.log 2 + intermediateFieldMvPolynomial_3 + intermediateFieldMvPolynomial_9 + S * sqrtBoundCard + intermediateFieldMvPolynomial_7 ≤ Uc)
    (hKu : 0 ≤ sqrtBoundCard) (hValueNonneg_141 : 0 ≤ intermediateFieldMvPolynomial_7) (hValueNonneg_134 : 0 ≤ intermediateFieldMvPolynomial_9) (st : MvPolynomialMatrixCarrier_3 w sc h η m f e A D R o ε) (k : ℕ)
    (hk : k ≤ S) :
    ∃ st' : MvPolynomialMatrixCarrier_3 w sc h η m f (updateInProof_15 e k) (A - 2 * (k : ℝ≥0) * θ)
      (D + A * h * (elimInrDep_3 η m f k - elimInrDep_3 η m f 0) * Real.log 2 + k * intermediateFieldInProof_6) (R + k * mvPolynomialInProof_23) (o + k * onePoint_31)
      (ε + k * intermediateFieldMvPolynomial_4),
      ∀ δ : ℝ, ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_119 A (matrixInProof_106 m f))) st.y lo Uc δ →
        ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_119 (A - 2 * (k : ℝ≥0) * θ) (matrixInProof_106 m f))) st'.y lo (Uc - k * sqrtBoundCard)
          (δ + k * hFieldSimp) := by
  have differentiableOnEqExp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hValuePos_26 : (0 : ℝ) ≤ θ := θ.coe_nonneg
  induction k with
  | zero =>
    have h0 : A - 2 * ((0 : ℕ) : ℝ≥0) * θ = A := by simp
    rw [h0]
    obtain ⟨s', hs'⟩ := mvPolynomialInProof_2.mono
      (D' := D + A * h * (elimInrDep_3 η m f 0 - elimInrDep_3 η m f 0) * Real.log 2 + ((0 : ℕ) : ℝ) * intermediateFieldInProof_6)
      (R' := R + ((0 : ℕ) : ℝ) * mvPolynomialInProof_23) (o' := o + ((0 : ℕ) : ℝ) * onePoint_31) (ε' := ε + ((0 : ℕ) : ℝ) * intermediateFieldMvPolynomial_4)
      (by simp) (by simp) (by simp) (by simp) st
    refine ⟨s', fun δ hδ => ?_⟩
    rw [hs']
    exact artinLSeriesAct (by simp) (by simp) hδ
  | succ k ih =>
    have hkS : k < S := hk
    obtain ⟨sk, hsk⟩ := ih hkS.le
    have hBMembershipIdentity_6 := bMembership (θ := θ) hA hkS.le
    have hMulNonneg : (k : ℝ) + 1 ≤ S := by exact_mod_cast hk
    have injRingHom : k < m := lt_of_lt_of_le hkS hValuationIdentity_2
    have h1 : 1 ≤ updateInProof_15 e k k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0Impl
      · exact he0
      · rw [addIdentity_1248 e hk0Impl]; split_ifs <;> omega
    have ha1Impl : 1 / 2 + 2 * (θ : ℝ) ≤ ((A - 2 * (k : ℝ≥0) * θ : ℝ≥0) : ℝ) := by
      rw [hBMembershipIdentity_6]
      have := mul_le_mul_of_nonneg_right hMulNonneg hValuePos_26
      linarith
    have ha2Impl : A - 2 * (k : ℝ≥0) * θ ≤ 1 := tsub_le_self.trans hA1
    have hx : 0 ≤ elimInrDep_3 η m f k - elimInrDep_3 η m f 0 := sub_nonneg.2 (unfoldMatrixLe_4 hη (Nat.zero_le k))
    have hLogEqBy_96 : 0 ≤ D + A * h * (elimInrDep_3 η m f k - elimInrDep_3 η m f 0) * Real.log 2 + k * intermediateFieldInProof_6 := by
      have := mul_nonneg (mul_nonneg (mul_nonneg A.coe_nonneg hh) hx) differentiableOnEqExp.le
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hIntermediateFieldNonneg
      linarith
    have hLogIntermediateField : D + A * h * (elimInrDep_3 η m f k - elimInrDep_3 η m f 0) * Real.log 2 + k * intermediateFieldInProof_6
        + h * elimInrDep_3 η m f (k + 1) * Real.log 2 + intermediateFieldInProof_6 ≤ intermediateFieldMvPolynomial_5 := by
      have e1 := expBound (m := m) (f := f) hh hη hA1 hkS.le
      have e2 : h * elimInrDep_3 η m f (k + 1) * Real.log 2 ≤ h * elimInrDep_3 η m f S * Real.log 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (unfoldMatrixLe_4 hη hk) hh) differentiableOnEqExp.le
      have e3Impl := mul_le_mul_of_nonneg_right hMulNonneg hIntermediateFieldNonneg
      linarith
    have aevalCoeff_5 : R + k * mvPolynomialInProof_23 + mvPolynomialInProof_23 ≤ ceilInProof_4 := by
      have := mul_le_mul_of_nonneg_right hMulNonneg hKr; linarith
    have hAddEqMulNonneg_6 : 0 ≤ o + k * onePoint_31 := by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) depInProof_136; linarith
    have hAddEqBy_200 : o + k * onePoint_31 + onePoint_31 ≤ ceilInProof_2 := by
      have := mul_le_mul_of_nonneg_right hMulNonneg depInProof_136; linarith
    have hAddEqMulNonneg : 0 ≤ ε + k * intermediateFieldMvPolynomial_4 := by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hValueNonneg_77; linarith
    have hAddEqBy_201 : ε + k * intermediateFieldMvPolynomial_4 ≤ ceilInProof_3 := by
      have := mul_le_mul_of_nonneg_right hMulNonneg hValueNonneg_77; linarith
    have hMulEqBy_259 : Uc - k * sqrtBoundCard ≤ U := by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hKu; linarith
    have hUkImpl : hToNNRealEqCoeToNNReal * Real.log 2 + intermediateFieldMvPolynomial_3 ≤ Uc - k * sqrtBoundCard := by
      have := mul_le_mul_of_nonneg_right hMulNonneg hKu; linarith
    obtain ⟨s1, hs1⟩ := zetaInProof_5 k (updateInProof_15 e k) (A - 2 * (k : ℝ≥0) * θ)
      (D + A * h * (elimInrDep_3 η m f k - elimInrDep_3 η m f 0) * Real.log 2 + k * intermediateFieldInProof_6) (R + k * mvPolynomialInProof_23) (o + k * onePoint_31)
      (ε + k * intermediateFieldMvPolynomial_4) (Uc - k * sqrtBoundCard) injRingHom h1 (powBoundInProof_1682 hMatrixBound hkS) (logBound he0 hAddLeFoldl k) ha1Impl ha2Impl hLogEqBy_96 hLogIntermediateField aevalCoeff_5 hAddEqMulNonneg_6 hAddEqBy_200 hAddEqMulNonneg hAddEqBy_201
      hMulEqBy_259 hUkImpl sk
    have hMatrixNonneg : A - 2 * (k : ℝ≥0) * θ - 2 * θ = A - 2 * ((k + 1 : ℕ) : ℝ≥0) * θ := by
      rw [tsub_tsub]; congr 1; push_cast; ring
    rw [← hMatrixNonneg, updateIdentity_31]
    have hD' : D + A * h * (elimInrDep_3 η m f k - elimInrDep_3 η m f 0) * Real.log 2 + k * intermediateFieldInProof_6 +
        ((A - 2 * (k : ℝ≥0) * θ : ℝ≥0) : ℝ) * h * (elimInrDep_3 η m f (k + 1) - elimInrDep_3 η m f k) * Real.log 2 + intermediateFieldInProof_6 ≤
        D + A * h * (elimInrDep_3 η m f (k + 1) - elimInrDep_3 η m f 0) * Real.log 2 + ((k + 1 : ℕ) : ℝ) * intermediateFieldInProof_6 := by
      rw [hBMembershipIdentity_6]
      have hΔ : 0 ≤ h * (elimInrDep_3 η m f (k + 1) - elimInrDep_3 η m f k) * Real.log 2 :=
        mul_nonneg (mul_nonneg hh (sub_nonneg.2 (unfoldMatrixLe_4 hη (Nat.le_succ k)))) differentiableOnEqExp.le
      have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hValuePos_26) hΔ
      push_cast
      linarith
    obtain ⟨s2, hs2Impl⟩ := mvPolynomialInProof_2.mono
      (D' := D + A * h * (elimInrDep_3 η m f (k + 1) - elimInrDep_3 η m f 0) * Real.log 2 + ((k + 1 : ℕ) : ℝ) * intermediateFieldInProof_6)
      (R' := R + ((k + 1 : ℕ) : ℝ) * mvPolynomialInProof_23) (o' := o + ((k + 1 : ℕ) : ℝ) * onePoint_31)
      (ε' := ε + ((k + 1 : ℕ) : ℝ) * intermediateFieldMvPolynomial_4) hD' (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) s1
    refine ⟨s2, fun δ hδ => ?_⟩
    rw [hs2Impl]
    exact artinLSeriesAct (by push_cast; linarith) (by push_cast; linarith) (hs1 (δ + k * hFieldSimp) (hsk δ hδ))

end SupportMonomialCondition

open SupportMonomialCondition in
theorem existsStDep (zetaInProof_5 : LogIntermediateFieldCondition w sc h η m f θ Hn J hToNNRealEqCoeToNNReal_2 hToNNRealEqCoeToNNReal lo U intermediateFieldMvPolynomial_5 ceilInProof_4 ceilInProof_2 ceilInProof_3 intermediateFieldInProof_6 mvPolynomialInProof_23 onePoint_31 intermediateFieldMvPolynomial_4 sqrtBoundCard hFieldSimp intermediateFieldMvPolynomial_3)
    (stInProof : IntermediateFieldMvPolynomial w sc h η m f hToNNRealEqCoeToNNReal_2 hToNNRealEqCoeToNNReal lo U intermediateFieldMvPolynomial_5 ceilInProof_4 ceilInProof_2 intermediateFieldMvPolynomial_8 intermediateFieldMvPolynomial_12 intermediateFieldMvPolynomial_10 intermediateFieldMvPolynomial_11 intermediateFieldMvPolynomial_7 intermediateFieldMvPolynomial_6 intermediateFieldMvPolynomial_9)
    (hh : 0 ≤ h) (hη : 0 ≤ η) {e : ℕ → ℕ} (he0 : 1 ≤ e 0) {S : ℕ} (hS1 : 1 ≤ S) (hValuationIdentity_2 : S ≤ m)
    (hMatrixBound : ∀ s < S, Hn * J * 2 ^ (e s + 1) ≤ (2 : ℝ) ^ e (s + 1))
    (hAddLeFoldl : ∀ α ≤ m, hToNNRealEqCoeToNNReal_2 + 1 ≤ e α ∧ (e α : ℝ) + 2 ≤ hToNNRealEqCoeToNNReal) {A : ℝ≥0} (hA : 1 / 2 + 2 * S * (θ : ℝ) ≤ A)
    (hA1 : A ≤ 1) {D R o ε Uc : ℝ} (hD0 : 0 ≤ D)
    (hD : D + 2 * h * elimInrDep_3 η m f S * Real.log 2 + S * intermediateFieldInProof_6 + intermediateFieldMvPolynomial_8 ≤ intermediateFieldMvPolynomial_5) (hR : R + S * mvPolynomialInProof_23 + intermediateFieldMvPolynomial_12 ≤ ceilInProof_4)
    (hONonneg_2 : 0 ≤ o) (ho : o + S * onePoint_31 + intermediateFieldMvPolynomial_10 ≤ ceilInProof_2) (hε0 : 0 ≤ ε) (hε : ε + S * intermediateFieldMvPolynomial_4 ≤ ceilInProof_3)
    (depInProof_136 : 0 ≤ onePoint_31) (hValueNonneg_77 : 0 ≤ intermediateFieldMvPolynomial_4) (hIntermediateFieldNonneg : 0 ≤ intermediateFieldInProof_6) (hValueNonneg_138 : 0 ≤ intermediateFieldMvPolynomial_8) (hKr : 0 ≤ mvPolynomialInProof_23) (hValueNonneg_133 : 0 ≤ intermediateFieldMvPolynomial_12) (hValueNonneg_98 : 0 ≤ intermediateFieldMvPolynomial_10) (hUc : Uc ≤ U) (hU : hToNNRealEqCoeToNNReal * Real.log 2 + intermediateFieldMvPolynomial_3 + intermediateFieldMvPolynomial_9 + S * sqrtBoundCard + intermediateFieldMvPolynomial_7 ≤ Uc)
    (hKu : 0 ≤ sqrtBoundCard) (hValueNonneg_141 : 0 ≤ intermediateFieldMvPolynomial_7) (hValueNonneg_149 : 0 ≤ intermediateFieldMvPolynomial_3) (hValueNonneg_134 : 0 ≤ intermediateFieldMvPolynomial_9) (st : MvPolynomialMatrixCarrier_3 w sc h η m f e A D R o ε) :
    ∃ st' : MvPolynomialMatrixCarrier_3 w sc h η m f (depInProof_6 e S) (A - 2 * S * θ)
        (D + A * h * elimInrDep_3 η m f S * Real.log 2 + S * intermediateFieldInProof_6 + intermediateFieldMvPolynomial_8) (R + S * mvPolynomialInProof_23 + intermediateFieldMvPolynomial_12) (o + S * onePoint_31 + intermediateFieldMvPolynomial_10)
        (ε + S * intermediateFieldMvPolynomial_4 + intermediateFieldMvPolynomial_11),
      ∀ δ : ℝ, ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_119 A (matrixInProof_106 m f))) st.y lo Uc δ →
        ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_119 (A - 2 * S * θ) (matrixInProof_106 m f))) st'.y lo (Uc - S * sqrtBoundCard - intermediateFieldMvPolynomial_7)
          (δ + S * hFieldSimp + intermediateFieldMvPolynomial_6) := by
  have differentiableOnEqExp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hMatrixZModEqZMod : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  obtain ⟨modularFormEta, hsS⟩ := mulGeSt zetaInProof_5 hh hη he0 hValuationIdentity_2 hMatrixBound hAddLeFoldl hA hA1 hD0 hD hR hONonneg_2 ho hε0 hε depInProof_136 hValueNonneg_77 hIntermediateFieldNonneg hValueNonneg_138
    hKr hValueNonneg_133 hValueNonneg_98 hUc hU hKu hValueNonneg_141 hValueNonneg_134 st S le_rfl
  have hLogEqBy_225 : D + A * h * (elimInrDep_3 η m f S - elimInrDep_3 η m f 0) * Real.log 2 + S * intermediateFieldInProof_6 + intermediateFieldMvPolynomial_8 ≤ intermediateFieldMvPolynomial_5 := by
    have e1 := expBound (m := m) (f := f) hh hη hA1 (le_refl S)
    have e2 : 0 ≤ h * elimInrDep_3 η m f S * Real.log 2 :=
      mul_nonneg (mul_nonneg hh (valueNonneg_175 hη S)) differentiableOnEqExp.le
    linarith
  have hSqNonnegIdentity_3 : 0 ≤ D + A * h * (elimInrDep_3 η m f S - elimInrDep_3 η m f 0) * Real.log 2 + S * intermediateFieldInProof_6 := by
    have := mul_nonneg (mul_nonneg (mul_nonneg A.coe_nonneg hh)
      (sub_nonneg.2 (unfoldMatrixLe_4 (m := m) (f := f) hη (Nat.zero_le S)))) differentiableOnEqExp.le
    have := mul_nonneg hMatrixZModEqZMod hIntermediateFieldNonneg
    linarith
  obtain ⟨s3Impl, hEquivIdentity⟩ := stInProof (e 0) (updateInProof_15 e S) (A - 2 * (S : ℝ≥0) * θ)
    (D + A * h * (elimInrDep_3 η m f S - elimInrDep_3 η m f 0) * Real.log 2 + S * intermediateFieldInProof_6) (R + S * mvPolynomialInProof_23) (o + S * onePoint_31)
    (ε + S * intermediateFieldMvPolynomial_4) (Uc - S * sqrtBoundCard) (logBound he0 hAddLeFoldl S)
    ⟨by linarith [(hAddLeFoldl 0 (Nat.zero_le m)).1], by linarith [(hAddLeFoldl 0 (Nat.zero_le m)).2]⟩
    (tsub_le_self.trans hA1) hSqNonnegIdentity_3 hLogEqBy_225 hR (by have := mul_nonneg hMatrixZModEqZMod depInProof_136; linarith) ho
    (by have := mul_nonneg hMatrixZModEqZMod hKu; linarith) (by linarith) modularFormEta
  have hcar : Function.update (updateInProof_15 e S) 0 (e 0) = depInProof_6 e S := by
    funext j
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [depInProof_6, (show S ≠ 0 by omega).symm]
    · simp [depInProof_6, Function.update_apply, addIdentity_1248 e hS1, hj0]
  rw [← hcar]
  have hfin : D + A * h * (elimInrDep_3 η m f S - elimInrDep_3 η m f 0) * Real.log 2 + S * intermediateFieldInProof_6 + intermediateFieldMvPolynomial_8 ≤
      D + A * h * elimInrDep_3 η m f S * Real.log 2 + S * intermediateFieldInProof_6 + intermediateFieldMvPolynomial_8 := by
    have := mul_nonneg (mul_nonneg (mul_nonneg A.coe_nonneg hh) (valueNonneg_175 (m := m) (f := f) hη 0)) differentiableOnEqExp.le
    linarith
  obtain ⟨s4Impl, hSBound_4⟩ := mvPolynomialInProof_2.mono (D' := D + A * h * elimInrDep_3 η m f S * Real.log 2 + S * intermediateFieldInProof_6 + intermediateFieldMvPolynomial_8)
    (R' := R + S * mvPolynomialInProof_23 + intermediateFieldMvPolynomial_12) (o' := o + S * onePoint_31 + intermediateFieldMvPolynomial_10) (ε' := ε + S * intermediateFieldMvPolynomial_4 + intermediateFieldMvPolynomial_11) hfin le_rfl le_rfl le_rfl s3Impl
  refine ⟨s4Impl, fun δ hδ => ?_⟩
  rw [hSBound_4]
  exact hEquivIdentity _ (hsS δ hδ)

end ArtinLSeries.FilterExpCondition
