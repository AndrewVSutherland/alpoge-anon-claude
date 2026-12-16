module

public import P.ResidueBoxFamilies.ProductApproximation.Matrix
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.RampProfiles.FamZMod
public import P.ResidueBoxFamilies.OrderReduction.ExistsMatrixNeZero2
public import P.ResidueBoxFamilies.ProductApproximation.MatrixLeMul
public import P.ResidueBoxFamilies.OrderReduction.RLeCard2
public import P.ResidueBoxFamilies.ProductApproximation.DBound
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.LieSubNormalizerClsData

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

private theorem minMinLeMinRight {σ : Type} {P : σ → MatrixInProof} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0)
    (hP : ∀ α, (P α).SubringLamCondition m k₀ k₁) (α : σ) : (matrixInProof_131 θ P α).SubringLamCondition m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP α
  refine ⟨fun k a b hab => ?_, fun i k => ?_, fun i k hi => ?_, fun i k hNeInProof => ?_⟩
  · show min (P α b k) θ ≤ min (P α a k) θ
    exact min_le_min_right θ (h1 k hab)
  · show min (P α i k) θ ≤ 1
    exact (min_le_left _ _).trans (h2 i k)
  · show min (P α i k) θ = 0
    rw [h3 i k hi]
    exact min_eq_left bot_le
  · refine h4 i k fun h0 => hNeInProof ?_
    show min (P α i k) θ = 0
    rw [h0]
    exact min_eq_left bot_le

private theorem elimEqMatrix_6 {σ : Type} (P : σ → MatrixInProof) :
    matrixInProof_119 2 (Sum.elim (matrixInProof_131 (1 / 2) P) (matrixInProof_194 (1 / 2) P)) = matrixInProof_291 P := by
  funext x
  cases x <;> rfl

private theorem logIdentity_180 (k : ℕ) : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
  push_cast
  rw [Real.log_pow]

private theorem logBound_575 {k l : ℕ} (existsDenCast : k ≤ l) :
    Real.log ((2 ^ k : ℕ) : ℝ) ≤ Real.log ((2 ^ l : ℕ) : ℝ) := by
  rw [logIdentity_180, logIdentity_180]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast existsDenCast) (Real.log_nonneg (by norm_num))

private theorem powBoundInProof_1146 {T : ℝ} {a b j : ℕ} (hT : 1 ≤ T) (hTj : T ^ 10 ≤ (2 : ℝ) ^ j)
    (hab : a + j ≤ b) : ((2 ^ a : ℕ) : ℝ) * T ^ 4 ≤ ((2 ^ b : ℕ) : ℝ) := by
  push_cast
  have h4 : T ^ 4 ≤ T ^ 10 := pow_le_pow_right₀ hT (by norm_num)
  calc (2 : ℝ) ^ a * T ^ 4 ≤ 2 ^ a * 2 ^ j := mul_le_mul_of_nonneg_left (h4.trans hTj) (by positivity)
    _ = 2 ^ (a + j) := (pow_add 2 a j).symm
    _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab

theorem sqrtBound_48 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → MatrixInProof} {D R o ε S S₁ realInProof_39 : ℝ} (e j : ℕ),
    ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.e ≤ (sc.T ^ c)⁻¹ → NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).SubringLamCondition m k₀ k₁) → zc ≤ Real.log ((2 ^ (e - 2 * j) : ℕ) : ℝ) → e * Real.log 2 ≤ z → 1 ≤ z →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → FamilyOperations.ElimBoundHRData S S₁ realInProof_39 →
    2 * (Fintype.card σ : ℝ) * z ≤ S₁ → 10 ^ 5 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ →
    10 ^ 12 * (S₁ ^ 6 * Real.log S) ≤ S → R ≤ S₁ / 8 → D ≤ S / 10 ^ 11 →
    e * Real.log 2 + 60 * Real.log sc.T ≤ U →
    lo + (c + 30) * Real.log sc.T ≤ U - 30 * Real.log sc.T → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → sc.T ^ 10 ≤ (2 : ℝ) ^ j → (2 : ℝ) ^ j ≤ 2 * sc.T ^ 10 →
    2 * j ≤ e →
    ∀ s : mvPolynomialInProof_2 w sc h η P (fun _ => 2 ^ e) D R o ε,
      ∃ s' : mvPolynomialInProof_2 w sc h η (matrixInProof_291 P) (fun _ => 2 ^ (e - 2 * j)) (2 * D + 50 * S₁ ^ 6 * Real.log S)
          (2 * R + 5000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + realInProof_39) (2 * o + 70 * realInProof_39)
          (2 * ε + 4 * o₁ sc),
        s'.y = restrictImpl 1 (fun _ => 2 ^ (e - 2 * j))
          ((ResidueFamilyEstimates.famZMod_8 (1 / 2) (fun _ : σ => 2 ^ (e - j)) s.y).smul 2) ∧
        ∀ δ : ℝ, ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η P) s.y lo U δ →
          ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_291 P)) s'.y lo (U - 30 * Real.log sc.T) (2 * δ + 4 * o₁ sc) := by
  obtain ⟨c₁, hsplit⟩ := ArtinLSeries.BoxShearEstimates.rLeCard
  obtain ⟨c₂, evalEqNatDegree⟩ := existsMatrixNeZero_7
  obtain ⟨c₃, hres⟩ := ArtinLSeries.BoxShearEstimates.dBound_3
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P D R o ε S S₁ realInProof_39 e j hT hce hSup hP hzcImpl hValueEqZero_24 hz1Impl hcard hCardLeR
    hcardS hNNRealEqBy hS hR hD hU hlo hLogBound_56 cardInProof_127 hUT hTj hjT hPowEqPowLePowRight_44 s
  rw [← elimEqMatrix_6 P]
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hT2Impl : (2 : ℝ) ≤ sc.T := le_trans ((by norm_num : (2 : ℝ) ≤ 10).trans (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
  have hL : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hPowIdentity_106 : ∀ c, c ≤ max c₁ (max c₂ c₃) → sc.e ≤ (sc.T ^ c)⁻¹ := fun c hc =>
    hce.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hc))
  have hSBound_3 := hCardLeR.hPowLeS
  have hPowEqPowPos_12 := hCardLeR.hPowBound_6
  have hδ1 := hCardLeR.hLe_9
  have hδ2 := hCardLeR.hOneBound
  have hValueNonneg : 0 ≤ realInProof_39 := le_trans (by positivity) hδ1
  have hLogBound_40 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hLogEqLogNonneg_37 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have hy0 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) hLogBound_40
  have hx0 : 0 ≤ Real.sqrt (Fintype.card σ * z) * Real.log S₁ :=
    mul_nonneg (Real.sqrt_nonneg _) hLogEqLogNonneg_37
  have hcz : 0 ≤ (Fintype.card σ : ℝ) * z := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hcard2 : (Fintype.card (σ ⊕ σ) : ℝ) = 2 * Fintype.card σ := by
    rw [Fintype.card_sum]
    push_cast
    ring
  have hσ2 : 1 ≤ Fintype.card (σ ⊕ σ) := by
    rw [Fintype.card_sum]; omega
  have hloc : ∀ c' : ℕ, c' ≤ max c₁ (max c₂ c₃) →
      lo + (c' + 30) * Real.log sc.T ≤ U - 30 * Real.log sc.T := fun c' hc' => by
    have hm := mul_le_mul_of_nonneg_right
      (show (c' : ℝ) ≤ ((max c₁ (max c₂ c₃) : ℕ) : ℝ) by exact_mod_cast hc') hL
    linarith
  have hsq2 : Real.sqrt (Fintype.card (σ ⊕ σ) * z) = Real.sqrt 2 * Real.sqrt (Fintype.card σ * z) := by
    rw [hcard2, mul_assoc, Real.sqrt_mul (by norm_num)]
  have hs2Impl : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hx2 : Real.sqrt 2 * (Real.sqrt (Fintype.card σ * z) * Real.log S₁) ≤
      3 / 2 * (Real.sqrt (Fintype.card σ * z) * Real.log S₁) := mul_le_mul_of_nonneg_right hs2Impl hx0
  have hLogIdentity_294 : ∀ {k : ℕ}, k ≤ e → Real.log ((2 ^ k : ℕ) : ℝ) ≤ e * Real.log 2 := fun hk =>
    (logBound_575 hk).trans (le_of_eq (logIdentity_180 e))
  have hLogEqLogBound_3 : zc ≤ Real.log ((2 ^ (e - j) : ℕ) : ℝ) := hzcImpl.trans (logBound_575 (by omega))
  have hLogIdentity_96 : zc ≤ Real.log ((2 ^ e : ℕ) : ℝ) := hzcImpl.trans (logBound_575 (by omega))
  have hSqrt_33 : ∀ α : σ ⊕ σ,
      zc ≤ Real.log ((Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ (e - j)) α : ℕ) : ℝ) := by
    rintro (a | a)
    exacts [hLogIdentity_96, hLogEqLogBound_3]
  have hLogBound_44 : ∀ α : σ ⊕ σ,
      Real.log ((Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ (e - j)) α : ℕ) : ℝ) ≤ e * Real.log 2 := by
    rintro (a | a)
    exacts [hLogIdentity_294 le_rfl, hLogIdentity_294 (by omega)]
  have hP' : ∀ α, (Sum.elim (matrixInProof_131 (1 / 2) P) (matrixInProof_194 (1 / 2) P) α).SubringLamCondition m k₀ k₁ := by
    rintro (a | a)
    exacts [minMinLeMinRight _ hP a, tsubLeTsubRightTsubLeSelf _ hP a]
  have hκ : ∀ α i k, (2 : ℝ≥0) * Sum.elim (matrixInProof_131 (1 / 2) P) (matrixInProof_194 (1 / 2) P) α i k ≤ 1 := by
    rintro (a | a) i k
    · show 2 * min (P a i k) (1 / 2) ≤ 1
      calc (2 : ℝ≥0) * min (P a i k) (1 / 2) ≤ 2 * (1 / 2) := by gcongr; exact min_le_right _ _
        _ = 1 := by norm_num
    · show 2 * (P a i k - 1 / 2) ≤ 1
      have h1 : P a i k - 1 / 2 ≤ 1 / 2 := by
        rw [tsub_le_iff_right, add_halves]
        exact (hP a).2.1 i k
      calc (2 : ℝ≥0) * (P a i k - 1 / 2) ≤ 2 * (1 / 2) := by gcongr
        _ = 1 := by norm_num
  have hθ : (sc.T)⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    linarith
  obtain ⟨s₁, hy₁, hab₁⟩ := hsplit (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀) (k₁ := k₁)
    (lo := lo) (U := U) (zc := zc) (z := z) (P := P) (q := fun _ => 2 ^ e) (1 / 2)
    (fun _ => 2 ^ (e - j)) hT (hPowIdentity_106 c₁ (le_max_left _ _)) hSup hP (fun _ => hLogIdentity_96)
    (fun _ => (hLogIdentity_294 le_rfl).trans hValueEqZero_24) hz1Impl (by linarith) hCardLeR (by linarith) (by linarith)
    (by linarith) (fun _ => by linarith [hLogIdentity_294 (le_refl e)]) (by linarith [hloc c₁ (le_max_left _ _)]) hLogBound_56 hUT hθ
    (by norm_num) (fun _ => powBoundInProof_1146 coefficientNormInProof hTj (by omega)) (fun _ => hLogEqLogBound_3) cardInProof_127 (by linarith) s
  obtain ⟨s₂, hy₂, hab₂⟩ := evalEqNatDegree (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀) (k₁ := k₁)
    (lo := lo) (U := U - 10 * Real.log sc.T) (zc := zc) (z := z) (σ := σ ⊕ σ)
    (P := Sum.elim (matrixInProof_131 (1 / 2) P) (matrixInProof_194 (1 / 2) P))
    (q := Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ (e - j))) (2 : ℝ≥0) hT
    (hPowIdentity_106 c₂ (le_trans (le_max_left _ _) (le_max_right _ _))) (NumberFieldFinrankCondition_9.mono (by linarith) hSup) hP' hSqrt_33
    (fun α => (hLogBound_44 α).trans hValueEqZero_24) hz1Impl (by rw [hcard2]; linarith) hCardLeR (by push_cast; linarith)
    (by rw [hcard2]; linarith) (by push_cast; linarith) (fun α => by linarith [hLogBound_44 α])
    (by linarith [hloc c₂ (le_trans (le_max_left _ _) (le_max_right _ _))]) hLogBound_56 hσ2
    (by linarith) (by norm_num) (by norm_num) hκ s₁
  obtain ⟨s₃, hOneStrictBound_7, hPowEqBy_243⟩ := hres (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀) (k₁ := k₁)
    (lo := lo) (U := U - 10 * Real.log sc.T - 10 * Real.log sc.T) (zc := zc) (z := z) (σ := σ ⊕ σ)
    (P := matrixInProof_119 2 (Sum.elim (matrixInProof_131 (1 / 2) P) (matrixInProof_194 (1 / 2) P)))
    (q := Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ (e - j))) (fun _ => 2 ^ (e - 2 * j)) hT
    (hPowIdentity_106 c₃ (le_trans (le_max_right _ _) (le_max_right _ _))) (NumberFieldFinrankCondition_9.mono (by linarith) hSup)
    (fun α => by rw [elimEqMatrix_6 P]; exact matrixInProof_529 hP α) hSqrt_33 (fun α => (hLogBound_44 α).trans hValueEqZero_24) hz1Impl
    (by rw [hcard2]; linarith) hCardLeR (by push_cast; linarith) (by rw [hcard2]; linarith)
    (by push_cast; linarith) (fun α => by linarith [hLogBound_44 α])
    (by linarith [hloc c₃ (le_trans (le_max_right _ _) (le_max_right _ _))]) hLogBound_56 (by linarith)
    (by
      rintro (a | a)
      exacts [powBoundInProof_1146 coefficientNormInProof hTj (by omega), powBoundInProof_1146 coefficientNormInProof hTj (by omega)])
    (fun _ => hzcImpl) hσ2 s₂
  obtain ⟨s₄, lamInProof_117⟩ := mvPolynomialInProof_2.mono (D' := 2 * D + 50 * S₁ ^ 6 * Real.log S)
    (R' := 2 * R + 5000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + realInProof_39) (o' := 2 * o + 70 * realInProof_39)
    (ε' := 2 * ε + 4 * o₁ sc) (by push_cast; linarith) (by rw [hsq2]; push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith) s₃
  refine ⟨s₄, ?_, fun δ hδ => ?_⟩
  · rw [lamInProof_117, hOneStrictBound_7, hy₂, hy₁]
  · rw [lamInProof_117]
    exact artinLSeriesAct (by linarith) (by push_cast; linarith) (hPowEqBy_243 _ (hab₂ _ (hab₁ δ hδ)))

end ArtinLSeries.CutOutInWeightImpl.LieSubNormalizerClsData
