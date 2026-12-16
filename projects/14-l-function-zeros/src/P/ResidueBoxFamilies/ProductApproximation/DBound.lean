module

public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.RationalPointProperty.RestrictGtCard
public import P.ResidueBoxFamilies.RationalPointProperty.RestrictLog
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

private theorem logBound_245 {S₁ : ℝ} (h : 10 ^ 9 ≤ S₁) : 3 ≤ Real.log S₁ := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have : Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he 3
  rw [h3]; linarith

private theorem logBound_223 : Real.log 31622 ≤ 10.4 := by
  have h1 : Real.log 31622 ≤ Real.log (2 ^ 15) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1; linarith [Real.log_two_lt_d9]

private theorem logBound_123 {x S₁ realInProof_39 : ℝ} (hx : 1 ≤ x) (hxS : x ≤ S₁) (hS₁ : 10 ^ 9 ≤ S₁)
    (hδ : 1 / S₁ ≤ realInProof_39) :
    20 * √x * (1 + Real.log (√x / realInProof_39)) + 2 ≤ 100 * √x * Real.log S₁ ∧
      100 * √x * Real.log S₁ ≤ S₁ / 2 := by
  have hS0 : 0 < S₁ := by linarith
  have hValueNonneg : 0 < realInProof_39 := lt_of_lt_of_le (by positivity) hδ
  have hL3 : 3 ≤ Real.log S₁ := logBound_245 hS₁
  set L := Real.log S₁ with hL
  set t := √x with ht
  have ht1Impl : 1 ≤ t := by rw [ht, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx
  have ht0Impl : 0 < t := by linarith
  have htu : t ≤ √S₁ := Real.sqrt_le_sqrt hxS
  have hLogIdentity_19 : Real.log t ≤ L / 2 := by
    calc Real.log t ≤ Real.log √S₁ := Real.log_le_log ht0Impl htu
      _ = L / 2 := by rw [Real.log_sqrt hS0.le]
  have hinv : 1 / realInProof_39 ≤ S₁ := by
    rw [div_le_iff₀ hValueNonneg]; rw [div_le_iff₀ hS0] at hδ; linarith
  have hB : 1 + Real.log (t / realInProof_39) ≤ 1 + 1.5 * L := by
    have h1 : t / realInProof_39 ≤ t * S₁ := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv ht0Impl.le
    have h2 : Real.log (t / realInProof_39) ≤ Real.log (t * S₁) := Real.log_le_log (by positivity) h1
    rw [Real.log_mul ht0Impl.ne' hS0.ne'] at h2
    linarith
  refine ⟨?_, ?_⟩
  · have e1 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 20 * t)
    have : 0 ≤ t * (L - 3) := mul_nonneg ht0Impl.le (by linarith)
    nlinarith
  · set u := √S₁ with hu'
    have hu : u ^ 2 = S₁ := Real.sq_sqrt hS0.le
    have hu0 : 31622 ≤ u := by
      rw [hu']
      calc (31622 : ℝ) = √(31622 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √S₁ := Real.sqrt_le_sqrt (by linarith)
    have hValueNonneg_33 : L = 2 * Real.log u := by
      rw [hL, hu', Real.log_sqrt hS0.le]; ring
    have logNumberField_4 : Real.log u ≤ 10.4 + u / 31622 := by
      have h1 : Real.log u = Real.log 31622 + Real.log (u / 31622) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 31622)
      have h3 := logBound_223
      linarith
    have hL0Impl : 0 ≤ L := by linarith
    have e1 : 100 * t * L ≤ 100 * u * L := by
      have := mul_le_mul_of_nonneg_right htu hL0Impl
      nlinarith
    have e2 : 100 * u * L ≤ 200 * u * (10.4 + u / 31622) := by
      rw [hValueNonneg_33]; have := mul_le_mul_of_nonneg_left logNumberField_4 (by positivity : (0 : ℝ) ≤ 200 * u)
      nlinarith
    have e3Impl : 200 * u * (10.4 + u / 31622) ≤ u ^ 2 / 2 := by
      have : 0 ≤ u * (u - 31622) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    rw [← hu]; linarith

private theorem unfoldRpowLeRpowOfExponentLeLe_2 {sc : UltrafilterTendstoAtTopRepData} (hT : 1 ≤ sc.T) {k : ℕ} (hk : k ≤ 5) : ResidueFamilyEstimates.oneInProof sc k ≤ o₁ sc := by
  unfold o₁ ResidueFamilyEstimates.oneInProof
  apply Real.rpow_le_rpow_of_exponent_le hT
  have : ((1 : ℝ) / 3) ^ 5 ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  linarith

theorem dBound_3 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → MatrixInProof} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ realInProof_39 : ℝ}
    (q' : σ → ℕ) [∀ α, NeZero (q' α)],
    ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.e ≤ (sc.T ^ c)⁻¹ → NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).SubringLamCondition m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → FamilyOperations.ElimBoundHRData S S₁ realInProof_39 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) → (∀ α, zc ≤ Real.log (q' α)) → 1 ≤ Fintype.card σ →
    ∀ s : mvPolynomialInProof_2 w sc h η P q D R o ε,
      ∃ s' : mvPolynomialInProof_2 w sc h η P q' (D + 2 * S₁ ^ 6 * Real.log S) (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
          (o + 5 * realInProof_39) (ε + o₁ sc),
        s'.y = restrictImpl 1 q' s.y ∧ ∀ δ : ℝ, ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η P) s.y lo U δ →
          ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (P)) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ realInProof_39 q' _ hT _ hS hP hzcImpl hz hz1Impl hcz hr hR
    hMulBound_46 hD hLogLeU hlo _ hNormLeExp hqqImpl hZModEqSpan hcard0 s
  have coefficientNormInProof : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hT0Impl : 0 < sc.T := by linarith
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hcard1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hcard0
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) hz1Impl) hcz
  have hq1Impl : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast NeZero.one_le
  have hOneLeIffNeZeroIdentity_2 : ∀ α, (1 : ℝ) ≤ q' α := fun α => by exact_mod_cast NeZero.one_le
  have logInProof_150 : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [hLogLeU α]
  have realInProof_54 : ∀ α, (q' α : ℝ) ≤ q α := fun α => by
    have h4 : 1 ≤ sc.T ^ 4 := one_le_pow₀ coefficientNormInProof
    have := hqqImpl α
    nlinarith [hOneLeIffNeZeroIdentity_2 α]
  have hLogEqLogNatCastNonneg_5 : ∀ α, Real.log (q' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (by linarith [hOneLeIffNeZeroIdentity_2 α]) (realInProof_54 α)).trans (logInProof_150 α)
  choose ζ' hζ' using fun α => (hS (P α) (hP α)).2 (q' α) (hZModEqSpan α) (hLogEqLogNatCastNonneg_5 α)
  obtain ⟨M, hM⟩ : ∃ M : σ → ℝ, ∀ α, M α = max lo (Real.log (q α) + 10 * Real.log sc.T) :=
    ⟨_, fun _ => rfl⟩
  have hM0Impl : ∀ α, 0 ≤ M α := fun α => by
    rw [hM]; exact le_max_of_le_right (add_nonneg (Real.log_nonneg (hq1Impl α)) (by linarith))
  have hMU : ∀ α, M α + 1 ≤ U + 30 * Real.log sc.T := fun α => by
    have hLogEqBy_37 : 1 ≤ Real.log sc.T := by
      rw [Real.le_log_iff_exp_le hT0Impl]
      have := Real.exp_one_lt_d9
      have h10Impl : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
      have hZeroLeIdentity_2 : (10 : ℝ) ≤ sc.T := h10Impl.trans hT.1
      linarith
    rw [hM]
    rcases le_total lo (Real.log (q α) + 10 * Real.log sc.T) with hle | hle
    · rw [max_eq_right hle]; linarith [hLogLeU α]
    · rw [max_eq_left hle]; push_cast at hlo; linarith
  obtain ⟨matrixInProof_56, hQf⟩ : ∃ matrixInProof_56 : σ → ℕ, ∀ α, matrixInProof_56 α = ⌈Real.exp (M α)⌉₊ := ⟨_, fun _ => rfl⟩
  have hQPos : ∀ α, 0 < matrixInProof_56 α := fun α => by rw [hQf]; exact Nat.ceil_pos.mpr (Real.exp_pos _)
  have : ∀ α, NeZero (matrixInProof_56 α) := fun α => ⟨(hQPos α).ne'⟩
  have hExpEqLeCeil_5 : ∀ α, Real.exp (M α) ≤ matrixInProof_56 α := fun α => by rw [hQf]; exact Nat.le_ceil _
  have hLogIdentity_121 : ∀ α, M α ≤ Real.log (matrixInProof_56 α) := fun α => by
    rw [Real.le_log_iff_exp_le (by exact_mod_cast hQPos α)]; exact hExpEqLeCeil_5 α
  have hLogIdentity_141 : ∀ α, Real.log (matrixInProof_56 α) ≤ M α + 1 := fun α => by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast hQPos α), Real.exp_add]
    have h1 : 1 ≤ Real.exp (M α) := Real.one_le_exp (hM0Impl α)
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have h3 : ((matrixInProof_56 α : ℕ) : ℝ) < Real.exp (M α) + 1 := by
      rw [hQf]; exact Nat.ceil_lt_add_one (Real.exp_pos _).le
    nlinarith
  have hExpBound_10 : Real.exp (10 * Real.log sc.T) = sc.T ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hT0Impl]
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ matrixInProof_56 α := fun α => by
    calc (q α : ℝ) * sc.T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log sc.T) := by
          rw [Real.exp_add, Real.exp_log (by linarith [hq1Impl α]), hExpBound_10]
      _ ≤ Real.exp (M α) := Real.exp_le_exp.mpr (by rw [hM]; exact le_max_right _ _)
      _ ≤ matrixInProof_56 α := hExpEqLeCeil_5 α
  have hPosOfNeZeroIdentity : ∀ α, lo ≤ Real.log (matrixInProof_56 α) := fun α =>
    le_trans (by rw [hM]; exact le_max_left _ _) (hLogIdentity_121 α)
  have hLogIdentity_16 : ∀ α, Real.log (matrixInProof_56 α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [hLogIdentity_141 α, hMU α]
  have J : ∀ α, w.AtTopMeasureCondition sc (matrixInProof_56 α) ((P α).of_applyInProof h η) := fun α =>
    ((hS (P α) (hP α)).1 (matrixInProof_56 α) (hPosOfNeZeroIdentity α) (hLogIdentity_16 α)).some
  have hcell := ResidueFamilyEstimates.restrictGtCard_2 (a := fun α => (P α).of_applyInProof h η) (Q := matrixInProof_56) hqqImpl hQ
    (fun α => (hLogIdentity_16 α).trans hNormLeExp) hT hcard J s.good hζ'
  have hMulNonnegIdentity : 0 < S₁ := by linarith [hr.hPowBound_6]
  have hAevalEqMapMul : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
  obtain ⟨hb1, hb2⟩ := logBound_123 hAevalEqMapMul hMulBound_46 hr.hPowBound_6 hr.hLe_9
  set s0 := √((Fintype.card σ : ℝ) * z) with hs0
  have hSubNeSubNeZero : 1 ≤ s0 := by rw [hs0, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hAevalEqMapMul
  have hByIdentity_86 : s0 ≤ S₁ := by
    rw [hs0]
    calc √((Fintype.card σ : ℝ) * z) ≤ √(S₁ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hr.hPowBound_6])
      _ = S₁ := Real.sqrt_sq hMulNonnegIdentity.le
  have hH : Real.log (∏ α, (q α : ℝ)) ≤ s0 ^ 2 := by
    rw [hs0, Real.sq_sqrt (by positivity), Real.log_prod (fun α _ => by linarith [hq1Impl α])]
    calc ∑ α, Real.log (q α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hz α
      _ = (Fintype.card σ : ℝ) * z := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hS0 : 0 ≤ S := by linarith [hr.hPowLeS]
  have hD' : D ≤ S / 10 ^ 9 := hD.trans (div_le_div_of_nonneg_left hS0 (by norm_num) (by norm_num))
  have logHeightLeNum := FamilyOperations.rationalPointRestrict hr 1 (by push_cast; linarith [hr.hPowBound_6]) q' hSubNeSubNeZero hByIdentity_86 hH
    (by linarith) (by push_cast; linarith) hD' s.rat
  refine ⟨⟨ζ', hζ', restrictImpl 1 q' s.y, ?_, ?_⟩, rfl, ?_⟩
  · refine FamilyOperations.rationalPoint logHeightLeNum (by push_cast; linarith) le_rfl (by push_cast; linarith)
  · intro X hX
    have a1 := CondSuccCondition.restrictImpl 1 q' s.isOpenMemTarget X hX
    have a2 := hcell X hX
    have he : ResidueFamilyEstimates.oneInProof sc 2 ≤ o₁ sc := unfoldRpowLeRpowOfExponentLeLe_2 coefficientNormInProof (by norm_num)
    have e3Impl := mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg (Fintype.card σ : ℝ))
    calc dist ((restrictImpl 1 q' s.y).Y X) ((FamImpl.productSubmodules fun α => (ζ' α).toFamImpl).Y X)
        ≤ dist ((restrictImpl 1 q' s.y).Y X) ((restrictImpl 1 q' (FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl)).Y X) +
          dist ((restrictImpl 1 q' (FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl)).Y X)
            ((FamImpl.productSubmodules fun α => (ζ' α).toFamImpl).Y X) := dist_triangle _ _ _
      _ ≤ (ε + o₁ sc) * √(Fintype.card σ) := by linarith
  · intro δ hab
    have hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
        (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
        ∀ α, Nonempty (w.AtTopMeasureCondition sc (Q α) (ofApply h η P α)) := fun Q _ _ negYInProof α =>
      (hS (P α) (hP α)).1 (Q α) (negYInProof α).1 (negYInProof α).2
    have := ResidueFamilyEstimates.restrictLog hT hcard hNormLeExp hqqImpl hLogLeU s.y hex hab
    exact artinLSeriesAct le_rfl (by linarith [unfoldRpowLeRpowOfExponentLeLe_2 (sc := sc) coefficientNormInProof (k := 2) (by norm_num)]) this

end ArtinLSeries.BoxShearEstimates
