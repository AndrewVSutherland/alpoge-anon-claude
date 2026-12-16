module

public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RationalPointProperty.Chart
public import P.ResidueBoxProfiles.RationalPointProperty.ExistsNeZeroFam
public import P.ResidueBoxProfiles.RationalPointProperty.CoeffConditionGtCard2
public import P.ResidueBoxProfiles.RationalPointProperty.IsRatLeDist

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.BoxNeZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations
open ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

private theorem distBound_195 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (boxSum s u) (boxSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (distBound _ _ _ _).trans (add_le_add le_rfl ih)

private theorem rationalPointFam_3 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] {S δ : ℝ} (hS : 100 ≤ S) (hSBound_5 : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (ω : TotalDegreeRegularCondition)
    (hΛ : S ^ 70 ≤ ω.Λ) (hN : (Fintype.card σ : ℝ) ≤ S) {F : ∀ α, FamImpl w (Γ α)} {R D o : ℝ}
    (hRS : R ≤ S) (hDS : D ≤ S) (h : ∀ α, RationalPointInProof (F α) R D o) :
    RationalPointInProof (FamImpl.productSubmodules F) (Fintype.card σ * R + δ)
      (Fintype.card σ * D + 2 * 10 ^ 5 * Fintype.card σ * (Fintype.card σ * R + 1) * Real.log S)
      (Fintype.card σ * o + δ) := by
  intro X hX
  have singleInProof_50 : ∀ α, IsUniformLocal fun o => X o α := fun α =>
    ((iffCardSubmoduleIndep (E := fun α o => X o α)).1 hX).1 α
  have h' : ∀ α, ∃ v, IsRat w.d v R D ∧ dist v ((F α).Y fun o => X o α) ≤ o := fun α => h α _ (singleInProof_50 α)
  choose u hu hdu using h'
  obtain ⟨v, hvImpl, hRangeNotMem, -⟩ := isRatLeDist_2 w.bGt ω hS hSBound_5 hδ₁ Finset.univ
    (by rw [Finset.card_univ]; exact hN) (u := u) (R := fun _ => R) (B := fun _ => D)
    (fun i _ => hu i) (fun _ _ => hRS) (fun _ _ => hDS) hΛ
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hvImpl hRangeNotMem
  refine ⟨v, hvImpl, ?_⟩
  have hsum : dist (boxSum Finset.univ u) (boxSum Finset.univ fun α => (F α).Y fun o => X o α) ≤
      Fintype.card σ * o := by
    refine (distBound_195 _ _ _).trans ?_
    calc ∑ α, dist (u α) ((F α).Y fun o => X o α) ≤ ∑ _α : σ, o := Finset.sum_le_sum fun α _ => hdu α
      _ = Fintype.card σ * o := by simp
  have htriImpl := dist_triangle v (boxSum Finset.univ u) (boxSum Finset.univ fun α => (F α).Y fun o => X o α)
  show dist v (boxSum Finset.univ fun α => (F α).Y fun o => X o α) ≤ Fintype.card σ * o + δ
  linarith

theorem existsNeZeroLog_8 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {h η β : ℝ} {r : ℕ}
    {k₀ : ℤ} {Θ z lo U envInProof US zc : ℝ} {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {st : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 → Real.log Q ≤ US →
    Real.log Q' ≤ US → ∀ J : ∀ α, w.AtTopMeasureCondition sc Q (st α), ∀ i : Fin 3,
    CoeffCondition_3 (setoidInProof (β := β) (some (onePointZMod_3 i)) Q' (valuationSubringInProof_9 (β := β) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
      (sc.G ^ 2) (ResidueFamilyEstimates.oneInProof sc 6) := by
  obtain ⟨C, hC0Impl, hC⟩ := existsNeZeroFam
  refine ⟨3000 + ⌈C⌉₊, ?_⟩
  intro w sc Φ _ _ h η β r k₀ Θ z lo U envInProof US zc Q Q' _ _ st hquotInProof_2 isLtInProof_6 hQ hQ' J i
  have env := isLtInProof_6.env
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hIndepGt : sc.T ≤ sc.G := sc.maxBound
  have filterInProof_54 := hquotInProof_2.hValuePos
  have hValuationIdentity_6 := hquotInProof_2.hLe_12
  have hValueNonneg_67 : (20 : ℝ) ≤ Θ := by
    have : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ filterInProof_54]; linarith
    linarith [isLtInProof_6.hLe_21]
  have hPowBound_3 : Θ ≤ sc.T := by
    have h1 : Θ ≤ Θ ^ (3000 + ⌈C⌉₊) := le_self_pow₀ (by linarith) (by omega)
    linarith [env.hPowBound_10]
  have hPc : (10 : ℝ) ^ 18 * (C + 1) * sc.T ^ 5 ≤ sc.T ^ (3000 + ⌈C⌉₊) := by
    have hN1 : C + 1 ≤ (100 : ℝ) ^ ⌈C⌉₊ := by
      have h1 : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
      have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 99 by norm_num) ⌈C⌉₊
      norm_num at h2
      linarith
    have hmarkedImpl : (100 : ℝ) ^ (9 + ⌈C⌉₊) ≤ sc.T ^ (2995 + ⌈C⌉₊) :=
      (pow_le_pow_right₀ (by norm_num) (by omega)).trans (pow_le_pow_left₀ (by norm_num) hTBound_2 _)
    have h9Impl : (100 : ℝ) ^ (9 + ⌈C⌉₊) = 10 ^ 18 * 100 ^ ⌈C⌉₊ := by rw [pow_add]; norm_num
    have hsplit : sc.T ^ (3000 + ⌈C⌉₊) = sc.T ^ 5 * sc.T ^ (2995 + ⌈C⌉₊) := by
      rw [← pow_add]; congr 1; omega
    have coefficientNormInProof_3 : (0 : ℝ) ≤ sc.T ^ 5 := by positivity
    rw [hsplit]
    have : (10 : ℝ) ^ 18 * (C + 1) ≤ sc.T ^ (2995 + ⌈C⌉₊) := by linarith only [hmarkedImpl, h9Impl, hN1]
    have h' := mul_le_mul_of_nonneg_left this coefficientNormInProof_3
    linarith only [h']
  have hP1 : (1 : ℝ) ≤ sc.T ^ (3000 + ⌈C⌉₊) := one_le_pow₀ coefficientNormInProof
  have hh1Impl : 1 ≤ h := le_trans hP1 env.maxBound
  have errInProof_16 : sc.T ^ (3000 + ⌈C⌉₊) ≤ sc.G :=
    (pow_le_pow_left₀ hT0Impl.le (le_mul_of_one_le_left hT0Impl.le hh1Impl) _).trans env.hPowBound_5
  have hG1Impl : (1 : ℝ) ≤ sc.G := by linarith
  have hG0Impl : (0 : ℝ) < sc.G := by linarith
  have hcomapImpl : (0 : ℝ) ≤ C := hC0Impl.le
  have coefficientNormInProof_3 : (1 : ℝ) ≤ sc.T ^ 5 := one_le_pow₀ coefficientNormInProof
  have hPowEqMulPow : (10 : ℝ) ^ 18 ≤ sc.G := by
    have : 1 ≤ (C + 1) * sc.T ^ 5 := one_le_mul_of_one_le_of_one_le (by linarith) coefficientNormInProof_3
    linarith only [this, hPc, errInProof_16]
  have hPowEqPowLePowRight_4 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hMulLeT : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T := by
    have h1 : Fintype.card (Φ × Fin (r + 1)) ≤ Fintype.card (SubringOrderExponentTestData Φ β r) := by
      simp only [SubringOrderExponentTestData, Fintype.card_prod, Fintype.card_fin]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have h2 : ((Fintype.card (Φ × Fin (r + 1)) : ℕ) : ℝ) ≤ (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) := by
      exact_mod_cast h1
    linarith [env.hCardLePow]
  have hm0 : (0 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := Nat.cast_nonneg _
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hquotInProof_2.hOneLeR
  have hAddNeZero : 2 * (r : ℝ) ≤ artinLSeriesCutOutInWeight β r := by
    have h1 : 60 * (r : ℝ) / β ≤ (artinLSeriesCutOutInWeight β r : ℝ) := by unfold artinLSeriesCutOutInWeight; exact Nat.le_ceil _
    have h2 : 60 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ filterInProof_54]; nlinarith
    linarith
  have hρ : (artinLSeriesCutOutInWeight_2 β r : ℝ) = artinLSeriesCutOutInWeight β r + 2 * r := by simp [artinLSeriesCutOutInWeight_2]
  have algebraMapInProof_148 : (1 : ℝ) ≤ artinLSeriesCutOutInWeight_2 β r := by rw [hρ]; linarith
  have realInProof_71 : (artinLSeriesCutOutInWeight_2 β r : ℝ) ≤ 2 * sc.T := by rw [hρ]; linarith [isLtInProof_6.realInProof_8]
  have hAddEqReal : (artinLSeriesCutOutInWeight β r : ℝ) + 1 ≤ 2 * sc.T := by linarith [isLtInProof_6.realInProof_8]
  have hMaxEqMaxLt : (1 : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) + 1 := by linarith [(Nat.cast_nonneg (artinLSeriesCutOutInWeight β r) : (0 : ℝ) ≤ _)]
  have hz1Impl : (1 : ℝ) ≤ max US 1 := le_max_right _ _
  have hQz : Real.log Q ≤ max US 1 := hQ.trans (le_max_left _ _)
  have hzT : max US 1 ≤ sc.T := max_le (isLtInProof_6.hUSLePow.trans hPowEqPowLePowRight_4) coefficientNormInProof
  have hG2Impl : sc.G ≤ sc.G ^ 2 := le_self_pow₀ hG1Impl (by norm_num)
  have hPowEqLeSelfPow_18 : sc.G ≤ sc.G ^ 16 := le_self_pow₀ hG1Impl (by norm_num)
  have hCardLePow_2 : sc.G ^ (3000 + ⌈C⌉₊) ≤ sc.ω.Λ := env.hPowBound_16
  have hCardLeR : ElimBoundHRData (sc.G ^ 16) (sc.G ^ 2) (sc.G ^ 2)⁻¹ :=
    { hPowLeS := by linarith
      hPowBound_6 := by  linarith only [hPowEqMulPow, hG2Impl]
      hSBound := pow_le_pow_right₀ hG1Impl (by norm_num)
      hPowLeS_2 := le_of_eq (by rw [← pow_mul])
      hLe_9 := by rw [one_div]
      hOneBound := inv_le_one_of_one_le₀ (one_le_pow₀ hG1Impl)
      elimBound := ⟨sc.ω, by
        rw [← pow_mul]
        exact (pow_le_pow_right₀ hG1Impl (by omega)).trans hCardLePow_2⟩ }
  have hJImpl : ∀ α, RationalPointInProof ((J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) sc.G sc.G sc.e := fun α X hX => (J α).approx X hX
  have hpi := rationalPointFam_3 (S := sc.G ^ 16) (δ := (sc.G ^ 2)⁻¹) (by linarith)
    (by rw [one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hG1Impl (by norm_num)))
    hCardLeR.hOneBound sc.ω (by rw [← pow_mul]; exact (pow_le_pow_right₀ hG1Impl (by omega)).trans hCardLePow_2)
    (by linarith) hPowEqLeSelfPow_18 hPowEqLeSelfPow_18 hJImpl
  have hL1Impl : Real.log (sc.G ^ 2) ≤ 2 * sc.G := by
    rw [Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos hG0Impl]
  have hLogEqLogNonneg_39 : 0 ≤ Real.log (sc.G ^ 2) := Real.log_nonneg (one_le_pow₀ hG1Impl)
  have hLogEqLogPos_5 : Real.log (sc.G ^ 16) ≤ 16 * sc.G := by
    rw [Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos hG0Impl]
  have hLogEqLogNonneg_119 : 0 ≤ Real.log (sc.G ^ 16) := Real.log_nonneg (one_le_pow₀ hG1Impl)
  have hsq : Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * max US 1 + 1) ≤ 2 * sc.T := by
    have h1 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) * max US 1 ≤ sc.T ^ 2 := by
      rw [pow_two]; exact mul_le_mul hMulLeT hzT (by linarith) hT0Impl.le
    have h2 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) * max US 1 + 1 ≤ (2 * sc.T) ^ 2 := by
      nlinarith only [h1, coefficientNormInProof]
    calc Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * max US 1 + 1) ≤ Real.sqrt ((2 * sc.T) ^ 2) :=
          Real.sqrt_le_sqrt h2
      _ = 2 * sc.T := Real.sqrt_sq (by linarith)
  have hSqrtEqSqrtNonneg : 0 ≤ Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * max US 1 + 1) := Real.sqrt_nonneg _
  have hsr : Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) ≤ (artinLSeriesCutOutInWeight β r : ℝ) + 1 := by
    have h1 : (artinLSeriesCutOutInWeight β r : ℝ) + 1 ≤ ((artinLSeriesCutOutInWeight β r : ℝ) + 1) ^ 2 := by nlinarith only [hMaxEqMaxLt]
    calc Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) ≤ Real.sqrt (((artinLSeriesCutOutInWeight β r : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt h1
      _ = (artinLSeriesCutOutInWeight β r : ℝ) + 1 := Real.sqrt_sq (by linarith)
  have hSqrtEqSqrtNonneg_5 : 0 ≤ Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) := Real.sqrt_nonneg _
  have hValueNonneg : (0 : ℝ) ≤ (sc.G ^ 2)⁻¹ := by positivity
  have hδ1 : (sc.G ^ 2)⁻¹ ≤ 1 := hCardLeR.hOneBound
  set m : ℝ := (Fintype.card (Φ × Fin (r + 1)) : ℝ) with hm
  set δ : ℝ := (sc.G ^ 2)⁻¹ with hδ
  have hPowEqLeSelfPow_22 : 2 ≤ sc.T * sc.G := by nlinarith only [hTBound_2, hG1Impl]
  have hPowIdentity_335 : sc.T * sc.G ≤ sc.T ^ 2 * sc.G ^ 2 := by nlinarith only [hPowEqLeSelfPow_22]
  have hPowEqMulNonneg_17 : 0 ≤ C * sc.T ^ 5 := mul_nonneg hcomapImpl (by positivity)
  have hinImpl : m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2) ≤ 6 * sc.T * sc.G := by
    have h1 : m * sc.G ≤ sc.T * sc.G := mul_le_mul_of_nonneg_right hMulLeT hG0Impl.le
    have h2 : Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2) ≤ (2 * sc.T) * (2 * sc.G) :=
      mul_le_mul hsq hL1Impl hLogEqLogNonneg_39 (by linarith)
    linarith only [h1, h2, hδ1, hPowEqLeSelfPow_22]
  have hLogEqAddNonneg : 0 ≤ m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2) := by positivity
  have expInProof_148 : 24 * C * sc.T ^ 3 ≤ sc.G := by
    have : sc.T ^ 3 ≤ sc.T ^ 5 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
    linarith only [hPc, errInProof_16, mul_le_mul_of_nonneg_left this hcomapImpl, hPowEqMulNonneg_17, coefficientNormInProof_3]
  have sqrtInProof_24 : C * artinLSeriesCutOutInWeight_2 β r * (m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2)) *
      (artinLSeriesCutOutInWeight β r + 1) ≤ sc.G ^ 2 := by
    calc C * artinLSeriesCutOutInWeight_2 β r * (m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2)) * (artinLSeriesCutOutInWeight β r + 1)
        ≤ C * (2 * sc.T) * (6 * sc.T * sc.G) * (2 * sc.T) := by gcongr
      _ = (24 * C * sc.T ^ 3) * sc.G := by ring
      _ ≤ sc.G * sc.G := by gcongr
      _ = sc.G ^ 2 := by ring
  have hRootInProof_5 : (artinLSeriesCutOutInWeight_2 β r : ℝ) * (artinLSeriesCutOutInWeight β r + 1) ^ 2 *
      (m * sc.G + 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16)) ≤ sc.G ^ 16 / 10 ^ 10 := by
    have hD : m * sc.G + 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16) ≤
        65 * 10 ^ 5 * sc.T ^ 2 * sc.G ^ 2 := by
      have h1 : m * sc.G ≤ sc.T * sc.G := mul_le_mul_of_nonneg_right hMulLeT hG0Impl.le
      have h2 : m * sc.G + 1 ≤ 2 * sc.T * sc.G := by linarith only [h1, hPowEqLeSelfPow_22]
      have h3 : 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16) ≤
          2 * 10 ^ 5 * sc.T * (2 * sc.T * sc.G) * (16 * sc.G) := by gcongr
      have h4 : 0 ≤ sc.T ^ 2 * sc.G ^ 2 := by positivity
      linarith only [h1, h3, hPowIdentity_335, h4]
    have hD0 : 0 ≤ m * sc.G + 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16) := by positivity
    have hGammaEqGammaPosOfPos : sc.G ≤ sc.G ^ 14 := le_self_pow₀ hG1Impl (by norm_num)
    calc (artinLSeriesCutOutInWeight_2 β r : ℝ) * (artinLSeriesCutOutInWeight β r + 1) ^ 2 * (m * sc.G + 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16))
        ≤ (2 * sc.T) * (2 * sc.T) ^ 2 * (65 * 10 ^ 5 * sc.T ^ 2 * sc.G ^ 2) := by gcongr
      _ = (52 * 10 ^ 6 * sc.T ^ 5) * sc.G ^ 2 := by ring
      _ ≤ (sc.G ^ 14 / 10 ^ 10) * sc.G ^ 2 := by
          gcongr
          rw [le_div_iff₀ (by norm_num)]
          linarith only [hPc, errInProof_16, hGammaEqGammaPosOfPos, hPowEqMulNonneg_17, coefficientNormInProof_3]
      _ = sc.G ^ 16 / 10 ^ 10 := by ring
  have hValueNeZero_21 := hC (q := Q) (q' := Q') (y := FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (S₁ := sc.G ^ 2)
    (z := max US 1) hquotInProof_2 hCardLeR hpi hQz hz1Impl sqrtInProof_24 hRootInProof_5 i
  have realInProof_64 : C * (Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (m * sc.e + δ) + δ) ≤ ResidueFamilyEstimates.oneInProof sc 6 := by
    set P : ℝ := sc.T ^ (3000 + ⌈C⌉₊) with hP
    have hP0 : 0 < P := by linarith
    have he : sc.e ≤ P⁻¹ := env.addLeLog
    have he0 : 0 ≤ sc.e := sc.valuePos.le
    have hUnivIdentity_18 : 0 ≤ P⁻¹ := by positivity
    have logHeightInProof_11 : P * P⁻¹ = 1 := mul_inv_cancel₀ hP0.ne'
    have hInvAntiIdentity : δ ≤ P⁻¹ := inv_anti₀ hP0 (errInProof_16.trans hG2Impl)
    have h1 : m * sc.e ≤ sc.T * P⁻¹ := mul_le_mul hMulLeT he he0 hT0Impl.le
    have h2 : Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (m * sc.e + δ) ≤ (2 * sc.T) * (2 * sc.T * P⁻¹) := by
      apply mul_le_mul (hsr.trans hAddEqReal)
        (by linarith only [h1, hInvAntiIdentity, le_mul_of_one_le_left hUnivIdentity_18 coefficientNormInProof]) (by positivity) (by linarith)
    have h3 : C * (Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (m * sc.e + δ) + δ) ≤ 5 * C * sc.T ^ 2 * P⁻¹ := by
      have hT2Impl : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ coefficientNormInProof
      have : Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (m * sc.e + δ) + δ ≤ 5 * sc.T ^ 2 * P⁻¹ := by
        linarith only [h2, hInvAntiIdentity, le_mul_of_one_le_left hUnivIdentity_18 hT2Impl]
      have h' := mul_le_mul_of_nonneg_left this hcomapImpl
      linarith only [h']
    have h4 : 5 * C * sc.T ^ 2 * P⁻¹ ≤ 1 / sc.T := by
      rw [le_div_iff₀ hT0Impl]
      have h5 : 5 * C * sc.T ^ 3 ≤ P := by
        have : sc.T ^ 3 ≤ sc.T ^ 5 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
        linarith only [hPc, mul_le_mul_of_nonneg_left this hcomapImpl, hPowEqMulNonneg_17, coefficientNormInProof_3]
      linarith only [mul_le_mul_of_nonneg_right h5 hUnivIdentity_18, logHeightInProof_11]
    have h6Impl : 1 / sc.T ≤ ResidueFamilyEstimates.oneInProof sc 6 := by
      unfold ResidueFamilyEstimates.oneInProof
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    linarith
  have hR' : C * (m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2)) * (artinLSeriesCutOutInWeight β r + 1) ≤
      sc.G ^ 2 := by
    refine le_trans ?_ sqrtInProof_24
    have : 0 ≤ C * (m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2)) * (artinLSeriesCutOutInWeight β r + 1) := by
      positivity
    linarith only [mul_le_mul_of_nonneg_left algebraMapInProof_148 this]
  exact ArtinLSeries.BoxShearEstimates.coeffCondition_7 (rationalPoint hValueNeZero_21 hR' le_rfl realInProof_64)

end ArtinLSeries.CutOutInWeightImpl.BoxNeZeroTheory
