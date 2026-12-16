module
public import P.BoxTileEstimates.ShearedBoxEstimates.FamBox
public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.ResidueBoxFamilies.RampProfiles.FamLeCard

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.IntegralIccEqIntegralIocSetTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates ArtinLSeries.BoxTileEstimates.BoxNeZeroTheory

theorem coneLeMul {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition m a) (h1 : ∀ j μ, a j μ ≤ 1) {lo hi : ℝ}
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hs : ∀ j μ, a j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) :
    rangeIoi n a a ≤ m * Real.log (hi / lo) := by
  have hL : 0 ≤ Real.log (hi / lo) := Real.log_nonneg (by rw [le_div_iff₀ hlo]; linarith)
  have key : ∀ j, ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ ≤ Real.log (hi / lo) := by
    intro j
    have hg : Integrable ((Set.Icc lo hi).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
      refine (IntegrableOn.integrable_indicator ?_ measurableSet_Icc).restrict
      exact (continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc lo hi) =>
        (ne_of_gt (lt_of_lt_of_le hlo hμ.1))).integrableOn_Icc
    calc ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc lo hi).indicator (fun μ => μ⁻¹) μ := by
          refine integral_mono_of_nonneg ?_ hg ?_
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            exact div_nonneg (mul_nonneg (a j μ).2 (a j μ).2) (le_of_lt hμ)
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            by_cases h : a j μ = 0
            · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
              exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_trans hlo.le hx.1)) μ
            · dsimp only
              rw [Set.indicator_of_mem (show μ ∈ Set.Icc lo hi from hs j μ h)]
              have hμ0 : (0 : ℝ) < μ := hμ
              have ha1Impl : (a j μ : ℝ) ≤ 1 := by exact_mod_cast h1 j μ
              rw [div_eq_mul_inv]
              calc (a j μ : ℝ) * a j μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by
                    gcongr
                _ = μ⁻¹ := by ring
      _ = Real.log (hi / lo) := by
          rw [setIntegral_indicator measurableSet_Icc,
            show Set.Ioi (0 : ℝ) ∩ Set.Icc lo hi = Set.Icc lo hi from
              Set.inter_eq_right.mpr fun μ hμ => lt_of_lt_of_le hlo hμ.1, integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le hlh, integral_inv_of_pos hlo (lt_of_lt_of_le hlo hlh)]
  have zero : ∀ j, m ≤ j → ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ = 0 := by
    intro j hj
    simp [ha.2.2.2 j hj]
  unfold rangeIoi
  rcases le_or_gt n m with hnm | hmn
  · calc ∑ j ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ
        ≤ ∑ _j ∈ Finset.range n, Real.log (hi / lo) := Finset.sum_le_sum fun j _ => key j
      _ = n * Real.log (hi / lo) := by simp
      _ ≤ m * Real.log (hi / lo) := mul_le_mul_of_nonneg_right (by exact_mod_cast hnm) hL
  · rw [← Finset.sum_subset (Finset.range_mono hmn.le) fun j _ hj => zero j (by simpa using hj)]
    calc ∑ j ∈ Finset.range m, ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ
        ≤ ∑ _j ∈ Finset.range m, Real.log (hi / lo) := Finset.sum_le_sum fun j _ => key j
      _ = m * Real.log (hi / lo) := by simp

theorem famLeCard_5 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} {m : ℕ} {lo hi : ℝ} (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α))
    (hst : ∀ α, MeasurableCondition m (st α)) (h1 : ∀ α j μ, st α j μ ≤ 1)
    (hs : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hhi : hi ≤ 19 / 10 * lo) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (he : 100 * sc.e * sc.T ≤ 1) (V : MixedSampleSpace → Box Q) (hV : IsUniformLocal V) :
    radius ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y V) ^ 2 ≤ Fintype.card σ * ((m : ℝ) + 1) := by
  have hBc := (iffCardSubmoduleIndep (E := fun α ω => V ω α)).1 hV
  have prodApply : ∀ α, (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => V o α) ∈ submoduleMatrix_14 w.A (fun o => V o α) :=
    fun α => ⟨(J α).toNeZeroSubmoduleZModDigitsData.toFamImpl.fix _ (hBc.1 α), (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl.mean _ (hBc.1 α)⟩
  have P : radius ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y V) ^ 2 =
      ∑ α, radius ((J α).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y fun o => V o α) ^ 2 := by
    rw [← matrixEqPow]
    simp only [← matrixEqPow]
    exact ResidueFamilyEstimates.InvLeInvMulLtMulTheory.matrixIdentity_82 hBc.2 prodApply prodApply
  have hAddBound_23 : Real.log (hi / lo) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hlo hlh) hlo)
    have h2 : hi / lo ≤ 19 / 10 := by rw [div_le_iff₀ hlo]; linarith
    linarith
  have powNeZero : ∀ α, radius ((J α).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y fun o => V o α) ^ 2 ≤ (m : ℝ) + 1 := by
    intro α
    have e1 : radius ((J α).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y fun o => V o α) ^ 2 - rangeIoi sc.n (st α) (st α) ≤
        100 * sc.e * sc.T := (abs_le.1 (ZeroFreeHalfPlane.PairMemDomUpperData.AtTopMeasureCondition.rangeIoiLeMul w (J α) (hBc.1 α))).2
    have e2 := coneLeMul (n := sc.n) (hst α) (h1 α) hlo hlh (hs α)
    have e3Impl : (m : ℝ) * Real.log (hi / lo) ≤ m := by
      have := mul_le_mul_of_nonneg_left hAddBound_23 (Nat.cast_nonneg (α := ℝ) m)
      linarith
    linarith
  rw [P]
  calc ∑ α, radius ((J α).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y fun o => V o α) ^ 2 ≤ ∑ _α : σ, ((m : ℝ) + 1) :=
        Finset.sum_le_sum fun α _ => powNeZero α
    _ = Fintype.card σ * ((m : ℝ) + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem powBoundInProof_1925 {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (x y : X) :
    radius (x ⊞₂ y) ^ 2 ≤ 2 * radius x ^ 2 + 2 * radius y ^ 2 := by
  rw [powEqMatrix]
  have h := le_abs_self (conePairing x y)
  have h' := matrixLeMul x y
  nlinarith [sq_nonneg (radius x - radius y)]

theorem logIdentity_68 {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ} [∀ α, NeZero (Q α)] {B : MixedSampleSpace → Box Q}
    (hB : IsUniformLocal B) : H B = ∑ α, Real.log (Q α) := by
  rw [IsUniformLocal.H hB, Fintype.card_pi]
  simp only [ZMod.card]
  push_cast
  exact Real.log_prod fun α _ => Nat.cast_ne_zero.mpr (NeZero.ne (Q α))

theorem logBound_403 (hS : NeZeroMeasurableConditionCondition) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi → 1 ≤ lo →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) →
      radius ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y (fun o => zMod_2 (B' o) (Z o))) ^ 2 ≤
              4 * Fintype.card σ * (m + Θ + 1) ∧
        radius ((famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y (pairVariables B' Z)) ^ 2 ≤ 4 * Fintype.card σ * (m + Θ + 1) ∧
        radius (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z) ⊞₂ entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e B')) ^ 2 ≤
          4 * Fintype.card σ * (m + Θ + 1) := by
  refine ⟨2, fun c hc w sc g hR _ => ?_⟩
  intro Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hsupp hhi hlh hOneLeLo Θ hMBound_6 hHconst_2 J u _ B' Z hBZ
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have he : 100 * sc.e * sc.T ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
    have h2 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) hc
    have h3 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ 2)⁻¹ := inv_anti₀ (by positivity) h2
    have h4 : sc.e * sc.T ≤ sc.T⁻¹ := by
      calc sc.e * sc.T ≤ (sc.T ^ 2)⁻¹ * sc.T := mul_le_mul_of_nonneg_right (h1.trans h3) hT0Impl.le
        _ = sc.T⁻¹ := by field_simp
    have h5 : sc.T⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
    linarith
  have algebraMapInProof_146 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hFrameIdentity_4 : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) hMBound_6
  have hlo : (0 : ℝ) < lo := by linarith
  have hX1 : IsUniformLocal fun o => zMod_2 (B' o) (Z o) := IsUniformLocal.comp hBZ boxGtZMod
  have hV : IsUniformLocal fun o => e.mvPolynomialDvdAeval u (zMod_2 (B' o) (Z o)) := IsUniformLocal.comp hX1 (e.submoduleCondition_3 u)
  have submoduleZMod_124 : radius ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y (fun o => zMod_2 (B' o) (Z o))) ^ 2 ≤
      Fintype.card σ * ((m : ℝ) + 1) :=
    famLeCard_5 J hCS.of_applyInProof hCS.le_one hsupp hhi hlo hlh he _ hV
  have hB' : IsUniformLocal B' := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleSubmoduleHA hBZ
  have hZImpl : IsUniformLocal Z := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleHASubmodule hBZ
  have hQs : ∑ α, Real.log (Q α) ≤ Fintype.card σ * Θ := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, Θ := Finset.sum_le_sum fun α _ => hHconst_2 α
      _ = Fintype.card σ * Θ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have idealAbsNorm_17 : ∀ α, Real.log (N α) ≤ Real.log (Q α) := by
    intro α
    have inlInr : (0 : ℝ) < N α := Nat.cast_pos.mpr (NeZero.pos _)
    have isPreconnectedInProof_12 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ (by linarith)
    have := hCS.hLe_4 α
    exact Real.log_le_log inlInr (by nlinarith)
  have hNsImpl : ∑ α, Real.log (N α) ≤ Fintype.card σ * Θ :=
    (Finset.sum_le_sum fun α _ => idealAbsNorm_17 α).trans hQs
  have hCardEqBy_47 : radius (entropyFiltration w.A.toGaussianGeometry B') ^ 2 ≤ Fintype.card σ * Θ := by
    rw [radius_sq_entropyFiltration_eq_entropy hB'.1, logIdentity_68 hB']
    exact hQs
  have hp1 := mul_nonneg algebraMapInProof_146 (Nat.cast_nonneg (α := ℝ) m)
  have hp2 := mul_nonneg algebraMapInProof_146 hFrameIdentity_4
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  ·
    have hsum := powBoundInProof_1925 ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y (fun o => zMod_2 (B' o) (Z o)))
      ((1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry B')
    rw [one_smul] at hsum
    have hY : (famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y (pairVariables B' Z) =
        (famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y (fun o => zMod_2 (B' o) (Z o)) ⊞₂
          (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry B' := rfl
    rw [hY, one_smul]
    linarith
  ·
    have hLinearIndependentEqBy_3 : IsDeterminedBy (submoduleZMod_34 e Z) Z := fun ω ω' h => by
      funext x
      simp only [submoduleZMod_34, h]
    have hfB : IsDeterminedBy (submoduleZMod_34 e B') B' := fun ω ω' h => by
      funext x
      simp only [submoduleZMod_34, h]
    have h1 : radius (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z)) ^ 2 ≤ Fintype.card σ * Θ := by
      rw [radius_sq_entropyFiltration_eq_entropy (Loc.rootSharpMordellConjecture hZImpl.1 hLinearIndependentEqBy_3)]
      exact (logIdentityCardBoundLe hZImpl.1 hLinearIndependentEqBy_3).trans (by rw [logIdentity_68 hZImpl]; exact hNsImpl)
    have h2 : radius (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e B')) ^ 2 ≤ Fintype.card σ * Θ := by
      rw [radius_sq_entropyFiltration_eq_entropy (Loc.rootSharpMordellConjecture hB'.1 hfB)]
      exact (logIdentityCardBoundLe hB'.1 hfB).trans (by rw [logIdentity_68 hB']; exact hQs)
    have h3 := powBoundInProof_1925 (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z)) (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e B'))
    linarith

end ArtinLSeries.BoxTileEstimates.IntegralIccEqIntegralIocSetTheory_2
