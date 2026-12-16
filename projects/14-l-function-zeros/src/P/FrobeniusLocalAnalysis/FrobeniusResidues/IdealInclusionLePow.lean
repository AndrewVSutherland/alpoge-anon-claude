module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.RestrictRestrictContinuousOnInvTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem tendstoGtRes (E : LocalResolutionData L) (y : E.w.W.M.F) : radius (E.S.polynomialIdentity y) = radius y :=
  (ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData.resIdentity_2 E.S.res y).2

theorem expIdentityEvalAddMonoidHom (E : LocalResolutionData L) {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    [∀ z, NeZero (q z)] {X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z)} (h : E.LocalResolutionDataCondition X) (z : ι) : IsUniformLocal (X z) :=
  (iffCardSubmoduleIndep.mp h).1 z

theorem polynomialIdentityLePow : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → MeasurableBddAboveCarrier L) (q : ι → ℕ) [∀ z, NeZero (q z)]
      (X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (∀ z, E.MatrixPosCardBitsData m (a z) (q z)) →
      E.LocalResolutionDataCondition X → radius (E.S.polynomialIdentity (E.spanUniv a q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) := by
  intro κ
  obtain ⟨c, hc⟩ := powBoundInProof_42 (L := L) κ
  refine ⟨c, fun E hE ι _ _ m a q _ X hcard elimSym_2 hX => ?_⟩
  have h1 := hc E hE m a q X hcard elimSym_2 (expIdentityEvalAddMonoidHom E hX)
  have hZImpl : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  rw [tendstoGtRes]
  have h0 : 0 ≤ radius (E.spanUniv a q X) := dist_nonneg
  calc radius (E.spanUniv a q X) ^ 2 ≤ (E.Z ^ (κ + 1)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = E.Z ^ (2 * κ + 2) := by rw [← pow_mul]; ring_nf
    _ ≤ E.Z ^ (2 * κ + 8) := pow_le_pow_right₀ hZImpl (by omega)

theorem powBoundInProof_843 (E : LocalResolutionData L) {q : ℕ} [NeZero q] (X : MixedSampleSpace → expIdentity E.w.D q) (hX : IsUniformLocal X)
    (hq : q ≤ E.top) : radius (E.S.repEqZero X) ^ 2 ≤ E.Z ^ 8 := by
  show radius (E.S.polynomialIdentity (entropyFiltration E.w.W X)) ^ 2 ≤ E.Z ^ 8
  rw [tendstoGtRes, powEqLog E X hX]
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have ncardInProof_6 : 5 ≤ E.P := E.mBound
  have hP1 : (1 : ℝ) < (E.P : ℝ) := by exact_mod_cast (by omega : 1 < E.P)
  have hq0Impl : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hcard : (Fintype.card (expIdentity E.w.D q) : ℝ) = (q : ℝ) ^ Fintype.card E.w.D := by
    simp [expIdentity, ZMod.card]
  set d := Fintype.card E.w.D
  set N := ⌈E.Z ^ 5⌉₊
  have hqt : (q : ℝ) ≤ (E.P : ℝ) ^ N := by
    have : q ≤ E.P ^ N := hq
    exact_mod_cast this
  have hlq : Real.log q ≤ N * Real.log E.P := by
    rw [← Real.log_pow]; exact Real.log_le_log hq0Impl hqt
  have hdP : (d : ℝ) * Real.log E.P ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have hLogLeS : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1.le
  have hCardEqBy_3 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hN : (N : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  rw [hcard, Real.log_pow]
  have hLogEqLogNonneg_52 : 0 ≤ Real.log E.Z := Real.log_nonneg (by linarith)
  calc (d : ℝ) * Real.log q ≤ d * (N * Real.log E.P) := mul_le_mul_of_nonneg_left hlq hd0Impl
    _ = N * (d * Real.log E.P) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := by
        apply mul_le_mul hN (hdP.trans hCardEqBy_3) (mul_nonneg hd0Impl hLogLeS) (by positivity)
    _ ≤ E.Z ^ 8 := by
        have h6Impl : E.Z ^ 5 + 1 ≤ E.Z ^ 7 := by
          have h5 : 1 ≤ E.Z ^ 5 := one_le_pow₀ (by linarith)
          have h7 : E.Z ^ 7 = E.Z ^ 5 * E.Z ^ 2 := by ring
          have h2 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ E.Z ^ 5 by positivity)]
        calc (E.Z ^ 5 + 1) * E.Z ≤ E.Z ^ 7 * E.Z := mul_le_mul_of_nonneg_right h6Impl (by linarith)
          _ = E.Z ^ 8 := by ring

theorem ioiLeMul_3 (g : TendstoFinsetSumCondition) (a : ℝ → ℝ≥0) (h1 : ∀ μ, a μ ≤ 1)
    (h0 : ∀ μ, (∀ i < g.K, μ ∉ g.tendstoGtElimDistinct i) → a μ = 0) :
    ∫ μ in Set.Ioi (0 : ℝ), (a μ : ℝ) / μ ≤ g.K * g.η := by
  set B := g.β * Real.exp (g.K * g.η) with hBdefImpl
  have hβ := g.hValuePos
  have hB : g.β ≤ B := le_mul_of_one_le_right hβ.le (Real.one_le_exp (by have := g.hValuePos_2; positivity))
  have hsupp : ∀ μ, μ ∉ Set.Ioc g.β B → a μ = 0 := by
    intro μ hμ
    apply h0
    intro i hi hmem
    apply hμ
    obtain ⟨hl, hr⟩ := hmem
    refine ⟨lt_of_le_of_lt ?_ hl, le_trans hr ?_⟩
    · exact le_mul_of_one_le_right hβ.le (Real.one_le_exp (by have := g.hValuePos_2; positivity))
    · apply mul_le_mul_of_nonneg_left _ hβ.le
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ g.hValuePos_2.le
      exact_mod_cast hi
  have hg : Integrable ((Set.Ioc g.β B).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioc).restrict
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc g.β B) =>
      (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  calc ∫ μ in Set.Ioi (0 : ℝ), (a μ : ℝ) / μ
      ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β B).indicator (fun μ => μ⁻¹) μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => ?_) hg
          (Filter.Eventually.of_forall fun μ => ?_)
        · by_cases hμ : μ ∈ Set.Ioc g.β B
          · exact div_nonneg (by positivity) (by linarith [hμ.1])
          · simp [hsupp μ hμ]
        · by_cases hμ : μ ∈ Set.Ioc g.β B
          · rw [Set.indicator_of_mem hμ]
            show (a μ : ℝ) / μ ≤ μ⁻¹
            rw [div_eq_mul_inv]
            have : 0 < μ := by linarith [hμ.1]
            calc (a μ : ℝ) * μ⁻¹ ≤ 1 * μ⁻¹ :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast h1 μ) (by positivity)
              _ = μ⁻¹ := one_mul _
          · simp [hsupp μ hμ, hμ]
    _ = ∫ μ in Set.Ioc g.β B, μ⁻¹ := by
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.mpr (show Set.Ioc g.β B ⊆ Set.Ioi (0 : ℝ) from fun μ hμ => lt_trans hβ hμ.1)]
    _ = Real.log (B / g.β) := by
        rw [← intervalIntegral.integral_of_le hB, integral_inv_of_pos hβ (lt_of_lt_of_le hβ hB)]
    _ = g.K * g.η := by
        rw [show B / g.β = Real.exp (g.K * g.η) by rw [hBdefImpl]; field_simp, Real.log_exp]

theorem cardBound_193 (E : LocalResolutionData L) : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z := by
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis E.w.b]
  have ncardInProof_6 : 5 ≤ E.P := E.mBound
  have h2 : (Fintype.card E.w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := by
    exact_mod_cast (Nat.lt_two_pow_self).le
  have h3 : (2 : ℝ) ^ Fintype.card E.w.D ≤ (E.P : ℝ) ^ Fintype.card E.w.D :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by omega : 2 ≤ E.P)) _
  exact h2.trans (h3.trans E.pow_le)

theorem idealInclusionLePow_3 (E : LocalResolutionData L) {m : ℕ} {f : MvPolynomialSubringCondition L} (hf : ∀ τ j, f τ j ≤ m) (hm : (m : ℝ) ≤ E.Z) :
    rangeIoi_6 m (E.idealInclusion f) ≤ E.Z ^ 4 := by
  have hon := IsGaloisNeZeroTheory_2.subringIdealInclusion E hf
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have expInProof_150 : (E.g.K : ℝ) * E.g.η ≤ E.Z := by
    have h1 := E.expBound_4
    have h2 := Real.add_one_le_exp ((E.g.K : ℝ) * E.g.η)
    linarith
  have hIsSaturatedIdentity : ∀ τ, rangeIoi_2 m (E.idealInclusion f τ) ≤ m * E.Z := by
    intro τ
    obtain ⟨-, hT, h1⟩ := hon τ
    unfold rangeIoi_2
    calc ∑ k ∈ Finset.range m, ∫ μ in Set.Ioi (0 : ℝ), (E.idealInclusion f τ k μ : ℝ) / μ
        ≤ ∑ _k ∈ Finset.range m, E.Z :=
          Finset.sum_le_sum fun k _ => (ioiLeMul_3 E.g (E.idealInclusion f τ k) (h1 k) (hT.2 k)).trans expInProof_150
      _ = m * E.Z := by simp
  have hd := cardBound_193 E
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  unfold rangeIoi_6
  calc ∑ τ, rangeIoi_2 m (E.idealInclusion f τ) ≤ ∑ sumLeSum : L ≃ₐ[ℚ] L, (m : ℝ) * E.Z :=
        Finset.sum_le_sum fun τ _ => hIsSaturatedIdentity τ
    _ = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (m * E.Z) := by simp
    _ ≤ E.Z * (E.Z * E.Z) :=
        mul_le_mul hd (mul_le_mul_of_nonneg_right hm (by linarith)) (by positivity) (by linarith)
    _ = E.Z ^ 3 := by ring
    _ ≤ E.Z ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)

end ArtinLSeries.LocalResolutionData.RestrictRestrictContinuousOnInvTheory

end
