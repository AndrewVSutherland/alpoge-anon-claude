module
public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.ToNatEqZeroPowRpowInvNatCastTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem logBound_613 {Γ : Type} [Fintype Γ] {Z : MixedSampleSpace → Γ} (h : Loc Z) :
    H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  rw [sizeCarrierIdentity hI]
  exact ContinuousDifferentiableCondition.logBound_3 _

theorem iccLeMax (qInProof : ℝ) :
    ((Finset.Icc (-⌊qInProof⌋) ⌊qInProof⌋).card : ℝ) ≤ 2 * max qInProof 0 + 1 := by
  rw [Int.card_Icc]
  rcases le_or_gt 0 ⌊qInProof⌋ with hF | hF
  · have e : (((⌊qInProof⌋ + 1 - -⌊qInProof⌋).toNat : ℕ) : ℤ) = 2 * ⌊qInProof⌋ + 1 := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    have e' : (((⌊qInProof⌋ + 1 - -⌊qInProof⌋).toNat : ℕ) : ℝ) = 2 * (⌊qInProof⌋ : ℝ) + 1 := by
      rw [← Int.cast_natCast, e]; push_cast; ring
    rw [e']
    have h1 := Int.floor_le qInProof
    have h2 := le_max_left qInProof 0
    linarith
  · rw [Int.toNat_eq_zero.mpr (by omega)]
    simp only [Nat.cast_zero]
    have := le_max_right qInProof 0
    linarith

theorem logLePow_119 (qInProof Θ : ℝ) (differentiableOnEqExp : Real.log qInProof ≤ Θ ^ 2) :
    Real.log (2 * max qInProof 0 + 1) ≤ Θ ^ 2 + 2 := by
  have hΘ := sq_nonneg Θ
  rcases le_or_gt qInProof 1 with h1 | h1
  · have h0 := le_max_right qInProof 0
    have hpos : 0 < 2 * max qInProof 0 + 1 := by linarith
    have hle : max qInProof 0 ≤ 1 := max_le h1 zero_le_one
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  · have hm : max qInProof 0 = qInProof := max_eq_left (by linarith)
    rw [hm]
    have hR0Impl : 0 < qInProof := by linarith
    have h3 : 2 * qInProof + 1 ≤ 3 * qInProof := by linarith
    have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    calc Real.log (2 * qInProof + 1) ≤ Real.log (3 * qInProof) := Real.log_le_log (by linarith) h3
      _ = Real.log 3 + Real.log qInProof := Real.log_mul (by norm_num) hR0Impl.ne'
      _ ≤ Θ ^ 2 + 2 := by linarith

theorem cardLeIcc {κ m N : ℕ} [NeZero N] (𝓔 : Finset (matrixInProof_2 κ m → ℤ))
    (hinj : Function.Injective (matrixInProof_47 𝓔 N)) (qInProof : ℝ) (hR : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) :
    Fintype.card (CoeffEvalCondition 𝓔 N) ≤ (Finset.Icc (-⌊qInProof⌋) ⌊qInProof⌋).card ^ (κ * (m + 1)) := by
  classical
  have hmem : ∀ x α, matrixInProof_47 𝓔 N x α ∈ Finset.Icc (-⌊qInProof⌋) ⌊qInProof⌋ := by
    intro x α
    have h := abs_le.mp (hR x α)
    rw [Finset.mem_Icc]
    constructor
    · have h' : ((-matrixInProof_47 𝓔 N x α : ℤ) : ℝ) ≤ qInProof := by push_cast; linarith [h.1]
      have := Int.le_floor.mpr h'
      omega
    · exact Int.le_floor.mpr h.2
  let g : CoeffEvalCondition 𝓔 N → (matrixInProof_2 κ m → ↥(Finset.Icc (-⌊qInProof⌋) ⌊qInProof⌋)) := fun x α => ⟨matrixInProof_47 𝓔 N x α, hmem x α⟩
  have hg : Function.Injective g := by
    intro x y hxy
    apply hinj
    funext α
    exact congrArg Subtype.val (congrFun hxy α)
  calc Fintype.card (CoeffEvalCondition 𝓔 N) ≤ Fintype.card (matrixInProof_2 κ m → ↥(Finset.Icc (-⌊qInProof⌋) ⌊qInProof⌋)) :=
        Fintype.card_le_of_injective g hg
    _ = (Finset.Icc (-⌊qInProof⌋) ⌊qInProof⌋).card ^ (κ * (m + 1)) := by
        rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem existsNeZeroInjective : ∃ c : ℕ, ∀ (C : ℕ) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0)
    (i₀ kl hMap : ℕ), PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      (∀ Z : MixedSampleSpace → CoeffEvalCondition 𝓔 N, Loc Z → H Z ≤ sc.T ^ (1 / 900 : ℝ)) ∧
      (∀ Z : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q, Loc Z → H Z ≤ sc.T ^ (1 / 900 : ℝ)) := by
  refine ⟨18000, ?_⟩
  intro C sc g ε Θ r κ m N _ ϖ i₀ kl hMap hS 𝓔 hinj qInProof hR differentiableOnEqExp Q _ hQ
  have hΘ : (100 : ℝ) ≤ Θ := hS.leTransLe
  have hT : Θ ^ 18000 ≤ sc.T := hS.hPowBound_7
  have hT0Impl : 0 ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sc.T ^ ((1 : ℝ) / 9000) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hMulLeU : Θ ^ 2 ≤ u := by
    have h1 : ((Θ ^ 2) ^ (9000 : ℕ)) ^ (((9000 : ℕ) : ℝ)⁻¹) = Θ ^ 2 :=
      Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    have h2 : ((Θ ^ 2) ^ (9000 : ℕ)) ^ (((9000 : ℕ) : ℝ)⁻¹) ≤ sc.T ^ (((9000 : ℕ) : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by positivity)
        (by calc (Θ ^ 2) ^ (9000 : ℕ) = Θ ^ 18000 := by ring
              _ ≤ sc.T := hT) (by positivity)
    rw [h1] at h2
    rw [hu]
    convert h2 using 2
    norm_num
  have hu1 : 1 ≤ u := le_trans (by nlinarith) hMulLeU
  have hPowIdentity_87 : sc.T ^ (1 / 900 : ℝ) = u ^ 10 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl]; norm_num
  have hPowEqLeTrans_2 : sc.T ^ (1 / 1000 : ℝ) = u ^ 9 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl]; norm_num
  have hK : ((κ * (m + 1) : ℕ) : ℝ) ≤ Θ * (Θ + 1) := by
    push_cast
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.hMLeR) hS.r_le
    exact mul_le_mul hS.realInProof_6 (by linarith) (by positivity) (by linarith)
  refine ⟨fun Z hZImpl => ?_, fun Z hZImpl => ?_⟩
  · refine (logBound_613 hZImpl).trans ?_
    rw [hPowIdentity_87]
    have hB := iccLeMax qInProof
    have hc := cardLeIcc 𝓔 hinj qInProof hR
    have hlB := logLePow_119 qInProof Θ differentiableOnEqExp
    have hLogEqBy_333 : Real.log (Fintype.card (CoeffEvalCondition 𝓔 N)) ≤ ((κ * (m + 1) : ℕ) : ℝ) * (Θ ^ 2 + 2) := by
      rcases Nat.eq_zero_or_pos (Fintype.card (CoeffEvalCondition 𝓔 N)) with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
      · have hcR : (Fintype.card (CoeffEvalCondition 𝓔 N) : ℝ) ≤ (2 * max qInProof 0 + 1) ^ (κ * (m + 1)) := by
          calc (Fintype.card (CoeffEvalCondition 𝓔 N) : ℝ)
              ≤ (((Finset.Icc (-⌊qInProof⌋) ⌊qInProof⌋).card ^ (κ * (m + 1)) : ℕ) : ℝ) := by exact_mod_cast hc
            _ = ((Finset.Icc (-⌊qInProof⌋) ⌊qInProof⌋).card : ℝ) ^ (κ * (m + 1)) := by push_cast; ring
            _ ≤ _ := pow_le_pow_left₀ (by positivity) hB _
        calc Real.log (Fintype.card (CoeffEvalCondition 𝓔 N)) ≤ Real.log ((2 * max qInProof 0 + 1) ^ (κ * (m + 1))) :=
              Real.log_le_log (by exact_mod_cast h0) hcR
          _ = ((κ * (m + 1) : ℕ) : ℝ) * Real.log (2 * max qInProof 0 + 1) := Real.log_pow _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left hlB (by positivity)
    have ha : Θ + 1 ≤ Θ ^ 2 := by nlinarith
    have hb : Θ ^ 2 + 2 ≤ Θ ^ 3 := by nlinarith
    calc Real.log (Fintype.card (CoeffEvalCondition 𝓔 N)) ≤ ((κ * (m + 1) : ℕ) : ℝ) * (Θ ^ 2 + 2) := hLogEqBy_333
      _ ≤ Θ * (Θ + 1) * (Θ ^ 2 + 2) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ ≤ Θ * Θ ^ 2 * Θ ^ 3 := by gcongr
      _ = (Θ ^ 2) ^ 3 := by ring
      _ ≤ u ^ 3 := pow_le_pow_left₀ (by positivity) hMulLeU 3
      _ ≤ u ^ 10 := pow_le_pow_right₀ hu1 (by norm_num)
  · refine (logBound_613 hZImpl).trans ?_
    rw [hPowIdentity_87]
    have hcard : (Fintype.card (AffineHeightSubfieldCondition (κ := κ) Q) : ℝ) = ∏ α : matrixInProof_2 κ m, (Q α.2 : ℝ) := by
      rw [Fintype.card_pi]; push_cast; simp only [ZMod.card]
    rw [hcard, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α.2)))]
    have hPowEqPowNonneg_6 : 0 ≤ u ^ 9 := pow_nonneg hu0 9
    have hsum : ∑ α : matrixInProof_2 κ m, Real.log (Q α.2) ≤ ((κ * (m + 1) : ℕ) : ℝ) * (u ^ 9 / 2) := by
      have := Finset.sum_le_card_nsmul (Finset.univ : Finset (matrixInProof_2 κ m)) (fun α => Real.log (Q α.2))
        (u ^ 9 / 2) (fun α _ => by have := hQ α.2; rwa [hPowEqLeTrans_2] at this)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul] at this
      exact_mod_cast this
    have hOneStrictBound_2 : 0 ≤ Θ - 1 := by linarith
    have hFrameIdentity_4 : 0 ≤ Θ := by linarith
    calc _ ≤ ((κ * (m + 1) : ℕ) : ℝ) * (u ^ 9 / 2) := hsum
      _ ≤ Θ * (Θ + 1) * (u ^ 9 / 2) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ ≤ Θ ^ 2 * u ^ 9 := by nlinarith [mul_nonneg (mul_nonneg hPowEqPowNonneg_6 hFrameIdentity_4) hOneStrictBound_2]
      _ ≤ u * u ^ 9 := mul_le_mul_of_nonneg_right hMulLeU hPowEqPowNonneg_6
      _ = u ^ 10 := by ring

end ArtinLSeries.Filter.ToNatEqZeroPowRpowInvNatCastTheory
