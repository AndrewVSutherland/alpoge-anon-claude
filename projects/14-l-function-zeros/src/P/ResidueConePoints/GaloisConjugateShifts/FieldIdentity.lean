module

public import P.ResidueConePoints.GaloisConjugateShifts.Enter
public import P.ResidueConePoints.GaloisConjugateShifts.AevalEqAlgebraMap
public import P.ResidueConePoints.GaloisConjugateShifts.ExistsNeZeroMatrix
public import P.ResidueConePoints.GaloisConjugateShifts.AddGt2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ArtinLSeries.GaloisConjugateShifts.SliceRevTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArtinLSeries.GaloisConjugateShifts

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem fieldIdentity (w₀ : PairMemDomUpperData L) {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ)
    (elimNode : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L))
    (w : PairMemDomUpperData L) (hw : w.toSubmoduleMaskElimMaskData = w₀.toSubmoduleMaskElimMaskData) {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G)
    {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (hOneBound_55 : c₀ ≤ 1)
    (hP : ∀ P ∈ ω.S, max (Classical.choose (aevalEqAlgebraMap w₀ hgen hconj elimNode)) (Classical.choose (existsNeZeroMatrix w₀ hgen hconj))
      ≤ (P : ℝ) ∧ r < (P : ℕ))
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {β₀ : ℝ} (hIcoInclusion : AddMonoidAlgebraCondition ω n k f β₀ h η) (hS : S ^ 12 ≤ h) (hG : h / c₀ ≤ G)
    {q₁ m : ℕ} [NeZero q₁] [NeZero m] (hm : Classical.choose (existsNeZeroMatrix w₀ hgen hconj) ^ r * S ^ 30 ≤ m)
    (hMLeMul : (4 : ℝ) ^ r * S ^ 30 ≤ m) (hbig : ContainsSpecialLinearImpl ω S n q₁)
    (elimSym_2 : (Fintype.card w.D : ℝ) * Real.log (q₁ * m * m) ≤ S)
    {B₁ e₁ ν : ℝ} (hB₁ : 0 ≤ B₁) (he₁ : 0 ≤ e₁) (hν : 0 ≤ ν) (he : e₁ + 3 / S ≤ 1)
    (hbasisApply : B₁ + S ^ 31 + Classical.choose (aevalEqAlgebraMap w₀ hgen hconj elimNode) *
        (h / c₀ * (ν + 3 * (e₁ + 1 / S) + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / c₀)) + S ^ 40 ≤ G)
    (zMod_272 : ∀ P ∈ ω.S, ∀ (s : ZMod ((P : ℕ) ^ n))
      (E : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)),
      IsUniformLocal (fun o i => E i o) → radius (resInProof_7 w P n (fun β i => c₀ • artinLSeries (n := k) f h η r β i) (fun _ => s) E) ≤ ν)
    (hQ : w.derivationInProof.SrcCompatAevalIffTgtData ω S n (fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) =>
      c₀ • artinLSeries (n := k) f h η r ν.1 ν.2.1) (fun _ => q₁ * m * m) B₁ e₁)
    (τ : L ≃ₐ[ℚ] L) :
    SubmoduleExpIdentityCondition w ω S n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
        c₀ • artinLSeries_7 (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2))
      (fun _ => q₁)
      (B₁ + S ^ 31 + Classical.choose (aevalEqAlgebraMap w₀ hgen hconj elimNode) *
        (h / c₀ * (ν + 3 * (e₁ + 1 / S) + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / c₀)) + S ^ 40)
      (e₁ + 3 / S) := by
  classical
  have hSBound_3 : 100 ≤ S := hreg.1.1
  have hS1 : 1 ≤ S := by linarith
  have hSPos : 0 < S := by linarith
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hq0Impl : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
  haveI : NeZero (q₁ * m) := ⟨Nat.mul_ne_zero (NeZero.ne q₁) (NeZero.ne m)⟩
  haveI : NeZero (q₁ * m * m) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne m)⟩
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by
    have hc : Fintype.card w.D = Module.finrank ℚ L := by
      rw [← Module.finrank_eq_card_basis w.ω, NumberField.RingOfIntegers.rank]
    have h1 : 1 ≤ Fintype.card w.D := by
      rw [hc]
      exact Module.finrank_pos
    exact_mod_cast h1
  have hl1Impl : q₁ ≤ q₁ * m := Nat.le_mul_of_pos_right q₁ hm0
  have hl2Impl : q₁ * m ≤ q₁ * m * m := Nat.le_mul_of_pos_right _ hm0
  have h4 : 4 * S ^ 20 ≤ S ^ 80 := by
    have relIndexInProof_2 : (4 : ℝ) ≤ S ^ 60 := le_trans (by linarith) (le_self_pow₀ hS1 (by norm_num))
    calc 4 * S ^ 20 ≤ S ^ 60 * S ^ 20 := by gcongr
      _ = S ^ 80 := by ring
  have toNNRealInProof_28 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ), q₁ ≤ q → q ≤ q₁ * m * m →
      w.MatrixPosCardBitsData ω S n (fun _ : σ => q) := by
    intro σ _ _ q hlo hhi α
    refine ⟨?_, fun P hP' => ?_⟩
    · have hCastPosIdentity : (0 : ℝ) < q := by exact_mod_cast lt_of_lt_of_le hq0Impl hlo
      have hle : Real.log q ≤ Real.log  ((q₁ : ℝ) * m * m) := Real.log_le_log hCastPosIdentity (by exact_mod_cast hhi)
      exact le_trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)) elimSym_2
    · have hSumMemRange : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
      calc 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 = ((P : ℕ)    : ℝ) ^ n * (4 * S ^ 20) := by ring
        _ ≤ ((P : ℕ) : ℝ) ^ n * S ^ 80 := mul_le_mul_of_nonneg_left h4 hSumMemRange
        _ ≤ q₁ := hbig P hP'
        _ ≤ q := by exact_mod_cast hlo
  have hContainsSpecialLinearEqHP : ContainsSpecialLinearImpl ω S n (q₁ * m) := fun P hP' => le_trans (hbig P hP') (by exact_mod_cast hl1Impl)
  have hnPImpl : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ S := by
    intro P hP'
    have hPosOfMulPosRightIdentity : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
    have h80 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ hS1
    have hSumMemRange : ((P : ℕ) : ℝ) ^ n ≤ (q₁ : ℝ) * m * m := by
      have hb := hbig P hP'
      have hq : (q₁ : ℝ) ≤ (q₁ : ℝ) * m * m := by exact_mod_cast le_trans hl1Impl hl2Impl
      have hPowEqPowPos_4 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
      nlinarith
    have differentiableOnEqExp : (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ Real.log ((q₁ : ℝ) * m * m) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hSumMemRange
    have hLogNonneg : 0 ≤ Real.log ((q₁ : ℝ) * m * m) := by
      have := Real.log_natCast_nonneg (q₁ * m * m)
      push_cast at this
      exact this
    exact le_trans differentiableOnEqExp (le_trans (le_mul_of_one_le_left hLogNonneg hD1) elimSym_2)
  have asIdealInProof_4 : ∀ P ∈ ω.S, r < (P : ℕ) := fun P hP' => (hP P hP').2
  have hHconj : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have hMaxEqLeMaxLeft_2 : (c₀ : ℝ) ≤ 1 := by exact_mod_cast hOneBound_55
  have hh1Impl : 1 ≤ h := hIcoInclusion.2.2.2.2.2.2.1
  have hCc := Classical.choose_spec (aevalEqAlgebraMap w₀ hgen hconj elimNode)
  have hClosureMembership := Classical.choose_spec (existsNeZeroMatrix w₀ hgen hconj)
  have hX : 0 ≤ Classical.choose (aevalEqAlgebraMap w₀ hgen hconj elimNode) *
      (h / c₀ * (ν + 3 * (e₁ + 1 / S) + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / c₀)) := by
    have frameInProof_12 : 1 ≤ S ^ 5 := one_le_pow₀ hS1
    have hargImpl : 1 ≤ 2 * h * S ^ 5 / c₀ := by
      rw [le_div_iff₀ hHconj]
      nlinarith
    have hlg : 0 ≤ Real.log (2 * h * S ^ 5 / c₀) := Real.log_nonneg hargImpl
    have hContDiffOnIdentity : 0 ≤ h / c₀ := div_nonneg (by linarith) hHconj.le
    exact mul_nonneg hCc.1.le (add_nonneg (mul_nonneg hContDiffOnIdentity (sq_nonneg _)) (mul_nonneg (by positivity) hlg))
  have hLamEqPowLePowRight : 0 ≤ S ^ 40 := by positivity
  have hPowEqOneLePow_14 : 0 ≤ S ^ 31 := by positivity
  have hHconj_2 : B₁ ≤ G := by linarith
  have realInProof_112 : B₁ + S ^ 31 ≤ G := by linarith
  have hDivPosIdentity : 0 < S⁻¹ := inv_pos.mpr hSPos
  have hinv1 : S⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hSBound_3
  have hPowEqLeTrans_10 : (0 : ℝ) ≤ S⁻¹ ^ 10 := by positivity
  have hδ1 : S⁻¹ ^ 11 ≤ S⁻¹ ^ 10 := pow_le_pow_of_le_one hDivPosIdentity.le (by linarith) (by norm_num)
  have hδ2 : 3 * S⁻¹ ^ 11 + S⁻¹ ^ 11 ≤ S⁻¹ ^ 10 := by
    have : 3 * S⁻¹ ^ 11 + S⁻¹ ^ 11 = (4 * S⁻¹) * S⁻¹ ^ 10 := by ring
    rw [this]
    exact mul_le_of_le_one_left hPowEqLeTrans_10 (by linarith)
  have hDimEqAdd : 3 * S ^ 5 + 20 ≤ S ^ 6 := by
    have frameInProof_12 : 1 ≤ S ^ 5 := one_le_pow₀ hS1
    have : S ^ 6 = S * S ^ 5 := by ring
    rw [this]
    nlinarith
  have hiS : 0 ≤ 1 / S := by positivity
  have hMulEqOneDiv : 3 / S = 3 * (1 / S) := by ring
  have hAddEqBy_150 : ZeroFreeHalfPlane.MatrixPosCardBitsData ω S n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D => q₁ * m * m) := by
    intro α
    obtain ⟨h1, h2⟩ := (toNNRealInProof_28 (σ := (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) (q₁ * m * m)
      (le_trans hl1Impl hl2Impl) le_rfl) α
    exact ⟨le_trans (le_mul_of_one_le_left (Real.log_natCast_nonneg _) hD1) h1, h2⟩
  have hPolynomialMembership := hCc.2 w hw hreg (fun P hP' => le_trans (le_max_left _ _) (hP P hP').1) f h η hc₀ hOneBound_55 hcard asIdealInProof_4
    hIcoInclusion hS hG (q₂ := q₁ * m) hContainsSpecialLinearEqHP (toNNRealInProof_28 (q₁ * m) hl1Impl hl2Impl) (one_le_pow₀ hS1) le_rfl realInProof_112 (by linarith)
    (by linarith) (by positivity) hδ1 hν zMod_272
    (fun v hv1 hOneIdentity_14 => enter hreg f h η hc₀ hOneBound_55 hcard asIdealInProof_4 (q₂ := q₁ * m) (q₃ := q₁ * m * m) (m := m) rfl hContainsSpecialLinearEqHP hMLeMul
      (toNNRealInProof_28 (q₁ * m) hl1Impl hl2Impl) hAddEqBy_150
      (CardEqNatCardToNNRealLeIffLeCoeTheory.addGt_109 w f h η hOneBound_55 hcard hIcoInclusion hnPImpl) hHconj_2 (by linarith) hQ v ⟨hv1, hOneIdentity_14⟩) τ
  have hHPIdentity_4 := hClosureMembership.2 w hw hreg (fun P hP' => le_trans (le_max_right _ _) (hP P hP').1) f h η hc₀ hOneBound_55 hcard asIdealInProof_4
    hIcoInclusion (q₁ := q₁) (q₂ := q₁ * m) (m := m) rfl hm hbig (toNNRealInProof_28 q₁ le_rfl (le_trans hl1Impl hl2Impl))
    (toNNRealInProof_28 (q₁ * m) hl1Impl hl2Impl) (CardEqNatCardToNNRealLeIffLeCoeTheory.addGt_68 w.fueterPolyaConjectureStatement f h η hOneBound_55 hcard hIcoInclusion hnPImpl) hDimEqAdd hbasisApply (by positivity)
    (by linarith) hδ2 τ hPolynomialMembership
  have hExpIdentity_2 : e₁ + 1 / S + 1 / S + 1 / S = e₁ + 3 / S := by ring
  rw [← hExpIdentity_2]
  exact hHPIdentity_4

end ArtinLSeries.GaloisConjugateShifts.SliceRevTheory
