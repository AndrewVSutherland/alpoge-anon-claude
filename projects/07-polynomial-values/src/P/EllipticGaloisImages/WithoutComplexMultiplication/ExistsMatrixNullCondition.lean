module

public import P.EllipticGaloisImages.WithoutComplexMultiplication.ZModEqDet
public import P.EllipticGaloisImages.WithoutComplexMultiplication.AdjugateEqZero
public import P.EllipticGaloisImages.WithoutComplexMultiplication.MulEqNullCondition
public import P.EllipticGaloisImages.WithoutComplexMultiplication.TraceDistinct
public import P.EllipticGaloisImages.WithoutComplexMultiplication.NullConditionMul
public import P.EllipticGaloisImages.WithoutComplexMultiplication.ZModMatrix
public import P.EllipticGaloisImages.WithoutComplexMultiplication.TraceEqDet
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open scoped UpperHalfPlane MatrixGroups

namespace NcardVolumeCondition

private lemma zModNeZero_29 {p : ℕ} {D : ℤ} (h0 : 0 < D) (hp : D < p) :
    (D : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro h
  exact h0.ne' (Int.eq_zero_of_dvd_of_nonneg_of_lt h0.le hp h)

private lemma mulLeL {D x y L : ℤ} (hD : 0 < D) (hDEqMul : D = x * y)
    (hx : 3 * x ^ 2 ≤ L) (hy : 3 * y ^ 2 ≤ L) : 3 * D ≤ L := by
  have h0 : 0 ≤ L := le_trans (by positivity) hx
  have h : (3 * D) ^ 2 ≤ L ^ 2 := by
    rw [hDEqMul]
    nlinarith [mul_le_mul hx hy (by positivity) h0]
  nlinarith

theorem existsMatrixNullCondition_2 {p : ℕ} (hp : p.Prime) {l : ℕ}
    (hlpImpl : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ)) {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (hA₁ : A₁.det = l) (hA₂ : A₂.det = l) (hs₁ : ∀ s : ℤ, A₁ ≠ s • 1) (hs₂ : ∀ s : ℤ, A₂ ≠ s • 1)
    {τ₁ τ₂ : ℍ} (hτ₁ : NullCondition A₁ τ₁ τ₁) (hτ₂ : NullCondition A₂ τ₂ τ₂)
    {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det ≠ 0)
    (hpEq : ψ * A₁.map ((↑) : ℤ → ZMod p) = A₂.map ((↑) : ℤ → ZMod p) * ψ) :
    ∃ X₀ : Matrix (Fin 2) (Fin 2) ℤ, NullCondition X₀ τ₁ τ₂ ∧
      ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → ZModDetCondition ψ ((k : ℤ) • X₀) := by
  have := Fact.mk hp
  have hl : 1 ≤ l := by
    have h := hτ₁.1
    rw [hA₁] at h
    exact_mod_cast h
  have logInProof_159 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hp_eq : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    norm_num
  have hPowEqBy_796 : 81 * l ^ 4 < p := by
    have h := pow_lt_pow_left₀ hlpImpl (by positivity) (by norm_num : (4 : ℕ) ≠ 0)
    rw [hp_eq] at h
    have e : (3 * (l : ℝ)) ^ 4 = 81 * (l : ℝ) ^ 4 := by ring
    have h' : ((81 * l ^ 4 : ℕ) : ℝ) < p := by push_cast; linarith
    exact_mod_cast h'
  have hkbImpl : ∀ k : ℕ, (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → 81 * k ^ 4 * l ^ 4 ≤ p := by
    intro k hk
    have h1 : (k : ℝ) * (3 * l) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := (le_div_iff₀ (by linarith)).mp hk
    have h2 := pow_le_pow_left₀ (by positivity) h1 4
    rw [hp_eq] at h2
    have e : ((k : ℝ) * (3 * l)) ^ 4 = 81 * (k : ℝ) ^ 4 * (l : ℝ) ^ 4 := by ring
    have h' : ((81 * k ^ 4 * l ^ 4 : ℕ) : ℝ) ≤ p := by push_cast; linarith
    exact_mod_cast h'
  have hl' : (1 : ℤ) ≤ l := by exact_mod_cast hl
  have hPowIdentity_697 : 81 * (l : ℤ) ^ 4 < p := by exact_mod_cast hPowEqBy_796
  have hltInProof : (l : ℤ) ≤ (l : ℤ) ^ 4 := le_self_pow₀ hl' (by norm_num)
  have hPowEqPowLePowRight_48 : (l : ℤ) ^ 2 ≤ (l : ℤ) ^ 4 := pow_le_pow_right₀ hl' (by norm_num)
  have hPowEqBy_329 : 16 * l ^ 2 < 3 * p := by
    have : 16 * (l : ℤ) ^ 2 < 3 * p := by linarith
    exact_mod_cast this
  have hd₁ := (traceDistinct hs₁ hτ₁).2
  have hd₂ := (traceDistinct hs₂ hτ₂).2
  rw [hA₁] at hd₁
  rw [hA₂] at hd₂
  have htrImpl : A₁.trace = A₂.trace := by
    have e1 : (ψ.adjugate * (ψ * A₁.map ((↑) : ℤ → ZMod p))).trace =
        ψ.det * (A₁.map ((↑) : ℤ → ZMod p)).trace := by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, smul_eq_mul]
    have e2 : (ψ.adjugate * (A₂.map ((↑) : ℤ → ZMod p) * ψ)).trace =
        ψ.det * (A₂.map ((↑) : ℤ → ZMod p)).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_adjugate, Matrix.smul_mul,
        Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    rw [hpEq, e2] at e1
    have hmodImpl : ((A₁.trace : ℤ) : ZMod p) = A₂.trace := by
      have := mul_left_cancel₀ hψ e1
      simpa [Matrix.trace_fin_two] using this.symm
    have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hmodImpl
    have hsq : (A₂.trace - A₁.trace) ^ 2 < (p : ℤ) ^ 2 := by
      nlinarith [sq_nonneg (A₂.trace + A₁.trace),
        le_self_pow₀ (by linarith : (1 : ℤ) ≤ p) (by norm_num : 2 ≠ 0)]
    have := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt_of_sq_lt_sq hsq (by positivity))
    linarith
  obtain ⟨g₁, hB₁, hc₁, hFactorialIdentity_9⟩ := nullConditionNeMatrix hs₁ hτ₁
  obtain ⟨g₂, hB₂, hc₂, hHpEq_3⟩ := nullConditionNeMatrix hs₂ hτ₂
  obtain ⟨B₁, hMatrix_24⟩ : ∃ B, B = (g₁ : Matrix (Fin 2) (Fin 2) ℤ) * A₁ *
      ((g₁⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := ⟨_, rfl⟩
  obtain ⟨B₂, hMatrix_35⟩ : ∃ B, B = (g₂ : Matrix (Fin 2) (Fin 2) ℤ) * A₂ *
      ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := ⟨_, rfl⟩
  obtain ⟨σ₁, hPowIdentity_12⟩ : ∃ σ : ℍ, σ = g₁ • τ₁ := ⟨_, rfl⟩
  obtain ⟨σ₂, hPowIdentity_13⟩ : ∃ σ : ℍ, σ = g₂ • τ₂ := ⟨_, rfl⟩
  rw [← hMatrix_24, ← hPowIdentity_12] at hB₁
  rw [← hMatrix_24] at hc₁ hFactorialIdentity_9
  rw [← hMatrix_35, ← hPowIdentity_13] at hB₂
  rw [← hMatrix_35] at hc₂ hHpEq_3
  rw [hA₁] at hFactorialIdentity_9
  rw [hA₂] at hHpEq_3
  have hDetIdentity_32 : B₁.det = l := by
    rw [hMatrix_24, Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one, hA₁]
  have hDetIdentity_28 : B₂.det = l := by
    rw [hMatrix_35, Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one, hA₂]
  have hTraceIdentity_15 : B₁.trace = A₁.trace := by
    rw [hMatrix_24, Matrix.trace_mul_cycle, matrixEqOne_43, Matrix.one_mul]
  have hTraceIdentity_18 : B₂.trace = A₂.trace := by
    rw [hMatrix_35, Matrix.trace_mul_cycle, matrixEqOne_43, Matrix.one_mul]
  have hG₁ : NullCondition (g₁ : Matrix (Fin 2) (Fin 2) ℤ) τ₁ σ₁ := by
    rw [hPowIdentity_12]
    exact nullConditionMatrix_2 g₁ τ₁
  have hH₂ : NullCondition ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) σ₂ τ₂ := by
    rw [hPowIdentity_13]
    have h := nullConditionMatrix_2 g₂⁻¹ (g₂ • τ₂)
    rwa [inv_smul_smul] at h
  have hUnivGtInl : ∀ {M Y' : Matrix (Fin 2) (Fin 2) ℤ}, NullCondition Y' σ₁ σ₂ →
      Y' * B₁ = (g₂ : Matrix (Fin 2) (Fin 2) ℤ) * M *
        ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * Y' →
      ∃ Y : Matrix (Fin 2) (Fin 2) ℤ, NullCondition Y τ₁ τ₂ ∧ Y * A₁ = M * Y ∧ Y.det = Y'.det := by
    intro M Y' hC hA
    refine ⟨((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * Y' *
      (g₁ : Matrix (Fin 2) (Fin 2) ℤ), ?_,
      matrixIdentity_667 g₁ g₂ (by rw [hMatrix_24] at hA; exact hA), ?_⟩
    · rw [Matrix.mul_assoc]
      exact NullCondition.mul hH₂ (NullCondition.mul hC hG₁)
    · rw [Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
        Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one]
  have hq : ∀ {B : Matrix (Fin 2) (Fin 2) ℤ} {σ : ℍ}, NullCondition B σ σ →
      ((B 1 0 : ℂ) * σ + B 1 1) ^ 2 - ((B 0 0 : ℂ) + B 1 1) * ((B 1 0 : ℂ) * σ + B 1 1) +
        ((B 0 0 : ℂ) * B 1 1 - B 0 1 * B 1 0) = 0 := by
    intro B σ hB
    linear_combination (-(B 1 0 : ℂ)) * hB.2
  have hTraceIdentity_6 : B₁.trace = B₂.trace := hTraceIdentity_15.trans (htrImpl.trans hTraceIdentity_18.symm)
  have hTrdegLeCard : (B₁ 0 0 : ℂ) + B₁ 1 1 = B₂ 0 0 + B₂ 1 1 := by
    have h := hTraceIdentity_6
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two] at h
    exact_mod_cast h
  have hDetIdentity_3 : (B₁ 0 0 : ℂ) * B₁ 1 1 - B₁ 0 1 * B₁ 1 0 = B₂ 0 0 * B₂ 1 1 - B₂ 0 1 * B₂ 1 0 := by
    have h := hDetIdentity_32.trans hDetIdentity_28.symm
    rw [Matrix.det_fin_two, Matrix.det_fin_two] at h
    exact_mod_cast h
  have hprodImpl : ((B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1 - (B₂ 1 0 * σ₂ + B₂ 1 1)) *
      ((B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1 + (B₂ 1 0 * σ₂ + B₂ 1 1) - (B₂ 0 0 + B₂ 1 1)) = 0 := by
    linear_combination hq hB₁ - hq hB₂ + ((B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1) * hTrdegLeCard - hDetIdentity_3
  rcases mul_eq_zero.mp hprodImpl with h | h
  ·
    have logHeightLeFinrank : (B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1 = B₂ 1 0 * σ₂ + B₂ 1 1 := by linear_combination h
    obtain ⟨Y', hHpEq, hHpEq_4, hHpEq_2⟩ :=
      mulEqNullCondition (hDetIdentity_32.trans hDetIdentity_28.symm) hTraceIdentity_6 logHeightLeFinrank hc₁
    obtain ⟨Y, hClosedBallMembership_2, hMulEqTrace, isUnitDet_26⟩ := hUnivGtInl (M := A₂) hHpEq_4 (by rw [← hMatrix_35]; exact hHpEq)
    have h3 : 3 * Y.det ≤ 4 * l := by
      rw [isUnitDet_26]
      exact mulLeL hHpEq_4.1 hHpEq_2 hFactorialIdentity_9 hHpEq_3
    obtain ⟨X₀, hHpEq_6, ⟨c, -, hc⟩, hHpEq_5⟩ :=
      zModEqDet_2 hp hPowEqBy_329 hA₁ hd₁ hτ₁ hClosedBallMembership_2 h3 hMulEqTrace hψ hpEq
    exact ⟨X₀, hHpEq_6, fun k hk1Impl hk =>
      zModMatrix_10 hp hl hk1Impl (hkbImpl k hk) hHpEq_6.1 (Or.inr ⟨⟨c, hc⟩, hHpEq_5⟩)⟩
  ·
    have logHeightLeFinrank : (B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1 = (B₂.adjugate 1 0 : ℂ) * σ₂ + B₂.adjugate 1 1 := by
      rw [Matrix.adjugate_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      linear_combination h
    have hDetEqAdjugate : B₁.det = B₂.adjugate.det := by
      rw [Matrix.det_adjugate, Fintype.card_fin, hDetIdentity_32, hDetIdentity_28]
      norm_num
    have hTraceEqAdjugate : B₁.trace = B₂.adjugate.trace := by
      rw [hTraceIdentity_6, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
      simp [add_comm]
    obtain ⟨Y', hHpEq, hHpEq_4, hHpEq_2⟩ := mulEqNullCondition hDetEqAdjugate hTraceEqAdjugate logHeightLeFinrank hc₁
    obtain ⟨Y, hClosedBallMembership_2, hMulEqTrace, isUnitDet_26⟩ := hUnivGtInl (M := A₂.adjugate) hHpEq_4
      (by rw [← matrixIdentity_523, ← hMatrix_35]; exact hHpEq)
    have h3 : 3 * Y.det ≤ 4 * l := by
      rw [isUnitDet_26]
      refine mulLeL hHpEq_4.1 hHpEq_2 hFactorialIdentity_9 ?_
      simpa [Matrix.adjugate_fin_two] using hHpEq_3
    have h2 : (2 : ZMod p) ≠ 0 := by
      have : ((2 : ℤ) : ZMod p) ≠ 0 := zModNeZero_29 (by norm_num) (by linarith)
      exact_mod_cast this
    have hZModIdentity_54 : Y.map ((↑) : ℤ → ZMod p) * A₁.map ((↑) : ℤ → ZMod p) =
        ((A₂.map ((↑) : ℤ → ZMod p)).trace • 1 - A₂.map ((↑) : ℤ → ZMod p)) *
          Y.map ((↑) : ℤ → ZMod p) := by
      have e := congrArg (Int.castRingHom (ZMod p)).mapMatrix hMulEqTrace
      rw [map_mul, map_mul, RingHom.map_adjugate, adjugateEqTrace] at e
      simpa using e
    have hB : (2 • A₂.map ((↑) : ℤ → ZMod p) -
        (A₂.map ((↑) : ℤ → ZMod p)).trace • 1).det ≠ 0 := by
      rw [traceEqDet_2]
      have hZModEqDet : (A₂.map ((↑) : ℤ → ZMod p)).det = ((A₂.det : ℤ) : ZMod p) := by
        simp [Matrix.det_fin_two]
      have hZModEqTrace : (A₂.map ((↑) : ℤ → ZMod p)).trace = ((A₂.trace : ℤ) : ZMod p) := by
        simp [Matrix.trace_fin_two]
      rw [hZModEqDet, hZModEqTrace, hA₂]
      have := zModNeZero_29 (p := p)
        (by linarith : 0 < 4 * (l : ℤ) - A₂.trace ^ 2) (by nlinarith [sq_nonneg A₂.trace])
      push_cast at this ⊢
      exact this
    have hYIdentity_2 := Matrix.adjugateEqZero_3 h2 hψ hpEq hZModIdentity_54 hB
    exact ⟨Y, hClosedBallMembership_2, fun k hk1Impl hk =>
      zModMatrix_10 hp hl hk1Impl (hkbImpl k hk) hClosedBallMembership_2.1 (Or.inl ⟨hYIdentity_2, h3⟩)⟩

end NcardVolumeCondition
