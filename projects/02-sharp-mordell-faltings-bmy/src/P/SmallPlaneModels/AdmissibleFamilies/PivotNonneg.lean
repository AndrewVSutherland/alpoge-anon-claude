module
public import P.SmallPlaneModels.AdmissibleFamilies.ExistsLogFactorial
public import P.SmallPlaneModels.AdmissibleFamilies.AdjointNorm
import P.SmallPlaneModels.SectionLatticeNorms.AsIdealLeLog

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

private theorem powEqNatAbs_2 {F : Type} [Field F] [NumberField F] (x : F) (e : ℤ) :
    ht (x ^ e) = (e.natAbs : ℝ) * ht x := by
  rcases e with n | n
  · simp [powEqMul_3]
  · rw [zpow_negSucc, unfoldLogHeightEq, powEqMul_3]
    simp [Int.natAbs_negSucc]

private theorem xLeNatAbs {x : ℝ} (hx : 0 < x) :
    ∃ e : ℤ, x ≤ (2 : ℝ) ^ e ∧ (2 : ℝ) ^ e ≤ 2 * x ∧ (e.natAbs : ℝ) * Real.log 2 ≤ |Real.log x| + 1 := by
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow hx (one_lt_two : (1 : ℝ) < 2)
  refine ⟨n + 1, hn2, ?_, ?_⟩
  · rw [zpow_add_one₀ two_ne_zero]
    linarith
  · have hl2Impl : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 : (n : ℝ) * Real.log 2 < Real.log x := by
      rw [← Real.log_zpow]
      exact Real.log_lt_log (zpow_pos two_pos _) hn1
    have h2 : Real.log x ≤ ((n + 1 : ℤ) : ℝ) * Real.log 2 := by
      rw [← Real.log_zpow]
      exact Real.log_le_log hx hn2
    have h3 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    rw [Nat.cast_natAbs, Int.cast_abs, ← abs_of_pos hl2Impl, ← abs_mul]
    push_cast at h2 ⊢
    rw [abs_le]
    constructor <;> cases abs_cases (Real.log x) <;> nlinarith

theorem tNeLog {F : Type} [Field F] [NumberField F] {x : ℝ} (hx : 0 < x) :
    ∃ t : F, t ≠ 0 ∧ ht t ≤ |Real.log x| + 1 ∧ ∀ v : InfinitePlace F, x ≤ v t ∧ v t ≤ 2 * x := by
  obtain ⟨e, he1, he2Impl, hExpIdentity_2⟩ := xLeNatAbs hx
  have hvImpl : ∀ v : InfinitePlace F, v ((2 : F) ^ e) = (2 : ℝ) ^ e := fun v => by
    rw [map_zpow₀]
    congr 1
    exact_mod_cast v.map_natCast 2
  refine ⟨(2 : F) ^ e, zpow_ne_zero _ two_ne_zero, ?_, fun v => ⟨(hvImpl v).symm ▸ he1, (hvImpl v).symm ▸ he2Impl⟩⟩
  rw [powEqNatAbs_2]
  refine le_trans ?_ hExpIdentity_2
  have : ht (2 : F) ≤ Real.log 2 := by exact_mod_cast logBound_10 (F := F) 2
  exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)

variable {hT : LogConditionLeafData} {s : BasisBranchData} {d : ℕ} {Ω : Type}

theorem LamLogCardBoundAdmissibleData.logLeExp (V : LamLogCardBoundAdmissibleData hT s d Ω) (o : Ω) :
    V.logInProof * ((discr (V.X o).F).natAbs : ℝ) ^ V.logInProof ≤ Real.exp (2 * V.logInProof * (V.X o).size) := by
  have hs : 1 ≤ (V.X o).size := (V.X o).oneLeMax
  have hD : 1 + Real.log |(discr (V.X o).F : ℝ)| ≤ (V.X o).size := logBound_100 _
  have hpos : (0 : ℝ) < ((discr (V.X o).F).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero (V.X o).F)
  have hDle : ((discr (V.X o).F).natAbs : ℝ) ≤ Real.exp (V.X o).size := by
    rw [← Real.log_le_iff_le_exp hpos, Nat.cast_natAbs, Int.cast_abs]
    linarith
  have hL : (V.logInProof : ℝ) ≤ Real.exp (V.logInProof * (V.X o).size) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith [(Nat.cast_nonneg V.logInProof : (0 : ℝ) ≤ V.logInProof)]
  calc (V.logInProof : ℝ) * ((discr (V.X o).F).natAbs : ℝ) ^ V.logInProof
      ≤ Real.exp (V.logInProof * (V.X o).size) * Real.exp (V.X o).size ^ V.logInProof :=
        mul_le_mul hL (pow_le_pow_left₀ hpos.le hDle _) (pow_nonneg hpos.le _) (Real.exp_pos _).le
    _ = Real.exp (2 * V.logInProof * (V.X o).size) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        ring_nf

private theorem logLeA_2 {Q a : ℝ} (hAevalGtElim : 0 ≤ Q) (ha : 0 ≤ a) (h : Q ≤ Real.exp a) : Real.log Q ≤ a := by
  rcases hAevalGtElim.eq_or_lt with rfl | hQ
  · simpa using ha
  · exact (Real.log_le_iff_le_exp hQ).2 h

private theorem expBound_151 : (256 : ℝ) ≤ Real.exp 6 := by
  rw [← Real.log_le_iff_le_exp (by norm_num), show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
  have := Real.log_two_lt_d9
  push_cast
  linarith

theorem LamLogCardBoundAdmissibleData.pivotNonneg (V : LamLogCardBoundAdmissibleData hT s d Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (A : ℕ) (c : ℝ), 0 ≤ c ∧ ∀ o pivot,
      (∀ a, V.lam o ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩ ≤ V.lam o ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, pivot⟩) →
      Real.exp (δ * V.J o) ≤ V.lam o ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, pivot⟩ →
      Nonempty (PivotHeightOneSpectrumInfiniteData V pivot A c δ o) := by
  obtain ⟨C₀, hValueNonneg_80, hC₀⟩ : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ V.cardBound ≤ C₀ := ⟨max V.cardBound 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨c', hValueNonneg_36, hSpanGtWithLp⟩ := s.adjointNormLeExp (2 * V.logInProof)
  obtain ⟨c₁, hValueNonneg_66, hc₁⟩ : ∃ c₁ : ℝ, 0 ≤ c₁ ∧
      Real.log (s.σ.irredInProof * s.β.d).factorial + (s.σ.irredInProof * s.β.d : ℕ) * (2 * V.logInProof + d) ≤ c₁ :=
    ⟨_, by positivity, le_rfl⟩
  refine ⟨⌈2 * ((4 : ℕ) : ℝ) * C₀ / δ⌉₊, C₀ + c₁ + c' + 7, by positivity, fun o pivot hmax expInProof_151 => ?_⟩
  have hJImpl : 1 ≤ V.J o := V.logBound_2 o
  have hsJImpl : (V.X o).size ≤ V.J o := V.size_le o
  have hs : 1 ≤ (V.X o).size := (V.X o).oneLeMax
  have hlam : ∀ i, V.lam o i ≤ Real.exp (C₀ * V.J o) := fun i => by
    rw [← Real.log_le_iff_le_exp (V.lamStrictBound o i)]
    have h1 := V.logLeT o i
    have h2 := le_abs_self (Real.log (V.lam o i))
    have h3 : V.cardBound * V.J o ≤ C₀ * V.J o := mul_le_mul_of_nonneg_right hC₀ (by linarith)
    linarith
  obtain ⟨q, hq1Impl, hAlgebraicNumbersIdentity_2, hAlgebraicNumbersIdentity, hPivot, hPivot_2⟩ :=
    hT.arithmeticCondition_27.1 4 (V.lam o ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, pivot⟩) δ (V.J o) (by norm_num) hδ (by linarith) expInProof_151
  have hqA := hPivot_2 C₀ hValueNonneg_80
  set A := ⌈2 * ((4 : ℕ) : ℝ) * C₀ / δ⌉₊ with hA
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast hq1Impl
  norm_num at hAlgebraicNumbersIdentity_2 hAlgebraicNumbersIdentity hPivot
  choose t ht0Impl pivotInProof_5 htv using fun i => tNeLog (F := (V.X o).F) (V.lamStrictBound o i)
  have hAevalGtElim : (0 : ℝ) ≤ V.logInProof * ((discr (V.X o).F).natAbs : ℝ) ^ V.logInProof := by positivity
  have hLogLePow_12 := logLeA_2 hAevalGtElim (by positivity) (V.logLeExp o)
  obtain ⟨U, hU0Impl, hLogBound_59, hAdmissibleReduced⟩ := (V.C o).existsLogFactorial (V.admissible o) hT (V.reduced o)
  choose pivotInProof_4 pivotInProof_7 using hAdmissibleReduced
  have hUc : Real.log U ≤ c₁ * (V.X o).size := by
    have hf : 0 ≤ Real.log (s.σ.irredInProof * s.β.d).factorial := Real.log_natCast_nonneg _
    have hm : (0 : ℝ) ≤ (s.σ.irredInProof * s.β.d : ℕ) := Nat.cast_nonneg _
    refine hLogBound_59.trans ?_
    calc Real.log (s.σ.irredInProof * s.β.d).factorial + (s.σ.irredInProof * s.β.d : ℕ) *
          (Real.log (V.logInProof * ((discr (V.X o).F).natAbs : ℝ) ^ V.logInProof) + d * (V.X o).size)
        ≤ Real.log (s.σ.irredInProof * s.β.d).factorial * (V.X o).size + (s.σ.irredInProof * s.β.d : ℕ) *
          ((2 * V.logInProof + d) * (V.X o).size) := by
          gcongr
          · nlinarith
          · linarith
      _ ≤ c₁ * (V.X o).size := by nlinarith
  have hExpEqBy_64 : (U : ℝ) ≤ Real.exp (c₁ * (V.X o).size) := by
    rw [← Real.log_le_iff_le_exp (by exact_mod_cast hU0Impl)]
    exact hUc
  have hInfinitePlace_21 : ∀ v : InfinitePlace (V.X o).F, ∃ T : InfiniteGoodLinesPivotData s, (V.C o).InfinitePlaceInfiniteNormLePivotData (V.f o) T
      (T.evalIff A (fun i => (t i)⁻¹) (q : (V.X o).F)⁻¹) (U * (q : (V.X o).F) ^ 8) pivot v
      (Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size)) := fun v => by
    have polynomialAeval_26 : ∀ n : ℕ, v ((q : (V.X o).F) ^ n) = (q : ℝ) ^ n := fun n => by
      rw [map_pow, v.map_natCast]
    refine (V.C o).evalIffGtComputableGt hT (V.reduced o) ht0Impl (fun i => (htv i v).1) (fun i => (htv i v).2)
      (fun i => ?_) (V.lamStrictBound o _) ?_
    · rw [inv_pow, map_inv₀, polynomialAeval_26, inv_mul_le_iff₀ (pow_pos hq0Impl _), mul_one]
      exact (hlam i).trans hqA
    · rw [map_mul, polynomialAeval_26, v.map_natCast]
      have hd := hSpanGtWithLp _ _ hAevalGtElim hs (V.logLeExp o)
      have hp := V.lamStrictBound o ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, pivot⟩
      have hE : Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size) ≤
          Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size) := by
        calc Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size)
            ≤ Real.exp (c₁ * (V.X o).size) * Real.exp (6 * (V.X o).size) * Real.exp (c' * (V.X o).size) := by
              gcongr
              exact expBound_151.trans (Real.exp_le_exp.2 (by linarith))
          _ = Real.exp ((c₁ + 6 + c') * (V.X o).size) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          _ ≤ Real.exp ((C₀ + c₁ + c' + 7) * (V.X o).size) := Real.exp_le_exp.2 (by nlinarith)
      calc (U : ℝ) * (q : ℝ) ^ 8 * s.adjointNorm (V.logInProof * ((discr (V.X o).F).natAbs : ℝ) ^ V.logInProof)
          ≤ (U : ℝ) * (q : ℝ) ^ 8 * Real.exp (c' * (V.X o).size) := by gcongr
        _ ≤ Real.exp (c₁ * (V.X o).size) * (256 * V.lam o ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, pivot⟩) *
            Real.exp (c' * (V.X o).size) := by gcongr
        _ = Real.exp (c₁ * (V.X o).size) * 256 * Real.exp (c' * (V.X o).size) *
            V.lam o ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, pivot⟩ := by ring
        _ ≤ _ := by gcongr
  choose relativeInequalityAtSubring pivotInProof_6 using hInfinitePlace_21
  refine ⟨{
      q := q
      U := U
      t := t
      heightOneSpectrum_8 := pivotInProof_4
      infinitePlaceInProof_4 := relativeInequalityAtSubring
      q_pos := hq1Impl
      hUPos := hU0Impl
      singleNeZero := ht0Impl
      logBound_14 := ?_
      logLeB := ?_
      hMulBound_12 := fun i => ?_
      hMulLeLog_2 := ?_
      powBoundInProof_114 := fun v a => ?_
      pivotInProof_2 := fun l => pivotInProof_7 l _ _ _ _
      infinitePlaceInProof_5 := pivotInProof_6 }⟩
  · have h8Impl : (q : ℝ) ^ 8 ≤ Real.exp (6 + C₀ * V.J o) := by
      rw [Real.exp_add]
      calc (q : ℝ) ^ 8 ≤ 256 * V.lam o ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, pivot⟩ := hAlgebraicNumbersIdentity
        _ ≤ Real.exp 6 * Real.exp (C₀ * V.J o) := mul_le_mul expBound_151 (hlam _)
            (V.lamStrictBound o _).le (Real.exp_pos _).le
    have := Real.log_le_log (pow_pos hq0Impl 8) h8Impl
    rw [Real.log_pow, Real.log_exp] at this
    push_cast at this
    nlinarith
  · nlinarith
  · have h1 := V.logLeT o i
    have h3 : V.cardBound * V.J o ≤ C₀ * V.J o := mul_le_mul_of_nonneg_right hC₀ (by linarith)
    have := pivotInProof_5 i
    nlinarith
  · linarith
  · have hvImpl := (htv ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩ v).2
    rw [map_mul, inv_pow, map_inv₀, map_pow, v.map_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hq0Impl _)]
    linarith [hmax a]

end Arithmetic.CurveReduction
