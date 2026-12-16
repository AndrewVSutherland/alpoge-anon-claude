module
public import P.SmallPlaneModels.AdmissibleFamilies.AevalAevalPoly
public import P.SmallPlaneModels.AdmissibleFamilies.BranchValues
public import P.SmallPlaneModels.AdmissibleFamilies.AdjointNormLeExp
public import P.SmallPlaneModels.AdmissibleFamilies.ComputableArithmetic
public import P.SmallPlaneModels.AdmissibleFamilies.PivotNonneg
import all P.SmallPlaneModels.AdmissibleFamilies.PivotNonneg

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {G : ℕ → ℕ} {hT : LogConditionLeafData} {s : BasisBranchData} {d b : ℕ} {Ω : Type}

private theorem LamLogCardBoundAdmissibleData.pivotInProof_3 (V : LamLogCardBoundAdmissibleData hT s d Ω) {δ C₀ c₁ c' : ℝ} (hδ : 0 < δ)
    (hValueNonneg_80 : 0 ≤ C₀) (hC₀ : V.cardBound ≤ C₀) (hValueNonneg_36 : 0 ≤ c')
    (hSpanGtWithLp : ∀ Q x : ℝ, 0 ≤ Q → 1 ≤ x → Q ≤ Real.exp (2 * V.logInProof * x) → s.adjointNorm Q ≤ Real.exp (c' * x))
    (hValueNonneg_66 : 0 ≤ c₁)
    (hc₁ : Real.log (s.σ.irredInProof * s.β.d).factorial + (s.σ.irredInProof * s.β.d : ℕ) * (2 * V.logInProof + d) ≤ c₁)
    (o : Ω) (pivot : Fin (branchInProof s.σ.g 4))
    (hmax : ∀ a, V.lam o ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩ ≤ V.lam o ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, pivot⟩)
    (expInProof_151 : Real.exp (δ * V.J o) ≤ V.lam o ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, pivot⟩) :
    Nonempty (PivotHeightOneSpectrumInfiniteData V pivot ⌈2 * ((4 : ℕ) : ℝ) * C₀ / δ⌉₊ (C₀ + c₁ + c' + 7) δ o) := by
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

theorem LamLogCardBoundAdmissibleData.SizePolyCentreClassesData.pivotNonneg (hG : ValuationCondition G) (hs : s.SizePolyCentreClassesData b) (hd : d ≤ b)
    {V : LamLogCardBoundAdmissibleData hT s d Ω} (hV : V.SizePolyCentreClassesData b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b) :
    ∃ A c : ℕ, A ≤ jump^[5] G b ∧ c ≤ jump^[5] G b ∧ ∀ o pivot,
      (∀ a, V.lam o ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩ ≤ V.lam o ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, pivot⟩) →
      Real.exp ((m : ℝ)⁻¹ * V.J o) ≤ V.lam o ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, pivot⟩ →
      Nonempty (PivotHeightOneSpectrumInfiniteData V pivot A c (m : ℝ)⁻¹ o) := by
  set n := s.σ.irredInProof * s.β.d
  have hs0 : s.SizePolyCentreClassesData (G^[0] b) := hs
  have hs1 : s.SizePolyCentreClassesData (G^[1] b) := hs.mono (hG.bLePow 1 b)
  have hn : n ≤ G^[4] b := hG.mulLeMax (hG.up (hs0.model.powBoundInProof_39 hG) (by norm_num)) (hG.lamInProof_2 3 hs.branch.degree)
  have hL : 2 * V.logInProof ≤ G^[1] b := by
    rw [two_mul]
    exact hG.add_memInProof (hG.lamInProof_2 0 hV.logInProof) (hG.lamInProof_2 0 hV.logInProof)
  have h3bImpl : 3 * b ≤ G^[5] b := hG.mulLeMax (hG.subalgebraBound (i := 2) (by norm_num)) (hG.lamInProof_2 4 le_rfl)
  have hFactorialIdentity_9 : n.factorial + n * (3 * b) ≤ G^[7] b :=
    hG.add_memInProof (hG.up (hG.factorialLeExp hn) (by norm_num)) (hG.mulLeMax (hG.up hn (by norm_num)) h3bImpl)
  have hc₁ : Real.log n.factorial + (n : ℝ) * (2 * V.logInProof + d) ≤ ((n.factorial + n * (3 * b) : ℕ) : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (x := (n.factorial : ℝ)) (by exact_mod_cast n.factorial_pos)
    have h2 : (V.logInProof : ℝ) ≤ b := by exact_mod_cast hV.logInProof
    have h3 : (d : ℝ) ≤ b := by exact_mod_cast hd
    have h4 := mul_le_mul_of_nonneg_left (show 2 * (V.logInProof : ℝ) + d ≤ 3 * b by linarith) (Nat.cast_nonneg n)
    push_cast
    linarith
  have hA : 2 * ((4 : ℕ) : ℝ) * (b : ℝ) / (m : ℝ)⁻¹ ≤ (G^[5] b : ℕ) := by
    have h8Impl : 8 * b * m ≤ G^[5] b :=
      hG.mulLeMax (hG.mulLeMax (hG.subalgebraBound (i := 1) (by norm_num)) (hG.lamInProof_2 3 le_rfl)) (hG.lamInProof_2 4 hmb)
    rw [div_inv_eq_mul]
    exact_mod_cast (show (2 * ((4 : ℕ) : ℝ) * b * m : ℝ) = ((8 * b * m : ℕ) : ℝ) by push_cast; ring).le.trans
      (Nat.cast_le.2 h8Impl)
  have hc : b + (n.factorial + n * (3 * b)) + G^[1 + 40] b + 7 ≤ G^[44] b :=
    hG.add_memInProof (hG.add_memInProof (hG.add_memInProof (hG.lamInProof_2 41 le_rfl) (hG.up hFactorialIdentity_9 (by norm_num))) (hG.up le_rfl (by norm_num)))
      (hG.subalgebraBound (i := 41) (by norm_num))
  have lamTop : ∀ {x : ℕ} {i : ℕ}, i ≤ 10 ^ 9 → x ≤ G^[i] b → x ≤ jump^[5] G b := fun hi hx =>
    hG.xLeEffectiveForm_2 (k := 1) (hG.xLeEffectiveForm hi hx) (by norm_num)
  refine ⟨⌈2 * ((4 : ℕ) : ℝ) * (b : ℝ) / (m : ℝ)⁻¹⌉₊, b + (n.factorial + n * (3 * b)) + G^[1 + 40] b + 7,
    lamTop (by norm_num) (hG.lamBound_12 hA), lamTop (by norm_num) hc, fun o pivot hmax expInProof_151 => ?_⟩
  have h := V.pivotInProof_3 (C₀ := b) (c' := (G^[1 + 40] b : ℕ)) (by positivity) (Nat.cast_nonneg _) hV.cardBound
    (Nat.cast_nonneg _) (fun Q x hQ hx hQx => hs1.adjointNormLeExp_2 hG (c := 2 * V.logInProof) (by exact_mod_cast hL) hQ hx hQx)
    (Nat.cast_nonneg _) hc₁ o pivot hmax expInProof_151
  have hcast : ((b + (n.factorial + n * (3 * b)) + G^[1 + 40] b + 7 : ℕ) : ℝ) =
      (b : ℝ) + ((n.factorial + n * (3 * b) : ℕ) : ℝ) + ((G^[1 + 40] b : ℕ) : ℝ) + 7 := by push_cast; ring
  rw [hcast]
  exact h

end Arithmetic.CurveReduction
