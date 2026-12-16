module
public import P.VojtaSharpForm.JacobianHeightDescent.System

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm.TopologicalSpaceENNRealCondition
open MvPolynomial Arithmetic.V.EffectiveForm
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition supportCoeff)
open Fintype (card)

namespace DimConditionCondition_4

theorem sizeBound_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem arithmeticCoeff {ι : Type} {N N' m m' : ℕ} {J : ℝ} {y : ι → ℚ} (hN : N ≤ N') (hm : m ≤ m')
    (h : MvPolynomialArithmeticCondition_2 N' m J y) : MvPolynomialArithmeticCondition_2 N m' J y := by
  intro H hH hs
  refine h H hH ⟨hs.1.trans hN, fun b => ?_⟩
  have h0 : 0 ≤ Arithmetic.intLogHeight (H.coeff b) := Real.log_nonneg (le_max_left _ _)
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) h0).trans (hs.2 b)

theorem logLeJ_2 {P X Y : ℕ} {J : ℝ} (hP : 0 < P) (hX : 2 ≤ X)
    (hJImpl : 4 * (P : ℝ) * Real.log X ≤ J) (hY : Y ≤ max X ⌈Real.exp (J / ((2 * P : ℕ) : ℝ))⌉₊) :
    (P : ℝ) * Real.log Y ≤ J := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hX2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have hl2Impl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdimLe_2 : 0 ≤ (P : ℝ) * Real.log X := mul_nonneg hP'.le (hl2Impl.le.trans hX2)
  have hJ0Impl : 0 ≤ J := by linarith
  rcases Nat.eq_zero_or_pos Y with rfl | hY0Impl
  · simpa using hJ0Impl
  have hElimEqBy : (0 : ℝ) < Y := by exact_mod_cast hY0Impl
  rcases le_max_iff.1 hY with h | h
  · have h1 : Real.log Y ≤ Real.log X := Real.log_le_log hElimEqBy (by exact_mod_cast h)
    nlinarith [mul_le_mul_of_nonneg_left h1 hP'.le]
  · set t := J / ((2 * P : ℕ) : ℝ) with ht
    have ht0Impl : 0 ≤ t := div_nonneg hJ0Impl (by positivity)
    have hE : (Y : ℝ) ≤ 2 * Real.exp t := by
      have h1 : (Y : ℝ) ≤ ⌈Real.exp t⌉₊ := by exact_mod_cast h
      have h2 := Nat.ceil_lt_add_one (Real.exp_pos t).le
      have h3 : 1 ≤ Real.exp t := Real.one_le_exp ht0Impl
      linarith
    have differentiableOnEqExp : Real.log Y ≤ Real.log 2 + t := by
      calc Real.log Y ≤ Real.log (2 * Real.exp t) := Real.log_le_log hElimEqBy hE
        _ = Real.log 2 + t := by rw [Real.log_mul (by norm_num) (Real.exp_pos t).ne', Real.log_exp]
    have hEvalGtElim : (P : ℝ) * t = J / 2 := by
      rw [ht]; push_cast; field_simp
    nlinarith [mul_le_mul_of_nonneg_left differentiableOnEqExp hP'.le, mul_le_mul_of_nonneg_left hX2 hP'.le]

theorem systemUniv {σ τ : Type} [Fintype τ] (X L : ℕ) (p : σ → ℚ) (ω : τ → ℚ) :
    System X L p ω Finset.univ :=
  ⟨0, fun _ => ⟨by simp, by simp [supportCoeff]⟩,
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun v hvImpl _ => funext fun l => hvImpl l (Finset.mem_univ l)⟩⟩

theorem polynomialIdentity_2 (stepsInProof : MatrixTranslateIsSymmPhaseCases) (primeCharP : DimCondition_4) (toSInProof : DimSizeCondition) {s : ℕ} {τ : Type} [Fintype τ]
    [DecidableEq τ] {a X L A m : ℕ} {J : ℝ} {p : Fin s → ℚ} {ω : τ → ℚ} (hs : s + card τ ≤ a)
    (hA : dimInProof a 3 ≤ A) (hALeL : a ≤ L) (hL : 0 < L) (hX : 2 ≤ X)
    (hJImpl : ((m + 2) ^ size (A ^ (2 * card τ + 2) * L) : ℕ) * Real.log X ≤ J)
    (hp : MvPolynomialArithmeticCondition_2 (size (A ^ (2 * card τ + 2) * L)) m J p) {i Y : ℕ} {U : Finset τ}
    (hU : U.card + i ≤ card τ) (hXY : X ≤ Y)
    (hY : Y ≤ max X ⌈Real.exp (J / ((2 * (matrixIdentity_3 a A L m (card τ) i + 2) ^
      size (A * (existsLogCard a A L i + dimInProof a 1)) : ℕ) : ℝ))⌉₊)
    (hAevalIdentity_6 : System Y (existsLogCard a A L i) p ω U) :
    (∃ (U : Finset τ) (X' L' m' : ℕ), X ≤ X' ∧ L ≤ L' ∧ L' + dimInProof a 1 ≤ A ^ (2 * card τ + 1) * L ∧
      System X' L' p ω U ∧ ((m' + 2) ^ size (A * (L' + dimInProof a 1)) : ℕ) * Real.log X' ≤ J ∧
      MvPolynomialArithmeticCondition_2 (size (A * (L' + dimInProof a 1))) m' J (Sum.elim p (ω ∘ Subtype.val : U → ℚ))) ∨
    ∃ (U' : Finset τ) (Y' : ℕ), U'.card + (i + 1) ≤ card τ ∧ X ≤ Y' ∧
      Y' ≤ max X ⌈Real.exp (J / ((2 * (matrixIdentity_3 a A L m (card τ) (i + 1) + 2) ^
        size (A * (existsLogCard a A L (i + 1) + dimInProof a 1)) : ℕ) : ℝ))⌉₊ ∧
      System Y' (existsLogCard a A L (i + 1)) p ω U' := by
  have hi : i ≤ card τ := by omega
  have hLogNonneg_2 : 0 < dimInProof a 3 := by unfold dimInProof; positivity
  have hA1 : 0 < A := by omega
  obtain ⟨hr0, hMLeR_2, hr4, hrec⟩ := toSInProof a A L m (card τ) X J hA hL hX (by omega) hJImpl i hi
  obtain ⟨isIntegralInProof_182, -, hli⟩ := primeCharP a A L i hA hL
  have hSumNeZero : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hJ0Impl : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) hSumNeZero) hJImpl
  have hpowImpl : A ^ (2 * i + 1) * L ≤ A ^ (2 * card τ + 1) * L :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hA1 (by omega))
  have hℓ : A * (existsLogCard a A L i + dimInProof a 1) ≤ A ^ (2 * card τ + 2) * L :=
    calc A * (existsLogCard a A L i + dimInProof a 1) ≤ A * (A ^ (2 * card τ + 1) * L) :=
          Nat.mul_le_mul_left _ (hli.trans hpowImpl)
      _ = A ^ (2 * card τ + 2) * L := by ring
  have hDimEqLeMulOfPosLeft_2 : existsLogCard a A L i + dimInProof a 1 ≤ A * (existsLogCard a A L i + dimInProof a 1) := Nat.le_mul_of_pos_left _ hA1
  by_cases hno : MvPolynomialArithmeticCondition_2 (size (A * (existsLogCard a A L i + dimInProof a 1))) (matrixIdentity_3 a A L m (card τ) i) J
      (Sum.elim p (ω ∘ Subtype.val : U → ℚ))
  · refine Or.inl ⟨U, Y, existsLogCard a A L i, matrixIdentity_3 a A L m (card τ) i, hXY, isIntegralInProof_182, hli.trans hpowImpl, hAevalIdentity_6, ?_, hno⟩
    have hP : 0 < (matrixIdentity_3 a A L m (card τ) i + 2) ^ size (A * (existsLogCard a A L i + dimInProof a 1)) := by positivity
    exact DimConditionCondition_4.logLeJ_2 hP hX hr4 hY
  rcases stepsInProof s τ a Y (existsLogCard a A L i) (A * (existsLogCard a A L i + dimInProof a 1)) (matrixIdentity_3 a A L m (card τ) i) J p ω U hs
      (by omega) (by omega) hr0 (hX.trans hXY) hAevalIdentity_6 hno with hd | ⟨j, hj, hSysIdentity⟩
  · exact absurd (DimConditionCondition_4.arithmeticCoeff (DimConditionCondition_4.sizeBound_2 hℓ) hMLeR_2 hp) hd
  have hcard := Finset.card_erase_of_mem hj
  have hpos := Finset.card_pos.2 ⟨j, hj⟩
  have hr := hrec (by omega)
  set P := (matrixIdentity_3 a A L m (card τ) i + 2) ^ size (A * (existsLogCard a A L i + dimInProof a 1)) with hPdef
  set Q := (matrixIdentity_3 a A L m (card τ) (i + 1) + 2) ^ size (A * (existsLogCard a A L (i + 1) + dimInProof a 1)) with hQEqAdd
  have hQP : 2 * Q ≤ 2 * P := by
    have : matrixIdentity_3 a A L m (card τ) i + 2 ≤ P :=
      Nat.le_self_pow (by unfold size; positivity) _
    omega
  have hQ : 0 < 2 * Q := by positivity
  have hmono : ⌈Real.exp (J / ((2 * P : ℕ) : ℝ))⌉₊ ≤ ⌈Real.exp (J / ((2 * Q : ℕ) : ℝ))⌉₊ :=
    Nat.ceil_mono (Real.exp_le_exp.2 (div_le_div_of_nonneg_left hJ0Impl (by exact_mod_cast hQ)
      (by exact_mod_cast hQP)))
  refine Or.inr ⟨U.erase j, max Y ⌈Real.exp (J / (matrixIdentity_3 a A L m (card τ) i : ℝ))⌉₊, by omega,
    le_max_of_le_left hXY, ?_, hSysIdentity⟩
  rw [hr]
  exact max_le (hY.trans (max_le_max le_rfl hmono)) (le_max_right _ _)

end DimConditionCondition_4

theorem keyCard : DimConditionCondition_4 := by
  intro stepsInProof primeCharP toSInProof s τ _ _ a X L A m J p ω hs hA hALeL hL hX hJImpl hp
  by_contra hNeInProof
  have key : ∀ i, ∃ (U : Finset τ) (Y : ℕ), U.card + i ≤ card τ ∧ X ≤ Y ∧
      Y ≤ max X ⌈Real.exp (J / ((2 * (matrixIdentity_3 a A L m (card τ) i + 2) ^
        size (A * (existsLogCard a A L i + dimInProof a 1)) : ℕ) : ℝ))⌉₊ ∧ System Y (existsLogCard a A L i) p ω U := by
    intro i
    induction i with
    | zero => exact ⟨Finset.univ, X, by simp, le_rfl, le_max_left _ _, DimConditionCondition_4.systemUniv X L p ω⟩
    | succ i ih =>
      obtain ⟨U, Y, hU, hXY, hY, hAevalIdentity_6⟩ := ih
      exact (DimConditionCondition_4.polynomialIdentity_2 stepsInProof primeCharP toSInProof hs hA hALeL hL hX hJImpl hp hU hXY hY hAevalIdentity_6).resolve_left hNeInProof
  obtain ⟨U, Y, hU, -⟩ := key (card τ + 1)
  omega

end Arithmetic.V.SharpForm.TopologicalSpaceENNRealCondition
