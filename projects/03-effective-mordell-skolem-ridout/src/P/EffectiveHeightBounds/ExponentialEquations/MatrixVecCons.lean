module
public import P.EffectiveHeightBounds.ExponentialEquations.DisjointConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace

open Matrix

variable {L D : ℕ}

private def arithmeticRoth_108 {α : Type*} [CommRing α] {k : ℕ} (mvPolynomialIffEval : Fin (k + 1) → Fin L)
    (N : Fin (k + 1) → ℤ) (x : Fin L → α) : α :=
  ∑ i : Fin (k + 1), (-1) ^ (i : ℕ) * x (mvPolynomialIffEval i) * (N i : α)

private def matrixInProof_341 (C' : Fin L → Fin D → ℤ) {k : ℕ} (mvPolynomialIffEval : Fin (k + 1) → Fin L)
    (S : Fin k → Fin D) (w : Fin L → ℤ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  Matrix.of fun i j => vecCons (w (mvPolynomialIffEval i)) (fun j' => C' (mvPolynomialIffEval i) (S j')) j

private def matrixSuccAbove (C' : Fin L → Fin D → ℤ) {k : ℕ} (mvPolynomialIffEval : Fin (k + 1) → Fin L)
    (S : Fin k → Fin D) (i : Fin (k + 1)) : ℤ :=
  (Matrix.of fun a b => C' (mvPolynomialIffEval (i.succAbove a)) (S b)).det

private def MatrixDetCondition_26 (C' : Fin L → Fin D → ℤ) (k : ℕ) : Prop :=
  ∃ (R : Fin k → Fin L) (S : Fin k → Fin D), (Matrix.of fun a b => C' (R a) (S b)).det ≠ 0

private theorem matrixEqDet_5 (C' : Fin L → Fin D → ℤ) {k : ℕ} (mvPolynomialIffEval : Fin (k + 1) → Fin L)
    (S : Fin k → Fin D) (w : Fin L → ℤ) :
    (matrixInProof_341 C' mvPolynomialIffEval S w).det = arithmeticRoth_108 mvPolynomialIffEval (matrixSuccAbove C' mvPolynomialIffEval S) w := by
  rw [det_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (matrixInProof_341 C' mvPolynomialIffEval S w).submatrix i.succAbove Fin.succ =
      Matrix.of fun a b => C' (mvPolynomialIffEval (i.succAbove a)) (S b) := by
    ext a b
    simp [matrixInProof_341]
  rw [h]
  simp [matrixInProof_341, matrixSuccAbove]

private theorem matrixIdentity_925 (C' : Fin L → Fin D → ℤ) {k : ℕ} (mvPolynomialIffEval : Fin (k + 1) → Fin L)
    (S : Fin k → Fin D) (w : Fin L → ℤ) :
    ∑ r, (matrixInProof_341 C' mvPolynomialIffEval S (Pi.single r 1)).det * w r =
      arithmeticRoth_108 mvPolynomialIffEval (matrixSuccAbove C' mvPolynomialIffEval S) w := by
  simp only [matrixEqDet_5, arithmeticRoth_108, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.single_apply, mul_ite, ite_mul]
  ring

private theorem matrixBound_241 (C' : Fin L → Fin D → ℤ) {H : ℕ}
    (hC : ∀ r d, |C' r d| ≤ H) {k : ℕ} (mvPolynomialIffEval : Fin (k + 1) → Fin L) (S : Fin k → Fin D)
    (r : Fin L) : |(matrixInProof_341 C' mvPolynomialIffEval S (Pi.single r 1)).det| ≤ factorialInProof_34 L H := by
  by_cases hinj : Function.Injective mvPolynomialIffEval
  · have hk : k + 1 ≤ L := by simpa using Fintype.card_le_of_injective mvPolynomialIffEval hinj
    have hNormLeX : ∀ i j, AbsoluteValue.abs (matrixInProof_341 C' mvPolynomialIffEval S (Pi.single r 1) i j) ≤
        ((H : ℤ) + 1) := by
      intro i j
      cases j using Fin.cases with
      | zero =>
        simp only [matrixInProof_341, of_apply, cons_val_zero, AbsoluteValue.abs_apply,
          Pi.single_apply]
        split_ifs
        · simp
        · simp
          positivity
      | succ j =>
        simp only [matrixInProof_341, of_apply, cons_val_succ, AbsoluteValue.abs_apply]
        linarith [hC (mvPolynomialIffEval i) (S j)]
    have hdetImpl := det_le hNormLeX
    simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at hdetImpl
    refine hdetImpl.trans ?_
    simp only [factorialInProof_34, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    have h1 : ((k + 1).factorial : ℤ) ≤ (L.factorial : ℤ) := by
      exact_mod_cast Nat.factorial_le hk
    have h2 : ((H : ℤ) + 1) ^ (k + 1) ≤ ((H : ℤ) + 1) ^ L :=
      pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg H : (0 : ℤ) ≤ H)]) hk
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  · obtain ⟨i, j, hij, hNeInProof⟩ : ∃ i j, mvPolynomialIffEval i = mvPolynomialIffEval j ∧ i ≠ j := by
      simp only [Function.Injective, not_forall] at hinj
      obtain ⟨i, j, hij, hNeInProof⟩ := hinj
      exact ⟨i, j, hij, hNeInProof⟩
    rw [det_zero_of_row_eq hNeInProof (by funext b; simp [matrixInProof_341, hij])]
    simp

private theorem injectiveInProof_16 {C' : Fin L → Fin D → ℤ} {k : ℕ} {R : Fin k → Fin L}
    {S : Fin k → Fin D} (h : (Matrix.of fun a b => C' (R a) (S b)).det ≠ 0) :
    Function.Injective R := by
  intro a a' hLeRflIdentity_4
  by_contra hNeInProof
  exact h (det_zero_of_row_eq hNeInProof (by funext b; simp [hLeRflIdentity_4]))

private theorem existsPushNot_7 (C' : Fin L → Fin D → ℤ) :
    ∃ k, MatrixDetCondition_26 C' k ∧ ¬ MatrixDetCondition_26 C' (k + 1) := by
  by_contra hcon
  push Not at hcon
  have hallImpl : ∀ k, MatrixDetCondition_26 C' k := by
    intro k
    induction k with
    | zero => exact ⟨Fin.elim0, Fin.elim0, by simp⟩
    | succ k ih => exact hcon k ih
  obtain ⟨R, S, h⟩ := hallImpl (L + 1)
  have := Fintype.card_le_of_injective R (injectiveInProof_16 h)
  simp at this

private theorem arithmeticRothIdentity {k : ℕ} (mvPolynomialIffEval : Fin (k + 1) → Fin L) (N : Fin (k + 1) → ℤ)
    (x : Fin L → ℤ) :
    ((arithmeticRoth_108 mvPolynomialIffEval N x : ℤ) : ℚ) = arithmeticRoth_108 mvPolynomialIffEval N fun r => (x r : ℚ) := by
  simp [arithmeticRoth_108]

private theorem subIdentity_277 {α : Type*} [CommRing α] {k : ℕ} (mvPolynomialIffEval : Fin (k + 1) → Fin L)
    (N : Fin (k + 1) → ℤ) (x y : Fin L → α) :
    arithmeticRoth_108 mvPolynomialIffEval N (fun r => x r - y r) = arithmeticRoth_108 mvPolynomialIffEval N x - arithmeticRoth_108 mvPolynomialIffEval N y := by
  simp only [arithmeticRoth_108, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem sumIdentity_683 {α : Type*} [CommRing α] {k : ℕ} (mvPolynomialIffEval : Fin (k + 1) → Fin L)
    (N : Fin (k + 1) → ℤ) (A : Fin L → Fin D → α) (t : Fin D → α) :
    arithmeticRoth_108 mvPolynomialIffEval N (fun r => ∑ d, A r d * t d) =
      ∑ d, t d * arithmeticRoth_108 mvPolynomialIffEval N (fun r => A r d) := by
  simp only [arithmeticRoth_108, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem vecConsEqMul {α : Type*} [CommRing α] {k : ℕ} (l : Fin L)
    (R : Fin k → Fin L) (N : Fin (k + 1) → ℤ) (x : Fin L → α) (hx : ∀ a, x (R a) = 0) :
    arithmeticRoth_108 (vecCons l R) N x = x l * N 0 := by
  simp [arithmeticRoth_108, Fin.sum_univ_succ, hx]

theorem matrixVecConsInProof : FactorialCondition_9 := by
  intro L D H C' hC
  obtain ⟨k, ⟨R, S, hM⟩, hmax⟩ := existsPushNot_7 C'
  refine ⟨fun l r => (matrixInProof_341 C' (vecCons l R) S (Pi.single r 1)).det,
    fun l r => matrixBound_241 C' hC _ S r, fun v => ?_⟩
  simp only [matrixIdentity_925]
  have hcol : ∀ l d,
      arithmeticRoth_108 (vecCons l R) (matrixSuccAbove C' (vecCons l R) S) (fun r => C' r d) = 0 := by
    intro l d
    rw [← matrixEqDet_5]
    by_contra hNeInProof
    refine hmax ⟨vecCons l R, vecCons d S, ?_⟩
    convert hNeInProof using 2
    ext i j
    cases j using Fin.cases <;> simp [matrixInProof_341]
  have hspanImpl : ∀ l (t : Fin D → ℚ), arithmeticRoth_108 (vecCons l R) (matrixSuccAbove C' (vecCons l R) S)
      (fun r => ∑ d, (C' r d : ℚ) * t d) = 0 := by
    intro l t
    rw [sumIdentity_683]
    refine Finset.sum_eq_zero fun d _ => ?_
    have h := congrArg (fun x : ℤ => (x : ℚ)) (hcol l d)
    simp only [arithmeticRothIdentity, Int.cast_zero] at h
    rw [h, mul_zero]
  constructor
  · intro hvImpl
    set B : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun a b => (C' (R a) (S b) : ℚ) with hB
    have hMatrixIdentity_12 : B.det ≠ 0 := by
      have h := RingHom.map_det (Int.castRingHom ℚ) (Matrix.of fun a b => C' (R a) (S b))
      have hmapImpl : (Int.castRingHom ℚ).mapMatrix (Matrix.of fun a b => C' (R a) (S b)) = B := by
        ext a b
        simp [hB]
      rw [hmapImpl] at h
      rw [← h]
      simpa using hM
    set t₀ := B⁻¹ *ᵥ (fun a => (v (R a) : ℚ)) with ht₀
    have hBt : B *ᵥ t₀ = fun a => (v (R a) : ℚ) := by
      rw [ht₀, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMatrixIdentity_12), one_mulVec]
    have hsum : ∀ r, ∑ d, (C' r d : ℚ) * (∑ b, if S b = d then t₀ b else 0) =
        ∑ b, (C' r (S b) : ℚ) * t₀ b := by
      intro r
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [mul_ite]
    refine ⟨fun d => ∑ b, if S b = d then t₀ b else 0, fun r => ?_⟩
    rw [hsum]
    have hSpecEqFromSpec : ∀ a, (fun r' => (v r' : ℚ) - ∑ b, (C' r' (S b) : ℚ) * t₀ b) (R a) = 0 := by
      intro a
      have h := congrFun hBt a
      simp only [mulVec, dotProduct, hB, of_apply] at h
      simp [← h]
    have hul := vecConsEqMul r R (matrixSuccAbove C' (vecCons r R) S)
      (fun r' => (v r' : ℚ) - ∑ b, (C' r' (S b) : ℚ) * t₀ b) hSpecEqFromSpec
    rw [show (fun r' => (v r' : ℚ) - ∑ b, (C' r' (S b) : ℚ) * t₀ b) =
        fun r' => (v r' : ℚ) - ∑ d, (C' r' d : ℚ) * (∑ b, if S b = d then t₀ b else 0) by
      funext r'; rw [hsum], subIdentity_277, hspanImpl, ← arithmeticRothIdentity, hvImpl r] at hul
    have hN : (matrixSuccAbove C' (vecCons r R) S 0 : ℚ) ≠ 0 := by
      have : matrixSuccAbove C' (vecCons r R) S 0 = (Matrix.of fun a b => C' (R a) (S b)).det := by
        simp [matrixSuccAbove]
      rw [this]
      exact_mod_cast hM
    have h0 := hul.symm
    simp only [Int.cast_zero, sub_zero] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hN)
  · rintro ⟨t, ht⟩ l
    have h := hspanImpl l t
    have hvImpl : (fun r => (v r : ℚ)) = fun r => ∑ d, (C' r d : ℚ) * t d := funext ht
    rw [← hvImpl, ← arithmeticRothIdentity] at h
    exact_mod_cast h

end Arithmetic.Roth.Subspace
