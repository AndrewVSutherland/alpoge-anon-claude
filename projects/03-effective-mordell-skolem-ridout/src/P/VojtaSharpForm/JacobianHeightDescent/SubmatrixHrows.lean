module
public import P.VojtaSharpForm.JacobianHeightDescent.ArithmeticDepthCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Arithmetic.One Arithmetic.V.UltrafilterLogDerivatives

namespace MatrixConditionSubmoduleCondition_2

theorem coeffCondition_36 {ι ι' : Type} {w : Option Nat.Primes} {ε : ℝ} {x u : ι' → ℚ} (j : ι → ι')
    (h : CoeffCondition_6 w ε x u) : CoeffCondition_6 w ε (x ∘ j) (u ∘ j) := by
  cases w with
  | none => exact fun l => h (j l)
  | some q =>
    obtain ⟨c, hc, hl⟩ := h
    exact ⟨c, hc, fun l => hl (j l)⟩

theorem mulIdentity_181 (bGt : PlaceDeterminants.NumberFieldPlaceCondition) (w : Option Nat.Primes) (a b : ℚ) :
    elimPadicNorm w (a * b) = elimPadicNorm w a * elimPadicNorm w b := by
  rw [← bGt.1, ← bGt.1, ← bGt.1, map_mul]

theorem valuePos_44 (bGt : PlaceDeterminants.NumberFieldPlaceCondition) (w : Option Nat.Primes) {a : ℚ} (ha : a ≠ 0) : 0 < elimPadicNorm w a := by
  rw [← bGt.1]
  exact (PlaceDeterminants.surjectiveIffValuation w).pos ha

theorem oneIdentity_62 (w : Option Nat.Primes) : elimPadicNorm w 1 = 1 := by
  cases w <;> simp [elimPadicNorm]

theorem bGtDet (bGt : PlaceDeterminants.NumberFieldPlaceCondition) {ι ι' κ κ' β β' : Type} [Fintype κ] [Fintype κ'] [Fintype β]
    [Fintype β'] [DecidableEq β] [DecidableEq β'] (x' : ι' → ℚ) (j : ι → ι') (V : Matrix κ ι ℚ)
    (U : Matrix β ι ℚ) (V' : Matrix κ' ι' ℚ) (U' : Matrix β' ι' ℚ) (P : Matrix κ' κ ℚ) (Q : Matrix β' κ ℚ)
    (R : Matrix β' β' ℚ) (e : β' ≃ β) {G G' : ℝ} (hG : G' ≤ G) (hV : V'.submatrix id j = P * V)
    (hU : U'.submatrix id j = Q * V + R * U.submatrix e id) (hR : R.det ≠ 0) (h : ComputableFactorialCondition (x' ∘ j) V U G) :
    ComputableFactorialCondition x' V' U' G' := by
  obtain ⟨o, ho, hG0Impl, hC⟩ := h
  obtain ⟨hfin, hsum, -⟩ := bGt.2.2 R.det hR
  refine ⟨fun w => o w + Real.log (elimPadicNorm w R.det), (ho.union hfin).subset (Function.support_add _ _), ?_, ?_⟩
  · rw [finsum_add_distrib ho hfin, hsum, add_zero]
    linarith
  intro w C' C hball
  have hM : (C' * V' + C * U').submatrix id j = (C' * P + C * Q) * V + (C * R) * U.submatrix e id := by
    have h1 : (C' * V' + C * U').submatrix id j = C' * V'.submatrix id j + C * U'.submatrix id j := rfl
    rw [h1, hV, hU]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  have hE : (C * R).submatrix e.symm e.symm * U = ((C * R) * U.submatrix e id).submatrix e.symm id := by
    rw [← submatrix_mul_equiv (C * R) (U.submatrix e id) e.symm e.symm id]
    congr 1
    ext b l
    simp
  have key : ∀ b, CoeffCondition_6 w 1 (x' ∘ j)
      (((C' * P + C * Q).submatrix e.symm id * V + (C * R).submatrix e.symm e.symm * U) b) := by
    intro b
    have hb := coeffCondition_36 j (hball (e.symm b))
    have mulLeAdd : ((C' * P + C * Q).submatrix e.symm id * V + (C * R).submatrix e.symm e.symm * U) b =
        (C' * V' + C * U') (e.symm b) ∘ j := by
      rw [hE]
      change (((C' * P + C * Q) * V + (C * R) * U.submatrix e id).submatrix e.symm id) b = _
      rw [← hM]
      rfl
    rw [mulLeAdd]
    exact hb
  have hdetImpl := hC w _ _ key
  rw [det_submatrix_equiv_self, det_mul, mulIdentity_181 bGt] at hdetImpl
  have hpos := valuePos_44 bGt w hR
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hpos, ← div_eq_mul_inv, le_div_iff₀ hpos]
  exact hdetImpl

theorem iffElimDetIsEmpty {ι κ : Type} [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (G : ℝ) :
    ComputableFactorialCondition x V (matrixEmpty ι) G ↔ G ≤ 0 := by
  constructor
  · rintro ⟨o, ho, hG, hC⟩
    have hle : ∀ w, o w ≤ 0 := fun w => by
      have h1 := hC w 0 1 (fun a => a.elim)
      rw [det_isEmpty, oneIdentity_62, Real.one_le_exp_iff] at h1
      linarith
    rw [finsum_eq_sum_of_support_subset o ho.coe_toFinset.symm.subset] at hG
    exact hG.trans (Finset.sum_nonpos fun w _ => hle w)
  · intro hG
    refine ⟨0, by simp, by simpa using hG, fun w C' C _ => ?_⟩
    rw [det_isEmpty, oneIdentity_62]
    simp

theorem supportPrimes_2 {ι κ : Type} [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (G : ℝ)
    (h : ComputableFactorialCondition x (matrixEmpty ι) V G) : FinitePlaceInfinitePlaceCondition x V G := by
  obtain ⟨o, ho, hG, hC⟩ := h
  have hfin : (Function.support fun q : Nat.Primes => o (some q)).Finite :=
    ho.preimage (Option.some_injective _).injOn
  have differentiableOnEqExp : ∀ q : Nat.Primes, 0 < Real.log (q : ℕ) := fun q =>
    Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hrows : ∀ (C : Matrix κ κ ℚ) a, ((0 : Matrix κ Empty ℚ) * matrixEmpty ι + C * V) a = (C * V) a := by
    intro C a
    simp
  refine ⟨hfin.toFinset, fun q => o (some q) / Real.log (q : ℕ), o none, fun q hq => ?_, ?_,
    fun C hC0Impl => ⟨fun q hq => ?_, fun hq => ?_⟩⟩
  · simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hq
    simp [hq]
  · rw [finsum_option hfin] at hG
    rw [Finset.sum_congr rfl fun q _ => div_mul_cancel₀ _ (differentiableOnEqExp q).ne',
      ← finsum_eq_sum_of_support_subset _ hfin.coe_toFinset.symm.subset]
    linarith
  · have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have h1 := hC (some q) 0 C fun a => by rw [hrows]; exact hq a
    change ((padicNorm q C.det : ℚ) : ℝ) ≤ _ at h1
    rw [padicNorm.eq_zpow_of_nonzero hC0Impl, Rat.cast_zpow, Rat.cast_natCast] at h1
    have hq0Impl : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
    have h2 := Real.log_le_log (zpow_pos hq0Impl _) h1
    rw [Real.log_zpow, Real.log_exp] at h2
    rw [div_le_iff₀ (differentiableOnEqExp q)]
    push_cast at h2
    linarith
  · have h1 := hC none 0 C fun a l => by
      rw [hrows]
      change |(((C * V) a l / x l : ℚ) : ℝ)| ≤ 1
      exact_mod_cast hq a l
    change |((C.det : ℚ) : ℝ)| ≤ _ at h1
    have hpos : 0 < |((C.det : ℚ) : ℝ)| := abs_pos.2 (by exact_mod_cast hC0Impl)
    have h2 := Real.log_le_log hpos h1
    rw [Real.log_exp] at h2
    linarith

end MatrixConditionSubmoduleCondition_2

open MatrixConditionSubmoduleCondition_2 in
theorem bGt_5 : MatrixConditionSubmoduleCondition_2 := by
  intro bGt
  refine ⟨?_, fun ι κ _ _ x V G => ⟨iffElimDetIsEmpty x V G, supportPrimes_2 x V G⟩⟩
  intro ι ι' κ κ' β β' _ _ _ _ _ _ x' j V U V' U' P Q R e G G' hG hV hU hR h
  exact bGtDet bGt x' j V U V' U' P Q R e hG hV hU hR h

end Arithmetic.V.SharpForm
