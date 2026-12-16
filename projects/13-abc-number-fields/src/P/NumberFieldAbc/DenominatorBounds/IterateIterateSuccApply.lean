import P.NumberFieldAbc.WittAuxiliaryPolynomials.Bounded

section

namespace Arithmetic.V.EffectiveForm
variable {G G' : ℕ → ℕ}

namespace ValuationCondition

theorem addBound_4 (h : ValuationCondition G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (h.2 b)

theorem valuationStrictBound_2 (h : ValuationCondition G) (b : ℕ) : b < G b := by have := h.addBound_4 b; omega

theorem addLeMax (h : ValuationCondition G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; have := h.valuationStrictBound_2 (G^[i] b); omega

theorem bLePow (h : ValuationCondition G) (i b : ℕ) : b ≤ G^[i] b :=
  le_trans (Nat.le_add_right _ _) (h.addLeMax i b)

theorem powLeSize (h : ValuationCondition G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤
    G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (hb.trans (h.bLePow k b'))

theorem up (h : ValuationCondition G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (h.powLeSize hij le_rfl)

theorem powBoundInProof_33 (h : ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2) (hy : y ≤ G^[i] b + 2) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact ((Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)).trans (h.2 _)

theorem derivIdealSheafIterate_pow_le (h : ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x ^ y ≤
    G^[i + 1] b :=
  h.powBoundInProof_33 (by omega) (by omega)

theorem add_memInProof (h : ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x + y ≤
    G^[i + 1] b :=
  le_trans (by nlinarith) (h.powBoundInProof_33 (i := i) (b := b) (y := 2) le_rfl (by omega))

theorem factorialLeExp (h : ValuationCondition G) {i b x : ℕ} (hx : x ≤ G^[i] b) : x.factorial ≤ G^[i + 1] b :=
  x.factorial_le_pow.trans (h.derivIdealSheafIterate_pow_le hx hx)

theorem powBoundInProof_7 (h : ValuationCondition G) (b : ℕ) : 1000 ≤ G^[2] b := by
  have h₁ : 4 ≤ G^[1] b := le_trans (by norm_num)
      (h.powBoundInProof_33 (i := 0) (b := b) (x := 2) (y := 2) (by omega) (by omega))
  exact le_trans (by norm_num) (h.powBoundInProof_33 (i := 1) (b := b) (x := 6) (y := 6) (by omega)
      (by omega))

theorem iterate (h : ValuationCondition G) {i : ℕ} (hi : 0 < i) : ValuationCondition G^[i] :=
  ⟨h.1.iterate i, fun b => (h.2 b).trans (h.powLeSize (i := 1) hi le_rfl)⟩

theorem powLeJump_2 (h : ValuationCondition G) {n b : ℕ} (hn : n ≤ G^[99] b) : G^[n] b ≤ jump G b :=
  h.powLeSize hn le_rfl

theorem powLeJump (h : ValuationCondition G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[99 ^ i] b ≤ jump G b :=
  h.powLeJump_2 (h.up (h.derivIdealSheafIterate_pow_le (le_trans (by norm_num) (h.powBoundInProof_7 b))
    (le_trans (by omega) (h.powBoundInProof_7 b))) (by norm_num))

theorem xLeJump (h : ValuationCondition G) (b : ℕ) : G b ≤ jump G b := h.powLeJump (i := 0) (by norm_num) b

theorem jumpImpl (h : ValuationCondition G) : ValuationCondition (jump G) :=
  ⟨fun _ _ hb => h.powLeSize (h.powLeSize le_rfl hb) hb, fun b => (h.2 b).trans (h.xLeJump b)⟩

theorem valuationConditionEffectiveForm (h : ValuationCondition G) (i : ℕ) : ValuationCondition (EffectiveForm.jump^[i] G) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.jumpImpl

theorem jumpLeRoot (h : ValuationCondition G) (i j b : ℕ) : EffectiveForm.jump^[i] G b ≤ EffectiveForm.jump^[i + j] G b := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans ((h.valuationConditionEffectiveForm _).xLeJump b)

theorem factorialBound_2 (h : ValuationCondition G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[99 ^ i] b ≤ G^[99 ^ j] b :=
  h.powLeSize (Nat.pow_le_pow_right (by norm_num) hij) le_rfl
end ValuationCondition

theorem Lift.le (h : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b :=
  (h.1.up hx hi).trans (h.2 b)

theorem ClosedConditionDimCondition.lift {i : ℕ} (h : ClosedConditionDimCondition (i + 1) G G') : Lift G G' :=
  ⟨h.1, fun b => (h.1.powLeJump (i := 1) (by norm_num) b).trans
    ((h.1.jumpLeRoot 1 i b).trans (by rw [Nat.add_comm]; exact h.2 b))⟩

end Arithmetic.V.EffectiveForm
