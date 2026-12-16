module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded

@[expose] public section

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

theorem bLePow (h : ValuationCondition G) (i b : ℕ) : b ≤ G^[i] b := le_trans (Nat.le_add_right _ _) (h.addLeMax i b)

theorem powLeSize (h : ValuationCondition G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (hb.trans (h.bLePow k b'))

theorem up (h : ValuationCondition G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b := hx.trans (h.powLeSize hij le_rfl)

theorem powBoundInProof_33 (h : ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2) (hy : y ≤ G^[i] b + 2) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact ((Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)).trans (h.2 _)

theorem derivIdealSheafIterate_pow_le (h : ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x ^ y ≤ G^[i + 1] b :=
  h.powBoundInProof_33 (by omega) (by omega)

theorem powLeExp (h : ValuationCondition G) {i b x : ℕ} (hx : x ≤ G^[i] b) : 2 ^ x ≤ G^[i + 1] b :=
  h.powBoundInProof_33 (by omega) (by omega)

theorem mulLeMax (h : ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b :=
  le_trans (by nlinarith [Nat.mul_le_mul hx hy]) (h.powBoundInProof_33 (i := i) (b := b) (y := 2) le_rfl (by omega))

theorem add_memInProof (h : ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b :=
  le_trans (by nlinarith) (h.powBoundInProof_33 (i := i) (b := b) (y := 2) le_rfl (by omega))

theorem factorialLeExp (h : ValuationCondition G) {i b x : ℕ} (hx : x ≤ G^[i] b) : x.factorial ≤ G^[i + 1] b :=
  x.factorial_le_pow.trans (h.derivIdealSheafIterate_pow_le hx hx)

theorem powBoundInProof_4 (h : ValuationCondition G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.1 hx

theorem powBoundInProof_32 (h : ValuationCondition G) (k : ℕ) {i b x : ℕ} (hx : x ≤ G^[i] b) : G^[k] x ≤ G^[k + i] b := by
  rw [Function.iterate_add_apply]
  exact h.powLeSize le_rfl hx

theorem powBoundInProof_7 (h : ValuationCondition G) (b : ℕ) : 1000 ≤ G^[2] b := by
  have h₁ : 4 ≤ G^[1] b := le_trans (by norm_num) (h.powBoundInProof_33 (i := 0) (b := b) (x := 2) (y := 2) (by omega) (by omega))
  exact le_trans (by norm_num) (h.powBoundInProof_33 (i := 1) (b := b) (x := 6) (y := 6) (by omega) (by omega))

theorem powBoundInProof_54 (h : ValuationCondition G) (b : ℕ) : 10 ^ 9 ≤ G^[3] b :=
  h.derivIdealSheafIterate_pow_le (le_trans (by norm_num) (h.powBoundInProof_7 b)) (le_trans (by norm_num) (h.powBoundInProof_7 b))

theorem iterate (h : ValuationCondition G) {i : ℕ} (hi : 0 < i) : ValuationCondition G^[i] :=
  ⟨h.1.iterate i, fun b => (h.2 b).trans (h.powLeSize (i := 1) hi le_rfl)⟩

theorem powLeJump_2 (h : ValuationCondition G) {n b : ℕ} (hn : n ≤ G^[99] b) : G^[n] b ≤ jump G b := h.powLeSize hn le_rfl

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

theorem powBoundInProof_454 (h : ValuationCondition G) (k : ℕ) {i b n : ℕ} {x : ℕ → ℕ} (h₀ : x 0 ≤ G^[i] b)
    (hx : ∀ j < n, x (j + 1) ≤ G^[k] (x j)) : x n ≤ G^[k * n + i] b := by
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    refine h.up ((hx n n.lt_succ_self).trans (h.powBoundInProof_32 k (ih fun j hj => hx j (by omega)))) ?_
    rw [Nat.mul_succ]
    omega

theorem powLeEffectiveForm (h : ValuationCondition G) {b n : ℕ} {x : ℕ → ℕ} (hn : n ≤ G^[97] b) (h₀ : x 0 ≤ G^[99] b)
    (hx : ∀ j < n, x (j + 1) ≤ G^[99] (x j)) : G^[99] (x n) ≤ EffectiveForm.jump G b := by
  refine (h.powBoundInProof_32 99 (h.powBoundInProof_454 99 h₀ hx)).trans (h.powLeJump_2 ?_)
  have h₁ : n + 2 ≤ G^[98] b := h.add_memInProof hn (h.up (le_trans (by norm_num) (h.powBoundInProof_7 b)) (by norm_num))
  have h₂ : 99 * (n + 2) ≤ G^[99] b := h.mulLeMax (h.up (le_trans (by norm_num) (h.powBoundInProof_7 b)) (by norm_num)) h₁
  omega

theorem liftInProof_6 (h : ValuationCondition G) (i : ℕ) (hG : ∀ b, G^[99 ^ (i + 1)] b ≤ G' b) : Lift G^[99 ^ i] G' :=
  ⟨h.iterate (by positivity), fun b => by rw [← Function.iterate_mul, ← pow_succ]; exact hG b⟩

theorem factorialBound_2 (h : ValuationCondition G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[99 ^ i] b ≤ G^[99 ^ j] b :=
  h.powLeSize (Nat.pow_le_pow_right (by norm_num) hij) le_rfl
end ValuationCondition

theorem Lift.le (h : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b := (h.1.up hx hi).trans (h.2 b)

theorem ClosedConditionDimCondition.lift {i : ℕ} (h : ClosedConditionDimCondition (i + 1) G G') : Lift G G' :=
  ⟨h.1, fun b => (h.1.powLeJump (i := 1) (by norm_num) b).trans
    ((h.1.jumpLeRoot 1 i b).trans (by rw [Nat.add_comm]; exact h.2 b))⟩

theorem iterateSuccPos : ValuationConditionJumpCondition := fun _ h =>
  ⟨h.valuationStrictBound_2, fun i => h.iterate i.succ_pos, h.jumpImpl, fun _ _ _ _ => h.powLeSize, fun _ _ _ _ hx hy =>
    ⟨h.add_memInProof hx hy, h.mulLeMax hx hy, h.derivIdealSheafIterate_pow_le hx hy, h.powLeExp hx, h.factorialLeExp hx, h.powBoundInProof_4 hx⟩, h.powBoundInProof_54,
    fun _ _ _ => h.powLeEffectiveForm, fun i _ hij => h.liftInProof_6 i (h.factorialBound_2 hij), fun _ hi => h.powLeJump hi,
    fun i j => ⟨h, h.jumpLeRoot i j⟩, fun _ _ hj => ⟨hj.lift, h.jumpImpl, hj.2⟩⟩

end Arithmetic.V.EffectiveForm
