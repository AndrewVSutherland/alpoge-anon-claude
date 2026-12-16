import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded

namespace Arithmetic.V.EffectiveForm.ValuationCondition

variable {G G' : ℕ → ℕ}

theorem addBound_4 (h : Arithmetic.V.EffectiveForm.ValuationCondition G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (h.2 b)

theorem valuationStrictBound_2 (h : Arithmetic.V.EffectiveForm.ValuationCondition G) (b : ℕ) : b < G b := by
  have := h.addBound_4 b
  omega

theorem addBound_9 (h : Arithmetic.V.EffectiveForm.ValuationCondition G) (b : ℕ) : b ≤ G b := (h.valuationStrictBound_2 b).le

theorem addLeMax (h : Arithmetic.V.EffectiveForm.ValuationCondition G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := h.valuationStrictBound_2 (G^[i] b)
    omega

theorem bLePow (h : Arithmetic.V.EffectiveForm.ValuationCondition G) (i b : ℕ) : b ≤ G^[i] b :=
  (Nat.le_add_right b i).trans (h.addLeMax i b)

theorem powLeSize (h : Arithmetic.V.EffectiveForm.ValuationCondition G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (hb.trans (h.bLePow k b'))

theorem up (h : Arithmetic.V.EffectiveForm.ValuationCondition G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (h.powLeSize hij le_rfl)

theorem powBoundInProof_33 (h : Arithmetic.V.EffectiveForm.ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2)
    (hy : y ≤ G^[i] b + 2) : x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  calc x ^ y ≤ (G^[i] b + 2) ^ (G^[i] b + 2) :=
        (Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)
    _ ≤ G (G^[i] b) := h.2 _

theorem derivIdealSheafIterate_pow_le (h : Arithmetic.V.EffectiveForm.ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x ^ y ≤ G^[i + 1] b :=
  h.powBoundInProof_33 (by omega) (by omega)

theorem powLeExp (h : Arithmetic.V.EffectiveForm.ValuationCondition G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    2 ^ x ≤ G^[i + 1] b :=
  h.powBoundInProof_33 (by omega) (by omega)

theorem mulLeMax (h : Arithmetic.V.EffectiveForm.ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x * y ≤ G^[i + 1] b :=
  calc x * y ≤ (G^[i] b + 2) ^ 2 := by nlinarith [Nat.mul_le_mul hx hy]
    _ ≤ G^[i + 1] b := h.powBoundInProof_33        le_rfl (by omega)

theorem add_memInProof (h : Arithmetic.V.EffectiveForm.ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b :=
  calc x + y ≤ (G^[i] b + 2) ^ 2 := by nlinarith
    _ ≤ G^[i + 1] b := h.powBoundInProof_33        le_rfl (by omega)

theorem factorialLeExp (h : Arithmetic.V.EffectiveForm.ValuationCondition G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  x.factorial_le_pow.trans (h.derivIdealSheafIterate_pow_le hx hx)

theorem powBoundInProof_4 (h : Arithmetic.V.EffectiveForm.ValuationCondition G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.1 hx

theorem powBoundInProof_32 (h : Arithmetic.V.EffectiveForm.ValuationCondition G) (k : ℕ) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G^[k] x ≤ G^[k + i] b := by
  rw [Function.iterate_add_apply]
  exact h.powLeSize le_rfl hx

theorem powBoundInProof_7 (h : Arithmetic.V.EffectiveForm.ValuationCondition G) (b : ℕ) : 1000 ≤ G^[2] b := by
  have h₁ : 4 ≤ G^[1] b := h.powBoundInProof_33 (i := 0) (x := 2) (y := 2) (by omega) (by omega)
  exact le_trans (by norm_num) (h.powBoundInProof_33 (x := 6) (y := 6) (by omega) (by omega))

theorem powBoundInProof_54 (h : Arithmetic.V.EffectiveForm.ValuationCondition G) (b : ℕ) : 10 ^ 9 ≤ G^[3] b :=
  h.derivIdealSheafIterate_pow_le ((show 10 ≤ 1000 by norm_num).trans (h.powBoundInProof_7 b))
    ((show 9 ≤ 1000 by norm_num).trans (h.powBoundInProof_7 b))

theorem iterate (h : Arithmetic.V.EffectiveForm.ValuationCondition G) {i : ℕ} (hi : 0 < i) : Arithmetic.V.EffectiveForm.ValuationCondition G^[i] :=
  ⟨h.1.iterate i, fun b ↦ (h.2 b).trans (h.powLeSize (i := 1) hi le_rfl)⟩

theorem powLeJump_2 (h : Arithmetic.V.EffectiveForm.ValuationCondition G) {n b : ℕ} (hn : n ≤ G^[99] b) :
    G^[n] b ≤ Arithmetic.V.EffectiveForm.jump G b :=
  h.powLeSize hn le_rfl

theorem powLeJump (h : Arithmetic.V.EffectiveForm.ValuationCondition G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) :
    G^[99 ^ i] b ≤ Arithmetic.V.EffectiveForm.jump G b :=
  h.powLeJump_2 <| h.up (h.derivIdealSheafIterate_pow_le ((show 99 ≤ 1000 by norm_num).trans (h.powBoundInProof_7 b))
    ((hi.trans (by norm_num)).trans (h.powBoundInProof_7 b))) (by norm_num)

theorem xLeJump (h : Arithmetic.V.EffectiveForm.ValuationCondition G) (b : ℕ) : G b ≤ Arithmetic.V.EffectiveForm.jump G b :=
  h.powLeJump (i := 0) (by norm_num) b

protected theorem jumpImpl (h : Arithmetic.V.EffectiveForm.ValuationCondition G) : Arithmetic.V.EffectiveForm.ValuationCondition (Arithmetic.V.EffectiveForm.jump G) :=
  ⟨fun _ _ hb ↦ h.powLeSize (h.powLeSize le_rfl hb) hb, fun b ↦ (h.2 b).trans (h.xLeJump b)⟩

theorem valuationConditionEffectiveForm (h : Arithmetic.V.EffectiveForm.ValuationCondition G) (i : ℕ) : Arithmetic.V.EffectiveForm.ValuationCondition (Arithmetic.V.EffectiveForm.jump^[i] G) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.jumpImpl

theorem jumpLeRoot (h : Arithmetic.V.EffectiveForm.ValuationCondition G) (i j b : ℕ) :
    Arithmetic.V.EffectiveForm.jump^[i] G b ≤ Arithmetic.V.EffectiveForm.jump^[i + j] G b := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans ((h.valuationConditionEffectiveForm _).xLeJump b)

theorem powBoundInProof_454 (h : Arithmetic.V.EffectiveForm.ValuationCondition G) (k : ℕ) {i b n : ℕ} {x : ℕ → ℕ} (h₀ : x 0 ≤ G^[i] b)
    (hx : ∀ j < n, x (j + 1) ≤ G^[k] (x j)) : x n ≤ G^[k * n + i] b := by
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    refine h.up ((hx n n.lt_add_one).trans
      (h.powBoundInProof_32 k (ih fun j hj ↦ hx j (by omega)))) ?_
    rw [Nat.mul_succ]
    omega

theorem powLeEffectiveForm (h : Arithmetic.V.EffectiveForm.ValuationCondition G) {b n : ℕ} {x : ℕ → ℕ} (hn : n ≤ G^[97] b)
    (h₀ : x 0 ≤ G^[99] b) (hx : ∀ j < n, x (j + 1) ≤ G^[99] (x j)) :
    G^[99] (x n) ≤ Arithmetic.V.EffectiveForm.jump G b := by
  refine (h.powBoundInProof_32 99 (h.powBoundInProof_454 99 h₀ hx)).trans (h.powLeJump_2 ?_)
  have hPowIdentity_605 (j : ℕ) (hj : 2 ≤ j) : 99 ≤ G^[j] b :=
    h.up ((show 99 ≤ 1000 by norm_num).trans (h.powBoundInProof_7 b)) hj
  have h₁ : n + 2 ≤ G^[98] b := h.add_memInProof hn ((by norm_num : 2 ≤ 99).trans (hPowIdentity_605 97 (by norm_num)))
  have h₂ : 99 * (n + 2) ≤ G^[99] b := h.mulLeMax (hPowIdentity_605 98 (by norm_num)) h₁
  omega

theorem liftInProof_6 (h : Arithmetic.V.EffectiveForm.ValuationCondition G) (i : ℕ) (hG : ∀ b, G^[99 ^ (i + 1)] b ≤ G' b) :
    Arithmetic.V.EffectiveForm.Lift G^[99 ^ i] G' :=
  ⟨h.iterate (by positivity), fun b ↦ by rw [← Function.iterate_mul, ← pow_succ]; exact hG b⟩

theorem factorialBound_2 (h : Arithmetic.V.EffectiveForm.ValuationCondition G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[99 ^ i] b ≤ G^[99 ^ j] b :=
  h.powLeSize (Nat.pow_le_pow_right (by norm_num) hij) le_rfl

theorem liftInProof_3 {P : (ℕ → ℕ) → Prop} (h : Arithmetic.V.EffectiveForm.ValuationCondition G) (i : ℕ)
    (hP : ∀ G', Arithmetic.V.EffectiveForm.Lift G^[99 ^ i] G' → P G') : Arithmetic.V.EffectiveForm.ChainLiftValidData G^[99 ^ (i + 1)] P :=
  fun _ h' ↦ hP _ (h.liftInProof_6 i h')

theorem effectiveFormJump {P : (ℕ → ℕ) → Prop} (h : Arithmetic.V.EffectiveForm.ValuationCondition G)
    (hP : ∀ G', Arithmetic.V.EffectiveForm.ClosedConditionDimCondition 1 G^[99 ^ 0] G' → P G') :
    Arithmetic.V.EffectiveForm.ChainLiftValidData (Arithmetic.V.EffectiveForm.jump G)^[99 ^ 0] P :=
  fun _ h' ↦ hP _ ⟨h, h'⟩

end Arithmetic.V.EffectiveForm.ValuationCondition

namespace Arithmetic.V.EffectiveForm.ChainLiftValidData

variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem «at» {i : ℕ} (h : Arithmetic.V.EffectiveForm.ChainLiftValidData G^[99 ^ i] P) (hG : Arithmetic.V.EffectiveForm.ValuationCondition G) (j : ℕ)
    (hij : i ≤ j := by norm_num) : P G^[99 ^ j] :=
  h _ (hG.factorialBound_2 hij)

theorem next {i : ℕ} (h : Arithmetic.V.EffectiveForm.ChainLiftValidData G^[99 ^ i] P) (hG : Arithmetic.V.EffectiveForm.ValuationCondition G)
    (hi : i ≤ 99 := by norm_num) : Arithmetic.V.EffectiveForm.ChainLiftValidData (Arithmetic.V.EffectiveForm.jump G)^[99 ^ 0] P :=
  fun _ h' ↦ h _ fun b ↦ (hG.powLeJump hi b).trans (by simpa using h' b)

end Arithmetic.V.EffectiveForm.ChainLiftValidData

namespace Arithmetic.V.EffectiveForm.Lift

variable {G G' : ℕ → ℕ}

theorem le (h : Arithmetic.V.EffectiveForm.Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b :=
  (h.1.up hx hi).trans (h.2 b)

theorem powBoundInProof_4 (h : Arithmetic.V.EffectiveForm.Lift G G') (b : ℕ) : G b ≤ G' b :=
  h.le (i := 1) le_rfl (by norm_num)

end Arithmetic.V.EffectiveForm.Lift

namespace Arithmetic.V.EffectiveForm.ClosedConditionDimCondition

variable {G G' : ℕ → ℕ}

theorem arithmeticEffectiveForm_34 {i : ℕ} (h : Arithmetic.V.EffectiveForm.ClosedConditionDimCondition (i + 1) G G') : Arithmetic.V.EffectiveForm.Lift G G' :=
  ⟨h.1, fun b ↦ (h.1.powLeJump (i := 1) (by norm_num) b).trans
    ((h.1.jumpLeRoot 1 i b).trans (by rw [Nat.add_comm]; exact h.2 b))⟩

end Arithmetic.V.EffectiveForm.ClosedConditionDimCondition

namespace ExplicitBounds.EffectiveFormSteps

theorem arithmeticEffectiveForm_43 : Arithmetic.V.EffectiveForm.ValuationConditionJumpCondition := fun _ h ↦
  ⟨h.valuationStrictBound_2, fun i ↦ h.iterate i.succ_pos, h.jumpImpl, fun _ _ _ _ ↦ h.powLeSize,
    fun _ _ _ _ hx hy ↦ ⟨h.add_memInProof hx hy, h.mulLeMax hx hy, h.derivIdealSheafIterate_pow_le hx hy, h.powLeExp hx,
      h.factorialLeExp hx, h.powBoundInProof_4 hx⟩,
    h.powBoundInProof_54, fun _ _ _ ↦ h.powLeEffectiveForm, fun i _ hij ↦ h.liftInProof_6 i (h.factorialBound_2 hij),
    fun _ hi ↦ h.powLeJump hi, fun i j ↦ ⟨h, h.jumpLeRoot i j⟩,
    fun _ _ hj ↦ ⟨hj.arithmeticEffectiveForm_34, h.jumpImpl, hj.2⟩⟩

private theorem computableGtPow_3 {G f g : ℕ → ℕ} (hG : Computable G) (hf : Computable f)
    (hg : Computable g) : Computable fun b ↦ G^[f b] (g b) :=
  (Computable.nat_rec hf hg (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun b ↦ by
    induction f b <;> simp [*, -Function.iterate_succ, Function.iterate_succ']

theorem computableConst : Arithmetic.V.EffectiveForm.ComputableJumpCondition := fun _ hG ↦
  computableGtPow_3 hG (computableGtPow_3 hG (Computable.const 99) Computable.id) Computable.id

end ExplicitBounds.EffectiveFormSteps
