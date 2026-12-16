import Mathlib

noncomputable section

namespace Arithmetic.EffectiveFormImpl

class CardNatAbsCondition (α : Type) where
  sz : α → ℕ

export CardNatAbsCondition (sz)

instance : CardNatAbsCondition ℕ := ⟨id⟩
instance : CardNatAbsCondition ℤ := ⟨Int.natAbs⟩
instance : CardNatAbsCondition ℝ := ⟨fun x => ⌈|x|⌉₊⟩
instance : CardNatAbsCondition Unit := ⟨fun _ => 0⟩
instance {α β : Type} [CardNatAbsCondition α] [CardNatAbsCondition β] : CardNatAbsCondition (α × β) := ⟨fun p => sz p.1 + sz p.2⟩
instance {α : Type} [CardNatAbsCondition α] {J : α → Type} : CardNatAbsCondition (Σ a, J a) := ⟨fun p => sz p.1⟩
instance {α : Type} [CardNatAbsCondition α] {p : α → Prop} : CardNatAbsCondition (Subtype p) := ⟨fun a => sz a.1⟩

variable {α β γ : Type} [CardNatAbsCondition α] [CardNatAbsCondition β] [CardNatAbsCondition γ]

@[fun_prop]
def lamInProof (f : α → β) : Prop := ∃ B : ℕ → ℕ, Computable B ∧ Monotone B ∧ ∀ a, sz (f a) ≤ B (sz a)

def FormsNcardCondition (J : α → Type) : Prop := (∀ a, Finite (J a)) ∧ lamInProof fun a => Nat.card (J a)

def primrecInProof_2 {σ : Type} (p : MvPolynomial σ ℤ) : ℕ := p.totalDegree + ∑ m ∈ p.support, (p.coeff m).natAbs

@[simp] theorem subalgebraMatrix_2 (n : ℕ) : sz n = n := rfl
theorem natAbsIdentity_20 (n : ℤ) : sz n = n.natAbs := rfl
theorem leCeilCeilLeEq_2 (x : ℝ) : sz x = ⌈|x|⌉₊ := rfl
@[simp] theorem addIdentity_763 (p : α × β) : sz p = sz p.1 + sz p.2 := rfl
@[simp] theorem leCeilCeilLeEq {J : α → Type} (p : Σ a, J a) : sz p = sz p.1 := rfl
theorem leCeilCeilLeLe (x : ℝ) : |x| ≤ (sz x : ℕ) := Nat.le_ceil _
theorem iffCeilLe {x : ℝ} {n : ℕ} : sz x ≤ n ↔ |x| ≤ n := Nat.ceil_le

theorem computableGtRange_5 {B : ℕ → ℕ} (h : Computable B) : Computable fun n => ∑ i ∈ Finset.range (n + 1), B i := by
  have : Computable fun n : ℕ => (Nat.rec (B 0) (fun i s => s + B (i + 1)) n : ℕ) :=
    Computable.nat_rec Computable.id (Computable.const (B 0))
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (h.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂
  refine this.of_eq fun n => ?_
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

namespace lamInProof

theorem memLpOfBound {f : α → β} {B : ℕ → ℕ} (h : Computable B) (le : ∀ a, sz (f a) ≤ B (sz a)) : lamInProof f :=
  ⟨_, computableGtRange_5 h, fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h)), fun a =>
    (le a).trans (Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ _))⟩

theorem lamInProof_17 {B : ℕ → ℕ} (h : Computable B) : lamInProof B := memLpOfBound h fun _ => le_rfl

theorem lamInProof_14 {f : α → β} {g : α → γ} (h : lamInProof g) (le : ∀ a, sz (f a) ≤ sz (g a)) : lamInProof f :=
  let ⟨B, c, m, b⟩ := h; ⟨B, c, m, fun a => (le a).trans (b a)⟩

theorem lamInProof_2 {f g : α → ℕ} (h : lamInProof g) (le : ∀ a, f a ≤ g a) : lamInProof f := h.lamInProof_14 le

theorem lamInProof_28 {f g : α → ℝ} (h : lamInProof g) (le : ∀ a, |f a| ≤ g a) : lamInProof f :=
  h.lamInProof_14 fun a => Nat.ceil_mono ((le a).trans (le_abs_self _))

@[fun_prop] theorem id' : lamInProof fun a : α => a := ⟨id, Computable.id, monotone_id, fun _ => le_rfl⟩

@[fun_prop] theorem const (b : β) : lamInProof fun _ : α => b :=
  ⟨fun _ => sz b, Computable.const _, monotone_const, fun _ => le_rfl⟩

@[fun_prop] theorem comp {f : β → γ} {g : α → β} (hf : lamInProof f) (hg : lamInProof g) : lamInProof fun a => f (g a) :=
  let ⟨B, c, m, b⟩ := hf; let ⟨B', c', m', b'⟩ := hg
  ⟨fun n => B (B' n), c.comp c', m.comp m', fun a => (b _).trans (m (b' a))⟩

@[fun_prop] theorem size {f : α → β} (h : lamInProof f) : lamInProof fun a => sz (f a) := h

@[fun_prop] theorem computableGt {f : α → β × γ} (h : lamInProof f) : lamInProof fun a => (f a).1 := h.lamInProof_14 fun _ => Nat.le_add_right _ _

@[fun_prop] theorem snd {f : α → β × γ} (h : lamInProof f) : lamInProof fun a => (f a).2 := h.lamInProof_14 fun _ => Nat.le_add_left _ _

@[fun_prop] theorem add {f g : α → ℕ} (hf : lamInProof f) (hg : lamInProof g) : lamInProof fun a => f a + g a :=
  let ⟨B, c, m, b⟩ := hf; let ⟨B', c', m', b'⟩ := hg
  ⟨fun n => B n + B' n, Primrec.nat_add.to_comp.comp c c', m.add m', fun a => Nat.add_le_add (b a) (b' a)⟩

@[fun_prop] theorem evalEqZero {f : α → β} {g : α → γ} (hf : lamInProof f) (hg : lamInProof g) : lamInProof fun a => (f a, g a) :=
  hf.size.add hg.size

@[fun_prop] theorem matrixGt_2 {J : β → Type} {f : α → Σ b, J b} (h : lamInProof f) : lamInProof fun a => (f a).1 := h

theorem lamGt_5 {J : β → Type} {f : α → β} (h : lamInProof f) (j : ∀ a, J (f a)) :
    lamInProof fun a => (⟨f a, j a⟩ : Σ b, J b) := h

@[fun_prop] theorem val {p : β → Prop} {f : α → Subtype p} (h : lamInProof f) : lamInProof fun a => (f a).1 := h

@[fun_prop] theorem mul {f g : α → ℕ} (hf : lamInProof f) (hg : lamInProof g) : lamInProof fun a => f a * g a :=
  let ⟨B, c, m, b⟩ := hf; let ⟨B', c', m', b'⟩ := hg
  ⟨fun n => B n * B' n, Primrec.nat_mul.to_comp.comp c c', m.mul' m', fun a => Nat.mul_le_mul (b a) (b' a)⟩

@[fun_prop] theorem pow {f g : α → ℕ} (hf : lamInProof f) (hg : lamInProof g) : lamInProof fun a => f a ^ g a :=
  let ⟨B, c, m, b⟩ := hf; let ⟨B', c', m', b'⟩ := hg
  have le {x y x' y' : ℕ} (h : x ≤ x' + 1) (h' : y ≤ y') : x ^ y ≤ (x' + 1) ^ y' :=
    (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) h')
  ⟨fun n => (B n + 1) ^ B' n, (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp (Computable.succ.comp c) c',
    fun _ _ h => le (Nat.succ_le_succ (m h)) (m' h), fun a => le ((b a).trans (Nat.le_succ _)) (b' a)⟩

@[fun_prop] theorem intermediateFieldGt {f g : α → ℕ} (hf : lamInProof f) : lamInProof fun a => f a - g a := hf.lamInProof_2 fun _ => Nat.sub_le _ _

@[fun_prop] theorem evalLePow {f g : α → ℕ} (hf : lamInProof f) : lamInProof fun a => f a / g a := hf.lamInProof_2 fun _ => Nat.div_le_self _ _

@[fun_prop] theorem max {f g : α → ℕ} (hf : lamInProof f) (hg : lamInProof g) : lamInProof fun a => max (f a) (g a) :=
  (hf.add hg).lamInProof_2 fun _ => by omega

@[fun_prop] theorem instFactorialMax {f : α → ℕ} (hf : lamInProof f) : lamInProof fun a => (f a).factorial :=
  (hf.pow hf).lamInProof_2 fun _ => Nat.factorial_le_pow _

@[fun_prop] theorem ofRealIdentity_3 {f : α → ℕ} (hf : lamInProof f) : lamInProof fun a => (f a : ℝ) :=
  hf.lamInProof_14 fun _ => iffCeilLe.2 (by simp)

@[fun_prop] theorem lamGt_14 {f : α → ℕ} (hf : lamInProof f) : lamInProof fun a => (f a : ℤ) := hf

@[fun_prop] theorem lamGt_21 {f : α → ℤ} (hf : lamInProof f) : lamInProof fun a => -f a :=
  hf.lamInProof_14 fun _ => (Int.natAbs_neg _).le

@[fun_prop] theorem computableGtNatAbs {f : α → ℤ} (hf : lamInProof f) : lamInProof fun a => (f a).natAbs := hf

@[fun_prop] theorem primeLogbPrime {f : α → ℝ} (hf : lamInProof f) : lamInProof fun a => ⌈f a⌉₊ :=
  hf.lamInProof_14 fun a => Nat.ceil_mono (le_abs_self (f a))

@[fun_prop] theorem mulIdentityNatAbs {f : α → ℝ} (hf : lamInProof f) : lamInProof fun a => |f a| := hf.lamInProof_14 fun _ => by simp [leCeilCeilLeEq_2]

@[fun_prop] theorem existsCharZeroIsAlgClosed {f : α → ℝ} (hf : lamInProof f) : lamInProof fun a => -f a := hf.lamInProof_14 fun _ => by simp [leCeilCeilLeEq_2]

@[fun_prop] theorem lamGtAdd {f g : α → ℝ} (hf : lamInProof f) (hg : lamInProof g) : lamInProof fun a => f a + g a :=
  (hf.size.add hg.size).lamInProof_14 fun _ => iffCeilLe.2 ((abs_add_le _ _).trans (by
    simpa using add_le_add (leCeilCeilLeLe _) (leCeilCeilLeLe _)))

@[fun_prop] theorem lamGtSub {f g : α → ℝ} (hf : lamInProof f) (hg : lamInProof g) : lamInProof fun a => f a - g a := by
  simpa [sub_eq_add_neg] using hf.lamGtAdd hg.existsCharZeroIsAlgClosed

@[fun_prop] theorem lamGtMul {f g : α → ℝ} (hf : lamInProof f) (hg : lamInProof g) : lamInProof fun a => f a * g a :=
  (hf.size.mul hg.size).lamInProof_14 fun _ => iffCeilLe.2 (by
    simpa [abs_mul] using mul_le_mul (leCeilCeilLeLe _) (leCeilCeilLeLe _) (abs_nonneg _) (Nat.cast_nonneg _))

@[fun_prop] theorem lamGtPow {f : α → ℝ} {g : α → ℕ} (hf : lamInProof f) (hg : lamInProof g) : lamInProof fun a => f a ^ g a :=
  (hf.size.pow hg).lamInProof_14 fun _ => iffCeilLe.2 (by
    simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (leCeilCeilLeLe _) _)

@[fun_prop] theorem lamGtMax {f g : α → ℝ} (hf : lamInProof f) (hg : lamInProof g) : lamInProof fun a => Max.max (f a) (g a) :=
  (hf.mulIdentityNatAbs.lamGtAdd hg.mulIdentityNatAbs).lamInProof_28 fun _ => (abs_max_le_max_abs_abs).trans
    (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))

@[fun_prop] theorem exp {f : α → ℝ} (hf : lamInProof f) : lamInProof fun a => Real.exp (f a) :=
  ((const (Real.exp 1)).lamGtPow hf.size).lamInProof_28 fun a => by
    rw [Real.abs_exp, ← Real.exp_nat_mul, mul_one]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (leCeilCeilLeLe _))

@[fun_prop] theorem lamGt_16 {f : α → ℝ} (hf : lamInProof f) (c : ℝ) : lamInProof fun a => f a / c := hf.lamGtMul (const c⁻¹)

theorem lamGtLog {f : α → ℕ} (hf : lamInProof f) : lamInProof fun a => Real.log (f a) :=
  hf.ofRealIdentity_3.lamInProof_28 fun a => by
    rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
    exact Real.log_le_self (Nat.cast_nonneg _)

theorem valuationBound_8 {f : α → ℝ} (hf : lamInProof f) (hi : lamInProof fun a => (f a)⁻¹) : lamInProof fun a => Real.log (f a) :=
  (hf.mulIdentityNatAbs.lamGtAdd hi.mulIdentityNatAbs).lamInProof_28 fun a => by
    have h1 := Real.log_le_self (abs_nonneg (f a))
    have h2 := Real.log_le_self (abs_nonneg (f a)⁻¹)
    rw [Real.log_abs] at h1 h2
    rw [Real.log_inv] at h2
    have := abs_nonneg (f a)
    have := abs_nonneg (f a)⁻¹
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem iocLeB {J : α → Type} {f : (Σ a, J a) → β} (h : lamInProof f) :
    ∃ c : α → ℕ, lamInProof c ∧ ∀ a j, sz (f ⟨a, j⟩) ≤ c a :=
  let ⟨B, c, m, b⟩ := h; ⟨fun a => B (sz a), ⟨B, c, m, fun _ => le_rfl⟩, fun a j => b ⟨a, j⟩⟩

theorem bound {f : α → ℝ} (h : lamInProof f) : ∃ B : ℕ → ℕ, lamInProof B ∧ Monotone B ∧ ∀ a, |f a| ≤ B (sz a) :=
  let ⟨B, c, m, b⟩ := h; ⟨B, lamInProof_17 c, m, fun a => iffCeilLe.1 (b a)⟩

theorem iterate {G : ℕ → ℕ} (h : lamInProof G) : ∃ H : ℕ → ℕ, lamInProof H ∧ Monotone H ∧ ∀ (x : ℕ → ℕ) (n b : ℕ), n ≤ b → x 0 ≤ b →
    (∀ i < n, ∃ c ≤ x i + b, x (i + 1) ≤ G c) → x n ≤ H b := by
  obtain ⟨B, c, m, le⟩ := h
  let F : ℕ → ℕ → ℕ := fun b n => Nat.rec b (fun _ s => s + B (s + b)) n
  have cF : Computable fun b => F b b := Computable.nat_rec Computable.id Computable.id
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd) (c.comp
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd) Computable.fst))).to₂
  obtain ⟨H, cH, logInProof_21, logInProof_23⟩ := lamInProof_17 cF
  refine ⟨H, lamInProof_17 cH, logInProof_21, fun x n b hn h0 hs => le_trans ?_ (logInProof_23 b)⟩
  have mono : Monotone (F b) := monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _
  refine le_trans ?_ (mono hn)
  clear hn
  induction n with
  | zero => exact h0
  | succ n ih =>
    obtain ⟨c, h1, h2⟩ := hs n (Nat.lt_succ_self n)
    have := ih fun i hi => hs i (Nat.lt_succ_of_lt hi)
    exact h2.trans ((le c).trans ((m (h1.trans (Nat.add_le_add_right this b))).trans (Nat.le_add_left _ _)))

end lamInProof

namespace FormsNcardCondition
variable {J J' : α → Type}

theorem fin {n : α → ℕ} (h : lamInProof n) : FormsNcardCondition fun a => Fin (n a) := ⟨fun _ => inferInstance, by simpa using h⟩

theorem const (ι : Type) [Finite ι] : FormsNcardCondition fun _ : α => ι := ⟨fun _ => inferInstance, .const _⟩

theorem comp (h : FormsNcardCondition J) {f : β → α} (hf : lamInProof f) : FormsNcardCondition fun b => J (f b) := ⟨fun _ => h.1 _, h.2.comp hf⟩

theorem injectiveAdjoinRoot (h : FormsNcardCondition J) (e : ∀ a, J' a → J a) (he : ∀ a, Function.Injective (e a)) : FormsNcardCondition J' :=
  have := h.1; ⟨fun a => .of_injective _ (he a), h.2.lamInProof_2 fun a => Nat.card_le_card_of_injective _ (he a)⟩

theorem subtypeValInjectiveGt (h : FormsNcardCondition J) (p : ∀ a, J a → Prop) : FormsNcardCondition fun a => {j // p a j} :=
  h.injectiveAdjoinRoot (fun _ j => j.1) fun _ => Subtype.val_injective

theorem inlMemInr (h : FormsNcardCondition J) (h' : FormsNcardCondition J') : FormsNcardCondition fun a => J a × J' a :=
  have := h.1; have := h'.1; ⟨fun _ => inferInstance, by simpa using h.2.mul h'.2⟩

theorem mprInProof (h : FormsNcardCondition J) (h' : FormsNcardCondition J') : FormsNcardCondition fun a => J a ⊕ J' a :=
  have := h.1; have := h'.1; ⟨fun _ => inferInstance, by simpa using h.2.add h'.2⟩

theorem option (h : FormsNcardCondition J) : FormsNcardCondition fun a => Option (J a) :=
  have := h.1; ⟨fun _ => inferInstance, by simpa using h.2.add (.const 1)⟩

theorem cardFunGt (h : FormsNcardCondition J) (h' : FormsNcardCondition J') : FormsNcardCondition fun a => J a → J' a :=
  have := h.1; have := h'.1; ⟨fun _ => inferInstance, by simpa [Nat.card_fun] using h'.2.pow h.2⟩

theorem cMemAdjoin (h : FormsNcardCondition J) : FormsNcardCondition fun a => Finset (J a) :=
  (h.cardFunGt (const Prop)).injectiveAdjoinRoot (fun _ s j => j ∈ s) fun _ _ _ e => Finset.ext fun j => iff_of_eq (congrFun e j)

theorem matrixGt_2 (h : FormsNcardCondition J) {I : ∀ a, J a → Type} (h' : FormsNcardCondition fun p : Σ a, J a => I p.1 p.2) : FormsNcardCondition fun a => Σ j, I a j := by
  have := h.1
  have f : ∀ a j, Finite (I a j) := fun a j => h'.1 ⟨a, j⟩
  obtain ⟨c, algebraMapIdentity_3, hc⟩ := h'.2.iocLeB
  refine ⟨fun _ => inferInstance, (h.2.mul algebraMapIdentity_3).lamInProof_2 fun a => ?_⟩
  have := Fintype.ofFinite (J a)
  rw [Nat.card_sigma, Nat.card_eq_fintype_card]
  exact (Finset.sum_le_card_nsmul _ _ _ fun j _ => hc a j).trans (by simp)

end FormsNcardCondition

example (f : ℕ × ℝ → ℝ) (hf : lamInProof f) : lamInProof fun p : ℕ × ℕ × ℝ => f (p.1 ^ 2 + p.2.1, p.2.2 * (p.1 + 1)) + 3 * p.1 := by
  fun_prop

end Arithmetic.EffectiveFormImpl
