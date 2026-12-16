import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.Sized

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimuraBounds.SizeBounds
open Filter
def powLePowRightOneLeTwo (P : ℕ → Prop) : EncArrTopEncData := ⟨fun R => ∀ c ≥ R, P c, fun h l c m => h c (l.trans m)⟩
def AddSubmonoidSubmoduleCarrier {α : Type} (b f : α → ℝ) : EncArrTopEncData := ⟨fun R => ∀ x, 2 ≤ b x → |f x| ≤ b x ^ R, fun h l x m =>
  (h x m).trans (pow_le_pow_right₀ (one_le_two.trans m) l)⟩
def n2Impl (X : ℕ) : ℝ := X + 2
def PullBindCondition {α : Type} (b : α → ℝ) (f : α → ℕ) : EncArrTopEncData := AddSubmonoidSubmoduleCarrier b fun x => f x
variable [Sc] {S : EncArrTopEncData} {i j n : ℕ} {P Q : ℕ → Prop} {α : Type} {b f g : α → ℝ} {u v : α → ℕ}
theorem mulIdentity_304 (h : ∀ᶠ c in atTop, P c) : matrixInProof_7 (powLePowRightOneLeTwo P) 0 subringInProof_5 P := .subringLinearMap h.exists fun R s => ⟨R, le_refl R, s R le_rfl⟩
theorem cLeI (h : ∀ᶠ c in atTop, P c) : matrixInProof_7 (powLePowRightOneLeTwo P) 0 subringInProof_5 fun a => ∀ c ≥ a, P c := .subringLinearMap (eventually_atTop.1 h) fun R s => ⟨R, le_refl R, s⟩
theorem valuationIdentity_2 {P : ℕ → ℕ → Prop} (h : ∀ e, ∀ᶠ c in atTop, P e c) (n : ℕ) : matrixInProof_7 (powLePowRightOneLeTwo fun c => ∀ e ≤ n, P e c) 0 subringInProof_5 fun c => ∀ e ≤ n, P e c :=
  mulIdentity_304 ((eventually_all_finite (Set.finite_le_nat n)).2 fun e _ => h e)
theorem matrixSubring_4 (h : ∃ c, P c) : matrixInProof_7 (powLePowRightOneLeTwo P) 0 subringInProof_5 P := .subringLinearMap h fun R s => ⟨R, le_refl R, s R le_rfl⟩
namespace Bd
instance instFunNat_8 [Bd S (powLePowRightOneLeTwo P) i] [Bd S (powLePowRightOneLeTwo Q) j] : Bd S (powLePowRightOneLeTwo fun c => P c ∧ Q c) (Nat.add i j) :=
  evalIdentity_31 (T := (powLePowRightOneLeTwo P).depGt (powLePowRightOneLeTwo Q)) fun _ h c m => ⟨h.1 c m, h.2 c m⟩
instance instFun_4 [Bd S (subringInProof_5 n) i] : Bd S (powLePowRightOneLeTwo fun c => n ≤ c) i := evalIdentity_31 (T := subringInProof_5 n) fun _ h _ m => le_trans h m
instance instFun_3 [Bd S (subringInProof_5 n.succ) i] : Bd S (powLePowRightOneLeTwo fun c => n < c) i := instFun_4
instance instFunNat_5 {P : ℕ → ℕ → Prop} [x : Bd S (subringInProof_5 n) i] [y : ∀ e, Bd (S.depGt (subringInProof_5 e)) (powLePowRightOneLeTwo (P e)) j] :
    Bd S (powLePowRightOneLeTwo fun c => ∀ e ≤ n, P e c) (Nat.add j i) := ⟨fun R h c m e l =>
  (y e).le _ ⟨S.mono h (rBound_3 i R), le_trans l (x.le R h)⟩ c ((addIdentity_45 j i R).ge.trans m)⟩
instance instFun_6 {f : ℝ → ℝ} [Bd S (AddSubmonoidSubmoduleCarrier (· + 2) f) i] : Bd S (powLePowRightOneLeTwo fun c => ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c) i :=
  evalIdentity_31 (T := AddSubmonoidSubmoduleCarrier (· + 2) f) fun _ h _ m x l => (AddSubmonoidSubmoduleCarrier (· + 2) f).mono h m x (le_add_of_nonneg_left l)
instance instFun {u : ℕ → ℕ} [Bd S (PullBindCondition (↑) u) i] : Bd S (powLePowRightOneLeTwo fun c => ∀ X, 2 ≤ X → u X ≤ X ^ c) i :=
  evalIdentity_31 (T := PullBindCondition (↑) u) fun _ h _ m X l => by
    exact_mod_cast (le_abs_self (u X : ℝ)).trans ((PullBindCondition (↑) u).mono h m X (by exact_mod_cast l))
instance instFun_7 {u : ℕ → ℕ} [Bd S (PullBindCondition n2Impl u) i] : Bd S (powLePowRightOneLeTwo fun c => ∀ X, u X ≤ (X + 2) ^ c) i :=
  evalIdentity_31 (T := PullBindCondition n2Impl u) fun _ h _ m X => by
    have := (le_abs_self (u X : ℝ)).trans ((PullBindCondition n2Impl u).mono h m X (le_add_of_nonneg_left X.cast_nonneg))
    rw [n2Impl] at this; exact_mod_cast this
theorem evalIdentitySubring (h : ∀ x, 2 ≤ b x → |f x| ≤ b x) : Bd S (AddSubmonoidSubmoduleCarrier b f) 2 :=
  evalIdentity_31 (T := subringInProof_5 (1 : ℕ)) fun _ l => (AddSubmonoidSubmoduleCarrier b f).mono (R := 1) (fun x m => (h x m).trans (pow_one _).ge) l
instance instFunNat_6 [Bd S (AddSubmonoidSubmoduleCarrier b f) i] [Bd S (AddSubmonoidSubmoduleCarrier b g) j] : Bd S (AddSubmonoidSubmoduleCarrier b fun x => f x + g x) (Nat.add 1 (Nat.add i j)) :=
  valuationBound_25 (T := AddSubmonoidSubmoduleCarrier b f) (U := AddSubmonoidSubmoduleCarrier b g) fun R h h' => (AddSubmonoidSubmoduleCarrier b _).mono (fun x m => (abs_add_le _ _).trans (by
    rw [pow_succ]; nlinarith [h x m, h' x m, (abs_nonneg _).trans (h x m)])) (finrankEqSubmodule R).2.2
instance instFunNat_7 [Bd S (AddSubmonoidSubmoduleCarrier b f) i] [Bd S (AddSubmonoidSubmoduleCarrier b g) j] : Bd S (AddSubmonoidSubmoduleCarrier b fun x => f x * g x) (Nat.add 1 (Nat.add i j)) :=
  valuationBound_25 (T := AddSubmonoidSubmoduleCarrier b f) (U := AddSubmonoidSubmoduleCarrier b g) fun R h h' => (AddSubmonoidSubmoduleCarrier b _).mono (fun x m => (abs_mul _ _).trans_le (by
    rw [pow_add]; exact mul_le_mul (h x m) (h' x m) (abs_nonneg _) ((abs_nonneg _).trans (h x m)))) (finrankEqSubmodule R).1
instance instFunNat_4 [Bd S (AddSubmonoidSubmoduleCarrier b f) i] [Bd S (subringInProof_5 n) j] : Bd S (AddSubmonoidSubmoduleCarrier b fun x => f x ^ n) (Nat.add 1 (Nat.add i j)) :=
  valuationBound_25 (T := AddSubmonoidSubmoduleCarrier b f) (U := subringInProof_5 n) fun R h h' => (AddSubmonoidSubmoduleCarrier b _).mono (fun x m => (abs_pow _ _).trans_le (by
    rw [pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (h x m) n)) ((Nat.mul_le_mul_left R h').trans (finrankEqSubmodule R).2.1)
instance instFun_13 [h : Bd S (PullBindCondition b u) i] : Bd S (AddSubmonoidSubmoduleCarrier b fun x => u x) i := h
instance instFun_14 : Bd S (AddSubmonoidSubmoduleCarrier (· + 2) fun x : ℝ => x) 2 := evalIdentitySubring fun x m => by rw [abs_of_nonneg (by linarith)]; linarith
instance instFun_10 {a : ℝ} [Bd S (subringInProof_5 a) i] : Bd S (AddSubmonoidSubmoduleCarrier b fun _ => a) i := evalIdentity_31 (T := subringInProof_5 a) fun R h x m =>
  le_trans h (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two m R))
theorem evalIdentityLeTrans_2 [h : Bd S (AddSubmonoidSubmoduleCarrier b f) i] (e : ∀ x, (u x : ℝ) = f x) : Bd S (PullBindCondition b u) i := (congrArg (fun f => Bd S (AddSubmonoidSubmoduleCarrier b f) i) (funext e)).mpr h
theorem evalIdentityLeTrans [Bd S (PullBindCondition b v) i] (e : ∀ x, u x ≤ v x) : Bd S (PullBindCondition b u) i := evalIdentity_31 (T := PullBindCondition b v) fun _ h x m =>
  le_trans (by simpa using e x) (h x m)
instance instFunNat_3 [Bd S (PullBindCondition b u) i] [Bd S (PullBindCondition b v) j] : Bd S (PullBindCondition b fun x => u x + v x) (Nat.add 1 (Nat.add i j)) :=
  evalIdentityLeTrans_2 (h := instFunNat_6) fun _ => Nat.cast_add _ _
instance instFunNat [Bd S (PullBindCondition b u) i] [Bd S (PullBindCondition b v) j] : Bd S (PullBindCondition b fun x => u x * v x) (Nat.add 1 (Nat.add i j)) :=
  evalIdentityLeTrans_2 (h := instFunNat_7) fun _ => Nat.cast_mul _ _
instance instFunNat_2 [Bd S (PullBindCondition b u) i] [Bd S (subringInProof_5 n) j] : Bd S (PullBindCondition b fun x => u x ^ n) (Nat.add 1 (Nat.add i j)) :=
  evalIdentityLeTrans_2 (h := instFunNat_4) fun _ => Nat.cast_pow _ _
instance instFun_8 [Bd S (PullBindCondition b u) i] : Bd S (PullBindCondition b fun x => u x - v x) i := evalIdentityLeTrans fun _ => Nat.sub_le _ _
instance instFun_9 [Bd S (PullBindCondition b u) i] : Bd S (PullBindCondition b fun x => u x / v x) i := evalIdentityLeTrans fun _ => Nat.div_le_self _ _
instance instMaxInProof_3 [Bd S (PullBindCondition b fun x => u x + v x) i] : Bd S (PullBindCondition b fun x => max (u x) (v x)) i :=
  evalIdentityLeTrans (v := fun x => u x + v x) fun _ => max_le le_self_add le_add_self
instance instFun_2 : Bd S (PullBindCondition (↑) fun X : ℕ => X) 2 := evalIdentitySubring fun X _ => (Nat.abs_cast X).le
instance instFun_15 : Bd S (PullBindCondition n2Impl fun X : ℕ => X) 2 := evalIdentitySubring fun X _ => (Nat.abs_cast X).trans_le (le_add_of_nonneg_right zero_le_two)
instance algebraMapEqA_4 [Bd S (subringInProof_5 n) i] : Bd S (PullBindCondition b fun _ => n) i := instFun_10
instance instFun_11 {f : ℝ → ℝ} [Bd S (AddSubmonoidSubmoduleCarrier (fun x => x) f) i] : Bd S (powLePowRightOneLeTwo fun c => ∀ x : ℝ, 2 ≤ x → f x ≤ x ^ c) i :=
  evalIdentity_31 (T := AddSubmonoidSubmoduleCarrier (fun x => x) f) fun _ h _ m x l => (le_abs_self _).trans ((AddSubmonoidSubmoduleCarrier (fun x => x) f).mono h m x l)
instance instFunFun : Bd S (AddSubmonoidSubmoduleCarrier (fun x => x) fun x : ℝ => x) 2 := evalIdentitySubring fun x m => (abs_of_nonneg (zero_le_two.trans m)).le
theorem evalIdentityAbsNeg [h : Bd S (AddSubmonoidSubmoduleCarrier b g) i] (e : ∀ x, f x = g x) : Bd S (AddSubmonoidSubmoduleCarrier b f) i := funext e ▸ h
instance instFun_12 [Bd S (AddSubmonoidSubmoduleCarrier b f) i] : Bd S (AddSubmonoidSubmoduleCarrier b fun x => -f x) i := evalIdentity_31 (T := AddSubmonoidSubmoduleCarrier b f) fun _ h x m => (abs_neg _).trans_le (h x m)
instance instFun_5 [Bd S (AddSubmonoidSubmoduleCarrier b fun x => f x + -g x) i] : Bd S (AddSubmonoidSubmoduleCarrier b fun x => f x - g x) i := evalIdentityAbsNeg fun _ => sub_eq_add_neg _ _
section
open Polynomial
variable {p q : ℝ[X]} {r s : ℕ[X]} {a : ℝ}
instance [Bd S (AddSubmonoidSubmoduleCarrier b fun x => p.eval (f x) + q.eval (f x)) i] : Bd S (AddSubmonoidSubmoduleCarrier b fun x => (p + q).eval (f x)) i := evalIdentityAbsNeg fun _ => eval_add
instance [Bd S (AddSubmonoidSubmoduleCarrier b fun x => p.eval (f x) * q.eval (f x)) i] : Bd S (AddSubmonoidSubmoduleCarrier b fun x => (p * q).eval (f x)) i := evalIdentityAbsNeg fun _ => eval_mul
instance [Bd S (AddSubmonoidSubmoduleCarrier b fun x => p.eval (f x) ^ n) i] : Bd S (AddSubmonoidSubmoduleCarrier b fun x => (p ^ n).eval (f x)) i := evalIdentityAbsNeg fun _ => eval_pow _
instance [Bd S (AddSubmonoidSubmoduleCarrier b f) i] : Bd S (AddSubmonoidSubmoduleCarrier b fun x => X.eval (f x)) i := evalIdentityAbsNeg fun _ => eval_X
instance [Bd S (subringInProof_5 a) i] : Bd S (AddSubmonoidSubmoduleCarrier b fun x => (C a).eval (f x)) i := evalIdentityAbsNeg (h := instFun_10) fun _ => eval_C
instance : Bd S (AddSubmonoidSubmoduleCarrier b fun x => (1 : ℝ[X]).eval (f x)) 2 := evalIdentityAbsNeg (h := instFun_10) fun _ => eval_one
instance [Bd S (subringInProof_5 n) i] : Bd S (AddSubmonoidSubmoduleCarrier b fun x => (n : ℝ[X]).eval (f x)) i := evalIdentityAbsNeg (h := instFun_10) fun _ => eval_natCast
instance [n.AtLeastTwo] [Bd S (subringInProof_5 n) i] : Bd S (AddSubmonoidSubmoduleCarrier b fun x => (OfNat.ofNat n : ℝ[X]).eval (f x)) i :=
  evalIdentityAbsNeg (g := fun _ => n) (h := instFun_10) fun _ => eval_natCast
instance [Bd S (PullBindCondition b fun x => r.eval (u x) + s.eval (u x)) i] : Bd S (PullBindCondition b fun x => (r + s).eval (u x)) i := evalIdentityLeTrans fun _ => eval_add.le
instance [Bd S (PullBindCondition b fun x => r.eval (u x) * s.eval (u x)) i] : Bd S (PullBindCondition b fun x => (r * s).eval (u x)) i := evalIdentityLeTrans fun _ => eval_mul.le
instance [Bd S (PullBindCondition b fun x => r.eval (u x) ^ n) i] : Bd S (PullBindCondition b fun x => (r ^ n).eval (u x)) i := evalIdentityLeTrans fun _ => (eval_pow _).le
instance [Bd S (PullBindCondition b u) i] : Bd S (PullBindCondition b fun x => X.eval (u x)) i := evalIdentityLeTrans fun _ => eval_X.le
instance [Bd S (subringInProof_5 n) i] : Bd S (PullBindCondition b fun x => (C n).eval (u x)) i := evalIdentityLeTrans (v := fun _ => n) fun _ => eval_C.le
instance : Bd S (PullBindCondition b fun x => (1 : ℕ[X]).eval (u x)) 2 := evalIdentityLeTrans (v := fun _ => 1) fun _ => eval_one.le
instance [Bd S (subringInProof_5 n) i] : Bd S (PullBindCondition b fun x => (n : ℕ[X]).eval (u x)) i := evalIdentityLeTrans (v := fun _ => n) fun _ => eval_natCast.le
instance [n.AtLeastTwo] [Bd S (subringInProof_5 n) i] : Bd S (PullBindCondition b fun x => (OfNat.ofNat n : ℕ[X]).eval (u x)) i :=
  evalIdentityLeTrans (v := fun _ => n) fun _ => eval_natCast.le
end
instance isHomogeneousEqMatrix {g : ℕ → ℕ} {a : ℕ} [Bd S (PullBindCondition n2Impl g) i] [Bd S (subringInProof_5 (max n a)) j] :
    Bd S (subringInProof_5 (g^[n] a)) (Nat.add 1 (Nat.add 1 (Nat.add i j))) :=
  up (T := .subringLinearMap fun M => g^[n] a ≤ (M + 2) ^ (M + 2)) (fun _ ⟨_, l, h⟩ => le_trans h (by gcongr; omega)) (x := valuationBound_25 (T := PullBindCondition n2Impl g)
    (U := subringInProof_5 (max n a)) fun R h h' => ⟨_, le_rfl, by
      have k : ∀ m, g^[m] a + 2 ≤ (R + 2) ^ (R + 2) ^ m := fun m => by
        induction m with
        | zero => simpa using le_of_max_le_right h'
        | succ m k =>
          have : g (g^[m] a) ≤ (g^[m] a + 2) ^ R := by
            have := (le_abs_self (g _ : ℝ)).trans (h (g^[m] a) (le_add_of_nonneg_left (Nat.cast_nonneg _)))
            rw [n2Impl] at this; exact_mod_cast this
          rw [Function.iterate_succ_apply', pow_succ _ m, pow_mul]
          refine le_trans ?_ (Nat.pow_le_pow_left k _)
          rw [pow_add]
          have := Nat.mul_le_mul_left ((g^[m] a + 2) ^ R) (Nat.pow_le_pow_left (Nat.le_add_left 2 (g^[m] a)) 2)
          have := Nat.one_le_pow R (g^[m] a + 2) (Nat.succ_pos _)
          omega
      exact le_self_add.trans ((k n).trans (powBoundInProof_29 (by have := (finrankEqSubmodule R).2.2; omega) (powBoundInProof_29 le_rfl (le_of_max_le_left h'))))⟩)
end Bd
def PbImpl (f : ℕ → ℕ) : Prop := matrixInProof_7 (powLePowRightOneLeTwo fun c => ∀ X, 2 ≤ X → f X ≤ X ^ c) 0 subringInProof_5 fun c => ∀ X, 2 ≤ X → f X ≤ X ^ c
def idealInProof_3 (f : ℕ → ℕ) : Prop := matrixInProof_7 (powLePowRightOneLeTwo fun c => ∀ X, f X ≤ (X + 2) ^ c) 0 subringInProof_5 fun c => ∀ X, f X ≤ (X + 2) ^ c
namespace PbImpl
variable {u v : ℕ → ℕ}
theorem const (n : ℕ) : PbImpl fun _ => n := matrixSubring_4 ⟨n, fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)⟩
theorem idImpl : PbImpl fun X => X := matrixSubring_4 ⟨1, fun _ _ => (pow_one _).ge⟩
theorem mul (h : PbImpl u) (h' : PbImpl v) : PbImpl fun X => u X * v X := let ⟨c, a⟩ := h.toLexIdentity; let ⟨d, b⟩ := h'.toLexIdentity
  matrixSubring_4 ⟨c + d, fun X l => pow_add X c d ▸ Nat.mul_le_mul (a X l) (b X l)⟩
theorem pow (n : ℕ) (h : PbImpl u) : PbImpl fun X => u X ^ n := let ⟨c, a⟩ := h.toLexIdentity
  matrixSubring_4 ⟨c * n, fun X l => pow_mul X c n ▸ Nat.pow_le_pow_left (a X l) n⟩
theorem add (h : PbImpl u) (h' : PbImpl v) : PbImpl fun X => u X + v X := let ⟨c, a⟩ := h.toLexIdentity; let ⟨d, b⟩ := h'.toLexIdentity
  matrixSubring_4 ⟨c + d + 1, fun X l => by
    have a := (a X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c d))
    have b := (b X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left d c))
    rw [pow_succ]; nlinarith⟩
end PbImpl

end PureShimuraBounds.SizeBounds
