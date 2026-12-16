import Mathlib.Computability.Partrec
import P.ExplicitAbelianVarieties.ThetaConstants.TowerConst

namespace ExplicitBounds.NatRecIntEquivNatTheory.IntEquivNatListReverseTheory

attribute [fun_prop] Computable

variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

@[fun_prop] theorem computableGtA_2 : Computable fun a : α => a := Computable.id

@[fun_prop] theorem computableGtS (s : σ) : Computable fun _ : α => s := Computable.const s

@[fun_prop] theorem computableGt_260 {f : β → σ} {g : α →
    β} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f (g a) := hf.comp hg

@[fun_prop] theorem computableGt_44 {f : α → β × γ} (hf : Computable f) :
    Computable fun a => (f a).1 :=
  Computable.fst.comp hf

@[fun_prop] theorem computableGt_23 {f : α → β × γ} (hf : Computable f) :
    Computable fun a => (f a).2 :=
  Computable.snd.comp hf

theorem computableGt_263 {f : β → γ → σ} (h : Primrec₂ f) {g : α → β} {k : α →
    γ} (hg : Computable g)
    (hk : Computable k) : Computable fun a => f (g a) (k a) := h.to_comp.comp hg hk

section Nat
variable {f g : α → ℕ} (hf : Computable f) (hg : Computable g)
include hf

@[fun_prop] theorem computableGtSucc_2 : Computable fun a => (f a).succ := Computable.succ.comp hf

@[fun_prop] theorem computableGtRange_4 : Computable fun a => List.range (f a) :=
  Primrec.list_range.to_comp.comp hf

@[fun_prop] theorem computableGtFactorial_3 : Computable fun a => (f a).factorial :=
  (Computable.nat_rec hf (Computable.const 1) (h := fun _ x => (x.1 + 1) * x.2)
    (computableGt_263 Primrec.nat_mul (computableGtSucc_2
      (computableGt_44 Computable.snd)) (computableGt_23 Computable.snd))).of_eq fun a => by
    induction f a with
    | zero => rfl
    | succ n ih => simp [Nat.factorial, ← ih]

include hg

@[fun_prop] theorem computableGtAdd : Computable fun a => f a + g a :=
  computableGt_263 Primrec.nat_add hf hg

@[fun_prop] theorem computableGtSub_5 : Computable fun a => f a - g a :=
  computableGt_263 Primrec.nat_sub hf hg

@[fun_prop] theorem computableGtMul : Computable fun a => f a * g a :=
  computableGt_263 Primrec.nat_mul hf hg

@[fun_prop] theorem computableGtPow_4 : Computable fun a => f a ^ g a :=
  computableGt_263 (Primrec₂.unpaired'.1 Nat.Primrec.pow) hf hg

end Nat

@[fun_prop] theorem computableGtPow_8 {h : α → σ → σ} {n : α → ℕ} {g : α → σ}
    (hh : Computable fun x : α × σ => h x.1 x.2) (hn : Computable n) (hg : Computable g) :
    Computable fun a => (h a)^[n a] (g a) :=
  (Computable.nat_rec hn hg (h := fun a x => h a x.2)
    (hh.comp (Computable.fst.pair (computableGt_23 Computable.snd)))).of_eq fun a => by
    induction n a with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ← ih]

section List
variable {f g : α → List β} (hf : Computable f)
include hf

@[fun_prop] theorem computableGt_183 {x : α → β} (hx : Computable x) :
    Computable fun a => x a :: f a :=
  Computable.list_cons.comp hx hf

@[fun_prop] theorem computableGt_235 : Computable fun a => (f a).length :=
  Computable.list_length.comp hf

@[fun_prop] theorem computableGtReverse_3 : Computable fun a => (f a).reverse :=
  Computable.list_reverse.comp hf

@[fun_prop] theorem computableGtFoldl_3 {h : α → σ → β → σ} {s : α → σ}
    (hh : Computable fun x : α × σ × β => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldl (h a) (s a) := by
  have h1 : Computable₂ fun (a : α) (x : ℕ × σ) =>
      (Option.casesOn (f a)[x.1]? x.2 (h a x.2) : σ) :=
    Computable.option_casesOn (o := fun y : α × ℕ × σ => (f y.1)[y.2.1]?)
      (Computable.list_getElem?.comp (hf.comp Computable.fst) (computableGt_44 Computable.snd))
      (computableGt_23 Computable.snd)
      (hh.comp ((computableGt_44 Computable.fst).pair
        ((computableGt_23 (computableGt_23 Computable.fst)).pair Computable.snd)))
  refine (Computable.nat_rec (computableGt_235 hf) hs h1).of_eq fun a => ?_
  suffices ∀ n, Nat.rec (motive := fun _ => σ) (s a)
      (fun y IH => (Option.casesOn (f a)[y]? IH (h a IH) : σ)) n =
      ((f a).take n).foldl (h a) (s a) by simpa using this (f a).length
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.take_add_one, List.foldl_append, ← ih]
    cases h2 : (f a)[n]? <;> simp [h2]

@[fun_prop] theorem computableGtFoldr {h : α → β → σ → σ} {s : α → σ}
    (hh : Computable fun x : α × β × σ => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldr (h a) (s a) :=
  (computableGtFoldl_3 (computableGtReverse_3 hf) (h := fun a x y => h a y x)
    (hh.comp (Computable.fst.pair ((computableGt_23 Computable.snd).pair
      (computableGt_44 Computable.snd)))) hs).of_eq
    fun a => by simp [List.foldl_reverse]

@[fun_prop] theorem computableGt_14 {h : α → β → σ} (hh : Computable fun x : α × β =>
    h x.1 x.2) :
    Computable fun a => (f a).map (h a) :=
  (computableGtFoldr hf (h := fun a b l => h a b :: l) (s := fun _ => [])
    (computableGt_183 (computableGt_23 Computable.snd)
      (hh.comp (Computable.fst.pair (computableGt_44 Computable.snd))))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

end List

@[fun_prop] theorem computableGtSum_2 {f : α → List ℕ} (hf : Computable f) :
    Computable fun a => (f a).sum :=
  (computableGtFoldr hf (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by
    fun_prop)).of_eq
    fun a => by induction f a <;> simp [*]

end ExplicitBounds.NatRecIntEquivNatTheory.IntEquivNatListReverseTheory

section

namespace ExplicitBounds.NatRecIntEquivNatTheory.EncodablePrimcodableTheory

open Encodable
variable {α : Type*} [Primcodable α]

theorem encodeEqMul_4 (n : ℕ) : encode (n : ℤ) = 2 * n := by
  change Equiv.intEquivNat (Int.ofNat n) = _
  simp only [Equiv.intEquivNat, Equiv.intEquivNatSumNat, Equiv.trans_apply,
    Equiv.natSumNatEquivNat_apply, Equiv.coe_fn_mk, Sum.elim_inl]

theorem encodeEqAdd (n : ℕ) : encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = _
  simp [Equiv.intEquivNat, Equiv.intEquivNatSumNat]

theorem primrecGt_15 : Primrec (fun n : ℕ => (n : ℤ)) :=
  Primrec.encode_iff.1 (Primrec.nat_double.of_eq fun n => (encodeEqMul_4 n).symm)

theorem primrecNegSucc_2 : Primrec Int.negSucc :=
  Primrec.encode_iff.1 (Primrec.nat_double_succ.of_eq fun n => (encodeEqAdd n).symm)

theorem primrecGtSub_3 {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a : ℤ) - (g a : ℤ)) := by
  have h : Primrec (fun a => if g a ≤ f a then ((f a - g a : ℕ) : ℤ)
      else Int.negSucc (g a - f a - 1)) :=
    Primrec.ite (Primrec.nat_le.comp hg hf) (primrecGt_15.comp (Primrec.nat_sub.comp hf hg))
      (primrecNegSucc_2.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hg hf)
        (Primrec.const 1)))
  refine h.of_eq fun a => ?_
  split_ifs <;> omega

theorem primrecSubring_2 : Primrec subringInProof_83 :=
  Primrec.list_map (Primrec.list_range.comp Primrec.nat_double_succ)
    (Primrec₂.mk (primrecGtSub_3 Primrec.snd Primrec.fst))

end ExplicitBounds.NatRecIntEquivNatTheory.EncodablePrimcodableTheory

namespace ExplicitBounds.NatRecIntEquivNatTheory.NatRecNatMulTheory

attribute [fun_prop] Computable
variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

@[fun_prop] theorem computableGtA : Computable fun a : α => a := Computable.id

@[fun_prop] theorem computableGtConst (s : σ) : Computable fun _ : α => s := Computable.const s

@[fun_prop] theorem computableGtAdd_7 {f : β → σ} {g : α →
    β} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f (g a) := hf.comp hg

@[fun_prop] theorem computableGt_186 {f : α → β × γ} (hf : Computable f) :
    Computable fun a => (f a).1 :=
  Computable.fst.comp hf

@[fun_prop] theorem computableGt_253 {f : α → β × γ} (hf : Computable f) :
    Computable fun a => (f a).2 :=
  Computable.snd.comp hf

theorem computableGt_141 {f : β → γ → σ} (h : Primrec₂ f) {g : α → β} {k : α →
    γ} (hg : Computable g)
    (hk : Computable k) : Computable fun a => f (g a) (k a) := h.to_comp.comp hg hk

section Nat
variable {f g : α → ℕ} (hf : Computable f) (hg : Computable g)
include hf

@[fun_prop] theorem computableGtSucc : Computable fun a => (f a).succ := Computable.succ.comp hf

@[fun_prop] theorem computableGtRange_20 : Computable fun a => List.range (f a) :=
  Primrec.list_range.to_comp.comp hf

@[fun_prop] theorem computableGtSubring : Computable fun a => EncodablePrimcodableTheory.subringInProof_83 (f a) :=
  EncodablePrimcodableTheory.primrecSubring_2.to_comp.comp hf

@[fun_prop] theorem computableGtFactorial_2 : Computable fun a => (f a).factorial :=
  (Computable.nat_rec hf (Computable.const 1) (h := fun _ x => (x.1 + 1) * x.2)
    (computableGt_141 Primrec.nat_mul (computableGtSucc (computableGt_186 Computable.snd))
      (computableGt_253 Computable.snd))).of_eq fun a => by
    induction f a with
    | zero => rfl
    | succ n ih => simp [Nat.factorial, ← ih]

include hg

@[fun_prop] theorem computableGt_6 : Computable fun a => f a + g a :=
  computableGt_141 Primrec.nat_add hf hg

@[fun_prop] theorem computableGt_5 : Computable fun a => f a * g a :=
  computableGt_141 Primrec.nat_mul hf hg

@[fun_prop] theorem computableGt_7 : Computable fun a => f a ^ g a :=
  computableGt_141 (Primrec₂.unpaired'.1 Nat.Primrec.pow) hf hg

end Nat

@[fun_prop] theorem computableGtPow_3 {h : α → σ → σ} {n : α → ℕ} {g : α → σ}
    (hh : Computable fun x : α × σ => h x.1 x.2) (hn : Computable n) (hg : Computable g) :
    Computable fun a => (h a)^[n a] (g a) :=
  (Computable.nat_rec hn hg (h := fun a x => h a x.2)
    (hh.comp (Computable.fst.pair (computableGt_253 Computable.snd)))).of_eq fun a => by
    induction n a with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ← ih]

section List
variable {f g : α → List β} (hf : Computable f)
include hf

@[fun_prop] theorem computableGt_175 {x : α → β} (hx : Computable x) :
    Computable fun a => x a :: f a :=
  Computable.list_cons.comp hx hf

@[fun_prop] theorem computableGt_190 (hg : Computable g) : Computable fun a => f a ++ g a :=
  Computable.list_append.comp hf hg

@[fun_prop] theorem computableGt_60 : Computable fun a => (f a).length :=
  Computable.list_length.comp hf

@[fun_prop] theorem computableGtReverse_2 : Computable fun a => (f a).reverse :=
  Computable.list_reverse.comp hf

@[fun_prop] theorem computableGtFoldl {h : α → σ → β → σ} {s : α → σ}
    (hh : Computable fun x : α × σ × β => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldl (h a) (s a) := by
  have h1 : Computable₂ fun (a : α) (x : ℕ × σ) =>
      (Option.casesOn (f a)[x.1]? x.2 (h a x.2) : σ) :=
    Computable.option_casesOn (o := fun y : α × ℕ × σ => (f y.1)[y.2.1]?)
      (Computable.list_getElem?.comp (hf.comp Computable.fst) (computableGt_186 Computable.snd))
      (computableGt_253 Computable.snd)
      (hh.comp ((computableGt_186 Computable.fst).pair
        ((computableGt_253 (computableGt_253 Computable.fst)).pair Computable.snd)))
  refine (Computable.nat_rec (computableGt_60 hf) hs h1).of_eq fun a => ?_
  suffices ∀ n, Nat.rec (motive := fun _ => σ) (s a)
      (fun y IH => (Option.casesOn (f a)[y]? IH (h a IH) : σ)) n =
      ((f a).take n).foldl (h a) (s a) by simpa using this (f a).length
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.take_add_one, List.foldl_append, ← ih]
    cases h2 : (f a)[n]? <;> simp [h2]

@[fun_prop] theorem computableGtFoldr_3 {h : α → β → σ → σ} {s : α → σ}
    (hh : Computable fun x : α × β × σ => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldr (h a) (s a) :=
  (computableGtFoldl (computableGtReverse_2 hf) (h := fun a x y => h a y x)
    (hh.comp (Computable.fst.pair ((computableGt_253 Computable.snd).pair
      (computableGt_186 Computable.snd)))) hs).of_eq
    fun a => by simp [List.foldl_reverse]

@[fun_prop] theorem computableGt_57 {h : α → β → σ} (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).map (h a) :=
  (computableGtFoldr_3 hf (h := fun a b l => h a b :: l) (s := fun _ => [])
    (computableGt_175 (computableGt_253 Computable.snd)
      (hh.comp (Computable.fst.pair (computableGt_186 Computable.snd))))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

@[fun_prop] theorem computableGtFlatMap_4 {h : α → β → List σ} (hh : Computable fun x : α × β =>
    h x.1 x.2) :
    Computable fun a => (f a).flatMap (h a) :=
  (computableGtFoldr_3 hf (h := fun a b l => h a b ++ l) (s := fun _ => [])
    (computableGt_190 (hh.comp (Computable.fst.pair (computableGt_186 Computable.snd)))
      (computableGt_253 Computable.snd))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

end List

@[fun_prop] theorem computableGtSum_4 {f : α → List ℕ} (hf : Computable f) :
    Computable fun a => (f a).sum :=
  (computableGtFoldr_3 hf (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by
    fun_prop)).of_eq
    fun a => by induction f a <;> simp [*]

end ExplicitBounds.NatRecIntEquivNatTheory.NatRecNatMulTheory

namespace ExplicitBounds.NatRecIntEquivNatTheory.EncodablePrimcodableTheory

open WithZero Module

theorem primrecGtPow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

end ExplicitBounds.NatRecIntEquivNatTheory.EncodablePrimcodableTheory

end
