import Mathlib

set_option autoImplicit false
namespace EffectiveDefinability.OptExistsFinSuccPiTheory
open Primrec Encodable
variable {α : Type} {e n : α → ℕ} {ι κ : α → Type} {c : ∀ a, ι a → ℕ} {c' : ∀ a, κ a → ℕ}
def Ls (e : α → ℕ) (c : ∀ a, ι a → ℕ) : Prop := ∃ l : ℕ → List ℕ, Primrec l ∧ ∀ a m, m ∈ l (e a) ↔ ∃ i, c a i = m
theorem primrecIff : (∃ (b : ℕ → ℕ) (m : ℕ → ℕ → Prop), Primrec b ∧ PrimrecRel m ∧ ∀ a, (∀ i, c a i < b (e a)) ∧ ∀ k, m (e a) k ↔ ∃ i, c a i = k) ↔ Ls e c := by
  classical
  refine ⟨fun ⟨b, m, hb, hm, h⟩ => ⟨_, list_flatMap (list_range.comp hb) (g := fun k j => if m k j then [j] else [])
    (Primrec.ite hm (list_cons.comp snd (const [])) (const [])), fun a k => ?_⟩, fun ⟨l, hl, h⟩ =>
    ⟨_, fun k j => ∃ x ∈ l k, x = j, succ.comp (list_foldr hl (const 0) (h := fun _ p => p.1 + p.2) (nat_add.comp (fst.comp snd) (snd.comp snd))),
      Primrec.eq.exists_mem_list.comp (hl.comp fst) snd, fun a => ⟨fun i => Nat.lt_succ_of_le
        (List.single_le_sum (fun _ _ => Nat.zero_le _) _ ((h a _).2 ⟨i, rfl⟩)), fun k => exists_eq_right.trans (h a k)⟩⟩⟩
  simp only [List.mem_flatMap, List.mem_range, List.mem_ite_nil_right, List.mem_singleton, (h a).2]
  exact ⟨fun ⟨_, _, p, q⟩ => q ▸ p, fun ⟨i, q⟩ => ⟨k, q ▸ (h a).1 i, ⟨i, q⟩, rfl⟩⟩
theorem zeroGt_5 : Ls e fun _ (_ : Unit) => 0 := ⟨_, const [0], fun _ _ => by simp [eq_comm]⟩
theorem listRangeMemRangeGt (h : ∃ g, Primrec g ∧ ∀ a, n a = g (e a)) : Ls e fun a (i : Fin (n a)) => i.1 :=
  let ⟨_, hg, h⟩ := h
  ⟨_, list_range.comp hg, fun a m => by rw [List.mem_range, ← h]; exact ⟨fun p => ⟨⟨m, p⟩, rfl⟩, fun ⟨i, q⟩ => q ▸ i.2⟩⟩
theorem Ls.opt (h : Ls e c) : Ls e fun a (o : Option (ι a)) => encode (o.map (c a)) :=
  let ⟨_, hl, h⟩ := h
  ⟨_, list_cons.comp (const 0) (list_map hl (g := fun _ x => Nat.succ x) (succ.comp snd)), fun a m => by simp [h, Option.exists, eq_comm]⟩
theorem Ls.inlMemInr (h : Ls e c) (h' : Ls e c') : Ls e fun a (p : ι a × κ a) => encode (p.map (c a) (c' a)) :=
  let ⟨_, hl, h⟩ := h
  let ⟨l', hl', h'⟩ := h'
  ⟨_, list_flatMap hl (g := fun k x => (l' k).map (Nat.pair x)) (list_map (hl'.comp fst) (Primrec₂.natPair.comp (snd.comp fst) snd)), fun a m => by simp [h, h']⟩
theorem Ls.mprInProof (h : Ls e c) (h' : Ls e c') : Ls e fun a (p : ι a ⊕ κ a) => encode (p.map (c a) (c' a)) :=
  let ⟨_, hl, h⟩ := h
  let ⟨_, hl', h'⟩ := h'
  ⟨_, list_append.comp (list_map hl (g := fun _ x => encode (Sum.inl x : ℕ ⊕ ℕ)) (Primrec.encode.comp (sumInl.comp snd)))
    (list_map hl' (g := fun _ x => encode (Sum.inr x : ℕ ⊕ ℕ)) (Primrec.encode.comp (sumInr.comp snd))), fun a m => by simp [h, h']⟩
theorem Ls.instMulIdentityCard (h : Ls e c) (hn : ∃ g, Primrec g ∧ ∀ a, n a = g (e a)) : Ls e fun a (w : Fin (n a) → ι a) => encode (List.ofFn (c a ∘ w)) := by
  obtain ⟨l, hl, h⟩ := h
  obtain ⟨g, hg, hn⟩ := hn
  refine ⟨_, nat_iterate hg (const [0]) (h := fun k L => (l k).flatMap fun x => L.map fun y => Nat.pair x y + 1)
    (list_flatMap (hl.comp fst) (list_map (snd.comp fst) (succ.comp (Primrec₂.natPair.comp (snd.comp fst) snd)))), fun a => ?_⟩
  rw [← hn]
  beta_reduce
  induction n a with
  | zero => simp [eq_comm]
  | succ j ih =>
    intro m
    simp only [Function.iterate_succ_apply', List.mem_flatMap, List.mem_map, h, ih, Fin.exists_fin_succ_pi, List.ofFn_succ, encode_list_cons]
    exact ⟨fun ⟨_, ⟨i, p⟩, _, ⟨w, q⟩, r⟩ => ⟨i, w, by rw [← r, ← p, ← q]; rfl⟩, fun ⟨i, w, r⟩ => ⟨_, ⟨i, rfl⟩, _, ⟨w, rfl⟩, r⟩⟩
theorem primrecGtDenumerable {β : Type} [Denumerable β] (d : β) : Primrec₂ fun A i => (Denumerable.ofNat (List β) A).getD i d :=
  (list_getD d).comp (((option_getD.comp Primrec.decode (const [])).of_eq fun k => congrArg (·.getD []) (Denumerable.decode_eq_ofNat (List β) k)).comp fst) snd
theorem denumerableIdentity {k : ℕ} (w : Fin k → ℕ) (i : Fin k) : w i = (Denumerable.ofNat (List ℕ) (encode (List.ofFn w))).getD i 0 := by
  rw [show Denumerable.ofNat (List ℕ) (encode (List.ofFn w)) = List.ofFn w from Denumerable.ofNat_encode _]
  simp
theorem inrLeCard {u : α → ℕ} {φ : ℕ → ℕ} (p : Primrec φ) (h : ∃ g, Primrec g ∧ ∀ a, u a = g (e a)) : ∃ g, Primrec g ∧ ∀ a, φ (u a) = g (e a) :=
  let ⟨_, hg, h⟩ := h; ⟨_, p.comp hg, fun a => congrArg φ (h a)⟩
theorem hasDerivAtGtEval {u v : α → ℕ} {φ : ℕ → ℕ → ℕ} (p : Primrec₂ φ) (h : ∃ g, Primrec g ∧ ∀ a, u a = g (e a)) (h' : ∃ g, Primrec g ∧ ∀ a, v a = g (e a)) :
    ∃ g, Primrec g ∧ ∀ a, φ (u a) (v a) = g (e a) :=
  let ⟨_, hg, h⟩ := h; let ⟨_, hg', h'⟩ := h'; ⟨_, p.comp hg hg', fun a => congrArg₂ φ (h a) (h' a)⟩
theorem natAbsEqFactorial {u v : α → ℕ} : (∃ g, Primrec g ∧ ∀ a, encode (u a, v a) = g (e a)) ↔ (∃ g, Primrec g ∧ ∀ a, u a = g (e a)) ∧ ∃ g, Primrec g ∧ ∀ a, v a = g (e a) :=
  ⟨fun h => ⟨by simpa using inrLeCard (fst.comp unpair) h, by simpa using inrLeCard (snd.comp unpair) h⟩, fun h => hasDerivAtGtEval Primrec₂.natPair h.1 h.2⟩
theorem natDegreeNeEval_2 : Primrec fun x : ℕ => encode (Sum.inl x : ℕ ⊕ ℕ) := Primrec.encode.comp sumInl
theorem degreeOfEqMinpoly : Primrec fun x : ℕ => encode (Sum.inr x : ℕ ⊕ ℕ) := Primrec.encode.comp sumInr
theorem primrecGtEncode : Primrec₂ fun A i => encode ((Denumerable.ofNat (List ℤ) A).getD i 0) := Primrec.encode.comp (primrecGtDenumerable 0)

end EffectiveDefinability.OptExistsFinSuccPiTheory
