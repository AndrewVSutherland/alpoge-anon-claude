module
public import P.EffectiveHeightBounds.PrimrecPolynomials.OthersZip
public import P.EffectiveHeightBounds.PrimrecPolynomials.Snd

@[expose] public section

namespace Arithmetic.AbelianHeights

variable {α β : Type} [Primcodable α] [Primcodable β]

@[fun_prop] private theorem computableGtTake {f : α → List β} {n : α → ℕ} (hf : Computable f)
    (hn : Computable n) : Computable fun a => (f a).take (n a) :=
  Primrec.list_take.to_comp.comp hn hf

@[fun_prop] private theorem computableIdentity_2 [BEq β] [LawfulBEq β] {f g : α → β}
    (hf : Computable f) (hg : Computable g) : Computable fun a => f a == g a := by
  classical
  exact (SearchProcedureComputableCondition.computableGt_2 (SearchProcedureComputableCondition.computablePredIdentity hf hg) (Computable.const true) (Computable.const false)).of_eq
    fun a => by
    by_cases h : f a = g a <;> simp [h]

@[fun_prop] private theorem computableGt_37 {f g : α → Bool} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a && g a :=
  Primrec.and.to_comp.comp hf hg

@[fun_prop] private theorem computableGt_145 {f g : α → Bool} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a || g a :=
  Primrec.or.to_comp.comp hf hg

@[fun_prop] private theorem computableGt_214 {f : α → Bool} (hf : Computable f) :
    Computable fun a => !f a :=
  Primrec.not.to_comp.comp hf

@[fun_prop] private theorem computableGtAll_2 {f : α → List β} {h : α → β → Bool}
    (hf : Computable f) (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).all (h a) :=
  (SearchProcedureComputableCondition.foldr hf (h := fun a b r => h a b && r) (s := fun _ => true) (by fun_prop)
    (by fun_prop)).of_eq fun a => by induction f a <;> simp [*]

@[fun_prop] private theorem computableGtContains {f : α → List ℕ} {x : α → ℕ}
    (hf : Computable f) (hx : Computable x) : Computable fun a => (f a).contains (x a) :=
  (SearchProcedureComputableCondition.foldr hf (h := fun a b r => (x a == b) || r) (s := fun _ => false) (by fun_prop)
    (by fun_prop)).of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; simp [Bool.beq_eq_decide_eq]

@[fun_prop] private theorem computableIdentity {i j : α → ℕ} {f g : α → β} (hi : Computable i)
    (hj : Computable j) (hf : Computable f) (hg : Computable g) :
    Computable fun a => if i a = j a then f a else g a :=
  SearchProcedureComputableCondition.computableGt_2 (SearchProcedureComputableCondition.computablePredIdentity hi hj) hf hg

@[fun_prop] private theorem computableGt_6 {f g : α → othersInProof_2} (hf : Computable f)
    (hg : Computable g) : Computable fun a => othersInProof_2.add (f a) (g a) :=
  Computable.list_append.comp hf hg

@[fun_prop] private theorem computableGt_232 {f : α → othersInProof_2} (hf : Computable f) :
    Computable fun a => othersInProof_2.existsCharZeroIsAlgClosed (f a) := by
  unfold othersInProof_2.existsCharZeroIsAlgClosed; fun_prop

@[fun_prop] private theorem computableGtRangeMax {f g : α → List ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => othersInProof_2.rangeMax (f a) (g a) := by
  unfold othersInProof_2.rangeMax; fun_prop

@[fun_prop] private theorem computableGt_5 {f g : α → othersInProof_2} (hf : Computable f)
    (hg : Computable g) : Computable fun a => othersInProof_2.mul (f a) (g a) := by
  unfold othersInProof_2.mul; fun_prop

@[fun_prop] private theorem computableGtConst {f : α → ℤ} (hf : Computable f) :
    Computable fun a => othersInProof_2.const (f a) := by
  unfold othersInProof_2.const; fun_prop

private theorem constIdentity_14 (p : othersInProof_2) (k : ℕ) :
    othersInProof_2.pow p k = (othersInProof_2.mul p)^[k] (othersInProof_2.const 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl

@[fun_prop] private theorem computableGt_7 {f : α → othersInProof_2} {k : α → ℕ} (hf : Computable f)
    (hk : Computable k) : Computable fun a => othersInProof_2.pow (f a) (k a) :=
  (SearchProcedureComputableCondition.iterate (h := fun a => othersInProof_2.mul (f a)) (by fun_prop) hk
    (computableGtConst (Computable.const 1))).of_eq fun a => (constIdentity_14 _ _).symm

@[fun_prop] private theorem computableGt_242 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => othersInProof_2.existsArithmeticAbelianHeights (f a) := by
  unfold othersInProof_2.existsArithmeticAbelianHeights; fun_prop

@[fun_prop] private theorem computableGtEvalGt {i : α → ℕ} {f : α → othersInProof_2} (hi : Computable i)
    (hf : Computable f) : Computable fun a => othersInProof_2.evalGt_2 (i a) (f a) := by
  unfold othersInProof_2.evalGt_2; fun_prop

@[fun_prop] private theorem computableGtTrunc {n : α → ℕ} {f : α → othersInProof_2} (hn : Computable n)
    (hf : Computable f) : Computable fun a => othersInProof_2.trunc (n a) (f a) := by
  unfold othersInProof_2.trunc; fun_prop

@[fun_prop] private theorem computableGtFoldr_2 {f : α → List (othersInProof_2 × othersInProof_2)}
    (hf : Computable f) : Computable fun a => othersInProof_2.foldrInProof (f a) := by
  unfold othersInProof_2.foldrInProof; fun_prop

@[fun_prop] private theorem computableGt_142 {f : α → List ℤ} (hf : Computable f) :
    Computable fun a => othersInProof_2.evalLtTaylor (f a) := by
  unfold othersInProof_2.evalLtTaylor; fun_prop

@[fun_prop] private theorem computableGt_164 {n : α → ℕ} {l : α → List ℤ}
    {f : α → othersInProof_2} (hn : Computable n) (hl : Computable l) (hf : Computable f) :
    Computable fun a => othersInProof_2.flatMapTake (n a) (l a) (f a) := by
  unfold othersInProof_2.flatMapTake; fun_prop

@[fun_prop] private theorem computableGtFilterRange {n : α → ℕ} {f : α → othersInProof_2} {e : α → List ℕ}
    (hn : Computable n) (hf : Computable f) (he : Computable e) :
    Computable fun a => othersInProof_2.filterRange (n a) (f a) (e a) := by
  unfold othersInProof_2.filterRange; fun_prop

@[fun_prop] private theorem computableGt_237 {n : α → ℕ} {f g : α → othersInProof_2} (hn : Computable n)
    (hf : Computable f) (hg : Computable g) :
    Computable fun a => othersInProof_2.allFilterRange (n a) (f a) (g a) := by
  unfold othersInProof_2.allFilterRange; fun_prop

@[fun_prop] private theorem computableGtAllRange_3 {n : α → ℕ} {ok : α → ℕ → Bool}
    {f : α → othersInProof_2} (hn : Computable n) (hok : Computable fun x : α × ℕ => ok x.1 x.2)
    (hf : Computable f) : Computable fun a => othersInProof_2.allRange (n a) (ok a) (f a) := by
  unfold othersInProof_2.allRange; fun_prop

@[fun_prop] private theorem computableGtSize {n : α → ℕ} {f : α → othersInProof_2} (hn : Computable n)
    (hf : Computable f) : Computable fun a => othersInProof_2.size (n a) (f a) := by
  unfold othersInProof_2.size; fun_prop

theorem computableGtComputable_4 : ComputableConstCondition :=
  ⟨computableGt_6 Computable.fst Computable.snd, computableGt_232 Computable.id,
    computableGt_5 Computable.fst Computable.snd, computableGt_7 Computable.fst Computable.snd,
    computableGtConst Computable.id, computableGt_242 Computable.id,
    computableGtEvalGt Computable.fst Computable.snd, computableGtTrunc Computable.fst Computable.snd,
    computableGtFoldr_2 Computable.id, by fun_prop, by fun_prop, by fun_prop,
    computableGtSize Computable.fst Computable.snd⟩

end Arithmetic.AbelianHeights

