module
public import P.ExplicitAbcCorollaries.PrimrecConstants.PrimrecComputableCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

namespace PrimrecCondition_4

private theorem primrecGtAdd_4 {α : Type*} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec (fun x => f x + g x) :=
  Primrec.nat_add.comp hf hg

private theorem primrecSearchProcedure {α : Type*} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec (fun x => f x * g x) :=
  Primrec.nat_mul.comp hf hg

private theorem primrecGtPow_7 {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun x => f x ^ 3) :=
  (primrecSearchProcedure (primrecSearchProcedure hf hf) hf).of_eq fun x => by ring

private theorem primrecGtPow_10 {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun x => f x ^ 2) :=
  (primrecSearchProcedure hf hf).of_eq fun x => by ring

private theorem primrecGtAdd_7 {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun x => f x + 1) :=
  primrecGtAdd_4 hf (Primrec.const 1)

end PrimrecCondition_4

open PrimrecCondition_4 in
theorem primrecConst : PrimrecCondition_4 := by
  refine ⟨?_, ?_⟩
  · have hOneBound_24 : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
    have hOneBound_31 : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
    exact primrecGtAdd_4 (primrecGtAdd_7 hOneBound_31)
      (primrecSearchProcedure (Primrec.const 2400)
        (primrecGtPow_10 (primrecSearchProcedure (primrecGtAdd_7 hOneBound_24) (primrecGtPow_7 hOneBound_31))))
  · have hOneBound_24 : Primrec (fun p : ℕ × ℕ × ℕ => p.1) := Primrec.fst
    have hbase : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
    have hshift : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
    exact primrecGtAdd_4 hshift
      (primrecSearchProcedure (Primrec.const 2)
        (primrecSearchProcedure (primrecSearchProcedure (primrecGtAdd_7 hOneBound_24) (primrecGtPow_7 hshift))
          (primrecGtPow_10 hbase)))

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
