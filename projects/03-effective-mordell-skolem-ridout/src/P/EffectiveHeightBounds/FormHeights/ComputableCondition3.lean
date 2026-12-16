module
public import P.EffectiveHeightBounds.FormHeights.ComputableConditionCondition
public import P.EffectiveHeightBounds.FormHeights.ComputableCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace

section Choose
variable {α : Type} [Primcodable α]

private theorem computableGt_261 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).choose 2 :=
  (computableGt_13 (coeffMemW hf (computableGtSub_2 hf (computableGtC 1))) (computableGtC 2)).of_eq fun a => (Nat.choose_two_right (f a)).symm

end Choose

theorem computableCondition_64 : ComputableCondition_110 := by
  intro A hA
  have hn : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have hvImpl : Computable fun p : ℕ × ℕ × ℕ => A (p.1 + 1, p.1 + 1, p.2.1, 2 * p.2.2 + 1) :=
    hA.comp ((coeffIdentity hn (computableGtC 1)).pair ((coeffIdentity hn (computableGtC 1)).pair (hd.pair (coeffIdentity (coeffMemW (computableGtC 2) ht) (computableGtC 1)))))
  exact (coeffIdentity (coeffIdentity (computableGtC 1) hd) (coeffMemW (coeffMemW hn hd) (coeffIdentity (coeffIdentity (computableGtC 3) hd)
    (coeffIdentity (coeffIdentity (coeffIdentity hn (computableGtC 1)) hvImpl) (coeffMemW hd (coeffIdentity (coeffIdentity hn (computableGtC 2)) hvImpl)))))).of_eq fun _ => rfl

theorem computableCondition_29 : ComputableCondition_120 := by
  intro A hA
  have hk : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have hvImpl : Computable fun p : ℕ × ℕ × ℕ => A (p.1 + 1, p.2.1, p.2.2) :=
    hA.comp ((coeffIdentity hk (computableGtC 1)).pair (hd.pair ht))
  exact (coeffIdentity (coeffIdentity (coeffIdentity (coeffMemW hvImpl (coeffIdentity hk (computableGtC 1))) (coeffMemW hk hd))
    (coeffMemW (coeffMemW (computableGtC 2) hk) (coeffIdentity hk (computableGtC 2)))) (computableGtC 1)).of_eq fun _ => rfl

theorem computableCondition_7 : ComputableCondition_117 := by
  intro A hA
  have hn : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have hvImpl : Computable fun p : ℕ × ℕ × ℕ => A (p.1, p.2.1, (p.2.2 + 1) * (p.1.choose 2 + 1)) :=
    hA.comp (hn.pair (hd.pair (coeffMemW (coeffIdentity ht (computableGtC 1)) (coeffIdentity (computableGt_261 hn) (computableGtC 1)))))
  exact (coeffIdentity hvImpl (coeffMemW (coeffMemW (computableGtC 2) hn) hn)).of_eq fun _ => rfl

theorem computableCondition_59 : ComputableCondition_112 := by
  intro A hA
  refine ⟨?_, ?_⟩
  · have hn : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
    have hd : Computable fun p : ℕ × ℕ => p.2 := Computable.snd
    have hvImpl : Computable fun p : ℕ × ℕ => A (p.1, p.2, 0) := hA.comp (hn.pair (hd.pair (computableGtC 0)))
    exact (coeffIdentity (coeffIdentity (coeffIdentity hvImpl (coeffMemW (coeffIdentity (computableGt_261 hn) (computableGtC 1))
      (coeffIdentity (coeffMemW (computableGtC 2) hn) (computableGtC 1)))) hn) (computableGtC 1)).of_eq fun _ => rfl
  · have hvImpl : Computable fun n : ℕ => A (n, 1, 0) := hA.comp (Computable.id.pair ((computableGtC 1).pair (computableGtC 0)))
    exact (coeffIdentity (coeffIdentity (coeffMemW (computableGtC 2) hvImpl) (computableGt_261 Computable.id)) (computableGtC 1)).of_eq fun _ => rfl

end Arithmetic.Roth.Subspace
