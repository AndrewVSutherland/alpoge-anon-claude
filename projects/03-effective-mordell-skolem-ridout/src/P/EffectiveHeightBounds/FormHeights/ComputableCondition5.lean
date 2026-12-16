module
public import P.EffectiveHeightBounds.FormHeights.ComputableConditionCondition
public import P.EffectiveHeightBounds.FormHeights.ComputableCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace

theorem maxEqRec (A : ℕ → ℕ → ℕ → ℕ → ℕ) (d t m : ℕ) : maxInProof_31 A (m + 1) d t =
    Nat.rec (motive := fun _ => ℕ) d
      (fun k x => max (d * (k + 3 + A (k + 2) (k + 3) d t)) (x * (2 + A (k + 2) (k + 3) d t))) m := by
  induction m with
  | zero => exact (by rw [maxInProof_31] : maxInProof_31 A 1 d t = d)
  | succ m ih => rw [maxInProof_31, ih]

theorem computableCondition_38 : ComputableCondition_111 := by
  intro A hA
  have hm : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have hstepImpl : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ =>
      max (x.1.1.2.1 * (x.2.1 + 3 + A (x.2.1 + 2, x.2.1 + 3, x.1.1.2.1, x.1.1.2.2)))
        (x.2.2 * (2 + A (x.2.1 + 2, x.2.1 + 3, x.1.1.2.1, x.1.1.2.2))) := by
    have f1 : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ => x.1.1 := Computable.fst.comp Computable.fst
    have k : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
    have e : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
    have hvImpl : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ =>
        A (x.2.1 + 2, x.2.1 + 3, x.1.1.2.1, x.1.1.2.2) :=
      hA.comp ((coeffIdentity k (computableGtC 2)).pair ((coeffIdentity k (computableGtC 3)).pair ((hd.comp f1).pair (ht.comp f1))))
    exact Primrec.nat_max.to_comp.comp (coeffMemW (hd.comp f1) (coeffIdentity (coeffIdentity k (computableGtC 3)) hvImpl))
      (coeffMemW e (coeffIdentity (computableGtC 2) hvImpl))
  have hrec := Computable.nat_rec (σ := ℕ) Computable.snd (hd.comp Computable.fst) hstepImpl.to₂
  refine (Computable.nat_casesOn hm (computableGtC 0) hrec.to₂).of_eq fun p => ?_
  obtain ⟨n, d, t⟩ := p
  cases n with
  | zero => exact (by rw [maxInProof_31] : maxInProof_31 (fun n R d t => A (n, R, d, t)) 0 d t = 0).symm
  | succ m => exact (maxEqRec (fun n R d t => A (n, R, d, t)) d t m).symm

end Arithmetic.Roth.Subspace
