module
public import P.EffectiveHeightBounds.FormHeights.ComputableConditionCondition
public import P.EffectiveHeightBounds.FormHeights.ComputableCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace

theorem rangeEqRec_2 (F : ℕ → ℕ) (m : ℕ) :
    (Finset.range m).sup F = Nat.rec (motive := fun _ => ℕ) 0 (fun k x => max (F k) x) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.range_add_one, Finset.sup_insert, ih]

theorem computableGt_224 {A : ℕ × ℕ × ℕ → ℕ} (hA : Computable A) :
    Computable fun p : ℕ × ℕ => rangeSup (fun n d t => A (n, d, t)) p.1 p.2 := by
  have hstepImpl : Computable fun x : (ℕ × ℕ) × ℕ × ℕ => max (A (x.2.1, x.1.2, 0)) x.2.2 :=
    Primrec.nat_max.to_comp.comp
      (hA.comp ((Computable.fst.comp Computable.snd).pair
        ((Computable.snd.comp Computable.fst).pair (computableGtC 0))))
      (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec (σ := ℕ) Computable.fst (computableGtC 0) hstepImpl.to₂).of_eq fun p =>
    (rangeEqRec_2 (fun n => A (n, p.2, 0)) p.1).symm

theorem algebraMapComputable : AlgebraMapComputableCondition := by
  intro A algebraMapInProof hA hAlgebraMapLeT
  have hn : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have he : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have hc : Computable fun p : ℕ × ℕ × ℕ => algebraMapInProof p.2.2 := hAlgebraMapLeT.comp hd
  have hM : Computable fun p : ℕ × ℕ × ℕ => rangeSup (fun n d t => A (n, d, t)) p.1 p.2.2 :=
    ((computableGt_224 hA).comp (hn.pair hd)).of_eq fun _ => rfl
  have hq : Computable fun p : ℕ × ℕ × ℕ => 2 * (p.1 ^ 2 + 2) :=
    coeffMemW (computableGtC 2) (coeffIdentity (computableGtPow hn (computableGtC 2)) (computableGtC 2))
  have hE : Computable fun p : ℕ × ℕ × ℕ =>
      2 * algebraMapInProof p.2.2 * (2 * (p.1 ^ 2 + 2) * (p.1 + 1 + p.1 * p.2.1) + rangeSup (fun n d t => A (n, d, t)) p.1 p.2.2) +
        (algebraMapInProof p.2.2 * (2 * (p.1 ^ 2 + 2) * p.1 * p.2.1)) ^ 2 :=
    coeffIdentity (coeffMemW (coeffMemW (computableGtC 2) hc) (coeffIdentity (coeffMemW hq (coeffIdentity (coeffIdentity hn (computableGtC 1)) (coeffMemW hn he))) hM))
      (computableGtPow (coeffMemW hc (coeffMemW (coeffMemW hq hn) he)) (computableGtC 2))
  exact hE.of_eq fun p => by rw [algebraMapInProof_16]

end Arithmetic.Roth.Subspace
