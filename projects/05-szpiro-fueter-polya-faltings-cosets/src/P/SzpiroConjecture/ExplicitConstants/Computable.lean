module
public import P.SzpiroConjecture.ExplicitConstants.PrimeConditionLogCondition

@[expose] public section

namespace Corollaries.DivisorsPowLogLeSelfTheory

private theorem primrecInProof : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem findGreatestEqLog (n : ℕ) :
    Nat.findGreatest (fun k => 2 ^ k ≤ n) n = Nat.log 2 n := by
  rw [Nat.findGreatest_eq_iff]
  refine ⟨Nat.log_le_self 2 n, fun h => Nat.pow_log_le_self 2 ?_, fun k hk _ hknImpl => ?_⟩
  · rintro rfl
    simp at h
  · exact hk.not_ge (Nat.le_log_of_pow_le one_lt_two hknImpl)

theorem primrecLog : Primrec (Nat.log 2) :=
  (Primrec.nat_findGreatest (p := fun n k => 2 ^ k ≤ n) Primrec.id
    (Primrec.nat_le.comp (primrecInProof.comp (Primrec.const 2) Primrec.snd) Primrec.fst)).of_eq
    findGreatestEqLog

theorem primrecInProof_44 : Primrec₂ corollariesInProof_94 :=
  Primrec.nat_mul.comp (Primrec.const 2)
    (primrecInProof.comp (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)
      (Primrec.succ.comp Primrec.fst))

theorem primrecGt_22 :
    Primrec fun t : ℕ × ℕ × ℕ => logInProof_57 t.1 t.2.1 t.2.2 := by
  have hd : Primrec fun t : ℕ × ℕ × ℕ => t.2.1 := Primrec.fst.comp Primrec.snd
  have hL : Primrec fun t : ℕ × ℕ × ℕ => corollariesInProof_94 t.2.1 t.2.2 :=
    primrecInProof_44.comp hd (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp hL
      (Primrec.nat_mul.comp (Primrec.const 3) (primrecInProof.comp (Primrec.const 256) hd)))
    (primrecLog.comp (primrecInProof.comp (Primrec.nat_mul.comp
      (primrecInProof.comp Primrec.fst (Primrec.const 2)) (primrecInProof.comp hL (Primrec.const 9))) hd))

theorem primrecInProof_62 : Primrec₂ logInProof_55 := by
  have hk : Primrec fun t : ℕ × ℕ => 6 * (t.2 + 1) :=
    Primrec.nat_mul.comp (Primrec.const 6) (Primrec.succ.comp Primrec.snd)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.const 13)
      (Primrec.nat_mul.comp (Primrec.const 6) (primrecLog.comp Primrec.fst)))
    (primrecInProof.comp (Primrec.nat_mul.comp (Primrec.const 8)
      (primrecInProof.comp hk (Primrec.succ.comp (primrecInProof.comp (Primrec.const 2) hk)))) hk)

theorem computableGtAdd_20 {K : ℕ → ℕ} (hK : Computable K) :
    Computable₂ fun e M : ℕ => logInProof_57 (K (2 * e + 3)) (e + 2) M := by
  have he : Primrec fun t : ℕ × ℕ => 2 * t.1 + 3 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 3)
  have hd : Primrec fun t : ℕ × ℕ => t.1 + 2 :=
    Primrec.nat_add.comp Primrec.fst (Primrec.const 2)
  have ht : Computable fun t : ℕ × ℕ => (K (2 * t.1 + 3), t.1 + 2, t.2) :=
    (hK.comp he.to_comp).pair (hd.to_comp.pair Computable.snd)
  exact (primrecGt_22.to_comp.comp ht).of_eq fun _ => rfl

theorem computableInProof_115 (K : ℕ) : Computable (logInProof_55 K) :=
  (primrecInProof_62.comp (Primrec.const K) Primrec.id).to_comp

end Corollaries.DivisorsPowLogLeSelfTheory
