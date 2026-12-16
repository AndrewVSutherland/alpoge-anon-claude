module
public import P.SzpiroConjecture.DiophantineCorollaries.ComputableCondition

@[expose] public section

namespace Corollaries

private theorem primrecInProof_71 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrecInProof_56 : Primrec₂ corollariesInProof_41 := by
  have hd : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have hJImpl : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have hc : ∀ n : ℕ, Primrec fun _ : ℕ × ℕ => n := fun n => Primrec.const n
  have hd1Impl : Primrec fun p : ℕ × ℕ => p.1 + 1 := Primrec.nat_add.comp hd (hc 1)
  have h3 : Primrec fun p : ℕ × ℕ => 3 ^ p.2 := primrecInProof_71.comp (hc 3) hJImpl
  have h2 : Primrec fun p : ℕ × ℕ => 2 ^ (p.1 + 1) := primrecInProof_71.comp (hc 2) hd1Impl
  have h9Impl : Primrec fun p : ℕ × ℕ => 9 ^ (p.1 * p.2) :=
    primrecInProof_71.comp (hc 9) (Primrec.nat_mul.comp hd hJImpl)
  have hbase : Primrec fun p : ℕ × ℕ => 2 ^ (p.1 + 1) * 9 ^ (p.1 * p.2) + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp h2 h9Impl) (hc 1)
  have hpowImpl : Primrec fun p : ℕ × ℕ => (2 ^ (p.1 + 1) * 9 ^ (p.1 * p.2) + 1) ^ (p.1 + 1) :=
    primrecInProof_71.comp hbase hd1Impl
  have hallImpl : Primrec fun p : ℕ × ℕ =>
      3 ^ p.2 * (p.1 * (2 ^ (p.1 + 1) * 9 ^ (p.1 * p.2) + 1) ^ (p.1 + 1)) :=
    Primrec.nat_mul.comp h3 (Primrec.nat_mul.comp hd hpowImpl)
  exact hallImpl

theorem computableCondition_110 : ComputableCondition_121 :=
  primrecInProof_56.to_comp

end Corollaries
