module
public import P.SzpiroConjecture.SzpiroFromAbc.CorollariesCondition

@[expose] public section

namespace Corollaries

private theorem primrecInProof_17 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computableGtMax_4 {K : ℕ → ℕ} (hK : Computable K) {a : ℕ → ℕ}
    (ha : Primrec a) (e : ℕ) : Computable fun m => max (K (a m)) 1 ^ e := by
  have hmax : Primrec fun n : ℕ => max n 1 :=
    Primrec.nat_max.comp Primrec.id (Primrec.const 1)
  have hpowImpl : Primrec fun n : ℕ => max n 1 ^ e :=
    primrecInProof_17.comp hmax (Primrec.const e)
  exact hpowImpl.to_comp.comp (hK.comp ha.to_comp)

private theorem primrecSzpiroIndex : Primrec szpiroIndex := by
  show Primrec fun m => 36 * m + 40
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 36) Primrec.id)
    (Primrec.const 40)

private theorem primrecInProof_38 : Primrec corollariesInProof_35 := by
  show Primrec fun m => 3 * m + 7
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)
    (Primrec.const 7)

private theorem computableInProof_32 {K : ℕ → ℕ} (hK : Computable K) :
    Computable (maxSzpiroIndex K) := by
  show Computable fun m => 6 ^ 12 * 36 ^ 7 * max (K (szpiroIndex m)) 1 ^ 7
  exact (Primrec.nat_mul.comp (Primrec.const (6 ^ 12 * 36 ^ 7)) Primrec.id).to_comp.comp
    (computableGtMax_4 hK primrecSzpiroIndex 7)

theorem computableCondition_68 : ComputableCondition_80 := by
  intro K hK
  refine ⟨?_, ?_, computableInProof_32 hK, ?_, ?_, ?_, ?_⟩
  · exact computableGtMax_4 hK primrecSzpiroIndex 3
  · exact computableGtMax_4 hK primrecSzpiroIndex 7
  · show Computable fun X => maxSzpiroIndex K 0 * X ^ 7
    exact (Primrec.nat_mul.comp (Primrec.const (maxSzpiroIndex K 0))
      (primrecInProof_17.comp Primrec.id (Primrec.const 7))).to_comp
  · show Computable fun m => 2 * max (K (corollariesInProof_35 m)) 1 + 8
    have h := computableGtMax_4 hK primrecInProof_38 1
    simp only [pow_one] at h
    exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 8)).to_comp.comp h
  · show Computable fun m => 3888 * max (K (corollariesInProof_35 m)) 1 ^ 2
    exact (Primrec.nat_mul.comp (Primrec.const 3888) Primrec.id).to_comp.comp
      (computableGtMax_4 hK primrecInProof_38 2)
  · show Computable fun m => (14 * m + 14) ^ 2 ^ (7 * m + 7) * maxSzpiroIndex K 0
    have hbase : Primrec fun m : ℕ => 14 * m + 14 :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 14) Primrec.id)
        (Primrec.const 14)
    have hexpImpl : Primrec fun m : ℕ => 2 ^ (7 * m + 7) :=
      primrecInProof_17.comp (Primrec.const 2)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 7) Primrec.id)
          (Primrec.const 7))
    exact (Primrec.nat_mul.comp (primrecInProof_17.comp hbase hexpImpl)
      (Primrec.const (maxSzpiroIndex K 0))).to_comp

end Corollaries
