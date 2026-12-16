module
public import P.SzpiroConjecture.CanonicalHeightBounds.ComputableMaxFactorialCondition

@[expose] public section

namespace Corollaries

private theorem primrecInProof : Primrec₂ fun a n : ℕ => a ^ n :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrecGtAdd_5 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => f a + g a :=
  Primrec.nat_add.comp hf hg

private theorem primrecGtMul_3 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => f a * g a :=
  Primrec.nat_mul.comp hf hg

private theorem primrecGtPow_11 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => f a ^ g a :=
  primrecInProof.comp hf hg

private theorem primrecGtMax_2 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => max (f a) (g a) :=
  Primrec.nat_max.comp hf hg

private theorem primrecInProof_78 : Primrec corollariesInProof_63 := by
  show Primrec fun K => 7 * K + 160
  exact primrecGtAdd_5 (primrecGtMul_3 (Primrec.const _) Primrec.id) (Primrec.const _)

private theorem primrecInProof_47 : Primrec corollariesInProof_61 := by
  show Primrec fun K => 2 * corollariesInProof_122 * corollariesInProof_63 K
  exact primrecGtMul_3 (Primrec.const _) primrecInProof_78

private theorem primrecInProof_48 : Primrec corollariesInProof_49 := by
  show Primrec fun H => 7 * 9 ^ H
  exact primrecGtMul_3 (Primrec.const _) (primrecGtPow_11 (Primrec.const _) Primrec.id)

private theorem primrecInProof_37 : Primrec corollariesInProof_121 := by
  show Primrec fun K => (corollariesInProof_49 (1 + corollariesInProof_13 * corollariesInProof_61 K) + 1) ^ 2 *
    (corollariesInProof_61 K + 1)
  exact primrecGtMul_3
    (primrecGtPow_11 (primrecGtAdd_5 (primrecInProof_48.comp (primrecGtAdd_5 (Primrec.const _)
      (primrecGtMul_3 (Primrec.const _) primrecInProof_47))) (Primrec.const _))
      (Primrec.const _))
    (primrecGtAdd_5 primrecInProof_47 (Primrec.const _))

private theorem primrecInProof_87 : Primrec maxRangeFactorial := by
  show Primrec fun K => max rangeFactorial_9 (corollariesInProof_121 K)
  exact primrecGtMax_2 (Primrec.const _) primrecInProof_37

private theorem primrecInProof_33 : Primrec corollariesInProof_158 := by
  show Primrec fun K => 20 * 4 ^ (corollariesInProof_157 - 1) * corollariesInProof_63 K
  exact primrecGtMul_3 (Primrec.const _) primrecInProof_78

private theorem primrecMaxFactorial_2 : Primrec maxFactorial_3 := by
  unfold maxFactorial_3
  exact primrecGtMax_2 (Primrec.const _)
    (primrecInProof_48.comp (primrecGtMul_3 (Primrec.const _) primrecInProof_33))

private theorem primrecMaxFactorial : Primrec maxFactorial_2 := by
  show Primrec fun K => 2 * ((maxFactorial_3 K + 1) * (maxFactorial_3 K + 1) *
    (2 * 4 ^ maxFactorial_3 K)) + 1
  have h₁ : Primrec fun K => maxFactorial_3 K + 1 :=
    primrecGtAdd_5 primrecMaxFactorial_2 (Primrec.const _)
  exact primrecGtAdd_5 (primrecGtMul_3 (Primrec.const _) (primrecGtMul_3 (primrecGtMul_3 h₁ h₁)
    (primrecGtMul_3 (Primrec.const _) (primrecGtPow_11 (Primrec.const _)
      primrecMaxFactorial_2)))) (Primrec.const _)

private theorem primrecInProof_81 : Primrec₂ maxMaxFactorial := by
  show Primrec fun p : ℕ × ℕ => max (4 * (p.2 + corollariesInProof_13) * maxRangeFactorial p.1 + 1)
    (maxFactorial_2 p.1 ^ 2)
  exact primrecGtMax_2
    (primrecGtAdd_5 (primrecGtMul_3 (primrecGtMul_3 (Primrec.const _)
      (primrecGtAdd_5 Primrec.snd (Primrec.const _))) (primrecInProof_87.comp Primrec.fst))
      (Primrec.const _))
    (primrecGtPow_11 (primrecMaxFactorial.comp Primrec.fst) (Primrec.const _))

theorem primrecToComp_4 : ComputableMaxFactorialCondition :=
  ⟨primrecInProof_87.to_comp, primrecMaxFactorial_2.to_comp,
    primrecMaxFactorial.to_comp, primrecInProof_81.to_comp⟩

end Corollaries
