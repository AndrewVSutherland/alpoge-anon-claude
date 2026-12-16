module

public import P.SzpiroConjecture.NewformLevels.ComputableFactorialCondition

@[expose] public section

namespace Corollaries

variable {α : Type} [Primcodable α]

private theorem primrecGtPow : Primrec₂ fun a n : ℕ => a ^ n :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computableGt_6 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computableGt_5 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computableGt_7 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  primrecGtPow.to_comp.comp hf hg

private theorem computableGtMax {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => max (f a) (g a) :=
  Primrec.nat_max.to_comp.comp hf hg

private theorem computableGtAdd_3 (a b : ℕ) : Computable fun n : ℕ => a * n + b :=
  computableGt_6 (computableGt_5 (Computable.const a) Computable.id) (Computable.const b)

private theorem computableGtSucc : Computable fun n : ℕ => n + 1 :=
  computableGt_6 Computable.id (Computable.const 1)

private theorem computableGtAdd_10 {C : ℕ → ℕ} (hC : Computable C) (a b : ℕ) :
    Computable fun n : ℕ => C (a * n + b) :=
  hC.comp (computableGtAdd_3 a b)

private theorem computableFactorial_18 : Computable factorialInProof_8 :=
  show Computable fun n : ℕ => (2 * (n + 1)) ^ 2 ^ (n + 1) from
    computableGt_7 (computableGt_5 (Computable.const 2) computableGtSucc)
      (computableGt_7 (Computable.const 2) computableGtSucc)

private theorem computableInProof_88 {C : ℕ → ℕ} (hC : Computable C) :
    Computable (corollariesInProof_154 C) :=
  show Computable fun n : ℕ => C (2 * n + 1) ^ 2 from
    computableGt_7 (computableGtAdd_10 hC 2 1) (Computable.const 2)

private theorem computableInProof_98 {S C : ℕ → ℕ} (hS : Computable S)
    (hC : Computable C) : Computable (corollariesInProof_164 S C) :=
  show Computable fun n : ℕ => 64 * S (4 * n + 3) * C (4 * n + 3) from
    computableGt_5 (computableGt_5 (Computable.const 64) (computableGtAdd_10 hS 4 3))
      (computableGtAdd_10 hC 4 3)

private theorem computableInProof_93 : Computable factorialInProof_74 :=
  computableInProof_98 (computableInProof_88 computableFactorial_18)
    computableFactorial_18

private theorem computableInProof_56 (c : ℕ) {P : ℕ → ℕ} (hP : Computable P) :
    Computable (corollariesInProof_168 c P) :=
  show Computable fun n : ℕ => 2560 * c ^ 2 * (n + 1) ^ 2 * P (2 * n + 1) from
    computableGt_5 (computableGt_5 (Computable.const _)
      (computableGt_7 computableGtSucc (Computable.const 2)))
      (computableGtAdd_10 hP 2 1)

private theorem computableInProof_70 : Computable logFactorial_3 :=
  computableInProof_56 logInProof_42 computableInProof_93

private theorem computableInProof_97 {K : ℕ → ℕ} (hK : Computable K) :
    Computable (maxSzpiroIndex K) :=
  show Computable fun m : ℕ => 6 ^ 12 * 36 ^ 7 * max (K (36 * m + 40)) 1 ^ 7 from
    computableGt_5 (Computable.const _)
      (computableGt_7 (computableGtMax (computableGtAdd_10 hK 36 40) (Computable.const 1))
        (Computable.const 7))

private theorem computableInProof_67 (c : ℕ) {P S : ℕ → ℕ} (hP : Computable P)
    (hS : Computable S) : Computable (corollariesInProof_141 c P S) :=
  show Computable fun n : ℕ => 80 * c ^ 2 * (72 * (n + 1) ^ 2) * P (3 * n + 2) * (S n + 1) from
    computableGt_5 (computableGt_5 (computableGt_5 (Computable.const _)
      (computableGt_5 (Computable.const 72)
        (computableGt_7 computableGtSucc (Computable.const 2))))
      (computableGtAdd_10 hP 3 2)) (computableGt_6 hS (Computable.const 1))

theorem computableFactorialComputable : ComputableFactorialCondition_4 :=
  ⟨computableFactorial_18, computableInProof_93, computableInProof_70,
    fun _ hK => computableInProof_67 logInProof_42 computableInProof_93
      (computableInProof_97 hK)⟩

end Corollaries
