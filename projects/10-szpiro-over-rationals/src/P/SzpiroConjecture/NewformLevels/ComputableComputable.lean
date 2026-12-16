module
public import P.SzpiroConjecture.NewformLevels.ComputableMaxCondition
public import P.SzpiroConjecture.NewformLevels.Computable
public import P.SzpiroConjecture.NewformLevels.ComputableFactorialComputable

@[expose] public section

namespace Corollaries

variable {α : Type} [Primcodable α]

private theorem primrecGtPow : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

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

private theorem computableGtSearchProcedure {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem computableGt_118 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a / g a :=
  Primrec.nat_div.to_comp.comp hf hg

private theorem computableGtAdd_3 {f : α → ℕ} (hf : Computable f) (a b : ℕ) :
    Computable fun x => a * f x + b :=
  computableGt_6 (computableGt_5 (Computable.const a) hf) (Computable.const b)

private theorem computableGtPow_16 {f : α → ℕ} (hf : Computable f) :
    Computable fun x => 2 ^ (f x * (f x - 1) / 2) :=
  computableGt_7 (Computable.const 2)
    (computableGt_118 (computableGt_5 hf (computableGtSearchProcedure hf (Computable.const 1)))
      (Computable.const 2))

private theorem computableMax_3 {K : ℕ → ℕ} (hK : Computable K) :
    Computable (maxInProof_19 K) :=
  show Computable fun m : ℕ => 3888 * max (K (3 * m + 7)) 1 ^ 2 from
    computableGt_5 (Computable.const 3888)
      (computableGt_7 (computableGtMax (hK.comp (computableGtAdd_3 Computable.id 3 7))
        (Computable.const 1)) (Computable.const 2))

private theorem computableInProof_106 (d s : ℕ) : Computable (corollariesInProof_130 d s) :=
  show Computable fun k : ℕ => 2 ^ (k * (k - 1) / 2) * (d * s) ^ k from
    computableGt_5 (computableGtPow_16 Computable.id)
      (computableGt_7 (Computable.const _) Computable.id)

private theorem computableGt_243 {C : ℕ → ℕ → ℕ} {P R : ℕ → ℕ}
    (hC : Computable₂ C) (hP : Computable P) (hR : Computable R) (t : ℕ) :
    Computable fun p : ℕ × ℕ × ℕ => corollariesInProof_106 C P R t p.1 p.2.1 p.2.2 := by
  have hm : Computable fun p : ℕ × ℕ × ℕ => 2 * p.2.2 + 1 :=
    computableGtAdd_3 (Computable.snd.comp Computable.snd) 2 1
  exact computableGt_5 (computableGt_5 (computableGt_5 (hC.comp Computable.fst hm)
    (Computable.const _)) (hP.comp hm)) (hR.comp (Computable.fst.comp Computable.snd))

private theorem computableInProof_94 (m l : ℕ) {C : ℕ → ℕ → ℕ} {P : ℕ → ℕ}
    (hC : Computable₂ C) (hP : Computable P) : Computable (corollariesInProof_84 m l C P) := by
  have hm : Computable fun n : ℕ => 4 * n + 3 := computableGtAdd_3 Computable.id 4 3
  exact computableGt_5 (computableGt_5 (computableGt_5 (Computable.const _)
    (computableGt_7 (computableGt_6 Computable.id (Computable.const 1)) (Computable.const 2)))
    (hC.comp (Computable.const 0) hm)) (hP.comp hm)

private theorem computableInProof_95 {S : ℕ → ℕ → ℕ → ℕ}
    (hS : Computable fun p : ℕ × ℕ × ℕ => S p.1 p.2.1 p.2.2) (d : ℕ) :
    Computable₂ (corollariesInProof_144 S d) := by
  have hS' : Computable fun p : ℕ × ℕ => S p.1 0 p.2 :=
    hS.comp (Computable.pair Computable.fst (Computable.pair (Computable.const 0) Computable.snd))
  exact computableGt_5 (computableGt_5 (computableGtPow_16 Computable.fst) hS')
    (computableGt_7 (Computable.const _) (computableGtSearchProcedure Computable.fst (Computable.const 1)))

private theorem computableInProof_108 (d : ℕ) :
    Computable (corollariesInProof_120 d) :=
  computableGt_5 (computableGtPow_16 Computable.id)
    (computableGt_7 (Computable.const _) (computableGtSearchProcedure Computable.id (Computable.const 1)))

private theorem computableGt_207 (m l : ℕ) {C : ℕ → ℕ → ℕ} {P R : ℕ → ℕ}
    (hC : Computable₂ C) (hP : Computable P) (hR : Computable R) (t : ℕ) :
    Computable fun p : ℕ × ℕ × ℕ => corollariesInProof_169 m l C P R t p.1 p.2.1 p.2.2 :=
  computableGt_6 (computableGt_6 (Computable.const 1) (computableGt_243 hC hP hR t))
    ((computableInProof_94 m l hC hP).comp (Computable.snd.comp Computable.snd))

private theorem computableInProof_96 {D : ℕ → ℕ} (hD : Computable D) :
    Computable (corollariesInProof_161 D) :=
  computableGt_5 hD (Computable.const _)

private theorem computableGt_284 {S : ℕ → ℕ → ℕ → ℕ}
    (hS : Computable fun p : ℕ × ℕ × ℕ => S p.1 p.2.1 p.2.2) :
    Computable fun p : ℕ × ℕ × ℕ => corollariesInProof_177 S p.1 p.2.1 p.2.2 :=
  computableGt_5 hS (Computable.const _)

theorem computableComputable_2 : ComputableMaxCondition_2 := by
  intro K hK
  have hC : Computable₂ factorialMaxFactorial := computableInProof_15.2.1
  have hP := computableMax_3 hK
  have hR : Computable (corollariesInProof_127 K) := computableInProof_106 _ _
  have hS : Computable fun p : ℕ × ℕ × ℕ => maxMaxFactorial_2 K p.1 p.2.1 p.2.2 :=
    computableGt_243 hC hP hR _
  exact ⟨hS, computableInProof_94 _ _ hC hP, computableInProof_95 hS _, hR,
    computableInProof_108 _, computableGt_207 _ _ hC hP hR _,
    computableInProof_96 (computableFactorialComputable.2.2.2 K hK),
    computableGt_284 hS⟩

end Corollaries
