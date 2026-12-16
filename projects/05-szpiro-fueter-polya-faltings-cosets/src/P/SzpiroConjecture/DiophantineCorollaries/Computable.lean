module
public import P.SzpiroConjecture.DiophantineCorollaries.CorollariesCondition2

@[expose] public section

namespace Corollaries

variable {α : Type} [Primcodable α]

private theorem computableGt_6 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computableGt_5 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computableGt_7 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

private theorem rangeEqRec (f : ℕ → ℕ) (n : ℕ) :
    ∑ e ∈ Finset.range (n + 1), f e =
      Nat.rec (motive := fun _ => ℕ) (f 0) (fun k s => f (k + 1) + s) n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, add_comm]

private theorem computableGtRange_2 {f : ℕ → ℕ} (hf : Computable f) :
    Computable fun d => ∑ e ∈ Finset.range (d + 1), f e := by
  have step : Computable₂ fun (_ : ℕ) (q : ℕ × ℕ) => f (q.1 + 1) + q.2 :=
    computableGt_6 (hf.comp (computableGt_6 (Computable.fst.comp Computable.snd)
      (Computable.const 1))) (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec Computable.id (Computable.const (f 0)) step).of_eq fun d =>
    (rangeEqRec f d).symm

private theorem computableInProof_120 : Computable₂ corollariesInProof_41 :=
  show Computable fun p : ℕ × ℕ =>
      3 ^ p.2 * (p.1 * (2 ^ (p.1 + 1) * 9 ^ (p.1 * p.2) + 1) ^ (p.1 + 1)) from
    computableGt_5 (computableGt_7 (Computable.const 3) Computable.snd)
      (computableGt_5 Computable.fst
        (computableGt_7
          (computableGt_6
            (computableGt_5
              (computableGt_7 (Computable.const 2)
                (computableGt_6 Computable.fst (Computable.const 1)))
              (computableGt_7 (Computable.const 9)
                (computableGt_5 Computable.fst Computable.snd)))
            (Computable.const 1))
          (computableGt_6 Computable.fst (Computable.const 1))))

private theorem computableInProof_65 {B : ℕ → ℕ → ℕ} (hB : Computable₂ B) :
    Computable (rangeInProof_21 B) :=
  show Computable fun d => (d + 1) * (∑ e ∈ Finset.range (d + 1), B e 1 + 1) from
    computableGt_5 (computableGt_6 Computable.id (Computable.const 1))
      (computableGt_6 (computableGtRange_2 (hB.comp Computable.id (Computable.const 1)))
        (Computable.const 1))

private theorem computableInProof_69 {A : ℕ → ℕ → ℕ} {C : ℕ → ℕ} (hA : Computable₂ A)
    (hC : Computable C) : Computable (rangeInProof_50 A C) :=
  computableGtRange_2 (computableGt_6 (hA.comp Computable.id (Computable.const 0)) hC)

private theorem computableInProof_117 {A : ℕ → ℕ → ℕ} {C : ℕ → ℕ} (hA : Computable₂ A)
    (hC : Computable C) : Computable (rangeInProof_57 A C) :=
  have hM := computableInProof_69 hA hC
  show Computable fun d =>
      2 * (5 + rangeInProof_50 A C d + rangeInProof_50 A C d * rangeInProof_50 A C d * d) from
    computableGt_5 (Computable.const 2)
      (computableGt_6 (computableGt_6 (Computable.const 5) hM)
        (computableGt_5 (computableGt_5 hM hM) Computable.id))

private theorem computableInProof_85 {A : ℕ → ℕ → ℕ} {C g : ℕ → ℕ} (hA : Computable₂ A)
    (hC : Computable C) (hg : Computable g) : Computable (fermatExponentBound A C g) :=
  have hK := computableInProof_117 hA hC
  show Computable fun d => rangeInProof_57 A C d * g d + rangeInProof_57 A C d + 1 from
    computableGt_6 (computableGt_6 (computableGt_5 hK hg) hK) (Computable.const 1)

theorem computableInProof_126 : ComputableRangeCondition_3 :=
  ⟨computableInProof_65 computableInProof_120, fun _ _ hA hC =>
    computableInProof_85 hA hC (computableInProof_65 computableInProof_120)⟩

end Corollaries
