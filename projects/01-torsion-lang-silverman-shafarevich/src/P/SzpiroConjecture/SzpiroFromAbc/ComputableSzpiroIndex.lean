module
public import P.SzpiroConjecture.SzpiroFromAbc.CorollariesCondition


@[expose] public section

namespace Corollaries

private theorem computableGtAdd_3 (a b : ℕ) : Computable fun n : ℕ => a * n + b :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const a) Primrec.id)
    (Primrec.const b)).to_comp

private theorem computableGt_129 {A : ℕ → ℕ → ℕ} (hA : Computable₂ A) {f g : ℕ → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable₂ fun d m => f (A d (g m)) :=
  hf.comp (hA.comp Computable.fst (hg.comp Computable.snd))

theorem computableSzpiroIndex : ComputableSzpiroFieldSharpConst := by
  intro A hA
  have hs : Computable szpiroIndex := (computableGtAdd_3 36 40).of_eq fun _ => rfl
  have hf : Computable corollariesInProof_35 := (computableGtAdd_3 3 7).of_eq fun _ => rfl
  have h1 : Computable₂ (szpiroIndexInProof A) := by
    have := computableGt_129 hA (computableGtAdd_3 7 84) hs
    refine this.of_eq ?_
    intro p
    simp only [szpiroIndexInProof]
    ring
  have h2 : Computable₂ (szpiroFieldSharpConst A) :=
    computableGt_129 hA (computableGtAdd_3 7 72) hs
  have h3 : Computable₂ (corollariesInProof_40 A) := by
    have := computableGt_129 hA (computableGtAdd_3 2 24) hf
    refine this.of_eq ?_
    intro p
    simp only [corollariesInProof_40]
    ring
  have h4 : Computable₂ (corollariesInProof_37 A) :=
    computableGt_129 hA (computableGtAdd_3 2 15) hf
  refine ⟨h1, h2, h3, h4, ?_⟩
  exact ((computableGtAdd_3 7 84).comp (hA.comp Computable.id (Computable.const 40))).of_eq
    fun d => by simp only [id_eq, szpiroIndexInProof_2, szpiroIndexInProof, szpiroIndex]; ring

end Corollaries
