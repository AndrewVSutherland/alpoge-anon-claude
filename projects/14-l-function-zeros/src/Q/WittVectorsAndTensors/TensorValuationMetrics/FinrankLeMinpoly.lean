module
public import Q.WittVectorsAndTensors.TensorValuationMetrics.Val

@[expose] public section

namespace IntegralBoundCenCondition
open Finset MulUnusedSectionVarsTheory hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition)
noncomputable section
variable [Val]
variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → 𝕂}

def finrankLeMinpoly {J : Type} [Fintype J] (S : J → Prop) (j : J) : ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma cardLtCardEquivFinLt (h : S j) : finrankLeMinpoly S j < #{j | S j} :=
  card_lt_card <| (ssubset_iff_of_subset fun _ hk => by simp_all).2
    ⟨j, by simpa using h, by simp⟩
lemma iEqJ (h : S i) (h' : S j) (e : finrankLeMinpoly S i = finrankLeMinpoly S j) : i = j := by
  have key : ∀ {a b}, S a → Fintype.equivFin J a < Fintype.equivFin J b → finrankLeMinpoly S a < finrankLeMinpoly S b :=
    fun ha hab => card_lt_card <| (ssubset_iff_of_subset fun _ hk => by
      simp at hk ⊢; exact ⟨hk.1, hk.2.trans hab⟩).2 ⟨_, by simpa using ⟨ha, hab⟩, by simp⟩
  by_contra hNeInProof
  rcases lt_or_gt_of_ne ((Fintype.equivFin J).injective.ne hNeInProof) with hl | hl
  exacts [(key h hl).ne e, (key h' hl).ne' e]
end

end
end IntegralBoundCenCondition
