import P.FixedDegreeWittMethod.WittCoordinateIdeals.FactorialConditionCondition2

namespace Arithmetic.FixedDegree
open Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.RelativeForm

namespace NumberFieldHeightCondition_6

private noncomputable def emptyElim_2 (d : ℕ) : IsAlgClosedCharZeroCondition_2 (Fin d) 0 :=
  IsAlgClosedCharZeroCondition_2.mk Empty Empty.elim d (Function.Embedding.refl _) (fun _ => 0) Fin.elim0

private theorem iMemEmptyElim (d : ℕ) (i : Fin d) :
    i ∈ Finset.map (emptyElim_2 d).e Finset.univ := by
  simp only [emptyElim_2, Finset.mem_map]
  exact ⟨i, Finset.mem_univ i, rfl⟩

private theorem sizeInProof_11 (d : ℕ) : (emptyElim_2 d).CardNatAbsCondition 0 := by
  refine ⟨(Fintype.card_eq_zero : Fintype.card Empty = 0).le, fun _ => ?_, fun i => Fin.elim0 i⟩
  simp [emptyElim_2, Bounded]

private theorem heightEqOne_3 (k : Type) [Field k] [NumberField k] (c : Empty → k) :
    heightImpl c = 1 := by
  simp [heightImpl]

private theorem emptyElim_7 (k : Type) [Field k] (d : ℕ) (c : (emptyElim_2 d).γ → k)
    (a : Fin d → k) : LamAevalCondition (emptyElim_2 d) c a := by
  refine ⟨fun i hi => absurd (iMemEmptyElim d i) hi, fun v hvImpl _ => funext fun l => hvImpl l (iMemEmptyElim d l)⟩

end NumberFieldHeightCondition_6

open NumberFieldHeightCondition_6 in
theorem emptyElimEmpty : NumberFieldHeightCondition_6 := fun k _ _ d =>
  ⟨emptyElim_2 d, Empty.elim, rfl, sizeInProof_11 d, heightEqOne_3 k _, emptyElim_7 k d _⟩

end Arithmetic.FixedDegree
