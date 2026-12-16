import P.ArithmeticHyperbolicity.RegularForms.BirationalData

noncomputable section

open Arithmetic.V.SchemeSetting Arithmetic.GeneralTypeModels

namespace Arithmetic.RegularForms

theorem finCasesOneMem {L K : Type} [Field L] [Field K] [Algebra L K] {p : ℕ} (y : Fin p → K) :
    ValuationSubringAlgebraMapCondition_2 (natDegreeIdentity L ![1 / ∏ i, y i] ![y]) := fun O _ =>
  ⟨1, ![1], ![y], fun a => by fin_cases a; exact O.one_mem, by simp [natDegreeIdentity]⟩

theorem wedgeDInProof_2 {L K : Type} [Field L] [Field K] [Algebra L K] {X : Model L K} {Δ : ModelCountSizeEqnData X}
    {n p m : ℕ} {τ : Fin p → K} {f : Fin (p + 1) → K} (h : IndependentRatiosPrimeSpectrum Δ n m τ f) :
    IndependentRatiosPrimeSpectrum_2 Δ n m (wedgeD L p τ) f := h

theorem univIsOpen : UnivRelativeInequalityAtCondition (n := 0) (J := Unit) (fun _ => Set.univ) (fun _ _ => Set.univ) (fun _ _ => id)
    (fun _ _ _ => 1) (fun _ _ => 0) fun _ _ _ => 0 where
  isOpen _ _ := ⟨isOpen_univ, isOpen_univ, le_rfl⟩
  transition _ _ _ _ := ⟨trivial, rfl, differentiableAt_id⟩
  smooth _ _ := ⟨contDiffOn_const, fun _ _ => zero_le_one⟩
  agree _ _ _ _ _ := rfl
  support _ _ _ h := (h.2 trivial).elim
  compact _ := ⟨Set.univ, le_rfl, (Set.toFinite _).isCompact, fun _ h => (h.2 trivial).elim⟩
  castZeroMapZeroEq _ _ _ := by simp
  subalgebraBall _ := ⟨contDiffOn_const, fun _ => contDiffOn_const⟩
  hFderivIdentity _ _ _ _ := by simp
  top _ _ _ _ := by simp
  below _ _ _ _ _ := Subsingleton.elim _ _

end Arithmetic.RegularForms
