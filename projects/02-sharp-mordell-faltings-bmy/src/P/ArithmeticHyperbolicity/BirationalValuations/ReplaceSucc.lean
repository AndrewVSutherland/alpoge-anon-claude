import P.ArithmeticHyperbolicity.BirationalValuations.IsAlgebraic
import P.ArithmeticHyperbolicity.BirationalValuations.GMemO
import P.ArithmeticHyperbolicity.BirationalValuations.ExistsRangeAlgebraicIndependent

namespace Arithmetic.BombieriLang

open Arithmetic.V Arithmetic.V.SchemeSetting IsTranscendenceBasisMapAddTheory

theorem replaceSucc : ArithmeticCondition_30 := by
  intro hLF hVolumeBound k K _ _ _ _ Y Δ p m τ f hF
  obtain ⟨hp, ⟨h0, g, hg, hgf⟩, hreg⟩ := hF
  replace h0 : existsSubalgebraAlgebraicIndependent k m τ (f 0) ≠ 0 := h0
  replace hgf : ∀ i : Fin p, existsSubalgebraAlgebraicIndependent k m τ (f i.succ) = g i • existsSubalgebraAlgebraicIndependent k m τ (f 0) := hgf
  set W : PluriForm k K p m := PiTensorProduct.tprod K fun _ => wedgeD k p τ with hW
  have hpowImpl : ∀ y, existsSubalgebraAlgebraicIndependent k m τ y = y • W := fun _ => rfl
  have hPolynomialGtAlgebraMap : W ≠ 0 := fun h => h0 (by rw [hpowImpl, h, smul_zero])
  have rEqZero : f 0 ≠ 0 := fun h => h0 (by rw [hpowImpl, h, zero_smul])
  have hfsImpl : ∀ i : Fin p, f i.succ = g i * f 0 := by
    intro i
    have h := hgf i
    rw [hpowImpl, hpowImpl, smul_smul, ← sub_eq_zero, ← sub_smul] at h
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hPolynomialGtAlgebraMap)
  have hfne : ∀ i, f i ≠ 0 := by
    intro i
    refine Fin.cases rEqZero (fun j => ?_) i
    rw [hfsImpl j]
    exact mul_ne_zero (hg.ne_zero j) rEqZero
  have hSuccIdentity_4 : ∀ i : Fin p, g i = f i.succ / f 0 := fun i => by
    rw [hfsImpl i, mul_div_cancel_right₀ _ rEqZero]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · exfalso
    subst hm
    have halImpl : ∀ i, f i ∈ algebraicClosure k K := by
      intro i
      have h := isAlgebraicInProof_21 (⊥ : IntermediateField k K) (f i) fun O hO =>
        gMemO Δ τ (f i) O
          (hreg i O fun a => hO _ (IntermediateField.algebraMap_mem _ a))
      exact mem_algebraicClosure_iff.mpr (Subalgebra.isAlgebraic_of_isAlgebraic_bot h)
    have h1 : g ⟨0, hp⟩ ∈ algebraicClosure k K := by
      rw [hSuccIdentity_4]
      exact div_mem (halImpl _) (halImpl _)
    exact hg.transcendental _ (mem_algebraicClosure_iff.mp h1)
  have hτ : AlgebraicIndependent k τ := by
    refine (hVolumeBound k K p).1 τ fun h => hPolynomialGtAlgebraMap ?_
    rw [hW]
    exact MultilinearMap.map_coord_zero _ (⟨0, hm⟩ : Fin m) h
  have hf : ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) (f i) := fun i =>
    isAlgebraicInProof_21 _ (f i) fun O hO =>
      gMemO_2 hLF hVolumeBound Δ τ hτ (f i) O
        (fun a => hO _ (IntermediateField.algebraMap_mem _ a)) hO
        (hreg i O fun a => hO _ (IntermediateField.algebraMap_mem _ a))
  exact existsRangeAlgebraicIndependent hLF τ f hτ hf hfne

end Arithmetic.BombieriLang
