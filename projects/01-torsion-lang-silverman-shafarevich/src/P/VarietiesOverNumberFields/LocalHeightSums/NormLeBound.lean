module
public import P.VarietiesOverNumberFields.RegularFunctions.ArithmeticCondition
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.ArithmeticCondition_9
open NumberField Module TopologicalSpace Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Variety

private theorem boundBound_3 (hL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (w : Place F) {ι : Type}
    [Fintype ι] [DecidableEq ι] (M : ι → ℕ+) (i : ι) : w.bound (M i) ≤ w.bound (∏ j, M j) := by
  have hB := (hL F).2.1 w
  rw [← Finset.mul_prod_erase Finset.univ M (Finset.mem_univ i), (hB _ _).2.1]
  have h1 := (hB (M i) 1).1
  have h2 := (hB (∏ j ∈ Finset.univ.erase i, M j) 1).1
  nlinarith

theorem normLeBound_2 (hL : NumberFieldPlaceCondition) (hW : NumberFieldAffineOpensCondition) {k : Type} [Field k] [NumberField k] {V : Variety k}
    {q s : ℕ} (𝒜 : V.Atlas q s) (D : V.Divisor) (l : V.LocalHeight) (f : Fin (q + 1) → V.K)
    (hl : D.IsWeilFunction l) (hf : ∀ i, D.EqnCondition_3 (𝒜.U i) (f i)) (N : ℕ+) :
    ∃ N' : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (w : Place F) (i : Fin (q + 1)),
      P.pt ∈ (𝒜.U i).1 → P.pt ∉ D.supportIdentity_2 → (∀ j, w.norm (P.value (𝒜.t i j)) ≤ w.bound N) →
        |l F P w + Real.log (w.norm (P.value (f i)))| ≤ Real.log (w.bound N') := by
  classical
  choose M hM using fun i => hW k V D l (𝒜.U i) (f i) s (𝒜.t i) hl (hf i) (𝒜.coordinates i) N
  refine ⟨∏ i, M i, fun F _ _ _ P w i hU hD hb => ?_⟩
  refine (hM i F P w hU hD hb).trans (Real.log_le_log ?_ (boundBound_3 hL w M i))
  exact lt_of_lt_of_le one_pos ((hL F).2.1 w (M i) 1).1

end Arithmetic.CompleteVarieties.ArithmeticCondition_9
