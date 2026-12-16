module

public import P.Framework.SubmoduleSystems.MeasuredSystems.MeasuredSubmoduleSystem

@[expose] public section

open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.PreorderOrderTopTheory

variable {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R}

structure ValuationSubringMvPolynomial (l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ) : Prop where
  mono : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → l A ≤ l B
  matrixSub_14 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    l A = l (A ⊓ SubmoduleSystem.Sub.comap t ⊥) + l (A.map t)

namespace ValuationSubringMvPolynomial
variable {l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ} (h : ValuationSubringMvPolynomial l)
  {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem numberFieldEqOne : l (⊥ : M.Sub ι) = 0 := by
  simpa using h.matrixSub_14 (0 : Matrix ι ι R) (⊥ : M.Sub ι)

theorem submoduleSystemSubEq_5 (t : Matrix κ ι R) (A : M.Sub ι) (hA : ∀ x ∈ A.1, arithmeticAction M.W t x = 0 → x = 0) :
    l (A.map t) = l A := by
  have e : A ⊓ SubmoduleSystem.Sub.comap t ⊥ = ⊥ := le_bot_iff.1 <| SubmoduleSystem.Sub.iffIffConst.2 fun x hx => by
    simp at hx ⊢
    exact hA x hx.1 hx.2
  rw [h.matrixSub_14 t A, e, h.numberFieldEqOne, zero_add]

private theorem notNotIteEqRightEq {ι' : Type} [Fintype ι'] (f : ι → ι') (X : M.Sub ι') (A : M.Sub ι)
    (hX : ∀ x ∈ X.1, x ∘ f = 0 → x = 0) (hA : ∀ y, y ∈ A.1 ↔ ∃ x ∈ X.1, x ∘ f = y) :
    l X = l A := by
  rw [show A = X.map (selImpl R f) from SubmoduleSystem.Sub.ext fun y => by rw [hA, SubmoduleSystem.Sub.selIff]]
  exact (h.submoduleSystemSubEq_5 _ X fun x hx h0 => hX x hx (by rwa [arithmeticActionIdentity_7] at h0)).symm

theorem selInlEq (X : M.Sub (ι ⊕ κ)) (A : M.Sub ι)
    (hX : ∀ x ∈ X.1, x ∘ Sum.inl = 0 → x ∘ Sum.inr = 0)
    (hA : ∀ y, y ∈ A.1 ↔ ∃ x ∈ X.1, x ∘ Sum.inl = y) : l X = l A :=
  h.notNotIteEqRightEq _ X A (fun x hx h0 => by
    ext (i | k)
    exacts [congrFun h0 i, congrFun (hX x hx h0) k]) hA

theorem directSumSubmodules (A : M.Sub ι) (B : M.Sub κ) : l (A.directSum B) = l A + l B := by
  rw [h.matrixSub_14 (selImpl R Sum.inl), add_comm, show (A.directSum B).map (selImpl R Sum.inl) = A from
    SubmoduleSystem.Sub.ext fun y => SubmoduleSystem.Sub.selIff.trans ⟨fun ⟨x, hx, hy⟩ => hy ▸ (SubmoduleSystem.Sub.directSumSubmodulesIffInl.1 hx).1,
      fun hy => ⟨Sum.elim y 0, SubmoduleSystem.Sub.directSumSubmodulesIffInl.2 ⟨hy, B.1.zero_mem⟩, rfl⟩⟩]
  congr 1
  refine h.notNotIteEqRightEq Sum.inr _ B (fun x hx h0 => ?_) fun y => ?_ <;>
    simp [SubmoduleSystem.Sub.directSumSubmodulesIffInl] at *
  · ext (i | k)
    exacts [congrFun hx.2 i, congrFun h0 k]
  · exact ⟨fun hy => ⟨Sum.elim 0 y, ⟨⟨A.1.zero_mem, hy⟩, rfl⟩, rfl⟩,
      fun ⟨x, hx, hy⟩ => hy ▸ hx.1.2⟩

theorem subDirectSumSubmodules (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) :
    l (A.map t ⊔ B) + l (A ⊓ B.comap t) = l A + l B := by
  classical
  have hI : (A.directSum B).map (Matrix.fromCols t 1) = A.map t ⊔ B := by
    ext y
    simp [Submodule.mem_sup, SubmoduleSystem.Sub.directSumSubmodulesIffInl, arithmeticActionIdentity_6]
    exact ⟨fun ⟨x, ⟨ha, hb⟩, e⟩ => ⟨_, ha, _, hb, e⟩,
      fun ⟨a, ha, b, hb, e⟩ => ⟨Sum.elim a b, ⟨ha, hb⟩, e⟩⟩
  have hK : l (A.directSum B ⊓ SubmoduleSystem.Sub.comap (Matrix.fromCols t 1) ⊥) = l (A ⊓ B.comap t) := by
    refine h.selInlEq _ _ (fun x hx h0 => ?_) fun y => ?_ <;>
      simp [SubmoduleSystem.Sub.directSumSubmodulesIffInl, arithmeticActionIdentity_6, Function.comp_def] at *
    · simpa [h0] using hx.2
    · refine ⟨fun ⟨ha, hb⟩ => ⟨Sum.elim y (-arithmeticAction M.W t y), ⟨⟨ha, B.1.neg_mem hb⟩,
        add_neg_cancel _⟩, rfl⟩, fun ⟨x, ⟨⟨ha, hb⟩, hx⟩, e⟩ =>
          e ▸ ⟨ha, eq_neg_of_add_eq_zero_left hx ▸ B.1.neg_mem hb⟩⟩
  linarith [hI ▸ hK ▸ h.matrixSub_14 (Matrix.fromCols t 1) (A.directSum B), h.directSumSubmodules A B]

theorem towGt : SubmoduleSystemRelSubRelMapData_2 M fun A B => ENNReal.ofReal (l A - l (A ⊓ B)) where
  relEqZero hAB := by simp [inf_eq_left.2 hAB]
  hRelIdentity A B := by rw [inf_left_idem]
  rel_add hCB hBA := by
    rw [inf_eq_right.2 (hCB.trans hBA), inf_eq_right.2 hBA, inf_eq_right.2 hCB,
      ← ENNReal.ofReal_add (sub_nonneg.2 (h.mono hBA)) (sub_nonneg.2 (h.mono hCB)),
      sub_add_sub_cancel]
  rel_map t A B := by
    rw [inf_eq_right.2 le_sup_right]
    congr 1
    linarith [h.subDirectSumSubmodules t A B]

end ValuationSubringMvPolynomial
end ArithmeticProofFramework.PreorderOrderTopTheory
