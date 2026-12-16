import P.CanonicalClassInequality.IntersectionPairing.InterHs2

noncomputable section

namespace Arithmetic.Parshin.Inter

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace SubTranscendentalCondition

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {x : K}

theorem trans (hx : ElimInrCondition Ω x) (C : Sub Ω x) : Transcendental Ω C.y :=
  (transcendental_algebraMap_iff (algebraMap C.F K).injective).1 (by rw [C.hy]; exact hx.trans)

theorem fin (k : SchemeBranchSmoothCurveIntegralData) (hx : ElimInrCondition Ω x) (C : Sub Ω x) : FiniteDimensional Ω⟮C.y⟯ C.F :=
  (k.aevalEqAlgebraMap.sumMax Ω C.F C.y fun c hc => trans hx C (hc ▸ isAlgebraic_algebraMap c)).1

theorem existsLogCard (k : SchemeBranchSmoothCurveIntegralData) (hx : ElimInrCondition Ω x) (T : Finset K) : ∃ N : GenElimCondition Ω x, IrreducibleSubmoduleCondition Ω N.1 ∧ ∀ a ∈ T, a ∈ N.1 := by
  obtain ⟨N, -, h, -⟩ := (k.meanInProof hx).level GenElimCondition.numberFieldEqOne T
  exact ⟨N, ((k.meanInProof hx).maximalIdealEqLog N).1, h⟩

theorem rangeEqTop (k : SchemeBranchSmoothCurveIntegralData) (hx : ElimInrCondition Ω x) (C : Sub Ω x) : ∃ T : Finset K, ∀ N : GenElimCondition Ω x, (∀ a ∈ T, a ∈ N.1) →
    ∀ a, algebraMap C.F K a ∈ N.1 := by
  obtain ⟨T, hT⟩ := (fin k hx C).fg_top
  refine ⟨T.image (algebraMap C.F K), fun N h a => ?_⟩
  have ha : a ∈ Submodule.span Ω⟮C.y⟯ (T : Set C.F) := hT ▸ trivial
  induction ha using Submodule.span_induction with
  | mem a ha => exact h _ (Finset.mem_image_of_mem _ ha)
  | zero => simp
  | add a a' _ _ h1 h2 => exact map_add (algebraMap C.F K) a a' ▸ add_mem h1 h2
  | smul c a _ h1 =>
    have h2 : algebraMap C.F K c ∈ Ω⟮x⟯ := by
      have := IntermediateField.adjoin_map Ω {C.y} (IsScalarTower.toAlgHom Ω C.F K)
      rw [Set.image_singleton, IsScalarTower.coe_toAlgHom', C.hy] at this
      exact this.le ⟨c, c.2, rfl⟩
    rw [Algebra.smul_def, map_mul]
    exact mul_mem (N.1.algebraMap_mem ⟨_, h2⟩) h1

def intermediateFieldGt (N : GenElimCondition Ω x) (h : IrreducibleSubmoduleCondition Ω N.1) : Sub Ω x :=
  @Sub.mk Ω K _ _ _ x N.1 _ _ _ (.of_algebraMap_eq fun _ => rfl) h ⟨x, N.1.algebraMap_mem (AdjoinSimple.gen Ω x)⟩ rfl

def mvPolynomialIdentity_12 (N : GenElimCondition Ω x) (h : IrreducibleSubmoduleCondition Ω N.1) (C : Sub Ω x) (hC : ∀ a, algebraMap C.F K a ∈ N.1) :
    C.F →ₐ[Ω] (intermediateFieldGt N h).F :=
  { (algebraMap C.F K).codRestrict N.1 hC with
    commutes' := fun c => Subtype.ext (IsScalarTower.algebraMap_apply Ω C.F K c).symm }

end SubTranscendentalCondition

theorem finFinrankPos : FamIndepCondition_2 := by
  intro k Ω K _ _ _ x hx
  refine ⟨?_, fun C => ⟨SubTranscendentalCondition.trans hx C, ?_⟩, fun C₁ C₂ T => ?_⟩
  · obtain ⟨N, h, -⟩ := SubTranscendentalCondition.existsLogCard k hx ∅
    exact ⟨SubTranscendentalCondition.intermediateFieldGt N h⟩
  · have := SubTranscendentalCondition.fin k hx C
    exact finrank_pos
  obtain ⟨T₁, h₁⟩ := SubTranscendentalCondition.rangeEqTop k hx C₁
  obtain ⟨T₂, h₂⟩ := SubTranscendentalCondition.rangeEqTop k hx C₂
  obtain ⟨N, h, hN⟩ := SubTranscendentalCondition.existsLogCard k hx (T ∪ (T₁ ∪ T₂))
  exact ⟨SubTranscendentalCondition.intermediateFieldGt N h, SubTranscendentalCondition.mvPolynomialIdentity_12 N h C₁ (h₁ N fun a ha => hN a (by simp [ha])),
    SubTranscendentalCondition.mvPolynomialIdentity_12 N h C₂ (h₂ N fun a ha => hN a (by simp [ha])), fun a ha => ⟨⟨a, hN a (by simp [ha])⟩, rfl⟩,
    fun _ => rfl, fun _ => rfl⟩

end Arithmetic.Parshin.Inter
