import P.CanonicalClassInequality.NodeLengthInequality.Uniform
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module Arithmetic.FunctionFieldCurves IntermediateField

namespace ValuationSubringIdealCondition_2

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem algebraMapDistinct_8 (X : Frame Ω F) (c : Ω) : X.x ≠ algebraMap Ω F c := fun h => by
  have := X.hD
  rw [h, Derivation.map_algebraMap] at this
  exact zero_ne_one this

theorem transcendentalInProof_18 [IsAlgClosed Ω] (X : Frame Ω F) : Transcendental Ω X.x := fun h => by
  have := isAlgebraic_adjoin_simple h.isIntegral
  obtain ⟨c, hc⟩ := adjoin_simple_eq_bot_iff.1 (eq_bot_of_isAlgClosed_of_isAlgebraic Ω⟮X.x⟯)
  exact algebraMapDistinct_8 X c hc.symm

theorem tensorProductMemAdjoin {K : Type} [Field K] [Algebra Ω K] [Algebra F K] [IsScalarTower Ω F K] (x : F)
    (a : Ω⟮x⟯) : algebraMap F K a ∈ Ω⟮algebraMap F K x⟯ := by
  have h : (Ω⟮x⟯).map (IsScalarTower.toAlgHom Ω F K) = Ω⟮algebraMap F K x⟯ := by
    rw [adjoin_map, Set.image_singleton]
    rfl
  exact h ▸ (mem_map _).2 ⟨a, a.2, rfl⟩

theorem isAlgebraicAlgebraMap_7 {K : Type} [Field K] [Algebra Ω K] [Algebra F K] [IsScalarTower Ω F K]
    [Algebra.IsAlgebraic F K] (x : F) [FiniteDimensional Ω⟮x⟯ F] :
    Algebra.IsAlgebraic Ω⟮algebraMap F K x⟯ K := by
  have := Algebra.IsAlgebraic.trans Ω⟮x⟯ F K
  let φ : Ω⟮x⟯ →+* Ω⟮algebraMap F K x⟯ :=
    (algebraMap Ω⟮x⟯ K).codRestrict Ω⟮algebraMap F K x⟯ (tensorProductMemAdjoin x)
  refine ⟨fun z => ?_⟩
  simpa using (Algebra.IsAlgebraic.isAlgebraic (R := Ω⟮x⟯) z).ringHom_of_comp_eq φ (RingHom.id K)
    φ.injective (by ext; rfl)

end ValuationSubringIdealCondition_2

open ValuationSubringIdealCondition_2 in
theorem isAlgClosedCharZero_2 : ArithmeticCondition_95 := by
  intro k L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE
  have : IsAlgClosed Ω := IrreducibleSubmoduleCondition.isAlgClosedInProof (k := Ω) (F := F)
  have : CharZero Ω := IrreducibleSubmoduleCondition.charZeroInProof (k := Ω) (F := F)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  obtain ⟨hfin, -⟩ := k.aevalEqAlgebraMap.sumMax Ω F E.X.x (algebraMapDistinct_8 E.X)
  refine ⟨⟨inferInstance, inferInstance, inferInstance,
    (transcendental_algebraMap_iff (algebraMap F (AlgebraicClosure F)).injective).2 (transcendentalInProof_18 E.X),
    isAlgebraicAlgebraMap_7 E.X.x⟩, finrank_pos, ?_⟩
  obtain ⟨A, hA, -⟩ := k.aevalEqAlgebraMap.ratFunc_20 F (AlgebraicClosure F) E.a
  obtain ⟨A', hA', -⟩ := k.aevalEqAlgebraMap.ratFunc_20 F (AlgebraicClosure F) (E.X.D.restrictScalars ℤ)
  obtain ⟨d, hd1Impl, algebraMapInProof_150, hlift⟩ := hE.lift
  have hA' : ∀ f, A' (algebraMap F _ f) = algebraMap F _ (E.X.D f) := hA'
  refine ⟨A, A', ⟨fun c => ?_, ?_, fun c => ?_, ?_⟩, fun f => ⟨hA f, hA' f⟩⟩
  · rw [coeffEqSupport, IsScalarTower.algebraMap_apply Ω F, hA, hlift, algebraMapInProof_150, map_zero, map_zero]
  · rw [IsScalarTower.algebraMap_apply Ω F, hA, hlift, hd1Impl, map_one, map_one]
  · rw [IsScalarTower.algebraMap_apply Ω F, hA', Derivation.map_algebraMap, map_zero]
  · rw [hA', E.X.hD, map_one]

end Arithmetic.Parshin.CanonicalClassInequality
