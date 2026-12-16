import P.FaltingsHeightBounds.SemiabelianReduction.Spec

noncomputable section

namespace Arithmetic.AbelianHeights.Semiabelian

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron

lemma isImmersionInProof {k : Type} [Field k] (G : GroupScheme k) :
    IsImmersion (η[G.X]).left := by
  have h := Over.w η[G.X]
  rw [Over.tensorUnit_hom] at h
  have : IsImmersion ((η[G.X]).left ≫ G.X.hom) := by
    rw [h]
    exact inferInstanceAs (IsImmersion (𝟙 (Spec (.of k))))
  exact IsImmersion.of_comp _ G.X.hom

open MonoidalCategory in
lemma quasiCompactInProof_8 {k : Type} [Field k] (G : GroupScheme k)
    (hG : LocallyOfFiniteTypeQuasiCompact G.X) : QuasiCompact (η[G.X]).left := by
  have := hG.1
  have := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : CompactSpace (𝟙_ (Over (Spec (.of k)))).left := by
    rw [Over.tensorUnit_left]; infer_instance
  exact quasiCompact_of_compactSpace _

lemma isPullbackPullback {S : Scheme.{0}} {X Y Z : Over S} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback (pullback.fst f g).left (pullback.snd f g).left f.left g.left :=
  (IsPullback.of_hasPullback f g).map (Over.forget S)

theorem overSpec_12 : SubmoduleConditionTangentCondition := by
  intro sumMemMap k _ G n hG
  have hpowImpl : ∀ {T : Over (Spec (.of k))} (P : T ⟶ G.X), P ^ n = P ≫ (𝟙 G.X) ^ n := by
    intro T P
    rw [comp_pow, Category.comp_id]
  have := hG.1
  have := hG.2
  have := isImmersionInProof G
  have := quasiCompactInProof_8 G hG
  have hi : IsImmersion (pullback.fst ((𝟙 G.X) ^ n) η[G.X]).left :=
    MorphismProperty.of_isPullback (isPullbackPullback _ _).flip ‹_›
  have hq : QuasiCompact (pullback.fst ((𝟙 G.X) ^ n) η[G.X]).left :=
    MorphismProperty.of_isPullback (isPullbackPullback _ _).flip ‹_›
  have hZImpl : LocallyOfFiniteTypeQuasiCompact (pullback ((𝟙 G.X) ^ n) η[G.X]) := by
    rw [LocallyOfFiniteTypeQuasiCompact, ← Over.w (pullback.fst ((𝟙 G.X) ^ n) η[G.X])]
    exact ⟨inferInstance, inferInstance⟩
  have hfst : (pullback.fst ((𝟙 G.X) ^ n) η[G.X]) ^ n = 1 := by
    refine (hpowImpl _).trans ?_
    rw [pullback.condition, Hom.one_def]
    congr 1
    exact CartesianMonoidalCategory.toUnit_unique _ _
  rcases sumMemMap k _ hZImpl with hfin | ⟨R, _, _, j, f, hj, hf⟩
  · left
    intro Ω _ _
    have := hfin Ω
    refine (Set.finite_range fun z : spec k Ω ⟶ pullback ((𝟙 G.X) ^ n) η[G.X] =>
      z ≫ pullback.fst _ _).subset ?_
    intro P hP
    refine ⟨pullback.lift P (CartesianMonoidalCategory.toUnit _) ?_, pullback.lift_fst _ _ _⟩
    rw [← hpowImpl P, show P ^ n = 1 from hP, Hom.one_def]
  · right
    refine ⟨R, _, _, j ≫ pullback.fst _ _, f, ?_, ?_, hf⟩
    · rw [Over.comp_left]
      infer_instance
    · rw [← comp_pow, hfst, comp_one]

end Arithmetic.AbelianHeights.Semiabelian
