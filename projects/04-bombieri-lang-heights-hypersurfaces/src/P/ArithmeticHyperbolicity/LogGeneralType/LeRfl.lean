import P.ArithmeticHyperbolicity.LogGeneralType.BirationalData
import P.ArithmeticHyperbolicity.ModelsAndBlowups.HopenCommRingCat

noncomputable section

open CategoryTheory AlgebraicGeometry Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic.Log

namespace CompAppCompBaseTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem isOpenImmersionBase {Y : Model k K} {X X' : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X} (g : X' ⟶ X) [IsIso g]
    (h : SpecCommRingCatCondition_2 Y f η) : SpecCommRingCatCondition_2 Y (g ≫ f) (η ≫ inv g) := by
  obtain ⟨ι, hι, hcov, hiff⟩ := h
  have : ∀ b, IsOpenImmersion (ι b) := fun b => (hι b).1
  have hgi : ∀ y, (inv g).base (g.base y) = y := fun y => by
    simpa using Scheme.hom_inv_apply (asIso g) y
  have hinj : Function.Injective (inv g).base := fun a a' e => by
    simpa [← Scheme.Hom.comp_apply] using congrArg g.base e
  refine ⟨fun b => ι b ≫ inv g, fun b => ⟨by dsimp only; infer_instance, ?_, ?_⟩,
    fun x => ?_, fun b c q => ?_⟩
  · simp [(hι b).2.1]
  · rw [← Category.assoc, (hι b).2.2]
  · obtain ⟨b, q, hq⟩ := hcov (g.base x)
    exact ⟨b, q, by simp only [Scheme.Hom.comp_base, TopCat.comp_app, hq, hgi]⟩
  · rw [← hiff b c q]
    simp only [Scheme.Hom.comp_base, TopCat.comp_app]
    exact ⟨fun ⟨q', e⟩ => ⟨q', hinj e⟩, fun ⟨q', e⟩ => ⟨q', by rw [e]; rfl⟩⟩

theorem isIsoInProof {X : Scheme.{0}} (t : FunctorialResolution.SequenceOfBlowups X) :
    IsIso (t.objSpec 0) := by
  have hd : t.transitionMapImpl (Nat.zero_le 0) = 𝟙 _ := by
    rw [FunctorialResolution.SequenceOfBlowups.transitionMapImpl, show (homOfLE (Nat.zero_le 0)).op = 𝟙 (Opposite.op 0) from
      Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
  rw [FunctorialResolution.SequenceOfBlowups.objSpec, hd]
  infer_instance

theorem submoduleEqDep (hIndepGt : ModelIdealCondition_4) {Y : Model k K} {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X}
    (t : FunctorialResolution.SequenceOfBlowups X) (hY : SpecCommRingCatCondition_2 Y f η) (htop : Nonempty t.top) :
    ∀ i, i ≤ t.length → ∃ (Y' : Model k K) (η' : Spec (CommRingCat.of K) ⟶ t.schemeAt i),
      SpecCommRingCatCondition_2 Y' (t.objSpec i ≫ f) η' ∧ η' ≫ t.objSpec i = η ∧
        ∀ b', ∃ b, Y.chartImpl b ≤ Y'.chartImpl b' := by
  intro i
  induction i with
  | zero =>
    intro _
    have := isIsoInProof t
    exact ⟨Y, η ≫ inv (t.objSpec 0), isOpenImmersionBase _ hY, by simp,
      fun b' => ⟨b', le_rfl⟩⟩
  | succ i ih =>
    intro hi
    obtain ⟨hLeOfSuccLe, hValueNeZero_51, hBallMembership_6, hNatEmbedding, hle⟩ := ih (Nat.le_of_succ_le hi)
    have hNeInProof : Nonempty (t.schemeAt (i + 1)) := ⟨(t.transitionMapImpl hi).base htop.some⟩
    obtain ⟨Y', η', hY', existsCongr, hle'⟩ := specEqChart hIndepGt hLeOfSuccLe (t.objSpec i ≫ f) hValueNeZero_51
      (t.transitionMapSucc i) (t.center i) hBallMembership_6 (t.isBlowup i hi) hNeInProof
    have hs : t.transitionMapSucc i ≫ t.objSpec i = t.objSpec (i + 1) :=
      t.transitionMap_comp_projectionToBase (Nat.le_succ i)
    refine ⟨Y', η', ?_, ?_, fun b' => ?_⟩
    · rw [← hs, Category.assoc]
      exact hY'
    · rw [← hs, ← Category.assoc, existsCongr, hNatEmbedding]
    · obtain ⟨b, hb⟩ := hle' b'
      obtain ⟨b₀, hb₀⟩ := hle b
      exact ⟨b₀, hb₀.trans hb⟩

end CompAppCompBaseTheory

theorem leRfl_12 : ArithmeticHyperbolicCondition_51 := by
  intro hIndepGt k K _ _ _ Y X f η t hY htop
  exact CompAppCompBaseTheory.submoduleEqDep hIndepGt t hY htop t.length le_rfl

end Arithmetic.Hyperbolic.Log
