import P.CurvesOverFunctionFields.LieDerivativeTraces.FinrankEqGenus

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open scoped Classical NNReal

theorem matrixIdentitySec : EndConditionCondition_11 := by
  intro cl matrixIdentity_5 L ι _ S n z Y π D e r q hn hY hG ap hD he hq
  obtain ⟨-, isUnitComap, ge, -, -, sec, -⟩ := matrixIdentity_5.skel L S
  have sh : ∀ β ∈ S.rangeBound, ∀ i f, Y.G β (i - n) f → β.2.oneLeFinrank i (f β.1 * S.gen β ^ n) := fun β hβ i f h => by
    refine β.2.leTransInProof (le_of_eq ?_) (β.2.algebraMapInProof_3 cl.unfoldVAdd ((hG _ _ _).1 h) (Or.inr le_rfl))
    rw [β.2.valuationIdentityIdentity cl.unfoldVAdd (ge β).1, (ge β).2, isUnitComap, if_pos hβ]
    ring
  have s0 : ∀ β ∈ S.rangeBound, ∀ f, Y.G β (-n) f → β.2.oneLeFinrank 0 (f β.1 * S.gen β ^ n) := fun β hβ f h =>
    sh β hβ 0 f (by simpa using h)
  let Γ : Submodule L (∀ i, S.K i) :=
    { carrier := {f | (∀ β ∈ S.rangeBound, Y.G β (-n) f) ∧ ∀ β ∈ S.rangeBound,
        β.2.val (f β.1 * S.gen β ^ n) = (-1) ^ n * (S.topInProof β).2.val (f (S.topInProof β).1 * S.gen (S.topInProof β) ^ n)}
      zero_mem' := ⟨fun _ _ _ _ => map_zero _, fun β _ => by
        simp [(PlaceImpl.iffAlgebraMap _ cl (PlaceImpl.inlInProof_5 _ 0)).2 (PlaceImpl.inlInProof_5 _ 1)]⟩
      add_mem' := fun {f g} hf hg => ⟨fun β hβ l hl => by rw [map_add, hf.1 β hβ l hl, hg.1 β hβ l hl, add_zero],
        fun β hβ => by
          have a := fun γ hγ => PlaceImpl.addNePadicValRat _ cl.unfoldVAdd cl.addValuationWithTop cl.ratFunc cl.ratFunc_2 (s0 γ hγ f (hf.1 γ hγ))
            (s0 γ hγ g (hg.1 γ hγ))
          rw [Pi.add_apply, Pi.add_apply, add_mul, add_mul, a β hβ, a _ (S.topMemRangeBound.2 hβ), hf.2 β hβ, hg.2 β hβ,
            mul_add]⟩
      smul_mem' := fun c f hf => ⟨fun β hβ l hl => by rw [map_smul, hf.1 β hβ l hl, smul_zero], fun β hβ => by
        have a := fun γ hγ => PlaceImpl.algebraMapIdentity_12 _ cl c (s0 γ hγ f (hf.1 γ hγ))
        rw [Pi.smul_apply, Pi.smul_apply, smul_mul_assoc, smul_mul_assoc, a β hβ, a _ (S.topMemRangeBound.2 hβ),
          hf.2 β hβ, mul_left_comm]⟩ }
  have mem : ∀ (E : ∀ i, EqnLocallyOpensToBaseData L (S.K i)) f, (∀ β ∈ S.rangeBound, E β.1 β.2 = 0) →
      (f ∈ S.mvPowerSeries_2 n E ↔ f ∈ Γ ∧ ∀ β ∉ S.rangeBound, Y.G β (-E β.1 β.2) f) := fun E f hE => by
    rw [sec n E f hE]
    simp only [coeffIff_2 cl, Finsupp.add_apply, Finsupp.smul_apply, isUnitComap]
    refine ⟨fun h => ⟨⟨fun β hβ => (hG _ _ _).2 ?_, h.2⟩, fun β hβ => (hG _ _ _).2 ?_⟩, fun h => ⟨fun i P => ?_, h.1.2⟩⟩
    · simpa [hβ, hE β hβ] using h.1 β.1 β.2
    · simpa [hβ] using h.1 β.1 β.2
    · split_ifs with c
      · simpa [hE _ c] using (hG _ _ _).1 (h.1.1 _ c)
      · simpa using (hG _ _ _).1 (h.2 _ c)
  refine ⟨Γ, hn, hD.1, hD.2.1, fun f h => ⟨fun β hβ l hl => h β hβ l (by omega), fun β hβ => ?_⟩, fun f h => h.1, hq.1,
    fun f => by simpa [hq.2] using mem 0 f (by simp), fun x hx j => ?_, fun v => ?_⟩
  · have a := fun γ hγ => (PlaceImpl.iffAlgebraMap _ cl (PlaceImpl.leTransInProof _ zero_le_one (sh γ hγ 1 f (h γ hγ)))).2
      (sh γ hγ 1 f (h γ hγ))
    rw [a β hβ, a _ (S.topMemRangeBound.2 hβ), mul_zero]
  · obtain ⟨h1, h2⟩ := (mem _ _ fun β hβ => by
      rw [singleIdentity_31, if_neg fun c : π x = β => hD.2.1 x hx (c ▸ hβ)]).1 (he x hx j).1
    refine ⟨h1, fun β hβ i => ?_⟩
    by_cases h : β = π x
    · simp [h, hY, (he x hx j).2]
    · rw [if_neg fun c => h c.1]
      exact h2 β hβ _ (by rw [singleIdentity_31, if_neg (Ne.symm h), valuationSubringInProof_2]; omega)
  · have : ∀ i, ∃ P, (⟨i, P⟩ : S.endInProof) ∈ D.image π := fun i => by
      obtain ⟨x, hx, rfl⟩ := hD.2.2 i
      exact ⟨(π x).2, Finset.mem_image_of_mem _ hx⟩
    choose Q hQ using this
    obtain ⟨g, hg⟩ := ap Q v
    exact ⟨g, fun y hy => hg y fun h => hy (by convert hQ y.1.1)⟩

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
