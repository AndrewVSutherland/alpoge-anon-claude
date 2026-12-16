import P.CurvesOverFunctionFields.LocalNodalReduction.Ground
import P.CurvesOverFunctionFields.PluriformReduction.OneSigmaMkInjective
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LocalImpl

open Module
open scoped NNReal Classical

theorem injInjective_7 : GroundRedConditionCondition_2 := by
  intro hC L _ S
  have inj : ∀ i, Function.Injective fun P : PlaceImpl L (S.K i) => (⟨i, P⟩ : S.endInProof) := fun i _ _ h =>
    eq_of_heq (Sigma.mk.inj h).2
  have isUnitComap : ∀ i P, S.wittVectorRangeBound i P = if ⟨i, P⟩ ∈ S.rangeBound then 1 else 0 := fun i P =>
    EqnLocallyOpensToBaseData.wittVectorIdentity_3 _ ((S.rangeBound.preimage _ (inj i).injOn).finite_toSet.subset fun Q h => by simpa using h) P
  have ge : ∀ β, S.gen β ≠ 0 ∧ β.2.valuationIdentity (S.gen β) = (S.X β.1).K β.2 + S.wittVectorRangeBound β.1 β.2 := fun β => by
    have p1 := β.2.evalIdentity_6 hC.ratFunc_3
    have p0 := β.2.aevalIffNeZero hC.ratFunc_3
    obtain ⟨d0, d1⟩ := (S.X β.1).valuationIdentityDistinct hC.ratFunc hC.frameCondition hC.derivationCondition hC.ratFunc_9 β.2 p1
    rw [FintFieldAlgRedData.gen, isUnitComap, d1]
    split_ifs
    · exact ⟨div_ne_zero p0 d0, by rw [β.2.valuationIdentityIdentity_2 hC.unfoldVAdd p0 d0, p1]; ring⟩
    · exact ⟨div_ne_zero one_ne_zero d0, by rw [β.2.valuationIdentityIdentity_2 hC.unfoldVAdd one_ne_zero d0, β.2.valuationIdentityIffExp hC.unfoldVAdd]; ring⟩
  refine ⟨fun i => ?_, isUnitComap, ge, fun n E q hE => ?_⟩
  · rw [FintFieldAlgRedData.d, EqnLocallyOpensToBaseData.mLeAdd, hC.ratFunc_7, EqnLocallyOpensToBaseData.asIdealEqP, Finsupp.sum_of_support_subset _
      (s := S.rangeBound.preimage _ (inj i).injOn) (fun P h => by simpa [isUnitComap] using h) _ fun _ _ => rfl,
      Finset.sum_congr rfl fun P h => (isUnitComap i P).trans (if_pos (Finset.mem_preimage.mp h)), Finset.sum_const,
      Finset.card_preimage, nsmul_one, FintFieldAlgRedData.val]
    congr 3
    exact Finset.filter_congr fun β _ => ⟨fun ⟨_, h⟩ => h ▸ rfl, fun h => h ▸ ⟨β.2, rfl⟩⟩
  have reg : ∀ {q : ∀ i, S.K i}, (∀ i, q i ∈ (S.X i).R n (n • S.wittVectorRangeBound i + E i)) → ∀ β ∈ S.rangeBound,
      β.2.oneLeFinrank 0 (q β.1 * S.gen β ^ n) := fun h β hβ => by
    have := β.2.algebraMapInProof_3 hC.unfoldVAdd ((hC.placeCondition _ _ _ _).mp (h β.1) β.2) (.inr (le_refl (β.2.valuationIdentity (S.gen β ^ n))))
    rw [β.2.valuationIdentityIdentity hC.unfoldVAdd (ge β).1, (ge β).2] at this
    simpa [hE β hβ, mul_add] using this
  let U : Submodule L (∀ i, S.K i) :=
    { carrier := {q | (∀ i, q i ∈ (S.X i).R n (n • S.wittVectorRangeBound i + E i)) ∧ ∀ β ∈ S.rangeBound,
        β.2.val (q β.1 * S.gen β ^ n) = (-1) ^ n * (S.topInProof β).2.val (q (S.topInProof β).1 * S.gen (S.topInProof β) ^ n)}
      add_mem' := fun h h' => ⟨fun i => add_mem (h.1 i) (h'.1 i), fun β hβ => by
        have va := fun γ hγ => PlaceImpl.addNePadicValRat _ hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (reg h.1 γ hγ) (reg h'.1 γ hγ)
        rw [Pi.add_apply, Pi.add_apply, add_mul, add_mul, va β hβ, va _ (S.topMemRangeBound.mpr hβ), h.2 β hβ,
          h'.2 β hβ, mul_add]⟩
      zero_mem' := ⟨fun i => zero_mem _, fun β _ => by
        have z := fun γ : S.endInProof => (γ.2.iffAlgebraMap hC (.inl rfl)).mpr (.inl rfl)
        simp [z]⟩
      smul_mem' := fun c _ h => ⟨fun i => Submodule.smul_mem _ c (h.1 i), fun β hβ => by
        rw [Pi.smul_apply, Pi.smul_apply, smul_mul_assoc, smul_mul_assoc, PlaceImpl.algebraMapIdentity_12 _ hC c (reg h.1 β hβ),
          PlaceImpl.algebraMapIdentity_12 _ hC c (reg h.1 _ (S.topMemRangeBound.mpr hβ)), h.2 β hβ, mul_left_comm]⟩ }
  exact SetLike.ext_iff.mp (Submodule.span_eq U) q

end Arithmetic.FunctionFieldCurves.LocalImpl
