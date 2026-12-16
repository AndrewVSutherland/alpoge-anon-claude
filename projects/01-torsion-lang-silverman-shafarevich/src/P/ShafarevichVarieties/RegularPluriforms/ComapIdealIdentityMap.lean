import P.ShafarevichVarieties.RegularPluriforms.TangentTangentSmoothHypersurfaces
import P.ShafarevichVarieties.RegularPluriforms.Trans2
import P.ShafarevichVarieties.RegularPluriforms.TransitionMap
set_option autoImplicit false

open Set
namespace ProjectiveVarieties.B
open NumberFieldFinrankCondition_7 ExistsComapEqOfMemMinimalPrimesOfTheory

theorem comapIdealIdentityMap : RingsProductRootAdaptData → IsAlgebraicCondition → AlgebraicNumbersIsAlgClosedCondition := by
  intro o comapInProof n p E Ω R R' _ _ _ _ _ _ _ _ _ _ j₀ τ _ tb idealIdentity hn l₀ le r ψ aevalDistinct_2
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbersImpl E).injective
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap E R).injective
  obtain ⟨m, w₀, hw⟩ : ∃ (m : ℕ) (w : Fin m → R), IntermediateField.adjoin E (range w) = ⊤ := by
    obtain ⟨m, g, e⟩ := ((finite_range fun u : Fin r × Fin r => ψ u.1 / ψ u.2).subset (t := {a | ∃ i i', a = ψ i / ψ i'})
      fun _ ⟨i, i', h⟩ => ⟨(i, i'), h.symm⟩).fin_embedding
    exact ⟨m, g, by rw [e]; exact aevalDistinct_2.2.2⟩
  have fg : UniformBounds.IntermediateFieldCharZeroCondition E R := by rw [UniformBounds.IntermediateFieldCharZeroCondition, ← hw]; exact IntermediateField.fg_adjoin_of_finite (finite_range _)
  have fg' : UniformBounds.IntermediateFieldCharZeroCondition Ω R' := by rw [UniformBounds.IntermediateFieldCharZeroCondition, ← top l₀.1 l₀.2.1 hw]; exact IntermediateField.fg_adjoin_of_finite (finite_range _)
  obtain ⟨η, hη⟩ : ∃ η : Fin n → R, IsTranscendenceBasis E η := by
    obtain ⟨ι, t, b⟩ := exists_isTranscendenceBasis' E R
    obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (b.cardinalMk_eq_trdeg.trans hn)
    exact ⟨_, b.comp_equiv e.symm⟩
  obtain ⟨s₁, mapDomainEqDegree⟩ := o.toAddEquivInProof E R r ψ idealIdentity aevalDistinct_2
  refine ⟨s₁ + 4, fun L _ _ _ _ ι finrankEqSubmodule w => by_contra fun h => ?_⟩
  let _ : Algebra AlgebraicNumbersImpl R := ((algebraMap E R).comp (algebraMap AlgebraicNumbersImpl E)).toAlgebra
  have : IsScalarTower AlgebraicNumbersImpl E R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have tendstoGtAtTop := aevalDistinct_2.1
  obtain ⟨e⟩ : Nonempty (Option (Fin r) ↪ Fin (s₁ + 4) × Fin r) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    nlinarith [Nat.zero_le (s₁ * r)])
  obtain ⟨M, M0, -, hM⟩ := (o.valuationInProof_5 AlgebraicNumbersImpl E R fg idealIdentity r ψ aevalDistinct_2 (Fin (s₁ + 4)) L ι finrankEqSubmodule).2.2 (by simp) e
  obtain ⟨F, _, _, _, j, hj, t⟩ : ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : Algebra L F) (j : L →+* F),
      (∀ c ∈ UniformBounds.Φ AlgebraicNumbersImpl ψ ι, j c = algebraMap L F c) ∧ Transcendental L (j (algebraMap E L w)) := by
    obtain ⟨F, _, _, j, hj, t⟩ := vEqAlgebraicIndependent (K := UniformBounds.Φ AlgebraicNumbersImpl ψ ι) h
    exact ⟨AlgebraicClosure F, inferInstance, inferInstance, inferInstance, (algebraMap F _).comp j, fun c a =>
      (congrArg (algebraMap F _) (hj ⟨c, a⟩)).trans (IsScalarTower.algebraMap_apply L F _ c).symm,
      (transcendental_algebraMap_iff (algebraMap F (AlgebraicClosure F)).injective).2 t⟩
  obtain ⟨g, g0Impl, hg⟩ := algebraMapLeMul (algebraMap L F) j M0
  obtain ⟨T, _, _, i', j', li, valuationEqMatrix⟩ := mapDomainEqDegree L F _ ι (algebraMap L F) j g (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.le_add_right _ 4).trans (Nat.le_mul_of_pos_right _ tendstoGtAtTop)) finrankEqSubmodule g0Impl fun z => by
      obtain ⟨c, ν, m, q⟩ := hM z
      exact hg c ν _ (fun a => hj _ (m a)) q
  let _ : Algebra E F := ((algebraMap L F).comp (algebraMap E L)).toAlgebra
  have : IsScalarTower E L F := .of_algebraMap_eq fun _ => rfl
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap E F).injective
  have : CharZero T := charZero_of_injective_algebraMap (algebraMap F T).injective
  let _ : Algebra E T := ((algebraMap F T).comp (algebraMap E F)).toAlgebra
  have : IsScalarTower E F T := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra E R' := ((algebraMap Ω R').comp (algebraMap E Ω)).toAlgebra
  have : IsScalarTower E Ω R' := .of_algebraMap_eq fun _ => rfl
  obtain ⟨s⟩ : Nonempty (Ω →ₐ[E] F) := ⟨IsAlgClosed.lift⟩
  obtain ⟨α, a1, a2⟩ := (o.evalEqSum.1 E Ω R' R ⟨j₀, l₀.1⟩ fg idealIdentity l₀.2).2.2 F T ⟨i', li.1⟩ s li.2
  let _ : Algebra Ω F := s.toRingHom.toAlgebra
  have : IsScalarTower E Ω F := .of_algebraMap_eq fun c => (s.commutes c).symm
  have k := (comapInProof Ω F R' T α.toRingHom fg' ⟨a2, top_unique (li.2.1.ge.trans (IntermediateField.adjoin.mono _ _ _
    (range_subset_iff.2 fun a => ⟨j₀ a, a1 a⟩))), li.2.2.trans l₀.2.2.symm⟩ n p).2 (j.comp (algebraMap E L) ∘ τ) le
    ⟨m, j' ∘ w₀, j' ∘ η, top valuationEqMatrix.1 valuationEqMatrix.2.1 hw, fun l => (algebraMapIff_2 j' (rangeAlgebraMap_2 hη (w₀ l))).trans (by
      rintro _ ⟨_, ⟨c, rfl⟩ | ⟨b, rfl⟩, rfl⟩
      · refine (algebraMapIff_2 (j'.comp (algebraMap E R)) (rangeInProof_64 tb c)).trans ?_
        rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
        exact isAlgebraicAlgebraMapSubring (.inl ⟨a, (valuationEqMatrix.1 _).symm⟩)
      · exact isAlgebraicAlgebraMapSubring (.inr ⟨b, rfl⟩))⟩
  refine t (rangeIffIsAlgebraic.1 ((algebraMapIff_2 (j.comp (algebraMap E L)) (rangeInProof_64 tb w)).trans ?_))
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact rangeIffIsAlgebraic.2 (((k a).restrictScalars E).tower_top L)

end ProjectiveVarieties.B
