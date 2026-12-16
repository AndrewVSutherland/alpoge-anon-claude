import P.ArithmeticHyperbolicity.RegularForms.BirationalData

noncomputable section

namespace Arithmetic.RegularForms

open Arithmetic.GeneralTypeModels

namespace hdiffExistsDerivation

theorem coeffIdentity_5 {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ}
    {D : Fin n → Derivation L K K} {z : Fin n → K} (hD : DetIdentityCondition D z) {w : K} {c : Fin n → K}
    (h : KaehlerDifferential.D L K w = ∑ j, c j • KaehlerDifferential.D L K (z j)) (i : Fin n) :
    D i w = c i := by
  classical
  have := congrArg (D i).liftKaehlerDifferential h
  simpa [Derivation.liftKaehlerDifferential_comp_D, hD.1] using this

theorem existsDerivation_20 {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ}
    {s z : Fin n → K} {D : Fin n → Derivation L K K}
    (hD : ∀ a i, D a (s i) = if a = i then 1 else 0)
    (hs : Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (s i)) = ⊤)
    (hz : Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i)) = ⊤) :
    ∃ D' : Fin n → Derivation L K K, DetIdentityCondition D' z := by
  classical
  have li : LinearIndependent K (fun i => KaehlerDifferential.D L K (s i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    have := congrArg (D a).liftKaehlerDifferential hg
    simpa [Derivation.liftKaehlerDifferential_comp_D, hD] using this
  have hr : Module.finrank K (KaehlerDifferential L K) = n := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk li hs.ge), Fintype.card_fin]
  let elimInProof_5 := basisOfTopLeSpanOfCardEqFinrank (fun i => KaehlerDifferential.D L K (z i)) hz.ge
    (by rw [hr, Fintype.card_fin])
  have hbz : ∀ i, elimInProof_5 i = KaehlerDifferential.D L K (z i) := fun i => by simp [elimInProof_5]
  refine ⟨fun a => (elimInProof_5.coord a).compDer (KaehlerDifferential.D L K), fun a i => ?_, fun w => ?_⟩
  · simp [← hbz, Finsupp.single_apply, eq_comm]
  · conv_lhs => rw [← elimInProof_5.sum_repr (KaehlerDifferential.D L K w)]
    simp [hbz]

def field {L K : Type} [Field L] [Field K] [Algebra L K]
    (N : Submodule K (KaehlerDifferential L K)) : IntermediateField L K where
  carrier := {w | KaehlerDifferential.D L K w ∈ N}
  mul_mem' {a c} ha hc := by
    simp only [Set.mem_ofPred_eq, Derivation.leibniz] at *
    exact N.add_mem (N.smul_mem _ hc) (N.smul_mem _ ha)
  one_mem' := by simp
  add_mem' {a c} ha hc := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact N.add_mem ha hc
  zero_mem' := by simp
  algebraMap_mem' r := by simp
  inv_mem' a ha := by
    rcases eq_or_ne a 0 with rfl | h
    · simp
    · have := (KaehlerDifferential.D L K).leibniz_of_mul_eq_one (inv_mul_cancel₀ h)
      simp only [Set.mem_ofPred_eq] at *
      rw [this]
      exact N.smul_mem _ ha

end hdiffExistsDerivation

theorem hdiffExistsDerivation : DualCutOutInWeightCondition := by
  intro hdiff L K _ _ _ _ n z
  refine ⟨fun hz => ?_, fun X b q htrImpl H => ?_⟩
  · obtain ⟨D, hD⟩ := (hdiff L K n).1 z hz.1
    exact hdiffExistsDerivation.existsDerivation_20 hD ((hdiff L K n).2.1 z hz).1 ((hdiff L K n).2.1 z hz).1
  · obtain ⟨s, hs⟩ := htrImpl
    obtain ⟨D, hD⟩ := (hdiff L K n).1 s hs.1
    have hz : Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i)) = ⊤ := by
      set N := Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i))
      have hloc : ∀ u ∈ X.localRingImpl b q, u ∈ hdiffExistsDerivation.field N := fun u hu => by
        obtain ⟨c, -, hdu⟩ := H u hu
        show KaehlerDifferential.D L K u ∈ N
        rw [hdu]
        exact Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hx : ∀ i, X.x i ∈ hdiffExistsDerivation.field N := fun i => by
        have h1 := hloc _ (aMemLocalRing q (chartMembership_2 X b i))
        have h0 := hloc _ (aMemLocalRing q (chartMembership_2 X b 0))
        have : X.x i / X.x b * (X.x 0 / X.x b)⁻¹ = X.x i := by
          rw [X.x_zero, one_div, inv_inv, div_mul_cancel₀ _ (X.x_ne b)]
        rw [← this]
        exact mul_mem h1 (inv_mem h0)
      have htop : hdiffExistsDerivation.field N = ⊤ := by
        rw [eq_top_iff, ← X.adjoin_x, IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact hx i
      rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      have hw : w ∈ hdiffExistsDerivation.field N := htop ▸ IntermediateField.mem_top
      exact hw
    obtain ⟨D', hD'⟩ := hdiffExistsDerivation.existsDerivation_20 hD ((hdiff L K n).2.1 s hs).1 hz
    refine ⟨D', hD', fun p hpq i w hw => ?_⟩
    have chartImpl : ∀ u ∈ X.chartImpl b, D' i u ∈ X.localRingImpl b p := fun u hu => by
      obtain ⟨c, hc, hdu⟩ := H u (aMemLocalRing q hu)
      rw [hdiffExistsDerivation.coeffIdentity_5 hD' hdu i]
      exact localRingInclusion hpq (hc i)
    obtain ⟨t, ht, htwImpl⟩ := id hw
    have key : D' i w = (t : K)⁻¹ * (D' i ((t : K) * w) - w * D' i (t : K)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp [dNeZero ht]
      ring
    rw [key]
    exact (detLog p).mul_mem (localRingMembership ht)
      ((detLog p).sub_mem (chartImpl _ htwImpl) ((detLog p).mul_mem hw (chartImpl _ t.2)))

end Arithmetic.RegularForms
