import P.CanonicalClassInequality.NodalReduction.ScaleFrame
import P.CanonicalClassInequality.NodalReduction.UnderRingsCentreRedData

noncomputable section

namespace Arithmetic.Parshin.NodalReduction

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

namespace closedSubMembership

theorem aIdentity_129 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {B : IntermediateField K Ω}
    (γ : Ω ≃ₐ[B] Ω) {a : Ω} (ha : a ∈ B) : γ a = a :=
  γ.commutes ⟨a, ha⟩

def mulIdentity_44 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {A B : IntermediateField K Ω}
    (h : A ≤ B) : (Ω ≃ₐ[B] Ω) →* (Ω ≃ₐ[A] Ω) where
  toFun γ := AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun a => aIdentity_129 γ (h a.2)
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

theorem mulIdentityIdentity_5 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {A B : IntermediateField K Ω}
    (h : A ≤ B) (γ : Ω ≃ₐ[B] Ω) (a : Ω) : mulIdentity_44 h γ a = γ a := rfl

theorem transcendentalField {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsAlgClosed Ω] (z : F)
    (hz : ∀ c : Ω, z ≠ algebraMap Ω F c) : Transcendental Ω z := by
  intro ha
  have hi := ha.isIntegral
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one Ω z
    (IsAlgClosed.degree_eq_one_of_irreducible Ω (minpoly.irreducible hi))
  exact hz c hc.symm

theorem finiteDimensionalIntermediateField_8 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {ι : Type} [Finite ι]
    (N : ι → GenElimCondition L t) :
    FiniteDimensional L⟮t⟯ (⨆ i, (N i).1 : IntermediateField L⟮t⟯ Ω) := by
  have : ∀ i, FiniteDimensional L⟮t⟯ (N i).1 := fun i => (N i).2
  exact IntermediateField.finiteDimensional_iSup_of_finite

end closedSubMembership

theorem closedSubMembership : ArithmeticConditionCondition_42 := by
  intro k L Ω F _ _ _ _ _ _ t ht C Φ
  have := ht.closed
  choose subMembership hlev using C.cont
  refine ⟨?_, ?_⟩
  ·
    let inlInr_2 : IntermediateField L⟮t⟯ Ω := ⨆ u : Φ, (subMembership u.1).1
    have h0 : FiniteDimensional L⟮t⟯ inlInr_2 := closedSubMembership.finiteDimensionalIntermediateField_8 fun u : Φ => subMembership u.1
    have := C.N.2
    let N' : GenElimCondition L t := ⟨C.N.1 ⊔ inlInr_2, IntermediateField.finiteDimensional_sup _ _⟩
    have hle : C.N.1 ≤ N'.1 := le_sup_left
    refine ⟨⟨N', C.X, C.ρ.comp (closedSubMembership.mulIdentity_44 hle), fun γ c => C.heightConjectureIffRoot _ c, fun γ => C.fix _,
      fun f => ⟨subMembership f, fun γ hγ => hlev f _ hγ⟩⟩, rfl, hle, fun γ u hu => ?_⟩
    show C.ρ (closedSubMembership.mulIdentity_44 hle γ) u = u
    refine hlev u _ fun a ha => ?_
    rw [closedSubMembership.mulIdentityIdentity_5]
    refine closedSubMembership.aIdentity_129 γ ?_
    exact le_sup_right (a := C.N.1) ((le_iSup (fun u : Φ => (subMembership u.1).1) ⟨u, hu⟩) ha)
  · intro b w z hw
    have hnc : ∀ c : Ω, z ≠ algebraMap Ω F c := by
      intro c hc
      have := (hw c).2
      rw [hc, sub_self, map_zero] at this
      exact absurd this (ne_of_lt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    have htrImpl := closedSubMembership.transcendentalField z hnc
    have hfin : FiniteDimensional Ω⟮z⟯ F := (k.aevalEqAlgebraMap.sumMax Ω F z hnc).1
    obtain ⟨n, v, hinj, hlist⟩ := k.heightInProof_6 L Ω F b.1 (k.scaleInProof_2 ht b) z htrImpl hfin
    have hs : ∀ i j : Fin (n + 1), ∃ f : F, i ≠ j → v i f ≠ v j f := by
      intro i j
      by_cases hij : i = j
      · exact ⟨0, fun h => absurd hij h⟩
      · by_contra hc
        push Not at hc
        exact hij (hinj (Valuation.ext fun f => (hc f).2))
    choose sep hsep using hs
    let S : Finset F :=
      insert z (Finset.univ.image fun p : Fin (n + 1) × Fin (n + 1) => sep p.1 p.2)
    refine ⟨⟨⨆ f : S, (subMembership f.1).1, closedSubMembership.finiteDimensionalIntermediateField_8 fun f : S => subMembership f.1⟩,
      fun γ hγ algebraMapInProof_147 => ?_⟩
    have hfix : ∀ f ∈ S, C.ρ γ f = f := fun f hf =>
      hlev f γ fun a ha => hγ a ((le_iSup (fun f : S => (subMembership f.1).1) ⟨f, hf⟩) ha)
    let w' : Valuation F ℝ≥0 := w.comap (C.ρ γ : F →+* F)
    have hg : ContinuousOnPtsCondition b.1 w' z := by
      intro c
      have hz : C.ρ γ z = z := hfix z (Finset.mem_insert_self _ _)
      have hb : b.1 (γ c) = b.1 c := (algebraMapInProof_147 c).symm
      refine ⟨?_, ?_⟩
      · simp only [w', Valuation.comap_apply, RingEquiv.coe_toRingHom]
        rw [C.heightConjectureIffRoot, (hw _).1, hb]
      · simp only [w', Valuation.comap_apply, RingEquiv.coe_toRingHom]
        rw [map_sub, C.heightConjectureIffRoot, hz, (hw _).2, hb]
    obtain ⟨i, hi⟩ := (hlist w').1 hg
    obtain ⟨j, hj⟩ := (hlist w).1 hw
    have hij : i = j := by
      by_contra hNeInProof
      apply hsep i j hNeInProof
      rw [hi, hj]
      simp only [w', Valuation.comap_apply, RingEquiv.coe_toRingHom]
      rw [hfix]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))
    intro f
    have := congrArg (fun v : Valuation F ℝ≥0 => v f) (hi.symm.trans (hij ▸ hj))
    simpa [w', Valuation.comap_apply, RingEquiv.coe_toRingHom] using this

end Arithmetic.Parshin.NodalReduction
