import P.CurvesOverFunctionFields.FieldOfModuli.TrdegFrame

noncomputable section

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli

namespace ClosedSubgroupIsOpenMonoTheory

section Group

variable {Ω : Type} (F : Type) [Field Ω] [Field F] [Algebra Ω F] (K : Type) [Field K] [Algebra K Ω]

def subgroupInProof_96 : Subgroup (Ω ≃ₐ[K] Ω) where
  carrier := {τ | AbsoluteValueCastCondition F τ}
  one_mem' := ⟨RingEquiv.refl F, fun _ => rfl⟩
  mul_mem' := by
    rintro τ₁ τ₂ ⟨j₁, h₁⟩ ⟨j₂, h₂⟩
    exact ⟨j₂.trans j₁, fun c => by simp [h₁, h₂]⟩
  inv_mem' := by
    rintro τ ⟨j, h⟩
    refine ⟨j.symm, fun c => j.injective ?_⟩
    rw [RingEquiv.apply_symm_apply, h]
    simp

end Group

theorem rangeIffPresheaf {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra ℂ Ω] [IsAlgClosed Ω]
    (M : IntermediateField ℂ Ω) [Algebra.IsAlgebraic M Ω] (i e : Ω →+* Ω')
    (hie : ∀ m ∈ M, i m = e m) (z : Ω) : ∃ r, e z = i r := by
  set P := (minpoly M z).map (algebraMap M Ω) with hP
  have hP0 : P ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral z))
  have hcomp : i.comp (algebraMap M Ω) = e.comp (algebraMap M Ω) := by
    ext m
    exact hie m m.2
  have hz : (P.map i).eval (e z) = 0 := by
    rw [hP, Polynomial.map_map, hcomp, ← Polynomial.map_map, Polynomial.eval_map,
      Polynomial.eval₂_at_apply, Polynomial.eval_map_algebraMap, minpoly.aeval, map_zero]
  rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))] at hz
  simp [Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff,
    hP0, sub_eq_zero] at hz
  obtain ⟨a, -, ha⟩ := hz
  exact ⟨a, ha⟩

theorem iffLogBoundIsAlgClosed {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]
    [Algebra.IsAlgebraic (logBound_13 Ω F) Ω] (hC : FlatIntermediateFieldCondition) (hg : 2 ≤ genusImpl Ω F) (x : Ω)
    (hx : ∀ τ ∈ subgroupInProof_96 F (logBound_13 Ω F), τ x = x) : x ∈ logBound_13 Ω F := by
  have : IsAlgClosed Ω := IrreducibleSubmoduleCondition.isAlgClosedInProof F
  intro Ω' F' _ _ _ _ _ i e j j' hi he
  have hagreeImpl : ∀ m ∈ logBound_13 Ω F, i.toRingHom m = e.toRingHom m :=
    fun m hm => hm Ω' F' i e j j' hi he
  choose ρ hρ using rangeIffPresheaf (logBound_13 Ω F) i.toRingHom e.toRingHom hagreeImpl
  choose ρ' hLamBound_4 using rangeIffPresheaf (logBound_13 Ω F) e.toRingHom i.toRingHom fun m hm => (hagreeImpl m hm).symm
  have hInjectiveEqToRingHom_3 : Function.Injective i := i.toRingHom.injective
  have hInjectiveEqToRingHom_2 : Function.Injective e := e.toRingHom.injective
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hρ hLamBound_4
  let r : Ω ≃ₐ[logBound_13 Ω F] Ω :=
    { toFun := ρ
      invFun := ρ'
      left_inv := fun z => hInjectiveEqToRingHom_2 (by rw [← hLamBound_4, hρ])
      right_inv := fun z => hInjectiveEqToRingHom_3 (by rw [← hρ, hLamBound_4])
      map_mul' := fun a b => hInjectiveEqToRingHom_3 (by rw [← hρ, map_mul, map_mul, hρ, hρ])
      map_add' := fun a b => hInjectiveEqToRingHom_3 (by rw [← hρ, map_add, map_add, hρ, hρ])
      commutes' := fun m => hInjectiveEqToRingHom_3 (by rw [← hρ]; exact (hagreeImpl m m.2).symm) }
  have fIdentity : i.toRingHom.comp r.toRingEquiv.toRingHom = e.toRingHom := by
    ext z
    exact (hρ z).symm
  have hr : r ∈ subgroupInProof_96 F (logBound_13 Ω F) :=
    hC Ω F Ω' F' i.toRingHom j hi hg r.toRingEquiv j' (fIdentity ▸ he)
  rw [hρ x]
  exact congrArg i (hx r hr).symm

end ClosedSubgroupIsOpenMonoTheory

open ClosedSubgroupIsOpenMonoTheory in
theorem coreCondition_29 : CoreCondition_9 := by
  intro hC hD g Ω F _ _ _ _ hG hg σ hσ
  have := hG.aevalEqAlgebraMap
  have : IsAlgClosed Ω := hG.aevalEqAlgebraMap.isAlgClosedInProof
  have := hG.alg
  have : IsAlgClosure (logBound_13 Ω F) Ω := ⟨inferInstance, hG.alg⟩
  have : CharZero (logBound_13 Ω F) := charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  have : IsGalois (logBound_13 Ω F) Ω := {}
  have hg' : 2 ≤ genusImpl Ω F := hG.genusIdentity ▸ hg
  obtain ⟨s, hs⟩ := hD Ω F 0
  let K : IntermediateField (logBound_13 Ω F) Ω := IntermediateField.adjoin (logBound_13 Ω F) (s : Set Ω)
  have : FiniteDimensional (logBound_13 Ω F) K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have fderivInProof_22 : K.fixingSubgroup ≤ subgroupInProof_96 F (logBound_13 Ω F) := by
    intro τ hτ
    obtain ⟨j, hj, -⟩ := hs τ.toRingEquiv fun c hc =>
      (mem_fixingSubgroup_iff _).1 hτ c (IntermediateField.subset_adjoin _ _ hc)
    exact ⟨j, hj⟩
  have hopen :=
    Subgroup.isOpen_mono fderivInProof_22 K.fixingSubgroup_isOpen
  let H : ClosedSubgroup (Ω ≃ₐ[logBound_13 Ω F] Ω) :=
    ⟨subgroupInProof_96 F (logBound_13 Ω F), Subgroup.isClosed_of_isOpen _ hopen⟩
  have hfix : IntermediateField.fixedField H.1 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [IntermediateField.mem_bot]
    exact ⟨⟨x, iffLogBoundIsAlgClosed hC hg' x fun τ hτ => hx ⟨τ, hτ⟩⟩, rfl⟩
  have htop : subgroupInProof_96 (Ω := Ω) F (logBound_13 Ω F) = ⊤ := by
    have := InfiniteGalois.fixingSubgroup_fixedField H
    rw [hfix, IntermediateField.fixingSubgroup_bot] at this
    exact this.symm
  let σ' : Ω ≃ₐ[logBound_13 Ω F] Ω := AlgEquiv.ofRingEquiv (f := σ) fun m => hσ m m.2
  have hσ' : σ' ∈ subgroupInProof_96 (Ω := Ω) F (logBound_13 Ω F) := htop ▸ Subgroup.mem_top σ'
  exact hσ'

end Arithmetic.FunctionFieldCurves.FieldOfModuli
