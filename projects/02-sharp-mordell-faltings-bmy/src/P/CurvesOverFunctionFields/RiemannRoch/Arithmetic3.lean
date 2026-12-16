import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

private theorem mulMemAdd_34 (hI : PlaceCondition_2) (hM : PlaceValuationIdentityCondition_2) {D E : EqnLocallyOpensToBaseData k F} {a b : F}
    (ha : a ∈ pImpl k D) (hb : b ∈ pImpl k E) : a * b ∈ pImpl k (D + E) := by
  rw [hI k F] at ha hb ⊢
  intro P
  rw [Finsupp.add_apply, neg_add]
  exact P.algebraMapInProof_3 hM (ha P) (hb P)

private noncomputable def linearMapMulLeft_5 (B : EqnLocallyOpensToBaseData k F) (s t : F) : (pImpl k B × pImpl k B) →ₗ[k] F :=
  (LinearMap.mulLeft k s).comp ((pImpl k B).subtype.comp (LinearMap.fst k _ _)) +
    (LinearMap.mulLeft k t).comp ((pImpl k B).subtype.comp (LinearMap.snd k _ _))

omit [IrreducibleSubmoduleCondition k F] in
private theorem addIdentity_919 (B : EqnLocallyOpensToBaseData k F) (s t : F) (p : pImpl k B × pImpl k B) :
    linearMapMulLeft_5 B s t p = s * p.1 + t * p.2 := rfl

private noncomputable def linearMapProd_2 (hI : PlaceCondition_2) (hM : PlaceValuationIdentityCondition_2) {A B : EqnLocallyOpensToBaseData k F} {s t : F}
    (hs : s ∈ pImpl k A) (ht : t ∈ pImpl k A) : pImpl k (B - A) →ₗ[k] pImpl k B × pImpl k B :=
  LinearMap.prod
    (LinearMap.codRestrict (pImpl k B) ((LinearMap.mulLeft k t).comp (pImpl k (B - A)).subtype)
      fun w => by
        have h := mulMemAdd_34 hI hM ht w.2
        rwa [add_sub_cancel] at h)
    (LinearMap.codRestrict (pImpl k B) (-(LinearMap.mulLeft k s).comp (pImpl k (B - A)).subtype)
      fun w => by
        have h := mulMemAdd_34 hI hM hs w.2
        rw [add_sub_cancel] at h
        exact neg_mem h)

private theorem linearMapEqAdd (hP : EtaleCoordinatesFrameCurParData) (hL : GenusFinrankCondition) (hN : ArithmeticCondition_190) (hI : PlaceCondition_2)
    (hF : FiniteDimensionalCondition) (hM : PlaceValuationIdentityCondition_2) {A B : EqnLocallyOpensToBaseData k F} {s t : F} (hs : s ∈ pImpl k A)
    (ht : t ∈ pImpl k A) (hs0 : s ≠ 0) (ht0Impl : t ≠ 0)
    (hst : ∀ P : PlaceImpl k F, P.valuationIdentity s + A P = 0 ∨ P.valuationIdentity t + A P = 0)
    (hdegImpl : 2 * (genusImpl k F : ℤ) - 2 < (B - A).asIdealEqP) :
    LinearMap.range (linearMapMulLeft_5 B s t) = pImpl k (A + B) := by
  have := hF k F B
  have := hF k F (B - A)
  have := hF k F (A + B)
  have hA : 0 ≤ A.asIdealEqP := by
    by_contra h
    have hbot := hN k F A (by omega)
    rw [hbot, Submodule.mem_bot] at hs
    exact hs0 hs
  have hBA := EqnLocallyOpensToBaseData.aevalLeTotalDegree B A
  have hAB := EqnLocallyOpensToBaseData.mLeAdd A B
  have dBImpl := hL k F B (by omega)
  have hSubIdentity_30 := hL k F (B - A) hdegImpl
  have hNatDegreeMulIdentity := hL k F (A + B) (by omega)
  have hle : LinearMap.range (linearMapMulLeft_5 B s t) ≤ pImpl k (A + B) := by
    rintro _ ⟨p, rfl⟩
    rw [addIdentity_919]
    exact add_mem (mulMemAdd_34 hI hM hs p.1.2) (mulMemAdd_34 hI hM ht p.2.2)
  have hkerImpl : LinearMap.ker (linearMapMulLeft_5 B s t) =
      LinearMap.range (linearMapProd_2 (B := B) hI hM hs ht) := by
    ext p
    constructor
    · intro hp
      rw [LinearMap.mem_ker, addIdentity_919] at hp
      obtain ⟨w, hw, h1, h2⟩ := hP k F A B s t p.1 p.2 hs ht hs0 ht0Impl hst p.1.2 p.2.2 hp
      refine ⟨⟨w, hw⟩, ?_⟩
      ext
      · exact h1.symm
      · exact h2.symm
    · rintro ⟨w, rfl⟩
      rw [LinearMap.mem_ker, addIdentity_919]
      show s * (t * (w : F)) + t * (-(s * (w : F))) = 0
      ring
  have hinj : Function.Injective (linearMapProd_2 (B := B) hI hM hs ht) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h := congrArg (fun p : pImpl k B × pImpl k B => (p.1 : F)) hw
    change t * (w : F) = 0 at h
    exact Subtype.ext ((mul_eq_zero.mp h).resolve_left ht0Impl)
  have hrn := LinearMap.finrank_range_add_finrank_ker (linearMapMulLeft_5 B s t)
  rw [hkerImpl, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod] at hrn
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hFinrankLinearMap : (Module.finrank k (LinearMap.range (linearMapMulLeft_5 B s t)) : ℤ) +
      Module.finrank k (pImpl k (B - A)) = Module.finrank k (pImpl k B) + Module.finrank k (pImpl k B) := by
    exact_mod_cast hrn
  have h : (Module.finrank k (LinearMap.range (linearMapMulLeft_5 B s t)) : ℤ) =
      Module.finrank k (pImpl k (A + B)) := by omega
  exact_mod_cast h

theorem arithmeticInProof_227 : PlaceConditionFrameCondition_4 := by
  intro hP _ hL hN hI hF hM _ k F _ _ _ _ A B s t hs ht hs0 ht0Impl hst hdegImpl f hf
  rw [← linearMapEqAdd hP hL hN hI hF hM hs ht hs0 ht0Impl hst hdegImpl] at hf
  obtain ⟨p, rfl⟩ := hf
  exact ⟨p.1, p.1.2, p.2, p.2.2, rfl⟩

end Arithmetic.FunctionFieldCurves
