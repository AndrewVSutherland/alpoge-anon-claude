import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

namespace PiCongrLeftApplyApplyBijectiveOfTheory

def pNeNatDegree_2 {L : Type} [Field L] {S : FintFieldAlgRedData L} (I : S.subsemiringDep S) : (∀ i, S.K i) →ₐ[L] (∀ i, S.K i) :=
  Pi.algHom L S.K fun i => (I.φ i).symm.toAlgHom.comp (Pi.evalAlgHom L S.K (I.π i))

theorem bijectiveInProof_28 {L : Type} [Field L] {S : FintFieldAlgRedData L} (I : S.subsemiringDep S) : Function.Bijective (pNeNatDegree_2 I) := by
  refine ⟨fun f g h => funext fun j => ?_, fun g => ⟨I.π.piCongrLeft S.K fun i => I.φ i (g i), funext fun i => ?_⟩⟩
  · obtain ⟨i, rfl⟩ := I.π.surjective j
    exact (I.φ i).symm.injective (congrFun h i)
  · exact (I.φ i).symm_apply_eq.2 (Equiv.piCongrLeft_apply_apply S.K I.π (fun i => I.φ i (g i)) i)

end PiCongrLeftApplyApplyBijectiveOfTheory

theorem injectiveInj : ArithmeticCondition_39 := by
  intro _ hM L Ω F _ _ _ _ _ _ t hb hg C b S M hm _ hk γ hγ
  choose σ hσ using hk γ hγ
  have hinj : Function.Injective σ := fun i i' h =>
    hm.inj (Valuation.ext fun f => by rw [← hσ i, h, hσ i'])
  obtain ⟨I, i1Impl, i2Impl, i3Impl, i4Impl, powBoundInProof_12, powDivisibility, -⟩ := hM.action L Ω F t hb C.X b S M hm.pre S M hm.pre (topEqAlg C γ)
    (fun x => γ.commutes ⟨_, C.N.1.algebraMap_mem (algebraMap L _ x)⟩) (fun c => (hγ c).symm)
    (.ofBijective σ hinj.bijective_of_finite) hσ
  have hvImpl : ∀ i f, M.v (I.π i) (C.ρ γ f) = M.v i f := i1Impl ▸ hσ
  let G : IsUnitCondition S := ⟨I, (AlgEquiv.ofBijective _ (PiCongrLeftApplyApplyBijectiveOfTheory.bijectiveInProof_28 I)).symm, .ofBijective _ powDivisibility, fun f i => by
    have := congrFun ((AlgEquiv.ofBijective _ (PiCongrLeftApplyApplyBijectiveOfTheory.bijectiveInProof_28 I)).apply_symm_apply f) i
    exact (I.φ i).symm_apply_eq.1 this, fun _ => rfl, i3Impl⟩
  refine ⟨G, fun k => ?_, powBoundInProof_12⟩
  have hρ : ∀ (k : ℕ) f, (topEqAlg C (γ ^ (k + 1))).σ f = C.ρ γ ((topEqAlg C (γ ^ k)).σ f) := fun k f => by
    change C.ρ _ f = (C.ρ γ * C.ρ (γ ^ k)) f
    rw [← map_mul, pow_succ']
  have h0 : (topEqAlg C (γ ^ 0)).σ = 1 := by
    change C.ρ _ = 1
    rw [pow_zero, map_one]
  induction k with
  | zero =>
    refine ⟨fun i f => by rw [h0]; rfl, fun i i' f y hi _ hy => ?_, fun β x => ?_⟩
    · obtain rfl : i = i' := hi
      rw [h0]
      exact hy
    · have : x.injectiveIdentity_2 (topEqAlg C (γ ^ 0)) = x := PlaceImpl.pEqQ_8 (by
        ext a
        change (topEqAlg C (γ ^ 0)).σ.symm a ∈ x.R ↔ _
        rw [h0]
        rfl)
      rw [this]
      rfl
  | succ k ih =>
    refine ⟨fun i f => ?_, fun i i' f y hi hf hy => ?_, fun β x => ?_⟩
    · rw [hρ, pow_succ', Equiv.Perm.mul_apply, ← ih.v i f]
      exact hvImpl _ _
    · rw [pow_succ', Equiv.Perm.mul_apply] at hi
      subst hi
      rw [hρ, pow_succ', AlgEquiv.mul_apply]
      refine (G.map _ _).trans ?_
      rw [ih.red i _ f y rfl hf hy]
      exact (i2Impl _ _ ((ih.v i f).trans_le hf)).symm
    · have : x.injectiveIdentity_2 (topEqAlg C (γ ^ (k + 1))) = (x.injectiveIdentity_2 (topEqAlg C (γ ^ k))).injectiveIdentity_2 (topEqAlg C γ) :=
        PlaceImpl.pEqQ_8 (by
          ext a
          obtain ⟨a, rfl⟩ := (topEqAlg C (γ ^ (k + 1))).σ.surjective a
          change (topEqAlg C (γ ^ (k + 1))).σ.symm _ ∈ x.R ↔ (topEqAlg C (γ ^ k)).σ.symm ((C.ρ γ).symm _) ∈ x.R
          rw [RingEquiv.symm_apply_apply, hρ, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply])
      rw [this, pow_succ', Equiv.Perm.mul_apply, ← ih.cls β x]
      exact i4Impl _ _

end Arithmetic.FunctionFieldCurves.AutomorphismAge
