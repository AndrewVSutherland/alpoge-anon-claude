import P.CurvesOverFunctionFields.RepartitionDuality.DerivationIntermediateFieldCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.PointsImpl.SupportSmulEqSmulDefTheory

open Arithmetic.FunctionFieldCurves

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]

theorem algebraMapRingEquivEq_2 (hO : DerivationCondition_4) (X : Frame Ω F) (j : F ≃+* F) (σ : Ω ≃+* Ω)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) (hx : j X.x = X.x) (f : F) :
    X.D (j f) = j (X.D f) := by
  have hs : ∀ c, j.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := fun c => by
    rw [RingEquiv.symm_apply_eq, hj, RingEquiv.apply_symm_apply]
  let D' : Derivation Ω F F :=
    { toFun := fun f => j (X.D (j.symm f))
      map_add' := fun a b => by simp only [map_add]
      map_smul' := fun c a => by
        change j (X.D (j.symm (c • a))) = c • j (X.D (j.symm a))
        rw [Algebra.smul_def, map_mul, hs, ← Algebra.smul_def, X.D.map_smul, Algebra.smul_def,
          map_mul, hj, RingEquiv.apply_symm_apply, ← Algebra.smul_def]
      map_one_eq_zero' := by
        change j (X.D (j.symm 1)) = 0
        rw [map_one, X.D.map_one_eq_zero, map_zero]
      leibniz' := fun a b => by
        change j (X.D (j.symm (a * b))) = a • j (X.D (j.symm b)) + b • j (X.D (j.symm a))
        simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, RingEquiv.apply_symm_apply] }
  have hPowEqPowBound_5 : D' X.x = 1 := by
    change j (X.D (j.symm X.x)) = 1
    rw [j.symm_apply_eq.2 hx.symm, X.hD, map_one]
  have h := congrArg (fun E : Derivation Ω F F => E (j f)) (hO Ω F X.D D' X.x X.hD)
  simp only [hPowEqPowBound_5, one_smul] at h
  change j (X.D (j.symm (j f))) = X.D (j f) at h
  rw [RingEquiv.symm_apply_apply] at h
  exact h.symm

theorem injectiveIdentityIdentity (cl : CardInjectiveSupportMonomialPrimes) (X : Frame Ω F) (j : F ≃+* F) (σ : Ω ≃+* Ω)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) (hx : j X.x = X.x) (P : PlaceImpl Ω F) :
    X.K (P.injectiveIdentity_2 ⟨j, σ, hj⟩) = X.K P := by
  have hp := P.evalIdentity_6 cl.ratFunc_3
  have hz : (P.injectiveIdentity_2 ⟨j, σ, hj⟩).valuationIdentity (j P.aevalIff_4) = 1 :=
    ((cl.ratFunc_12 Ω F F ⟨j, σ, hj⟩ P P.aevalIff_4).1).trans hp
  rw [(X.valuationIdentityDistinct cl.ratFunc cl.frameCondition cl.derivationCondition cl.ratFunc_9 _ hz).2,
    (X.valuationIdentityDistinct cl.ratFunc cl.frameCondition cl.derivationCondition cl.ratFunc_9 P hp).2,
    algebraMapRingEquivEq_2 cl.derivationCondition X j σ hj hx, (cl.ratFunc_12 Ω F F ⟨j, σ, hj⟩ P _).1]

theorem algebraMapRingEquiv [Algebra ℂ Ω] (cl : CardInjectiveSupportMonomialPrimes) (X : Frame Ω F) (hx : X.x ∈ existsMvPolynomialAeval_3 Ω F) :
    DerivationIntermediateFieldCondition (pImpl Ω X.K) := by
  intro j σ hj q hq
  have hs : ∀ c, j.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := fun c => by
    rw [RingEquiv.symm_apply_eq, hj, AlgEquiv.apply_symm_apply]
  have hxs : j.symm X.x = X.x := j.symm_apply_eq.2 (hx j σ hj).symm
  rw [cl.placeCondition] at hq ⊢
  intro Q
  let φ : CommAlgebraMapNeTopData Ω F F := ⟨j.symm, σ.symm.toRingEquiv, hs⟩
  have hK := injectiveIdentityIdentity cl X j.symm σ.symm.toRingEquiv hs hxs Q
  have hordImpl := (cl.ratFunc_12 Ω F F φ Q (j q)).1
  change (Q.injectiveIdentity_2 φ).valuationIdentity (j.symm (j q)) = Q.valuationIdentity (j q) at hordImpl
  rw [RingEquiv.symm_apply_apply] at hordImpl
  rcases hq (Q.injectiveIdentity_2 φ) with h | h
  · left
    rw [h, map_zero]
  · right
    change -(X.K (Q.injectiveIdentity_2 φ)) ≤ (Q.injectiveIdentity_2 φ).valuationIdentity q at h
    rw [hK, hordImpl] at h
    exact h

end Arithmetic.FunctionFieldCurves.PointsImpl.SupportSmulEqSmulDefTheory
