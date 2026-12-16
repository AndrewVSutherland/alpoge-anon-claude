import P.CurvesOverFunctionFields.AdelicNormedSpaces.CutOutInWeight

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Pair

namespace NolintUnusedArgumentsTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F]

@[nolint unusedArguments]
def FrameCarrier_2 (k F : Type) [Field k] [Field F] [Algebra k F] (_σ : k ≃+* k) : Type := F

instance instFrameCarrier (σ : k ≃+* k) : Field (FrameCarrier_2 k F σ) := inferInstanceAs (Field F)

instance instAlgebraInProof_4 (σ : k ≃+* k) : Algebra k (FrameCarrier_2 k F σ) :=
  @RingHom.toAlgebra k (FrameCarrier_2 k F σ) _ _ ((algebraMap k F).comp σ.symm.toRingHom)

def zMod_109 (σ : k ≃+* k) : F ≃+* FrameCarrier_2 k F σ := RingEquiv.refl F

def zModComm_2 (σ : k ≃+* k) : CommAlgebraMapNeTopData k F (FrameCarrier_2 k F σ) where
  σ := zMod_109 σ
  τ := σ
  comm c := by
    show algebraMap k F c = algebraMap k F (σ.symm (σ c))
    rw [RingEquiv.symm_apply_apply]

def zModComm (σ : k ≃+* k) : CommAlgebraMapNeTopData k (FrameCarrier_2 k F σ) F where
  σ := (zMod_109 σ).symm
  τ := σ.symm
  comm _ := rfl

def derivationInProof_101 (σ : k ≃+* k) (D : Derivation k F F) :
    Derivation k (FrameCarrier_2 k F σ) (FrameCarrier_2 k F σ) where
  toFun f := zMod_109 σ (D ((zMod_109 σ).symm f))
  map_add' a b := D.map_add a b
  map_smul' c f := by
    show zMod_109 σ (D (algebraMap k F (σ.symm c) * (zMod_109 σ).symm f)) =
      zMod_109 σ (algebraMap k F (σ.symm c) * D ((zMod_109 σ).symm f))
    rw [D.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' a b := D.leibniz a b

def frameInProof_59 (σ : k ≃+* k) (X : Frame k F) : Frame k (FrameCarrier_2 k F σ) where
  x := zMod_109 σ X.x
  D := derivationInProof_101 σ X.D
  hD := X.hD

variable {F' : Type} [Field F'] [Algebra k F']

theorem injectiveIdentityIff (hT : PlaceInjectiveIdentityCondition) [IrreducibleSubmoduleCondition k F] (φ : CommAlgebraMapNeTopData k F F') (P : PlaceImpl k F)
    (n : ℤ) (f : F) : (P.injectiveIdentity_2 φ).oneLeFinrank n (φ.σ f) ↔ P.oneLeFinrank n f := by
  unfold PlaceImpl.oneLeFinrank
  rw [(hT k F F' φ P f).1, map_eq_zero_iff φ.σ φ.σ.injective]

theorem injectiveIdentityIdentity (L : CardInjectiveSupportMonomialPrimes) [IrreducibleSubmoduleCondition k F] [IrreducibleSubmoduleCondition k F'] (φ : CommAlgebraMapNeTopData k F F')
    (X : Frame k F) (X' : Frame k F') (hD : ∀ f, φ.σ (X.D f) = X'.D (φ.σ f)) (P : PlaceImpl k F) :
    X'.K (P.injectiveIdentity_2 φ) = X.K P := by
  obtain ⟨z, hz⟩ := L.ratFunc_3 k F P
  have hz' : (P.injectiveIdentity_2 φ).valuationIdentity (φ.σ z) = 1 := by rw [(L.ratFunc_12 k F F' φ P z).1, hz]
  rw [L.ratFunc_9 k F' X' _ _ hz', L.ratFunc_9 k F X P z hz, ← hD, (L.ratFunc_12 k F F' φ P _).1]

theorem unfoldFrameMem (L : CardInjectiveSupportMonomialPrimes) [IrreducibleSubmoduleCondition k F] [IrreducibleSubmoduleCondition k F'] (φ : CommAlgebraMapNeTopData k F F')
    (ψ : CommAlgebraMapNeTopData k F' F) (hψφ : ∀ f, ψ.σ (φ.σ f) = f) (X : Frame k F) (X' : Frame k F')
    (hD : ∀ f, ψ.σ (X'.D f) = X.D (ψ.σ f)) (n : ℤ) (q : F) (hq : q ∈ X.R n 0) :
    φ.σ q ∈ X'.R n 0 := by
  unfold Frame.R at hq ⊢
  rw [L.placeCondition] at hq ⊢
  intro P'
  have h := hq (P'.injectiveIdentity_2 ψ)
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul] at h ⊢
  rw [injectiveIdentityIdentity L ψ X' X hD P', ← hψφ q] at h
  exact (injectiveIdentityIff L.ratFunc_12 ψ P' _ _).1 h

end NolintUnusedArgumentsTheory

open NolintUnusedArgumentsTheory in
theorem submoduleCompletionRangeBound : FinrankConditionCutOutInWeight_2 := by
  intro L k F _ _ _ _ X σ
  have hG := L.genusCondition k F (FrameCarrier_2 k F σ) (zModComm_2 σ)
  have := hG.1
  refine ⟨FrameCarrier_2 k F σ, inferInstance, inferInstance, hG.1, frameInProof_59 σ X, zMod_109 σ,
    (zModComm_2 σ).comm, hG.2, fun n q => ⟨unfoldFrameMem L (zModComm_2 σ) (zModComm σ)
      (fun _ => rfl) X (frameInProof_59 σ X) (fun _ => rfl) n q, fun h => ?_⟩⟩
  exact unfoldFrameMem L (zModComm σ) (zModComm_2 σ) (fun _ => rfl) (frameInProof_59 σ X) X
    (fun _ => rfl) n _ h

end Arithmetic.FunctionFieldCurves.Pair
