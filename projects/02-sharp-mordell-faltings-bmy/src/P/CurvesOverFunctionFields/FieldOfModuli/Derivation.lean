import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli.CoeRingHomHyperfilterTheory

open Arithmetic.FunctionFieldCurves

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]

def derivationInProof_41 (D : Derivation Ω F F) (σ : Ω ≃+* Ω) (τ : F ≃+* F)
    (hτ : ∀ c, τ (algebraMap Ω F c) = algebraMap Ω F (σ c)) : Derivation Ω F F where
  toFun f := τ (D (τ.symm f))
  map_add' a b := by simp
  map_smul' c f := by
    have hs : τ.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := by
      apply τ.injective; simp [hτ]
    simp only [Algebra.smul_def, map_mul, hs, RingHom.id_apply, Derivation.leibniz,
      Derivation.map_algebraMap]
    simp [hτ]
  map_one_eq_zero' := by simp
  leibniz' a b := by simp [Derivation.leibniz, smul_eq_mul]

omit [IrreducibleSubmoduleCondition Ω F] in
theorem derivationIdentity_36 (D : Derivation Ω F F) (σ : Ω ≃+* Ω) (τ : F ≃+* F)
    (hτ : ∀ c, τ (algebraMap Ω F c) = algebraMap Ω F (σ c)) (f : F) :
    derivationInProof_41 D σ τ hτ f = τ (D (τ.symm f)) := rfl

theorem powDistinct_11 (L : CardInjectiveSupportMonomialPrimes) (X : Frame Ω F) (σ : Ω ≃+* Ω) (τ : F ≃+* F)
    (hτ : ∀ c, τ (algebraMap Ω F c) = algebraMap Ω F (σ c)) :
    X.D (τ X.x) ≠ 0 ∧ ∀ q ∈ X.R 3 0, τ q * X.D (τ X.x) ^ 3 ∈ X.R 3 0 := by
  set d := X.D (τ X.x) with hd
  have hD' : derivationInProof_41 X.D σ τ hτ (τ X.x) = 1 := by simp [derivationIdentity_36, X.hD]
  have honeImpl := L.derivationCondition Ω F (derivationInProof_41 X.D σ τ hτ) X.D (τ X.x) hD'
  have hDf : ∀ f, X.D f = d * τ (X.D (τ.symm f)) := fun f => by
    conv_lhs => rw [honeImpl]
    rfl
  have hd0Impl : d ≠ 0 := by
    intro h0
    have := hDf X.x
    rw [X.hD, h0, zero_mul] at this
    exact one_ne_zero this
  refine ⟨hd0Impl, fun q hq => ?_⟩
  have hsymm : ∀ c, τ.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := fun c => by
    apply τ.injective; simp [hτ]
  let φ : CommAlgebraMapNeTopData Ω F F := ⟨τ.symm, σ.symm, hsymm⟩
  have hE : ∀ (P : PlaceImpl Ω F), ((3 : ℤ) • X.K + 0 : EqnLocallyOpensToBaseData Ω F) P = 3 * X.K P := fun P => by
    simp
  have hq' := (L.placeCondition Ω F _ q).mp hq
  refine (L.placeCondition Ω F _ _).mpr fun P' => ?_
  rw [hE]
  by_cases hq0Impl : q = 0
  · rw [hq0Impl, map_zero, zero_mul]; exact Or.inl rfl
  set P := P'.injectiveIdentity_2 φ
  have hordImpl : ∀ g : F, P'.valuationIdentity (τ g) = P.valuationIdentity g := fun g => by
    have := (L.ratFunc_12 Ω F F φ P' (τ g)).1
    simpa [φ] using this.symm
  obtain ⟨z, hz⟩ := L.ratFunc_3 Ω F P
  have hz' : P'.valuationIdentity (τ z) = 1 := by rw [hordImpl, hz]
  obtain ⟨hDz, hKP⟩ := X.valuationIdentityDistinct L.ratFunc L.frameCondition L.derivationCondition L.ratFunc_9 P hz
  obtain ⟨-, hRatFuncFrameCondition_2⟩ := X.valuationIdentityDistinct L.ratFunc L.frameCondition L.derivationCondition L.ratFunc_9 P' hz'
  have hMulIdentity_56 : X.D (τ z) = d * τ (X.D z) := by rw [hDf]; simp
  have hHsymm : τ (X.D z) ≠ 0 := by simpa using hDz
  have hCardEqBy_12 : τ q ≠ 0 := by simpa using hq0Impl
  have h1 : P'.valuationIdentity (X.D (τ z)) = P'.valuationIdentity d + P.valuationIdentity (X.D z) := by
    rw [hMulIdentity_56, L.unfoldVAdd Ω F P' _ _ hd0Impl hHsymm, hordImpl]
  have h2 : P'.valuationIdentity (τ q * d ^ 3) = P.valuationIdentity q + 3 * P'.valuationIdentity d := by
    rw [L.unfoldVAdd Ω F P' _ _ hCardEqBy_12 (pow_ne_zero 3 hd0Impl), hordImpl, P'.orderIdentity_3 L.unfoldVAdd hd0Impl]
    push_cast; ring
  have h3 := ((hq' P).resolve_left hq0Impl)
  rw [hE, hKP] at h3
  right
  rw [hRatFuncFrameCondition_2, h1, h2]
  linarith

end Arithmetic.FunctionFieldCurves.FieldOfModuli.CoeRingHomHyperfilterTheory
