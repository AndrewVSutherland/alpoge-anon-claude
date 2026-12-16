import P.CurvesOverFunctionFields.FieldOfModuli.TrdegFrame

noncomputable section

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli

namespace NotBddAboveUnivSSupOfNotBddAboveTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem valuationIdentityEqZero_27 (P : PlaceImpl k F) : P.valuationIdentity (0 : F) = 0 := by
  have hsetImpl : {n : ℕ | ∃ h : (0 : F) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ := by
    ext n
    exact ⟨fun _ => trivial, fun _ => ⟨P.R.zero_mem, Ideal.zero_mem _⟩⟩
  have hn : P.sSupIsLocalRing 0 = 0 := by
    unfold PlaceImpl.sSupIsLocalRing
    rw [hsetImpl]
    exact Nat.sSup_of_not_bddAbove not_bddAbove_univ
  simp [PlaceImpl.valuationIdentity, P.R.zero_mem, hn]

theorem zNeAlgebraMap_3 [IrreducibleSubmoduleCondition k F] (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {z : F}
    (hz : P.valuationIdentity z = 1) (c : k) : z ≠ algebraMap k F c := by
  rintro rfl
  by_cases hc : c = 0
  · subst hc
    rw [map_zero, valuationIdentityEqZero_27] at hz
    exact absurd hz (by norm_num)
  · rw [hL.ratFunc k F P c hc] at hz
    exact absurd hz (by norm_num)

theorem valueNeZero_547 [IrreducibleSubmoduleCondition k F] (hL : CardInjectiveSupportMonomialPrimes) (X : Frame k F) (P : PlaceImpl k F)
    {z : F} (hz : P.valuationIdentity z = 1) : X.D z ≠ 0 := by
  intro h0
  obtain ⟨D', hD'⟩ := hL.frameCondition k F z (zNeAlgebraMap_3 hL P hz)
  have hD := hL.derivationCondition k F D' X.D z hD'
  rw [h0, zero_smul] at hD
  have := X.hD
  rw [hD] at this
  simp at this

def derivationInProof_41 (j : F ≃ₐ[k] F) (D : Derivation k F F) : Derivation k F F :=
  Derivation.mk' (j.toLinearMap ∘ₗ D.toLinearMap ∘ₗ j.symm.toLinearMap) fun a b => by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply,
      Derivation.coeFn_coe, map_mul]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    rfl

theorem derivationIdentity_36 (j : F ≃ₐ[k] F) (D : Derivation k F F) (f : F) :
    derivationInProof_41 j D f = j (D (j.symm f)) := rfl

theorem mulIdentity_1355 [IrreducibleSubmoduleCondition k F] (hL : CardInjectiveSupportMonomialPrimes) (X : Frame k F) (j : F ≃ₐ[k] F) (f : F) :
    X.D (j f) = X.D (j X.x) * j (X.D f) := by
  have h1 : derivationInProof_41 j X.D (j X.x) = 1 := by
    rw [derivationIdentity_36, AlgEquiv.symm_apply_apply, X.hD, map_one]
  have hD := hL.derivationCondition k F (derivationInProof_41 j X.D) X.D (j X.x) h1
  conv_lhs => rw [hD]
  rw [Derivation.smul_apply, derivationIdentity_36, AlgEquiv.symm_apply_apply, smul_eq_mul]

theorem valueNeZero_529 [IrreducibleSubmoduleCondition k F] (hL : CardInjectiveSupportMonomialPrimes) (X : Frame k F) (j : F ≃ₐ[k] F) :
    X.D (j X.x) ≠ 0 := by
  intro h0
  have h := mulIdentity_1355 hL X j (j.symm X.x)
  rw [AlgEquiv.apply_symm_apply, X.hD, h0, zero_mul] at h
  exact one_ne_zero h

theorem coeffConditionMemSubtype [IrreducibleSubmoduleCondition k F] (hL : CardInjectiveSupportMonomialPrimes) (X : Frame k F) (j : F ≃ₐ[k] F) {q : F}
    (hq : q ∈ X.R 2 0) : j q * X.D (j X.x) ^ 2 ∈ X.R 2 0 := by
  unfold Frame.R at hq ⊢
  rw [hL.placeCondition] at hq ⊢
  intro Q
  let ψ : CommAlgebraMapNeTopData k F F := ⟨j.symm.toRingEquiv, RingEquiv.refl k, fun c => by simp⟩
  set P := Q.injectiveIdentity_2 ψ
  have hordImpl : ∀ g, Q.valuationIdentity g = P.valuationIdentity (j.symm g) := fun g =>
    ((hL.ratFunc_12 k F F ψ Q g).1).symm
  obtain ⟨z, hz⟩ := hL.ratFunc_3 k F P
  have hz' : Q.valuationIdentity (j z) = 1 := by rw [hordImpl, AlgEquiv.symm_apply_apply, hz]
  have hKQ := hL.ratFunc_9 k F X Q (j z) hz'
  have hKP := hL.ratFunc_9 k F X P z hz
  set c := X.D (j X.x)
  have hc0 : c ≠ 0 := valueNeZero_529 hL X j
  set u := j.symm c with hu
  have hu0 : u ≠ 0 := by simpa [hu] using hc0
  have hDz := valueNeZero_547 hL X P hz
  have hqPImpl := hq P
  by_cases hq0Impl : q = 0
  · left
    simp [hq0Impl]
  right
  have e1 : Q.valuationIdentity (X.D (j z)) = P.valuationIdentity u + P.valuationIdentity (X.D z) := by
    rw [mulIdentity_1355 hL X j z, hordImpl, map_mul, AlgEquiv.symm_apply_apply,
      hL.unfoldVAdd k F P _ _ hu0 hDz]
  have e2 : Q.valuationIdentity (j q * c ^ 2) = P.valuationIdentity q + 2 * P.valuationIdentity u := by
    rw [hordImpl, map_mul, map_pow, AlgEquiv.symm_apply_apply, pow_two,
      hL.unfoldVAdd k F P _ _ hq0Impl (mul_ne_zero hu0 hu0), hL.unfoldVAdd k F P _ _ hu0 hu0]
    ring
  rcases hqPImpl with h | h
  · exact absurd h hq0Impl
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, add_zero] at h ⊢
  rw [e2]
  rw [hKP] at h
  rw [hKQ, e1]
  linarith

theorem powEqQ [IrreducibleSubmoduleCondition k F] (hL : CardInjectiveSupportMonomialPrimes) (hP : FrameDerivationCondition) (X : Frame k F) (hV : DerivationCondition_5 X)
    (j : F ≃ₐ[k] F) {q : F} (hq : q ∈ X.R 2 0) : j q * X.D (j X.x) ^ 2 = q := by
  obtain ⟨-, θ, mulIdentity_8, -, -, hlast⟩ := hP k F X
  have hq' := coeffConditionMemSubtype hL X j hq
  have hθ : ∀ d : Derivation ℤ k k,
      θ d ⟨j q * X.D (j X.x) ^ 2, hq'⟩ = θ d ⟨q, hq⟩ := fun d =>
    hlast j.toRingEquiv (RingEquiv.refl k) (fun c => by simp) d d (fun c => rfl) ⟨q, hq⟩
      ⟨j q * X.D (j X.x) ^ 2, hq'⟩ rfl
  have hsub := Submodule.sub_mem _ hq' hq
  have h0 := hV _ hsub fun d a ha => by
    rw [mulIdentity_8 d a ha ⟨_, hsub⟩]
    have : (⟨j q * X.D (j X.x) ^ 2 - q, hsub⟩ : X.R 2 0) =
        ⟨j q * X.D (j X.x) ^ 2, hq'⟩ - ⟨q, hq⟩ := rfl
    rw [this, map_sub, hθ, sub_self]
  exact sub_eq_zero.mp h0

end NotBddAboveUnivSSupOfNotBddAboveTheory

open NotBddAboveUnivSSupOfNotBddAboveTheory in
theorem coreCondition_30 : CoreCondition_7 := by
  intro hL hP k F _ _ _ _ X hg hV j
  have hc2Impl : X.D (j X.x) ^ 2 ≠ 0 := pow_ne_zero 2 (valueNeZero_529 hL X j)
  have hgen := hL.ratFunc_37 k F X 2 (Or.inl ⟨rfl, hg⟩)
  have key : ∀ f ∈ IntermediateField.adjoin k
      {f : F | ∃ q ∈ X.R 2 0, ∃ q' ∈ X.R 2 0, q' ≠ 0 ∧ f = q / q'}, j f = f := fun f hf => by
    induction hf using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨q, hq, q', hq', -, rfl⟩ := hx
      rw [map_div₀, eq_div_of_mul_eq hc2Impl (powEqQ hL hP X hV j hq),
        eq_div_of_mul_eq hc2Impl (powEqQ hL hP X hV j hq'), div_div_div_cancel_right₀ hc2Impl]
    | algebraMap x => exact j.commutes x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  ext f
  rw [AlgEquiv.one_apply]
  exact key f (hgen ▸ IntermediateField.mem_top)

end Arithmetic.FunctionFieldCurves.FieldOfModuli
