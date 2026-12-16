import P.EffectiveAbelianVarieties.ComputableUniformBounds.InlIdentityIdentity
import P.EffectiveAbelianVarieties.RiemannForms.ComputableAddSubgroupCondition

namespace ExplicitAbelianVarieties

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ} {N t k g : ℕ}

private theorem subIdentity_73 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : V → ℂ} (hc : Continuous c)
    (h0 : ∀ a, c a ≠ 0) {β β' : V → ℂ} (hβ : Continuous β) (hβ' : Continuous β') {l l' : V}
    (h : ∀ a, c (a + l) = Complex.exp (β a) * c a) (h' : ∀ a, c (a + l') = Complex.exp (β' a) * c a) :
    β l' - β 0 = β' l - β' 0 := by
  obtain ⟨φ, -, hφ⟩ := (Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun a => ⟨c a, h0 a⟩, hc.subtype_mk _⟩ : C(V, {z : ℂ // z ≠ 0})) 0 _
    (Subtype.ext (Complex.exp_log (h0 0)))).exists
  have e : ∀ a, Complex.exp (φ a) = c a := fun a => congrArg Subtype.val (congrFun hφ a)
  have key : ∀ {β : V → ℂ} {l : V}, Continuous β → (∀ a, c (a + l) = Complex.exp (β a) * c a) →
      ∀ a, φ (a + l) - φ a - β a = φ (0 + l) - φ 0 - β 0 := fun {β l} hβ h a => by
    have one : ∀ a, Complex.exp (φ (a + l) - φ a - β a) = 1 := fun a => by
      rw [Complex.exp_sub, Complex.exp_sub, e, e, h, mul_div_cancel_right₀ _ (h0 a), div_self (Complex.exp_ne_zero _)]
    exact Complex.isCoveringMap_exp.const_of_comp (g := fun a => φ (a + l) - φ a - β a) (by fun_prop)
      (fun a a' => Subtype.ext ((one a).trans (one a').symm)) a 0
  have e₁ := key hβ h l'
  have e₂ := key hβ' h' l
  rw [zero_add] at e₁ e₂
  rw [add_comm] at e₂
  linear_combination e₂ - e₁

private theorem continuousInProof_13 {X ι : Type} [TopologicalSpace X] {f f' : X → ι → ℂ} {c : X → ℂ}
    (hf : Continuous f) (hf' : Continuous f') (h0 : ∀ a, f' a ≠ 0) (h : ∀ a, f a = c a • f' a) : Continuous c := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h0 a)
  have h1 : Continuous fun x => f' x i := (continuous_apply i).comp hf'
  refine (((continuous_apply i).comp hf).continuousAt.div h1.continuousAt hi).congr ?_
  filter_upwards [h1.continuousAt.eventually_ne hi] with x hx
  simp only [Pi.div_apply, Function.comp_apply, h, Pi.smul_apply, smul_eq_mul]
  exact mul_div_cancel_right₀ _ hx

open ThetaCharacteristics.K in
private theorem symIdentity_36 {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) (h' : subringMvPolynomial Ω') (S : V (Fin g) →L[ℝ] V (Fin g))
    (hS : ∀ l, ∃ u, S (weierstrassPIdentity l) = weierstrassPIdentity u) (k : ∀ a, ∃ c : ℂ, inlIdentity 2 Ω a = c • inlIdentity 2 Ω' (S a))
    (l l' : (Fin g → ℤ) × (Fin g → ℤ)) : sym (S (weierstrassPIdentity l)) (S (weierstrassPIdentity l')) = sym (weierstrassPIdentity l) (weierstrassPIdentity l') := by
  choose c hc using k
  have cont : ∀ {W : Matrix (Fin g) (Fin g) ℂ}, subringMvPolynomial W → Continuous (inlIdentity 2 W) := fun hW =>
    continuous_pi fun b => (OpensDifferentiableAtToMulData.algebraicIndependentEqZero hW hW.differentiableAtGtTop (mvPolynomialEqAeval b)).continuousInProof.comp (continuous_const_smul _)
  have ne := h'.valueNeZero_10 even_two two_ne_zero
  have h0 : ∀ a, c a ≠ 0 := fun a e => h.valueNeZero_10 even_two two_ne_zero a (by rw [hc, e, zero_smul])
  let β : (Fin g → ℤ) × (Fin g → ℤ) → V (Fin g) → ℂ := fun l a =>
    Real.pi * Complex.I * ((2 : ℕ) ^ 2 * sym a (weierstrassPIdentity l) - (2 : ℕ) ^ 2 * sym (S a) (S (weierstrassPIdentity l)))
  have hβ : ∀ l, Continuous (β l) := fun l => by
    simp only [β, sym]
    fun_prop
  have mult : ∀ l a, c (a + weierstrassPIdentity l) = Complex.exp (β l a) * c a := fun l a => by
    obtain ⟨u, hu⟩ := hS l
    have e := hc (a + weierstrassPIdentity l)
    rw [map_add, hu, h.inlIdentityEqSym even_two, h'.inlIdentityEqSym even_two, hc, smul_smul, smul_smul] at e
    have e' := smul_left_injective ℂ (ne _) e
    simp only [β, hu, mul_sub, Complex.exp_sub]
    rw [div_mul_eq_mul_div, eq_div_iff (Complex.exp_ne_zero _)]
    exact e'.symm
  have key := subIdentity_73 (continuousInProof_13 (cont h) ((cont h').comp S.continuous) (fun a => ne _) hc) h0
    (hβ l) (hβ l') (mult l) (mult l')
  have zero : ∀ a : V (Fin g), sym 0 a = 0 := fun a => by simp [sym]
  simp only [β, map_zero, zero, symIdentity_17 (weierstrassPIdentity l) (weierstrassPIdentity l'), symIdentity_17 (S (weierstrassPIdentity l)) (S (weierstrassPIdentity l'))] at key
  have p : (Real.pi : ℂ) * Complex.I * 8 ≠ 0 := by simp [Real.pi_ne_zero]
  refine Complex.ofReal_injective (mul_left_cancel₀ p ?_)
  push_cast at key
  linear_combination key

open ThetaCharacteristics.K in
private theorem inlIdentity_54 (Ω : Matrix (Fin g) (Fin g) ℂ) (v : Fin g ⊕ Fin g → ℤ) :
    matrixInProof_84 Ω *ᵥ (fun i => (v i : ℂ)) = mapsToIdentity Ω (weierstrassPIdentity (v ∘ Sum.inl, v ∘ Sum.inr)) := by
  funext i
  simp [mapsToIdentity, weierstrassPIdentity, ofRealIdentity, mulVec, dotProduct, one_apply]

open ThetaCharacteristics.K in
private theorem symIdentity_63 (v w : Fin g ⊕ Fin g → ℤ) :
    sym (weierstrassPIdentity (v ∘ Sum.inl, v ∘ Sum.inr)) (weierstrassPIdentity (w ∘ Sum.inl, w ∘ Sum.inr)) = (-(v ⬝ᵥ J (Fin g) ℤ *ᵥ w) : ℤ) := by
  rw [symEqSub_2, J, fromBlocks_mulVec]
  simp [dotProduct, neg_mulVec, sub_eq_neg_add]

open ThetaCharacteristics.K in
theorem mulIdentity_207 {M : ℕ} {L : Type} [Field L] [NumberField L] (z : MatrixRootIntermediateFieldData g M L) (M₀ : M ≠ 0)
    (hM : factorialInProof_6 g ∣ M) {Ω' : Matrix (Fin g) (Fin g) ℂ} (h : ThetaCharacteristics.K.subringMvPolynomial Ω') {c : ℂ}
    (k : intermediateFieldInProof_3 M z.Ω = c • intermediateFieldInProof_3 M Ω') : ∃ (T : Matrix (Fin g) (Fin g) ℂ) (U : Matrix _ _ ℤ),
      T * matrixInProof_84 z.Ω = matrixInProof_84 Ω' * U.map ((↑) : ℤ → ℂ) ∧ Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ := by
  obtain ⟨T, hT, hvImpl⟩ := addSubgroupIdentity z M₀ hM h k
  obtain ⟨P, hP⟩ := z.pNeEval.algebraMapEqAeval
  obtain ⟨P', hP'⟩ := h.algebraMapEqAeval
  let S : V (Fin g) →L[ℝ] V (Fin g) := P'.symm.toContinuousLinearMap ∘L
    (T.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ) ∘L P.toContinuousLinearMap
  have hS : ∀ a, mapsToIdentity Ω' (S a) = T (mapsToIdentity z.Ω a) := fun a => by
    rw [← hP, ← hP']
    exact P'.apply_symm_apply _
  have image : ∀ v : Fin g ⊕ Fin g → ℤ, ∃ u : Fin g ⊕ Fin g → ℤ,
      S (weierstrassPIdentity (v ∘ Sum.inl, v ∘ Sum.inr)) = weierstrassPIdentity (u ∘ Sum.inl, u ∘ Sum.inr) := fun v => by
    obtain ⟨u, hu⟩ := (hT (matrixInProof_84 z.Ω *ᵥ fun i => (v i : ℂ))).2 ⟨v, rfl⟩
    refine ⟨u, P'.injective ?_⟩
    rw [hP', hS, ← inlIdentity_54, ← inlIdentity_54]
    exact hu.symm
  have form := symIdentity_36 z.pNeEval h S (fun l => (image (Sum.elim l.1 l.2)).elim fun u hu => ⟨_, hu⟩) fun a => by
    obtain ⟨c, hc⟩ := hvImpl (mapsToIdentity z.Ω a)
    rw [z.pNeEval.inlIdentityEqPow, h.inlIdentityEqPow, hS, hc, smul_smul]
    exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (valueNeZero_7 _)]⟩
  choose u hu using fun k => image (Pi.single k 1)
  refine ⟨LinearMap.toMatrix' T.toLinearMap, of fun i k => u k i, ?_, ?_⟩
  · ext i k
    have e := hS (weierstrassPIdentity (Pi.single k 1 ∘ Sum.inl, Pi.single k 1 ∘ Sum.inr))
    rw [hu, ← inlIdentity_54, ← inlIdentity_54, ← LinearEquiv.coe_coe, ← LinearMap.toMatrix'_mulVec,
      mulVec_mulVec] at e
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using (congrFun e i).symm
  · ext k k'
    have e := form (Pi.single k 1 ∘ Sum.inl, Pi.single k 1 ∘ Sum.inr) (Pi.single k' 1 ∘ Sum.inl, Pi.single k' 1 ∘ Sum.inr)
    rw [hu, hu, symIdentity_63, symIdentity_63, Int.cast_inj, neg_inj, mulVec_single_one,
      single_one_dotProduct] at e
    rw [Matrix.mul_assoc]
    exact e

end ExplicitAbelianVarieties
