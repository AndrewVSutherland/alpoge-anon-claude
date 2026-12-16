import P.CurvesOverFunctionFields.RepartitionDuality.ArithmeticPointsCondition

noncomputable section

namespace Arithmetic.FunctionFieldCurves.PointsImpl

open Module IntermediateField FieldOfModuli

namespace OfRingEquivApplyAutInvTheory

variable {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

theorem iffLogBoundIsAlgClosed {μ : Ω} : μ ∈ logBound_13 Ω F ↔ ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra ℂ Ω']
    [Algebra Ω' F'] [IsAlgClosed Ω'] (i e : Ω →ₐ[ℂ] Ω') (j j' : F →+* F'), AlgebraMapSubmoduleCondition i.toRingHom j →
      AlgebraMapSubmoduleCondition e.toRingHom j' → i μ = e μ := Iff.rfl

theorem fIdentity_44 {f : F} : f ∈ existsMvPolynomialAeval_3 Ω F ↔ ∀ (j : F ≃+* F) (σ : Ω ≃ₐ[ℂ] Ω),
    (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) → j f = f := Iff.rfl

theorem toRingHomInProof_6 [IrreducibleSubmoduleCondition Ω F] (τ : Ω ≃ₐ[ℂ] Ω) (j : F ≃+* F)
    (h : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (τ c)) :
    AlgebraMapSubmoduleCondition (τ : Ω →ₐ[ℂ] Ω).toRingHom (j : F →+* F) where
  comm := h
  gen := eq_top_iff.2 fun x _ => subset_adjoin _ _ ⟨j.symm x, by simp⟩
  free := by
    obtain ⟨x, hx, -⟩ := ‹IrreducibleSubmoduleCondition Ω F›.heightOneSpectrumEqAsIdeal
    exact ⟨j.symm x, by simpa using hx⟩

theorem algEquivReflEq [IrreducibleSubmoduleCondition Ω F] {μ : Ω} (hμ : μ ∈ logBound_13 Ω F) (τ : Ω ≃ₐ[ℂ] Ω) (j : F ≃+* F)
    (h : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (τ c)) : τ μ = μ := by
  have := ‹IrreducibleSubmoduleCondition Ω F›.isAlgClosedInProof
  exact (iffLogBoundIsAlgClosed.1 hμ Ω F (AlgEquiv.refl : Ω ≃ₐ[ℂ] Ω) τ (RingEquiv.refl F) j
    (toRingHomInProof_6 _ _ fun _ => rfl) (toRingHomInProof_6 τ j h)).symm

theorem algebraMapIdentity_146 (hd : CharZeroTrdegCondition_2) {g : ℕ} (hG : FilterCondition Ω F g) (hg : 3 ≤ g)
    (σ : Ω ≃ₐ[logBound_13 Ω F] Ω) : ∃ j : F ≃+* F, ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c) :=
  hd g Ω F hG (by omega) σ.toRingEquiv fun μ hμ => σ.commutes ⟨μ, hμ⟩

theorem fIdentity_52 {f : F} (hf : f ∈ existsMvPolynomialAeval_3 Ω F) (σ : Ω ≃ₐ[logBound_13 Ω F] Ω) (j : F ≃+* F)
    (h : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) : j f = f :=
  fIdentity_44.1 hf j (σ.restrictScalars ℂ) h

theorem uniqueEq (subringCondition_5 : ∀ j : F ≃ₐ[Ω] F, j = 1) (σ : Ω ≃ₐ[logBound_13 Ω F] Ω) (j₁ j₂ : F ≃+* F)
    (h₁ : ∀ c, j₁ (algebraMap Ω F c) = algebraMap Ω F (σ c))
    (h₂ : ∀ c, j₂ (algebraMap Ω F c) = algebraMap Ω F (σ c)) (x : F) : j₁ x = j₂ x := by
  have e : ∀ c, (j₁.symm.trans j₂) (algebraMap Ω F c) = algebraMap Ω F c := by
    intro c
    have : j₁.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := by
      rw [RingEquiv.symm_apply_eq, h₁, AlgEquiv.apply_symm_apply]
    rw [RingEquiv.trans_apply, this, h₂, AlgEquiv.apply_symm_apply]
  have := congrArg (fun φ : F ≃ₐ[Ω] F => φ (j₁ x)) (subringCondition_5 (AlgEquiv.ofRingEquiv (f := j₁.symm.trans j₂) e))
  simp only [AlgEquiv.ofRingEquiv_apply, RingEquiv.trans_apply, RingEquiv.symm_apply_apply,
    AlgEquiv.one_apply] at this
  exact this.symm

theorem algebraMapIffLogBound (hk : SchemeBranchSmoothCurveIntegralData) {g : ℕ} (hg : 3 ≤ g) (hG : FilterCondition Ω F g) (c : Ω) :
    algebraMap Ω F c ∈ existsMvPolynomialAeval_3 Ω F ↔ c ∈ logBound_13 Ω F := by
  have := hG.aevalEqAlgebraMap
  have := hG.aevalEqAlgebraMap.isAlgClosedInProof
  refine ⟨fun h => (hk.subringCondition_9 ℂ Ω ⊥ (logBound_13 Ω F)).2 inferInstance c fun σ => ?_, fun hc =>
    fIdentity_44.2 fun j τ h => by rw [h, algEquivReflEq hc τ j h]⟩
  obtain ⟨j, hj⟩ := algebraMapIdentity_146 hk.descend hG hg σ
  have := fIdentity_52 h σ j hj
  rw [hj] at this
  exact (algebraMap Ω F).injective this

theorem linearIndependentInProof_21 (hk : SchemeBranchSmoothCurveIntegralData) {g : ℕ} (hg : 3 ≤ g) (hG : FilterCondition Ω F g) (ι : Type) [Fintype ι] (f : ι → F)
    (hf : ∀ l, f l ∈ existsMvPolynomialAeval_3 Ω F)
    (hM : ∀ c : ι → Ω, (∀ l, c l ∈ logBound_13 Ω F) → ∑ l, c l • f l = 0 → c = 0) : LinearIndependent Ω f := by
  classical
  have := hG.aevalEqAlgebraMap
  have := hG.aevalEqAlgebraMap.isAlgClosedInProof
  rw [Fintype.linearIndependent_iff]
  suffices H : ∀ n, ∀ c : ι → Ω, (Finset.univ.filter fun l => c l ≠ 0).card ≤ n →
      ∑ l, c l • f l = 0 → c = 0 by
    intro c hc
    exact congrFun (H _ c le_rfl hc)
  intro n
  induction n with
  | zero =>
    intro c hn _
    ext l
    by_contra h
    have : l ∈ Finset.univ.filter fun l => c l ≠ 0 := by simpa using h
    simp_all
  | succ n ih =>
    intro c hn hc
    by_contra hNeInProof
    obtain ⟨l₀, hl₀⟩ := Function.ne_iff.1 hNeInProof
    let c' : ι → Ω := fun l => (c l₀)⁻¹ * c l
    have hValueNonneg_36 : ∑ l, c' l • f l = 0 := by
      simp only [c', mul_smul, ← Finset.smul_sum, hc, smul_zero]
    have h1 : c' l₀ = 1 := inv_mul_cancel₀ hl₀
    have hfix : ∀ l, c' l ∈ logBound_13 Ω F := by
      have hd : ∀ σ : Ω ≃ₐ[logBound_13 Ω F] Ω, (fun l => σ (c' l) - c' l) = 0 := by
        intro σ
        obtain ⟨j, hj⟩ := algebraMapIdentity_146 hk.descend hG hg σ
        refine ih _ ?_ ?_
        · calc _ ≤ ((Finset.univ.filter fun l => c l ≠ 0).erase l₀).card := by
                apply Finset.card_le_card
                intro l hl
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hl ⊢
                refine ⟨fun h => hl (by subst h; simp [h1]), fun h => hl ?_⟩
                simp [c', h]
            _ ≤ n := by
                rw [Finset.card_erase_of_mem (by simpa using hl₀)]
                omega
        · have e1 : ∑ l, σ (c' l) • f l = 0 := by
            have := congrArg j hValueNonneg_36
            rw [map_sum, map_zero] at this
            rw [← this]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Algebra.smul_def, Algebra.smul_def, map_mul j, hj, fIdentity_52 (hf l) σ j hj]
          simp only [sub_smul, Finset.sum_sub_distrib, e1, hValueNonneg_36, sub_zero]
      intro l
      exact (hk.subringCondition_9 ℂ Ω ⊥ _).2 inferInstance _ fun σ => sub_eq_zero.1 (congrFun (hd σ) l)
    have := congrFun (hM c' hfix hValueNonneg_36) l₀
    rw [h1] at this
    exact one_ne_zero this

theorem submoduleEqTop_2 (hk : SchemeBranchSmoothCurveIntegralData) (hvImpl : FilterConditionIsAlgClosedCondition) {g : ℕ} (hg : 3 ≤ g) (hG : FilterCondition Ω F g) :
    Submodule.span Ω (existsMvPolynomialAeval_3 Ω F : Set F) = ⊤ := by
  classical
  have := hG.aevalEqAlgebraMap
  have := hG.aevalEqAlgebraMap.isAlgClosedInProof
  have := hG.alg
  have subringCondition_5 : ∀ j : F ≃ₐ[Ω] F, j = 1 := by
    obtain ⟨x, hx, -⟩ := ‹IrreducibleSubmoduleCondition Ω F›.heightOneSpectrumEqAsIdeal
    obtain ⟨D, hD⟩ := hk.aevalEqAlgebraMap.frameCondition Ω F x fun c h => hx (by rw [h]; exact isAlgebraic_algebraMap c)
    exact hk.subringCondition_5 Ω F ⟨x, D, hD⟩ (hG.genusIdentity ▸ hg)
      (hvImpl g hg Ω F hG Ω F (AlgEquiv.refl : Ω ≃ₐ[ℂ] Ω) (RingEquiv.refl F)
        (toRingHomInProof_6 _ _ fun _ => rfl) _)
  choose ρ hρ using fun σ : Ω ≃ₐ[logBound_13 Ω F] Ω => algebraMapIdentity_146 hk.descend hG hg σ
  have hmul : ∀ σ τ x, ρ (σ * τ) x = ρ σ (ρ τ x) := fun σ τ x =>
    uniqueEq subringCondition_5 (σ * τ) (ρ (σ * τ)) ((ρ τ).trans (ρ σ)) (hρ _) (fun c => by
      rw [RingEquiv.trans_apply, hρ, hρ, AlgEquiv.mul_apply]) x
  have huniv : ∀ u : F, (∀ σ, ρ σ u = u) → u ∈ existsMvPolynomialAeval_3 Ω F := by
    intro u hu
    refine fIdentity_44.2 fun j τ h => ?_
    let τ' : Ω ≃ₐ[logBound_13 Ω F] Ω := AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) fun μ => algEquivReflEq μ.2 τ j h
    rw [uniqueEq subringCondition_5 τ' j (ρ τ') h (hρ τ') u, hu]
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨s, hs⟩ := hk.ofBasisInProof Ω F f
  have hfix : ∀ σ : Ω ≃ₐ[logBound_13 Ω F] Ω, (∀ c ∈ s, σ c = c) → ρ σ f = f := by
    intro σ hσ
    obtain ⟨j, hj, castGt_2⟩ := hs σ.toRingEquiv hσ
    rw [← uniqueEq subringCondition_5 σ j (ρ σ) hj (hρ σ) f, castGt_2]
  let K : IntermediateField (logBound_13 Ω F) Ω := adjoin (logBound_13 Ω F) (s : Set Ω)
  have : FiniteDimensional (logBound_13 Ω F) K :=
    finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let E := K →ₐ[logBound_13 Ω F] Ω
  let _ : Fintype E := Fintype.ofFinite E
  have : IsAlgClosure (logBound_13 Ω F) Ω := ⟨inferInstance, inferInstance⟩
  let ext : E → Ω ≃ₐ[logBound_13 Ω F] Ω := fun e =>
    AlgEquiv.ofBijective (e.liftNormal Ω) (Algebra.IsAlgebraic.algHom_bijective _)
  have fIdentity : ∀ (e : E) (x : K), ext e x = e x := fun e x => by
    have := e.liftNormal_commutes Ω x
    simp only [IntermediateField.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
    exact this
  have hDepPos_3 : ∀ σ₁ σ₂ : Ω ≃ₐ[logBound_13 Ω F] Ω, (∀ x ∈ K, σ₁ x = σ₂ x) → ∀ x ∈ K,
      ρ σ₁ (algebraMap Ω F x * f) = ρ σ₂ (algebraMap Ω F x * f) := by
    intro σ₁ σ₂ h x hx
    have e : σ₁ = σ₂ * (σ₂⁻¹ * σ₁) := by rw [mul_inv_cancel_left]
    have hK : ∀ y ∈ K, (σ₂⁻¹ * σ₁) y = y := fun y hy => by
      rw [AlgEquiv.mul_apply, h y hy, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    rw [e, hmul, map_mul, hρ, hK x hx, hfix _ fun c hc => hK c (subset_adjoin _ _ hc)]
  have hT : ∀ c : K, (∑ e : E, ρ (ext e) (algebraMap Ω F c * f)) ∈ existsMvPolynomialAeval_3 Ω F := by
    intro c
    refine huniv _ fun τ => ?_
    rw [map_sum]
    simp_rw [← hmul]
    let π : E ≃ E :=
      { toFun := fun e => (τ : Ω →ₐ[logBound_13 Ω F] Ω).comp e
        invFun := fun e => (τ.symm : Ω →ₐ[logBound_13 Ω F] Ω).comp e
        left_inv := fun e => AlgHom.ext fun x => by simp
        right_inv := fun e => AlgHom.ext fun x => by simp }
    refine Fintype.sum_equiv π _ _ fun e => hDepPos_3 _ _ (fun x hx => ?_) c c.2
    rw [AlgEquiv.mul_apply]
    exact (congrArg τ (fIdentity e ⟨x, hx⟩)).trans (fIdentity (π e) ⟨x, hx⟩).symm
  let v : K → E → Ω := fun c e => e c
  have hV : Submodule.span Ω (Set.range v) = ⊤ := by
    by_contra hNeInProof
    obtain ⟨φ, hConstantCoeffEqZero, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hNeInProof)
    apply hConstantCoeffEqZero
    have hli := (linearIndependent_monoidHom K Ω).comp (fun e : E => e.toRingHom.toMonoidHom)
      fun e₁ e₂ h => AlgHom.ext fun x => DFunLike.congr_fun h x
    rw [Fintype.linearIndependent_iff] at hli
    have ha := hli (fun e => φ fun e' => if e = e' then 1 else 0) (by
      funext c
      have := hφ (Submodule.subset_span ⟨c, rfl⟩)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
      simpa [v, mul_comm] using this)
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp [ha]
  let Λ : (E → Ω) →ₗ[Ω] F := ∑ e : E, (LinearMap.proj e : (E → Ω) →ₗ[Ω] Ω).smulRight (ρ (ext e) f)
  have hΛ : ∀ a : E → Ω, Λ a = ∑ e : E, a e • ρ (ext e) f := fun a => by simp [Λ]
  have hle : Submodule.span Ω (Set.range v) ≤ (Submodule.span Ω (existsMvPolynomialAeval_3 Ω F : Set F)).comap Λ := by
    rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    refine Submodule.subset_span ?_
    have e : Λ (v c) = ∑ e : E, ρ (ext e) (algebraMap Ω F c * f) := by
      rw [hΛ]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_mul, hρ, fIdentity, Algebra.smul_def]
    rw [e]
    exact hT c
  have := hle (hV ▸ Submodule.mem_top : Pi.single K.val 1 ∈ Submodule.span Ω (Set.range v))
  rw [Submodule.mem_comap, hΛ] at this
  simpa [Pi.single_apply, hfix (ext K.val) fun c hc => (fIdentity K.val ⟨c, subset_adjoin _ _ hc⟩)] using this

end OfRingEquivApplyAutInvTheory

theorem submoduleSubfieldZMod_3 : ArithmeticAllDegreesFormCondition_29 := by
  intro hk hvImpl g hg Ω F _ _ _ _ hG
  exact ⟨OfRingEquivApplyAutInvTheory.algebraMapIffLogBound hk hg hG, OfRingEquivApplyAutInvTheory.submoduleEqTop_2 hk hvImpl hg hG,
    fun ι _ f hf hM => OfRingEquivApplyAutInvTheory.linearIndependentInProof_21 hk hg hG ι f hf hM⟩

end Arithmetic.FunctionFieldCurves.PointsImpl
