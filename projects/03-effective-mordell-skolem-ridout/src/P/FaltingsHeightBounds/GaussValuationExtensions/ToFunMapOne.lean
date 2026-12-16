module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
namespace AddSubgroupCondition_4

section Group
variable {E H : Type} [Field E] [Algebra AlgebraicClosureCarrier E] [AddCommGroup H] (Θ : AddSubgroupAddGtFaithfulRelIndexData E H)

theorem xIdentity_84 (x : E) : Θ.t 0 x = x := by
  have h := Θ.addGt_5 0 0 x
  rw [add_zero] at h
  exact ((Θ.t 0).injective h).symm

theorem algebraMapIdentity_530 : ∃ c : AlgebraicClosureCarrier, algebraMap AlgebraicClosureCarrier E c = Θ.r 0 :=
  Θ.const 0 (zero_mem _)

theorem coeReflLe {G₀ G₁ G₀' hScIdentity : AddSubgroup H} (h₀ : Θ.RelIndexCondition_6 G₀ G₀') (h₁ : Θ.RelIndexCondition_6 G₁ hScIdentity)
    (hle : G₀ ≤ G₁) : hScIdentity ≤ G₀' := fun m hm =>
  (h₀.2 m).2 fun l hl => (h₁.2 m).1 hm l (hle hl)

end Group

section Restrict
variable {Φ A : Type} [Field Φ] [Algebra AlgebraicClosureCarrier Φ] [Field A] [Algebra AlgebraicClosureCarrier A]

def toFunMapOne_7 (F : IntermediateField AlgebraicClosureCarrier Φ) (f : A →ₐ[AlgebraicClosureCarrier] Φ) (h : ∀ x, f x ∈ F) : A →ₐ[AlgebraicClosureCarrier] F where
  toFun x := ⟨f x, h x⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)
  commutes' c := Subtype.ext (by simp)

end Restrict

theorem letIInProof_43 {K A : Type} [Field K] [Field A] (f : K →+* A) {n : ℕ}
    (x : Fin n → A) :
    (letI := f.toAlgebra; LinearIndependent K x) ↔ ∀ g : Fin n → K, ∑ i, f (g i) * x i = 0 → ∀ i, g i = 0 := by
  letI := f.toAlgebra
  rw [Fintype.linearIndependent_iff]
  simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra]

theorem hprodRingHom {E Φ F₁ F₂ : Type} [Field E] [Algebra AlgebraicClosureCarrier E] [Field Φ] [Algebra AlgebraicClosureCarrier Φ] [Field F₁]
    [Algebra AlgebraicClosureCarrier F₁] [Field F₂] [Algebra AlgebraicClosureCarrier F₂] (i₁ i₂ : E →ₐ[AlgebraicClosureCarrier] Φ) (j₁ : F₁ →ₐ[AlgebraicClosureCarrier] E)
    (j₂ : F₂ →ₐ[AlgebraicClosureCarrier] E) (hprodImpl : IsCompositumAlgebraMapCondition_2 i₁ i₂) (F : IntermediateField AlgebraicClosureCarrier Φ)
    (hF : F = IntermediateField.adjoin AlgebraicClosureCarrier (Set.range (i₁.comp j₁) ∪ Set.range (i₂.comp j₂)))
    (h₁ : ∀ x, i₁.comp j₁ x ∈ F) (h₂ : ∀ x, i₂.comp j₂ x ∈ F) :
    IsCompositumAlgebraMapCondition_2 (toFunMapOne_7 F (i₁.comp j₁) h₁) (toFunMapOne_7 F (i₂.comp j₂) h₂) := by
  subst hF
  obtain ⟨-, hind, -⟩ := hprodImpl
  refine ⟨RingHom.ext fun c => by
    rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.coe_toRingHom, AlgHom.commutes,
      AlgHom.commutes], ?_, ?_⟩
  · intro n x hx
    have hx₁ := (letIInProof_43 _ x).1 hx
    have hE : ∀ g : Fin n → AlgebraicClosureCarrier, ∑ i, algebraMap AlgebraicClosureCarrier E (g i) * j₁ (x i) = 0 → ∀ i, g i = 0 := by
      intro g hg
      refine hx₁ g (j₁.toRingHom.injective ?_)
      simpa [map_sum] using hg
    have h := (letIInProof_43 _ _).1
      (hind n (j₁ ∘ x) ((letIInProof_43 _ _).2 hE))
    refine (letIInProof_43 _ _).2 fun g hg i => ?_
    have hg' := congrArg Subtype.val hg
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_zero] at hg'
    have := h (j₂ ∘ g) hg'
    simpa using this i
  · rw [eq_top_iff]
    rintro ⟨z, hz⟩ -
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact Subfield.subset_closure (Or.inr ⟨w, rfl⟩)
      · exact Subfield.subset_closure (Or.inl ⟨w, rfl⟩)
    | algebraMap c =>
      exact Subfield.subset_closure (Or.inr ⟨algebraMap AlgebraicClosureCarrier F₁ c, Subtype.ext ((i₁.comp j₁).commutes c)⟩)
    | add x y hx hy ihx ihy => exact Subfield.add_mem _ ihx ihy
    | inv x hx ih => exact Subfield.inv_mem _ ih
    | mul x y hx hy ihx ihy => exact Subfield.mul_mem _ ihx ihy

end AddSubgroupCondition_4

open AddSubgroupCondition_4 in
public theorem hprodHle : ArithmeticAbelianHeightsCondition_349 := by
  intro hPowBound_76 overInProof_24 errInProof_14 E H _ _ _ _ Θ hPowEqMatrix F₁ F₂ _ _ _ _ j₁ j₂ G₀ G₁ G₀' hScIdentity a b ζ σ₁ σ₂ hp₀ hp₁ hle ha hb hab
    hj₁ hj₂ hPowIdentity_12 hPowIdentity_13
  obtain ⟨Φ, _, _, i₁, i₂, μ, hPowEqMatrix⟩ := hPowEqMatrix
  have hprodImpl : IsCompositumAlgebraMapCondition_2 i₁ i₂ := hPowEqMatrix.1
  have hle' : hScIdentity ≤ G₀' := coeReflLe Θ hp₀ hp₁ hle
  obtain ⟨β₀, hβ₀, hCoeRefl_3⟩ := errInProof_14 E H Θ Φ i₁ i₂ μ G₀ G₀' hPowEqMatrix hp₀
  obtain ⟨β₁, hβ₁, hCoeRefl_4⟩ := errInProof_14 E H Θ Φ i₁ i₂ μ G₁ hScIdentity hPowEqMatrix hp₁
  have hMulLeD : ∀ m, μ (Θ.r m) ≠ 0 := fun m => by simpa using Θ.valueNeZero_51 m
  have hCoeRefl : ∀ m, i₂ (Θ.r m) ≠ 0 := fun m => by simpa using Θ.valueNeZero_51 m
  set y : Φ := β₁ / β₀ with hy
  have hy0 : y ≠ 0 := div_ne_zero hβ₁ hβ₀
  have hfix : ∀ (τ : Φ ≃ₐ[AlgebraicClosureCarrier] Φ), ∀ a ∈ G₀, ∀ b ∈ hScIdentity, (∀ x, τ (i₁ x) = i₁ (Θ.t a x)) →
      (∀ x, τ (i₂ x) = i₂ (Θ.t b x)) → τ y = y := by
    intro τ a' ha' b' hb' h₁ h₂
    have e₀ := hCoeRefl_3 τ a' ha' b' (hle' hb') h₁ h₂
    have e₁ := hCoeRefl_4 τ a' (hle ha') b' hb' h₁ h₂
    have hDivMulCancelIdentity_4 : τ β₀ ≠ 0 := by simpa using hβ₀
    rw [hy, map_div₀, div_eq_div_iff hDivMulCancelIdentity_4 hβ₀]
    apply mul_right_cancel₀ (hMulLeD b')
    linear_combination β₀ * e₁ - β₁ * e₀
  have hyS := overInProof_24 E H Θ Φ i₁ i₂ G₀ hScIdentity y hprodImpl hfix
  set F : IntermediateField AlgebraicClosureCarrier Φ :=
    IntermediateField.adjoin AlgebraicClosureCarrier (Set.range (i₁.comp j₁) ∪ Set.range (i₂.comp j₂)) with hF
  have hS : i₁ '' {x | ∀ a ∈ G₀, Θ.t a x = x} ∪ i₂ '' {x | ∀ b ∈ hScIdentity, Θ.t b x = x} =
      Set.range (i₁.comp j₁) ∪ Set.range (i₂.comp j₂) := by
    have e₁ : {x | ∀ a ∈ G₀, Θ.t a x = x} = Set.range j₁ := Set.ext fun x => (hj₁ x).symm
    have e₂ : {x | ∀ b ∈ hScIdentity, Θ.t b x = x} = Set.range j₂ := Set.ext fun x => (hj₂ x).symm
    rw [e₁, e₂, AlgHom.coe_comp, AlgHom.coe_comp, Set.range_comp, Set.range_comp]
  rw [hS] at hyS
  have h₁ : ∀ x, i₁.comp j₁ x ∈ F := fun x =>
    IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, rfl⟩)
  have h₂ : ∀ x, i₂.comp j₂ x ∈ F := fun x =>
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨x, rfl⟩)
  set k₁ := toFunMapOne_7 F (i₁.comp j₁) h₁
  set k₂ := toFunMapOne_7 F (i₂.comp j₂) h₂
  have hHprodIdentity : IsCompositumAlgebraMapCondition_2 k₁ k₂ := hprodRingHom i₁ i₂ j₁ j₂ hprodImpl F hF h₁ h₂
  obtain ⟨σ', ⟨hσ'₁, hHprodAlgEquiv⟩, -⟩ := hPowBound_76 E E Φ i₁ i₂ hprodImpl (Θ.t a) (AlgEquiv.refl)
  obtain ⟨τ', ⟨hHprodAlgEquiv_2, hHprodAlgEquiv_3⟩, -⟩ := hPowBound_76 E E Φ i₁ i₂ hprodImpl (AlgEquiv.refl) (Θ.t b)
  obtain ⟨ρ, -, hρ⟩ := hPowBound_76 E E Φ i₁ i₂ hprodImpl (Θ.t a) (Θ.t b)
  have hcomm : ∀ z, σ' (τ' z) = τ' (σ' z) := by
    have e₁ := hρ (τ'.trans σ') ⟨fun x => by simp [hHprodAlgEquiv_2, hσ'₁], fun x => by simp [hHprodAlgEquiv_3, hHprodAlgEquiv]⟩
    have e₂ := hρ (σ'.trans τ') ⟨fun x => by simp [hHprodAlgEquiv_2, hσ'₁], fun x => by simp [hHprodAlgEquiv_3, hHprodAlgEquiv]⟩
    intro z
    have := congrArg (fun e : Φ ≃ₐ[AlgebraicClosureCarrier] Φ => e z) (e₁.trans e₂.symm)
    simpa using this
  obtain ⟨σ, ⟨hAlgEquivRefl_4, hAlgEquivRefl_3⟩, -⟩ := hPowBound_76 F₁ F₂ F k₁ k₂ hHprodIdentity σ₁ AlgEquiv.refl
  obtain ⟨τ, ⟨hAlgEquivRefl_2, hAlgEquivRefl⟩, -⟩ := hPowBound_76 F₁ F₂ F k₁ k₂ hHprodIdentity AlgEquiv.refl σ₂
  have hk₁ : ∀ w, ((k₁ w : F) : Φ) = i₁ (j₁ w) := fun w => rfl
  have hk₂ : ∀ w, ((k₂ w : F) : Φ) = i₂ (j₂ w) := fun w => rfl
  have hσσ' : ∀ z : F, (σ z : Φ) = σ' z := by
    have e := IntermediateField.algHom_ext_of_eq_adjoin AlgebraicClosureCarrier hF (φ₁ := F.val.comp σ.toAlgHom)
      (φ₂ := σ'.toAlgHom.comp F.val) (by
        rintro _ (⟨w, rfl⟩ | ⟨w, rfl⟩)
        · change ((σ (k₁ w) : F) : Φ) = σ' (i₁ (j₁ w))
          rw [hAlgEquivRefl_4, hk₁, hPowIdentity_12, hσ'₁]
        · change ((σ (k₂ w) : F) : Φ) = σ' (i₂ (j₂ w))
          rw [hAlgEquivRefl_3, hk₂, hHprodAlgEquiv]
          simp only [AlgEquiv.coe_refl, id_eq])
    exact fun z => congrArg (fun f => f z) e
  have hττ' : ∀ z : F, (τ z : Φ) = τ' z := by
    have e := IntermediateField.algHom_ext_of_eq_adjoin AlgebraicClosureCarrier hF (φ₁ := F.val.comp τ.toAlgHom)
      (φ₂ := τ'.toAlgHom.comp F.val) (by
        rintro _ (⟨w, rfl⟩ | ⟨w, rfl⟩)
        · change ((τ (k₁ w) : F) : Φ) = τ' (i₁ (j₁ w))
          rw [hAlgEquivRefl_2, hk₁, hHprodAlgEquiv_2]
          simp only [AlgEquiv.coe_refl, id_eq]
        · change ((τ (k₂ w) : F) : Φ) = τ' (i₂ (j₂ w))
          rw [hAlgEquivRefl, hk₂, hPowIdentity_13, hHprodAlgEquiv_3])
    exact fun z => congrArg (fun f => f z) e
  obtain ⟨c, hc⟩ := algebraMapIdentity_530 Θ
  have hr₀ : μ (Θ.r 0) = i₂ (Θ.r 0) := by rw [← hc, AlgHom.commutes, AlgHom.commutes]
  have hCoeRefl_2 : σ' β₁ = β₁ := by
    have e := hCoeRefl_4 σ' a ha 0 (zero_mem _) hσ'₁ (fun x => by rw [hHprodAlgEquiv, AlgEquiv.coe_refl, id_eq, xIdentity_84])
    rw [hr₀] at e
    exact mul_right_cancel₀ (hCoeRefl 0) e
  have hDivMulCancelIdentity_4 : τ' β₀ * μ (Θ.r b) = β₀ * i₂ (Θ.r b) :=
    hCoeRefl_3 τ' 0 (zero_mem _) b hb (fun x => by rw [hHprodAlgEquiv_2, AlgEquiv.coe_refl, id_eq, xIdentity_84]) hHprodAlgEquiv_3
  have hζ : ζ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hab
    exact Θ.valueNeZero_51 b ((Θ.t a).injective (hab.trans (map_zero _).symm))
  have hζ' : algebraMap AlgebraicClosureCarrier Φ ζ ≠ 0 := (map_ne_zero _).mpr hζ
  have hPowEqOne_2 : σ' (μ (Θ.r b)) = algebraMap AlgebraicClosureCarrier Φ ζ * μ (Θ.r b) := by
    rw [hPowEqMatrix.2 σ' a 0 hσ'₁ (fun x => by rw [hHprodAlgEquiv, AlgEquiv.coe_refl, id_eq, xIdentity_84]), add_zero, hab,
      map_smul, Algebra.smul_def]
  have hσi : σ' (i₂ (Θ.r b)) = i₂ (Θ.r b) := by rw [hHprodAlgEquiv, AlgEquiv.coe_refl, id_eq]
  have hQ : σ' (τ' β₀) * (algebraMap AlgebraicClosureCarrier Φ ζ * μ (Θ.r b)) = σ' β₀ * i₂ (Θ.r b) := by
    rw [← hPowEqOne_2, ← hσi, ← map_mul, ← map_mul, hDivMulCancelIdentity_4]
  have hT : τ' β₀ = β₀ * i₂ (Θ.r b) / μ (Θ.r b) := eq_div_of_mul_eq (hMulLeD b) hDivMulCancelIdentity_4
  have hQ' : σ' (τ' β₀) = σ' β₀ * i₂ (Θ.r b) / (algebraMap AlgebraicClosureCarrier Φ ζ * μ (Θ.r b)) :=
    eq_div_of_mul_eq (mul_ne_zero hζ' (hMulLeD b)) hQ
  have hP : σ' β₀ ≠ 0 := (map_ne_zero _).mpr hβ₀
  have hX : τ' β₁ ≠ 0 := (map_ne_zero _).mpr hβ₁
  have key : σ' (τ' y) * y = algebraMap AlgebraicClosureCarrier Φ ζ * (σ' y * τ' y) := by
    rw [hy, map_div₀, map_div₀, map_div₀, hcomm β₁, hCoeRefl_2, hQ', hT]
    have := hCoeRefl b
    have := hMulLeD b
    field_simp
  refine ⟨F, inferInstance, inferInstance, k₁, k₂, σ, τ, ⟨y, hyS⟩, hHprodIdentity, hAlgEquivRefl_4,
    fun x => by rw [hAlgEquivRefl_3, AlgEquiv.coe_refl, id_eq], fun x => by rw [hAlgEquivRefl_2, AlgEquiv.coe_refl, id_eq], hAlgEquivRefl, ?_, ?_⟩
  · intro h
    exact hy0 (congrArg Subtype.val h)
  · apply Subtype.ext
    have hA : ((algebraMap AlgebraicClosureCarrier F ζ : F) : Φ) = algebraMap AlgebraicClosureCarrier Φ ζ := rfl
    have hM : ∀ u v : F, ((u * v : F) : Φ) = (u : Φ) * v := fun _ _ => rfl
    rw [hM, hM, hM, hA, hσσ', hσσ', hττ']
    exact key

end Arithmetic.AbelianHeights.Dual
