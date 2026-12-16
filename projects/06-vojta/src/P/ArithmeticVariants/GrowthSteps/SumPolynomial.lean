module
public import P.ArithmeticVariants.GrowthSteps.ArithmeticVariantsCondition2
public import P.ArithmeticVariants.GrowthSteps.HWKey

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps

namespace CharZeroIsAlgClosedCondition_60

variable {γ σ S S' : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] [Field S'] {s r : ℕ}
  (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r))

omit [Fintype γ] in
theorem wittVectorEqDerivation (φ : S →+* S') {ι : Type} (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (derivationInProof_2 c x f) = derivationInProof_2 (φ ∘ c) (φ ∘ x) f := by
  unfold derivationInProof_2
  rw [MvPolynomial.map_eval₂Hom, show φ.comp (Int.castRingHom S) = Int.castRingHom S' from RingHom.ext_int _ _]
  exact congrArg (fun y => eval₂Hom (Int.castRingHom S') y f) (funext fun i => by cases i <;> rfl)

omit [Fintype γ] in
theorem elimIdentity (φ : S →+* S') {ι : Type} (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : φ (evalDerivation c x Θ a) = evalDerivation (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  unfold evalDerivation
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (wittVectorEqDerivation φ c x)

omit [Fintype σ] [DecidableEq σ] in
theorem valuationIdentityIdentity_23 (φ : S →+* S') (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    φ (𝒮.valuationIdentity_9 c t ϑ z l) = 𝒮.valuationIdentity_9 (φ ∘ c) (φ ∘ t) (φ ϑ) (φ ∘ z) l := by
  simp only [FieldCharZeroCharZeroData.valuationIdentity_9, FieldCharZeroCharZeroData.valuationIdentity_5, map_sub, map_div₀, map_mul, map_sum, elimIdentity, Function.comp_apply]

def sumPolynomialInProof_2 (c : γ → S) (t : Fin s → S) (ϑ : S) (k : γ ⊕ Fin s) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  evalDerivation c t ϑ (f.sum fun n b => Polynomial.monomial n (pderiv k b)) - evalDerivation c t ϑ (Polynomial.derivative f) *
    evalDerivation c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b)) / evalDerivation c t ϑ (Polynomial.derivative 𝒮.W)

omit [Fintype σ] [DecidableEq σ] in
theorem valuationIdentityIdentity_30 (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.valuationIdentity_5 c t ϑ z f = ∑ k, z k * sumPolynomialInProof_2 𝒮 c t ϑ k f := by
  simp only [FieldCharZeroCharZeroData.valuationIdentity_5, sumPolynomialInProof_2, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem valuationIdentityEqElim (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationIdentity_9 c t ϑ z l = ∑ k, z k * (sumPolynomialInProof_2 𝒮 c t ϑ k (𝒮.A l) / evalDerivation c t ϑ (𝒮.A l) -
      sumPolynomialInProof_2 𝒮 c t ϑ k 𝒮.B / evalDerivation c t ϑ 𝒮.B) := by
  simp only [FieldCharZeroCharZeroData.valuationIdentity_9, valuationIdentityIdentity_30, Finset.sum_div, mul_sub, Finset.sum_sub_distrib, mul_div_assoc]

omit [Fintype σ] [DecidableEq σ] in
theorem valuationIdentityIdentity_14 {β : Type} [Fintype β] (c : γ → S) (t : Fin s → S) (ϑ : S) (a : β → S)
    (w : β → γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationIdentity_9 c t ϑ (∑ b, a b • w b) l = ∑ b, a b * 𝒮.valuationIdentity_9 c t ϑ (w b) l := by
  simp only [valuationIdentityEqElim, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring

theorem coordEqValuationIdentity (D : Derivation ℤ S S) (c : γ → S) (t : Fin s → S) (ϑ : S) (h : 𝒮.RegularImpl c t ϑ)
    (l : σ ⊕ Fin r) :
    D (𝒮.coordImpl c t ϑ l) / 𝒮.coordImpl c t ϑ l = 𝒮.valuationIdentity_9 c t ϑ (Sum.elim (D ∘ c) (D ∘ t)) l := by
  obtain ⟨hW, hW', hx⟩ := h
  have hB : evalDerivation c t ϑ 𝒮.B ≠ 0 := fun h0 => hx l (by simp [FieldCharZeroCharZeroData.coordImpl, h0])
  have hA : evalDerivation c t ϑ (𝒮.A l) ≠ 0 := fun h0 => hx l (by simp [FieldCharZeroCharZeroData.coordImpl, h0])
  have hxl := hx l
  have key : 𝒮.coordImpl c t ϑ l * evalDerivation c t ϑ 𝒮.B = evalDerivation c t ϑ (𝒮.A l) := by
    simp [FieldCharZeroCharZeroData.coordImpl, div_mul_cancel₀ _ hB]
  have hD := congrArg D key
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hD
  simp only [FieldCharZeroCharZeroData.valuationIdentity_9, ← hWKey γ σ S s r 𝒮 D c t ϑ _ hW hW']
  field_simp
  rw [← hD, ← key]
  ring

end CharZeroIsAlgClosedCondition_60

theorem dualIntermediateField_2 : ArithmeticVariantsCondition_49 := by
  intro dual _ γ σ Ω _ _ _ _ _ _ s r 𝒮 c t ϑ hreg hind
  classical
  set κ := IntermediateField.adjoin ℚ (Set.range c ∪ Set.range t ∪ {ϑ})
  have hc : ∀ k, c k ∈ κ := fun k => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl ⟨k, rfl⟩))
  have ht : ∀ j, t j ∈ κ := fun j => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨j, rfl⟩))
  have hValuePos_4 : ϑ ∈ κ := IntermediateField.subset_adjoin _ _ (Or.inr rfl)
  have hfg : κ.FG := IntermediateField.fg_adjoin_of_finite
    (((Set.finite_range c).union (Set.finite_range t)).union (Set.finite_singleton ϑ))
  let c' : γ → κ := fun k => ⟨c k, hc k⟩
  let t' : Fin s → κ := fun j => ⟨t j, ht j⟩
  let sumSubtypeAddSumSubtype : κ := ⟨ϑ, hValuePos_4⟩
  let φ : κ →+* Ω := algebraMap κ Ω
  have hφc : φ ∘ c' = c := rfl
  have hφt : φ ∘ t' = t := rfl
  have hHbasis_9 : φ sumSubtypeAddSumSubtype = ϑ := rfl
  have hvalImpl : ∀ f, φ (evalDerivation c' t' sumSubtypeAddSumSubtype f) = evalDerivation c t ϑ f := fun f => by
    rw [CharZeroIsAlgClosedCondition_60.elimIdentity]; rfl
  have hcoord : ∀ l, φ (𝒮.coordImpl c' t' sumSubtypeAddSumSubtype l) = 𝒮.coordImpl c t ϑ l := fun l => by
    simp only [FieldCharZeroCharZeroData.coordImpl, map_div₀, hvalImpl]
  obtain ⟨h1, h2, h3⟩ := hreg
  have hIdealEqBy_3 : 𝒮.RegularImpl c' t' sumSubtypeAddSumSubtype := by
    refine ⟨φ.injective ?_, fun h => h2 ?_, fun l h => h3 l ?_⟩
    · rw [hvalImpl, h1, map_zero]
    · rw [← hvalImpl, h, map_zero]
    · rw [← hcoord, h, map_zero]
  let x : σ → κ := fun i => 𝒮.coordImpl c' t' sumSubtypeAddSumSubtype (.inl i)
  have hAlgebraicIndependentEqOfComp_2 : AlgebraicIndependent ℚ x :=
    AlgebraicIndependent.of_comp κ.val (by convert hind using 1; funext i; exact hcoord (.inl i))
  have hAlgebraicIndependentEqExtend_2 : AlgebraicIndependent (⊥ : IntermediateField ℚ κ) x := hAlgebraicIndependentEqOfComp_2.extendScalars _
  obtain ⟨u, hu, hbasis⟩ := exists_isTranscendenceBasis_superset hAlgebraicIndependentEqExtend_2.to_subtype_range
  obtain ⟨δ, -, hδ⟩ := dual κ ⊥ u Subtype.val hbasis
  have hxu : ∀ i, x i ∈ u := fun i => hu ⟨i, rfl⟩
  have hx0 : ∀ i, x i ≠ 0 := fun i h => hIdealEqBy_3.2.2 (.inl i) h
  let e := Fintype.equivFin σ
  let D : Fin (Fintype.card σ) → Derivation ℚ κ κ := fun b => x (e.symm b) • δ ⟨x (e.symm b), hxu _⟩
  have hD : ∀ b i, D b (x i) = if e.symm b = i then x i else 0 := by
    intro b i
    have := hδ ⟨x (e.symm b), hxu _⟩ ⟨x i, hxu i⟩
    simp only [D, Derivation.smul_apply, smul_eq_mul]
    rw [this]
    by_cases hb : e.symm b = i
    · subst hb; simp
    · have : (⟨x (e.symm b), hxu _⟩ : u) ≠ ⟨x i, hxu i⟩ := fun h => hb (hAlgebraicIndependentEqOfComp_2.injective (congrArg Subtype.val h))
      simp [this, hb]
  refine ⟨κ, hc, D, hfg, fun v => ⟨fun j => ∑ b, v (e.symm b) * φ (D b (t' j)), fun b => v (e.symm b),
    fun i => ?_⟩⟩
  have hw : Sum.elim (∑ b, v (e.symm b) • fun k => (D b ⟨c k, hc k⟩ : Ω))
      (fun j => ∑ b, v (e.symm b) * φ (D b (t' j))) =
      ∑ b, v (e.symm b) • (φ ∘ Sum.elim (D b ∘ c') (D b ∘ t')) := by
    funext k
    cases k <;> simp [Finset.sum_apply, φ, c']
  rw [hw, CharZeroIsAlgClosedCondition_60.valuationIdentityIdentity_14]
  have honeImpl : ∀ b, 𝒮.valuationIdentity_9 c t ϑ (φ ∘ Sum.elim (D b ∘ c') (D b ∘ t')) (.inl i) =
      if e.symm b = i then 1 else 0 := by
    intro b
    rw [← hφc, ← hφt, ← hHbasis_9, ← CharZeroIsAlgClosedCondition_60.valuationIdentityIdentity_23]
    have h := CharZeroIsAlgClosedCondition_60.coordEqValuationIdentity 𝒮 ((D b).restrictScalars ℤ) c' t' sumSubtypeAddSumSubtype hIdealEqBy_3 (.inl i)
    change (D b) (x i) / x i = 𝒮.valuationIdentity_9 c' t' sumSubtypeAddSumSubtype (Sum.elim (D b ∘ c') (D b ∘ t')) (.inl i) at h
    rw [← h, hD]
    split_ifs <;> simp [hx0 i]
  simp only [honeImpl, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_equiv e.symm _ (fun i' => if i' = i then v i' else 0) (fun b => by simp)]
  simp

end Arithmetic.Variants.Toolkit.ParameterDependence
