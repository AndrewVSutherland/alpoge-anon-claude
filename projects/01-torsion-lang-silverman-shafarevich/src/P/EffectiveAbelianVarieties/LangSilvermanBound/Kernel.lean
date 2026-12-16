import P.EffectiveAbelianVarieties.LangSilvermanBound.AvoidsCenters
import P.EffectiveAbelianVarieties.ThetaValueHeights.Subfield
import P.EffectiveAbelianVarieties.ThetaValueHeights.AlgebraMapEqZero
import P.EffectiveAbelianVarieties.EtaleCoordinates.AMemRange

namespace ExplicitAbelianVarieties.RelativeFormImpl

open ThetaCharacteristics.K ChartsAndUniformization Matrix GaloisIsCommMonObjOfIsProperOfTheory NumberField Height Module SubgroupRingAutMatrixActionData ThetaHeights Arithmetic.AbelianHeights.RelativeForm
open scoped Polynomial AlgebraicGeometry

namespace ThetaKernelTheory

section Kernel
variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : SubgroupRingAutMatrixActionData g k Γ)

def kernel (n : ℕ) : Subgroup Γ where
  carrier := {σ | ∀ y, n • y = 0 → X.action σ y = y}
  one_mem' y _ := by rw [map_one]; rfl
  mul_mem' {a b} ha hb y hy := by
    calc X.action (a * b) y = X.action a (X.action b y) := by rw [map_mul]; rfl
      _ = y := by rw [hb y hy, ha y hy]
  inv_mem' {a} ha y hy := by
    calc X.action a⁻¹ y = X.action a⁻¹ (X.action a y) := by rw [ha y hy]
      _ = X.action (a⁻¹ * a) y := by rw [map_mul]; rfl
      _ = y := by rw [inv_mul_cancel, map_one]; rfl

end Kernel

variable {K : snocLast} {e : AlgebraicNumbers →+* ℂ}

def isLocalRingIdentity (e : AlgebraicNumbers →+* ℂ) (H : Subgroup (GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K))) : snocLast where
  carrier := {x | ∀ σ ∈ H, σ.1 (e x) = e x}
  mul_mem' {a b} ha hb σ hσ := by rw [map_mul, map_mul, ha σ hσ, hb σ hσ]
  one_mem' σ _ := by rw [map_one, map_one]
  add_mem' {a b} ha hb σ hσ := by rw [map_add, map_add, ha σ hσ, hb σ hσ]
  zero_mem' σ _ := by rw [map_zero, map_zero]
  algebraMap_mem' q σ _ := by rw [eq_ratCast (algebraMap ℚ AlgebraicNumbers) q, map_ratCast, map_ratCast]
  inv_mem' a ha σ hσ := by rw [map_inv₀, map_inv₀, ha σ hσ]

theorem submoduleMatrixIff_7 {S : Set AlgebraicNumbers} {σ : RingAut ℂ} : σ ∈ GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' S) ↔ ∀ x ∈ S, σ (e x) = e x :=
  Set.forall_mem_image

theorem distLeR {H : Subgroup (GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K))} {N : snocLast} (hKN : K ≤ N)
    (hN : ∀ σ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K), (∀ x ∈ N, σ.1 (e x) = e x) → σ ∈ H) {z : ℂ} (hz : ∀ σ ∈ H, σ.1 z = z) :
    ∃ x ∈ N, e x = z := by
  obtain ⟨n, hn⟩ := aMemRange 1 (N.toSubfield.map e) (x := z) fun σ hσ => by
    have hσ' : ∀ x ∈ N, σ (e x) = e x := fun x hx => hσ _ (Subfield.mem_map.2 ⟨x, hx, rfl⟩)
    exact hz ⟨σ, submoduleMatrixIff_7.2 fun x hx => hσ' x (hKN hx)⟩ (hN _ hσ')
  rw [one_pow, pow_one] at hn
  obtain ⟨x, hx, rfl⟩ := Subfield.mem_map.1 hn
  exact ⟨x, hx, rfl⟩

theorem powerSeriesIdentity_2 (N : snocLast) [Normal ℚ N] (σ : RingAut ℂ) : ∃ s : N ≃ₐ[ℚ] N, ∀ x : N, σ (e x) = e (s x) := by
  let : Algebra N ℂ := (e.comp (algebraMap N AlgebraicNumbers)).toAlgebra
  have : IsScalarTower ℚ N ℂ := IsScalarTower.of_algebraMap_eq fun q => by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, eq_ratCast (algebraMap ℚ ℂ), eq_ratCast (algebraMap ℚ N),
      map_ratCast, map_ratCast]
  let ϕ : AlgebraicNumbers →ₐ[ℚ] ℂ := ((σ : ℂ →+* ℂ).comp e).toRatAlgHom
  exact ⟨ϕ.restrictNormal' N, fun x => (ϕ.restrictNormal_commutes N x).symm⟩

theorem hMembership_4 {H : Subgroup (GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K))} {N : snocLast} [Normal ℚ N] [FiniteDimensional ℚ N]
    (hN : ∀ τ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K), (∀ x ∈ N, τ.1 (e x) = e x) → τ ∈ H) {σ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K)}
    (hσ : ∀ x ∈ isLocalRingIdentity e H, σ.1 (e x) = e x) : σ ∈ H := by
  let CoeffWeightedHomogeneousComponent : Subgroup (N ≃ₐ[ℚ] N) :=
    { carrier := {s | ∃ τ ∈ H, ∀ x : N, τ.1 (e x) = e (s x)}
      one_mem' := ⟨1, H.one_mem, fun _ => rfl⟩
      mul_mem' := by
        rintro s₁ s₂ ⟨τ₁, h₁, e₁⟩ ⟨τ₂, h₂, e₂⟩
        exact ⟨τ₁ * τ₂, H.mul_mem h₁ h₂, fun x => by
          change τ₁.1 (τ₂.1 (e x)) = e (s₁ (s₂ x))
          rw [e₂, e₁]⟩
      inv_mem' := by
        rintro s ⟨τ, h, hPowIdentity_20⟩
        refine ⟨τ⁻¹, H.inv_mem h, fun x => ?_⟩
        change τ.1.symm (e x) = e (s.symm x)
        rw [RingEquiv.symm_apply_eq, hPowIdentity_20, AlgEquiv.apply_symm_apply] }
  obtain ⟨s, hs⟩ := powerSeriesIdentity_2 (e := e) N σ.1
  have existsThreePosDvdRfl (x : N) (hx : x ∈ IntermediateField.fixedField CoeffWeightedHomogeneousComponent) : (x : AlgebraicNumbers) ∈ isLocalRingIdentity e H := fun τ hτ => by
    obtain ⟨t, ht⟩ := powerSeriesIdentity_2 (e := e) N τ.1
    rw [ht, (IntermediateField.mem_fixedField_iff _ _).1 hx t ⟨τ, hτ, ht⟩]
  have hsbImpl : s ∈ CoeffWeightedHomogeneousComponent := by
    rw [← IntermediateField.fixingSubgroup_fixedField CoeffWeightedHomogeneousComponent, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply Subtype.ext
    apply e.injective
    rw [← hs]
    exact hσ _ (existsThreePosDvdRfl x hx)
  obtain ⟨τ, hτ, hPowIdentity_20⟩ := hsbImpl
  have hρ : τ⁻¹ * σ ∈ H := hN _ fun x hx => by
    change τ.1.symm (σ.1 (e x)) = e x
    rw [RingEquiv.symm_apply_eq]
    exact (hs ⟨x, hx⟩).trans (hPowIdentity_20 ⟨x, hx⟩).symm
  simpa using H.mul_mem hτ hρ

theorem finrankBound_9 [NumberField K] {H : Subgroup (GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K))} (H₀ : H.index ≠ 0) (hKL : K ≤ isLocalRingIdentity e H)
    [FiniteDimensional ℚ (isLocalRingIdentity e H)] : finrank ℚ (isLocalRingIdentity e H) ≤ finrank ℚ K * H.index := by
  have : Finite (GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K) ⧸ H) := Nat.finite_of_card_ne_zero H₀
  have : Countable (isLocalRingIdentity e H) := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  choose trivSqZeroExtToRingHom hMatrixZModEqAdd using fun φ : isLocalRingIdentity e H →ₐ[ℚ] ℂ => algebraicNumbersIdentity_3 (e.comp (algebraMap (isLocalRingIdentity e H) AlgebraicNumbers)) (φ : _ →+* ℂ)
  choose hKEquiv hRingHomIdentity_4 using fun ψ : K →ₐ[ℚ] ℂ => algebraicNumbersIdentity_3 (e.comp (algebraMap K AlgebraicNumbers)) (ψ : K →+* ℂ)
  let γ (φ : isLocalRingIdentity e H →ₐ[ℚ] ℂ) : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K) :=
    ⟨(hKEquiv (φ.comp (IntermediateField.inclusion hKL)))⁻¹ * trivSqZeroExtToRingHom φ, submoduleMatrixIff_7.2 fun x hx => by
      change (hKEquiv (φ.comp (IntermediateField.inclusion hKL))).symm (trivSqZeroExtToRingHom φ (e x)) = e x
      rw [RingEquiv.symm_apply_eq]
      exact (hMatrixZModEqAdd φ ⟨x, hKL hx⟩).trans (hRingHomIdentity_4 (φ.comp (IntermediateField.inclusion hKL)) ⟨x, hx⟩).symm⟩
  have inj : Function.Injective fun φ : isLocalRingIdentity e H →ₐ[ℚ] ℂ =>
      (φ.comp (IntermediateField.inclusion hKL), (γ φ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K) ⧸ H)) := by
    intro φ φ' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    rw [QuotientGroup.eq] at h₂
    have e₁ : ((γ φ)⁻¹ * γ φ').1 = (trivSqZeroExtToRingHom φ)⁻¹ * trivSqZeroExtToRingHom φ' := by
      simp only [γ, Subgroup.coe_mul, Subgroup.coe_inv, h₁]
      group
    ext x
    have hx := x.2 _ h₂
    rw [e₁] at hx
    change (trivSqZeroExtToRingHom φ).symm (trivSqZeroExtToRingHom φ' (e x)) = e x at hx
    rw [RingEquiv.symm_apply_eq] at hx
    exact (hMatrixZModEqAdd φ x).symm.trans (hx.symm.trans (hMatrixZModEqAdd φ' x))
  have c := Nat.card_le_card_of_injective _ inj
  rwa [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := K →ₐ[ℚ] ℂ), AlgHom.card,
    AlgHom.card] at c


section Theta
variable {g M : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : SubgroupRingAutMatrixActionData g 1 Γ}

theorem powIdentity_455 (g₀ : g ≠ 0) (M₀ : M ≠ 0) {σ : Γ} (hσ : σ ∈ kernel X (2 * M ^ 4)) :
    σ.1 (ex (1 / M ^ 2)) = ex (1 / M ^ 2) := by
  have M₁ : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  let i : Fin g := ⟨0, Nat.pos_of_ne_zero g₀⟩
  let u : Fin g → ℚ := (M : ℚ)⁻¹ • Pi.single i 1
  have weierstrassPIdentity (m : ℕ) (c : ZmultiplesCarrier (Fin g)) (h : m • c ∈ submoduleInProof_19 (Fin g)) : m • c ∈ X.lattice := by
    simpa using X.exponent _ h
  have int (m : ℕ) (j : Fin g) : ∃ z : ℤ, m * (M : ℚ) * u j = z := by
    by_cases h : j = i
    · exact ⟨m, by simp [u, h, M₁]⟩
    · exact ⟨0, by simp [u, h]⟩
  have ha : M • ((u, 0) : ZmultiplesCarrier (Fin g)) ∈ X.lattice := weierstrassPIdentity _ _ (NatCastPosMemZmultiplesIffTheory.zModIff.2
    ⟨fun j => (int 1 j).imp fun z hz => by simpa using hz, fun _ => ⟨0, by simp⟩⟩)
  have hb : M • ((0, u) : ZmultiplesCarrier (Fin g)) ∈ X.lattice := weierstrassPIdentity _ _ (NatCastPosMemZmultiplesIffTheory.zModIff.2
    ⟨fun _ => ⟨0, by simp⟩, fun j => (int 1 j).imp fun z hz => by simpa using hz⟩)
  have mv (c : ZmultiplesCarrier (Fin g)) (hc : M ^ 3 • c ∈ submoduleInProof_19 (Fin g)) : MatrixAlgCondition (X.action σ) (2 * M) c c := by
    refine hσ _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    convert weierstrassPIdentity _ _ hc using 1
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    congr 1
    push_cast
    field_simp
  have hu (j : Fin g) : ∃ z : ℤ, ((M ^ 3 : ℕ) : ℚ) * u j = z := (int (M ^ 2) j).imp fun z hz => by
    rw [← hz]; push_cast; ring
  have p := pairingMonoEq (X := X) (σ := σ) M₀ ha hb
    (mv _ (NatCastPosMemZmultiplesIffTheory.zModIff.2 ⟨fun j => (hu j).imp fun z hz => by simpa using hz, fun _ => ⟨0, by simp⟩⟩))
    (mv _ (NatCastPosMemZmultiplesIffTheory.zModIff.2 ⟨fun _ => ⟨0, by simp⟩, fun j => (hu j).imp fun z hz => by simpa using hz⟩))
  have s : ((subIsSymm ((u, 0) : ZmultiplesCarrier (Fin g)) (0, u) : ℚ) : ℂ) = 1 / M ^ 2 := by
    simp [subIsSymm, u, i]
    ring
  rwa [s] at p

theorem intermediateFieldIdentity_63 (M₀ : M ≠ 0) (hM : Even M) {σ : Γ} (hσ : σ ∈ kernel X (2 * M ^ 4)) :
    ∃ μ : ℂ, ∀ b, σ.1 (intermediateFieldInProof_3 M X.Ω b) = μ * intermediateFieldInProof_3 M X.Ω b := by
  obtain ⟨d, -, hd⟩ := dNeLattice (X := X) (σ := σ) M₀ hM fun y hy => hσ y (by
    rwa [show 2 * (M ^ 2 * 1 ^ 2) ^ 2 = 2 * M ^ 4 by ring] at hy)
  refine ⟨d, fun b => ?_⟩
  obtain ⟨n, -, hn⟩ := hd _ (EvenValuationIdentityCondition.latticeInProof_10 M₀ b) 0
  have h := hn 0 (by simp [MatrixAlgCondition])
  have e₀ : isOfFinOrderEqValuationIdentity X.Ω M (natDegreeEqEval b) (existsEncArr 0) = intermediateFieldInProof_3 M X.Ω b := by
    rw [← EvenValuationIdentityCondition.valuationIdentityIdentity_50 (X := X)]
    simp [valuationIdentity_18, existsEncArr, valuationIdentityEqIntermediate X.pNeEval, algebraicIndependentEqZero, intermediateFieldInProof_3, ← Pi.zero_def, Prod.mk_zero_zero, symEqZero, SpanBoundArithmeticActionCondition.oneIdentity]
  rw [← e₀]
  simpa using h

theorem mulSmulSmulZero (hM : 4 ∣ M) {σ : Γ} (hσ : σ ∈ kernel X (2 * M ^ 4)) : X.DifferentiableOnIccCondition σ (valuationIdentity_18 4 X.Ω) := by
  obtain ⟨m, rfl⟩ := hM
  obtain ⟨d, d₀, hd⟩ := dNeLattice (X := X) (σ := σ) (r := 4) (by norm_num) ⟨2, rfl⟩
    fun y hy => hσ y (by rw [show 2 * (4 * m) ^ 4 = m ^ 4 * (2 * (4 ^ 2 * 1 ^ 2) ^ 2) by ring, mul_smul, hy, smul_zero])
  exact ⟨d, d₀, fun b => by rw [EvenValuationIdentityCondition.valuationIdentityIdentity_50 (X := X)]; exact hd _ (EvenValuationIdentityCondition.latticeInProof_10 (by norm_num) b)⟩

end Theta

end ThetaKernelTheory

open ThetaKernelTheory in
theorem intermediateFieldInProof_31 : NumberFieldAlgebraicNumbersCondition_13 := by
  intro K _ e G M W G₀ M₀ hM hW
  set H := kernel W (2 * M ^ 4)
  obtain ⟨H₁, hAction, hAction_2, hAction_3⟩ := EvenValuationIdentityCondition.actionEqY W (n := 2 * M ^ 4) (by positivity)
  have le₁ : H₁ ≤ H := fun σ hσ => hAction_3 σ hσ
  have H₀ : H.index ≠ 0 := ne_zero_of_dvd_ne_zero hAction (Subgroup.index_dvd_of_le le₁)
  have bound : H.index ≤ factorialInProof_15 G 1 M := by
    refine (Nat.le_of_dvd (Nat.pos_of_ne_zero hAction) (Subgroup.index_dvd_of_le le₁)).trans (hAction_2.trans_eq ?_)
    unfold factorialInProof_15
    congr 3
    ring
  obtain ⟨Z, hZImpl⟩ := hW (2 * M ^ 4) (by positivity)
  let F : snocLast := K ⊔ IntermediateField.adjoin ℚ (Z : Set AlgebraicNumbers)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Z : Set AlgebraicNumbers)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_sup _ _
  let N : snocLast := IntermediateField.normalClosure ℚ F AlgebraicNumbers
  have submoduleTrace : F ≤ N := IntermediateField.le_normalClosure F
  have IntegralBoundCenCondition : K ≤ N := le_sup_left.trans submoduleTrace
  have hN (σ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K)) (hσ : ∀ x ∈ N, σ.1 (e x) = e x) : σ ∈ H :=
    hZImpl σ fun z hz => hσ z (submoduleTrace (le_sup_right (a := K) (IntermediateField.subset_adjoin ℚ _ hz)))
  set L := isLocalRingIdentity e H
  have hPowBound_18 : K ≤ L := fun x hx σ _ => submoduleMatrixIff_7.1 σ.2 x hx
  have IsRegularDetCondition : L ≤ N := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := distLeR IntegralBoundCenCondition hN (z := e x) hx
    exact e.injective hyx ▸ hy
  have : FiniteDimensional ℚ L :=
    FiniteDimensional.of_injective (IntermediateField.inclusion IsRegularDetCondition).toLinearMap (IntermediateField.inclusion IsRegularDetCondition).injective
  have : NumberField L := {}
  have algebraMapIdentity_40 {z : ℂ} (hz : ∀ σ ∈ H, σ.1 z = z) : z ∈ (e.comp (algebraMap L AlgebraicNumbers)).range := by
    obtain ⟨x, -, rfl⟩ := distLeR IntegralBoundCenCondition hN hz
    exact ⟨⟨x, hz⟩, rfl⟩
  obtain ⟨ζ, hζ⟩ := algebraMapIdentity_40 fun σ hσ => powIdentity_455 G₀ M₀ hσ
  have hM₂ : Even M := even_iff_two_dvd.2 ((by norm_num : (2 : ℕ) ∣ 4).trans hM)
  obtain ⟨y, hy⟩ := DepMatrixCondition.existsOneNeZeroNotForall (H.map (GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K)).subtype) (e.comp (algebraMap L AlgebraicNumbers))
    (fun z hz => algebraMapIdentity_40 fun σ hσ => hz _ (Subgroup.mem_map_of_mem _ hσ)) (intermediateFieldInProof_3 M W.Ω) fun σ hσ => by
      obtain ⟨τ, hτ, rfl⟩ := Subgroup.mem_map.1 hσ
      exact intermediateFieldIdentity_63 M₀ hM₂ hτ
  refine ⟨L, ‹_›, ⟨W.Ω, e.comp (algebraMap L AlgebraicNumbers), y, W.pNeEval, ⟨ζ, hζ⟩, hy⟩, hPowBound_18,
    (finrankBound_9 H₀ hPowBound_18).trans (Nat.mul_le_mul_left _ bound), rfl, rfl, fun σ => ⟨fun hσ => ?_, fun hσ => ?_⟩⟩
  · exact mulSmulSmulZero hM (hMembership_4 hN (submoduleMatrixIff_7.1 hσ))
  · exact submoduleMatrixIff_7.2 fun x hx => hx σ hσ


end ExplicitAbelianVarieties.RelativeFormImpl
