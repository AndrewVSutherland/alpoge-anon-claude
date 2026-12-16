import Mathlib
import P.SpecialClosureComplexity.AdicRootDecompositions.RelativeInequalityAt

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix PureShimura.L LieModule LieAlgebra

section SchemeSetting
variable {n : ℕ} (L : LieLattice n)

def FderivIdentityFiniteDimensional_2 (_L : LieLattice n) : Type := Fin n → ℂ
instance FderivIdentityFiniteDimensional_2.instAddCommGroupInProof : AddCommGroup (FderivIdentityFiniteDimensional_2 L) := inferInstanceAs (AddCommGroup (Fin n → ℂ))
instance FderivIdentityFiniteDimensional_2.isIntegralIdeal : Module ℂ (FderivIdentityFiniteDimensional_2 L) := inferInstanceAs (Module ℂ (Fin n → ℂ))
instance FderivIdentityFiniteDimensional_2.fderivIdentity_3 : FiniteDimensional ℂ (FderivIdentityFiniteDimensional_2 L) := inferInstanceAs (FiniteDimensional ℂ (Fin n → ℂ))
def FderivIdentityFiniteDimensional_2.v : FderivIdentityFiniteDimensional_2 L ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.refl ℂ (Fin n → ℂ)
instance FderivIdentityFiniteDimensional_2.mulMemToSubmodule : LieRing (FderivIdentityFiniteDimensional_2 L) :=
  { FderivIdentityFiniteDimensional_2.instAddCommGroupInProof L with
    bracket := fun x y => (FderivIdentityFiniteDimensional_2.v L).symm (ad L ℂ (FderivIdentityFiniteDimensional_2.v L x) *ᵥ FderivIdentityFiniteDimensional_2.v L y)
    add_lie := fun x y z => by
      apply (FderivIdentityFiniteDimensional_2.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply, addIdentity_2, add_mulVec]
    lie_add := fun x y z => by
      apply (FderivIdentityFiniteDimensional_2.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply, mulVec_add]
    lie_self := fun x => by
      apply (FderivIdentityFiniteDimensional_2.v L).injective
      simp only [map_zero, valueEqZero_5]
    leibniz_lie := fun x y z => by
      apply (FderivIdentityFiniteDimensional_2.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply]
      exact arithmeticEqMvPolynomial (L := L) _ _ _ }
instance FderivIdentityFiniteDimensional_2.la : LieAlgebra ℂ (FderivIdentityFiniteDimensional_2 L) :=
  { FderivIdentityFiniteDimensional_2.isIntegralIdeal L with
    lie_smul := fun c x y => by
      apply (FderivIdentityFiniteDimensional_2.v L).injective
      show FderivIdentityFiniteDimensional_2.v L ((FderivIdentityFiniteDimensional_2.v L).symm (ad L ℂ (FderivIdentityFiniteDimensional_2.v L x) *ᵥ FderivIdentityFiniteDimensional_2.v L (c • y))) =
        FderivIdentityFiniteDimensional_2.v L (c • (FderivIdentityFiniteDimensional_2.v L).symm (ad L ℂ (FderivIdentityFiniteDimensional_2.v L x) *ᵥ FderivIdentityFiniteDimensional_2.v L y))
      simp only [map_smul, LinearEquiv.apply_symm_apply, mulVec_smul] }

theorem FderivIdentityFiniteDimensional_2.colIdentity (x y : FderivIdentityFiniteDimensional_2 L) : FderivIdentityFiniteDimensional_2.v L ⁅x, y⁆ = ad L ℂ (FderivIdentityFiniteDimensional_2.v L x) *ᵥ FderivIdentityFiniteDimensional_2.v L y :=
  LinearEquiv.apply_symm_apply _ _

theorem FderivIdentityFiniteDimensional_2.lamNeZero_2 (x y : FderivIdentityFiniteDimensional_2 L) : killingForm ℂ (FderivIdentityFiniteDimensional_2 L) x y = FderivIdentityFiniteDimensional_2.v L x ⬝ᵥ isKillingDistinct L ℂ *ᵥ FderivIdentityFiniteDimensional_2.v L y := by
  rw [killingForm_apply_apply, traceIdentity]
  have h : (LieAlgebra.ad ℂ (FderivIdentityFiniteDimensional_2 L) x ∘ₗ LieAlgebra.ad ℂ (FderivIdentityFiniteDimensional_2 L) y) =
      (FderivIdentityFiniteDimensional_2.v L).symm.conj (Matrix.toLin' (ad L ℂ (FderivIdentityFiniteDimensional_2.v L x) * ad L ℂ (FderivIdentityFiniteDimensional_2.v L y))) := by
    apply LinearMap.ext; intro w
    apply (FderivIdentityFiniteDimensional_2.v L).injective
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearEquiv.symm_symm, Matrix.toLin'_apply, FderivIdentityFiniteDimensional_2.colIdentity, mulVec_mulVec]
  rw [h, LinearMap.trace_conj', Matrix.trace_toLin'_eq]

theorem FderivIdentityFiniteDimensional_2.lieAlgebraIsKilling_5 (hk : (isKillingDistinct L ℂ).det ≠ 0) : LieAlgebra.IsKilling ℂ (FderivIdentityFiniteDimensional_2 L) := by
  refine ⟨?_⟩
  ext x
  rw [LieIdeal.mem_killingCompl]
  constructor
  · intro h
    have h1 : isKillingDistinct L ℂ *ᵥ FderivIdentityFiniteDimensional_2.v L x = 0 := by
      funext i
      have := h ((FderivIdentityFiniteDimensional_2.v L).symm (Pi.single i 1)) (LieSubmodule.mem_top _)
      rw [FderivIdentityFiniteDimensional_2.lamNeZero_2, LinearEquiv.apply_symm_apply] at this
      simpa [dotProduct, Pi.single_apply] using this
    have hu : IsUnit (isKillingDistinct L ℂ).det := isUnit_iff_ne_zero.2 hk
    have : FderivIdentityFiniteDimensional_2.v L x = 0 := by
      have e : (isKillingDistinct L ℂ)⁻¹ *ᵥ (isKillingDistinct L ℂ *ᵥ FderivIdentityFiniteDimensional_2.v L x) = FderivIdentityFiniteDimensional_2.v L x := by
        rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
      rw [← e, h1, mulVec_zero]
    refine (LieSubmodule.mem_bot x).2 ?_
    exact (FderivIdentityFiniteDimensional_2.v L).injective (this.trans (map_zero _).symm)
  · intro h y _
    rw [(LieSubmodule.mem_bot x).1 h, map_zero]

end SchemeSetting

section Decomp
variable {n : ℕ} (L : LieLattice n)

structure SubmoduleCenResData (T : Submodule ℂ (Fin n → ℂ)) (m : ℕ) (z : Fin m → Fin n → ℂ) (α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ) : Prop where
  differentiableOnIdentity : ∀ s ∈ T, ∀ s' ∈ T, ad L ℂ s *ᵥ s' = 0
  cenImpl : ∀ y, (∀ s ∈ T, ad L ℂ s *ᵥ y = 0) → y ∈ T
  mulEqDiagonal_2 : ∀ s ∈ T, ∀ i, ad L ℂ s *ᵥ z i = α i s • z i
  aevalEqSpan : ∀ y, ∃ c : Fin m → ℂ, y - ∑ i, c i • z i ∈ T
  ind : ∀ c : Fin m → ℂ, ∑ i, c i • z i ∈ T → c = 0

variable {L} {T : Submodule ℂ (Fin n → ℂ)} {m : ℕ} {z : Fin m → Fin n → ℂ} {α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ}

theorem CardMonoCondition.finsuppIdentity_7 (i : Fin m) (a : ℂ) (w : Fin m → Fin n → ℂ) :
    ∑ k, (Pi.single i a : Fin m → ℂ) k • w k = a • w i := by
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  simp

theorem SubmoduleCenResData.valuationLtOne_2 (hd : SubmoduleCenResData L T m z α) (i : Fin m) (a : ℂ) (h : a • z i ∈ T) : a = 0 := by
  have := congrFun (hd.ind (Pi.single i a) (by rwa [CardMonoCondition.finsuppIdentity_7])) i
  simpa using this

theorem SubmoduleCenResData.algebraicIndependentElim_2 (hd : SubmoduleCenResData L T m z α) {i j : Fin m} (hij : i ≠ j) (a b : ℂ) (h : a • z i + b • z j ∈ T) :
    a = 0 ∧ b = 0 := by
  have e := hd.ind (Pi.single i a + Pi.single j b) (by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, CardMonoCondition.finsuppIdentity_7]; exact h)
  have e1 := congrFun e i
  have e2 := congrFun e j
  simp [hij, Ne.symm hij] at e1 e2
  exact ⟨e1, e2⟩

theorem SubmoduleCenResData.valueNeZero_12 (hd : SubmoduleCenResData L T m z α) (i : Fin m) : z i ≠ 0 := by
  intro h0
  have := hd.valuationLtOne_2 i 1 (by rw [one_smul, h0]; exact T.zero_mem)
  exact one_ne_zero this

theorem SubmoduleCenResData.nz (hd : SubmoduleCenResData L T m z α) (i : Fin m) : ∃ s ∈ T, α i s ≠ 0 := by
  by_contra hc
  push Not at hc
  have hz : z i ∈ T := hd.cenImpl _ fun s hs => by rw [hd.mulEqDiagonal_2 s hs i, hc s hs, zero_smul]
  exact one_ne_zero (hd.valuationLtOne_2 i 1 (by rwa [one_smul]))

def lieSubalgebra_7 (differentiableOnIdentity : ∀ s ∈ T, ∀ s' ∈ T, ad L ℂ s *ᵥ s' = 0) : LieSubalgebra ℂ (FderivIdentityFiniteDimensional_2 L) :=
  { T.comap (FderivIdentityFiniteDimensional_2.v L).toLinearMap with
    lie_mem' := fun {a b} ha hb => by
      show FderivIdentityFiniteDimensional_2.v L ⁅a, b⁆ ∈ T
      rw [FderivIdentityFiniteDimensional_2.colIdentity, differentiableOnIdentity (FderivIdentityFiniteDimensional_2.v L a) ha (FderivIdentityFiniteDimensional_2.v L b) hb]; exact T.zero_mem }

theorem lieSubalgebra_7.zModIff (differentiableOnIdentity : ∀ s ∈ T, ∀ s' ∈ T, ad L ℂ s *ᵥ s' = 0) (a : FderivIdentityFiniteDimensional_2 L) :
    a ∈ lieSubalgebra_7 (L := L) differentiableOnIdentity ↔ FderivIdentityFiniteDimensional_2.v L a ∈ T := Iff.rfl

instance lieSubalgebra_7.instIsLieAbelianLieSubalgebra_2 (differentiableOnIdentity : ∀ s ∈ T, ∀ s' ∈ T, ad L ℂ s *ᵥ s' = 0) : IsLieAbelian (lieSubalgebra_7 (L := L) differentiableOnIdentity) :=
  ⟨fun a b => by
    apply Subtype.ext
    apply (FderivIdentityFiniteDimensional_2.v L).injective
    rw [LieSubalgebra.coe_bracket, FderivIdentityFiniteDimensional_2.colIdentity, differentiableOnIdentity (FderivIdentityFiniteDimensional_2.v L a) a.2 (FderivIdentityFiniteDimensional_2.v L b) b.2]
    simp⟩

theorem SubmoduleCenResData.isCartanSubalgebraInProof (hd : SubmoduleCenResData L T m z α) : (lieSubalgebra_7 hd.differentiableOnIdentity).IsCartanSubalgebra := by
  refine ⟨inferInstance, le_antisymm ?_ (LieSubalgebra.le_normalizer _)⟩
  intro x hx
  rw [LieSubalgebra.mem_normalizer_iff] at hx
  obtain ⟨c, hc⟩ := hd.aevalEqSpan (FderivIdentityFiniteDimensional_2.v L x)
  have key : ∀ i, ∀ s ∈ T, c i * α i s = 0 := by
    intro i s hs
    have h1 := hx ((FderivIdentityFiniteDimensional_2.v L).symm s) (by rw [lieSubalgebra_7.zModIff, LinearEquiv.apply_symm_apply]; exact hs)
    rw [lieSubalgebra_7.zModIff, FderivIdentityFiniteDimensional_2.colIdentity, LinearEquiv.apply_symm_apply, mulVecDotProductEq] at h1
    have h2 : ad L ℂ s *ᵥ FderivIdentityFiniteDimensional_2.v L x ∈ T := by simpa using T.neg_mem h1
    have h3 : ad L ℂ s *ᵥ FderivIdentityFiniteDimensional_2.v L x = ∑ i, (c i * α i s) • z i := by
      have : FderivIdentityFiniteDimensional_2.v L x = (FderivIdentityFiniteDimensional_2.v L x - ∑ i, c i • z i) + ∑ i, c i • z i := by abel
      rw [this, mulVec_add, hd.differentiableOnIdentity _ hs _ hc, zero_add, mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mulVec_smul, hd.mulEqDiagonal_2 s hs i, smul_smul]
    rw [h3] at h2
    exact congrFun (hd.ind _ h2) i
  have c0 : c = 0 := by
    funext i
    obtain ⟨s, hs, hNeInProof⟩ := hd.nz i
    exact (mul_eq_zero.1 (key i s hs)).resolve_right hNeInProof
  rw [lieSubalgebra_7.zModIff]
  simpa [c0] using hc

theorem SubmoduleCenResData.zModIff (hd : SubmoduleCenResData L T m z α) (χ : lieSubalgebra_7 hd.differentiableOnIdentity → ℂ) (i : Fin m) (hχ : ∀ h, χ h = α i (FderivIdentityFiniteDimensional_2.v L h)) :
    (FderivIdentityFiniteDimensional_2.v L).symm (z i) ∈ genWeightSpace (FderivIdentityFiniteDimensional_2 L) χ := by
  rw [mem_genWeightSpace]
  intro h
  refine ⟨1, ?_⟩
  rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply, LinearMap.smul_apply, Module.End.one_apply, hχ]
  apply (FderivIdentityFiniteDimensional_2.v L).injective
  rw [map_sub, map_smul, LieSubalgebra.coe_bracket_of_module, FderivIdentityFiniteDimensional_2.colIdentity, LinearEquiv.apply_symm_apply, map_zero,
    hd.mulEqDiagonal_2 (FderivIdentityFiniteDimensional_2.v L h) h.2 i, sub_self]

def SubmoduleCenResData.valuationInProof_2 (hd : SubmoduleCenResData L T m z α) (i : Fin m) : Weight ℂ (lieSubalgebra_7 hd.differentiableOnIdentity) (FderivIdentityFiniteDimensional_2 L) where
  toFun h := α i (FderivIdentityFiniteDimensional_2.v L h)
  genWeightSpace_ne_bot' := by
    intro h0
    have h1 := hd.zModIff _ i fun _ => rfl
    rw [h0, LieSubmodule.mem_bot] at h1
    apply hd.valueNeZero_12 i
    simpa using congrArg (FderivIdentityFiniteDimensional_2.v L) h1

theorem SubmoduleCenResData.valuationIdentity_189 (hd : SubmoduleCenResData L T m z α) (i : Fin m) (h : lieSubalgebra_7 hd.differentiableOnIdentity) : hd.valuationInProof_2 i h = α i (FderivIdentityFiniteDimensional_2.v L h) := rfl

theorem SubmoduleCenResData.valuationIsNonZero (hd : SubmoduleCenResData L T m z α) (i : Fin m) : (hd.valuationInProof_2 i).IsNonZero := by
  intro h0
  obtain ⟨s, hs, hNeInProof⟩ := hd.nz i
  have := congrFun h0 ⟨(FderivIdentityFiniteDimensional_2.v L).symm s, by rw [lieSubalgebra_7.zModIff, LinearEquiv.apply_symm_apply]; exact hs⟩
  apply hNeInProof
  simpa [SubmoduleCenResData.valuationIdentity_189] using this

end Decomp

section Roots
open LieAlgebra.IsKilling

theorem CardMonoCondition.chainLengthLeFinrank {K submoduleInProof_23 : Type} [Field K] [CharZero K] [LieRing submoduleInProof_23] [LieAlgebra K submoduleInProof_23] [LieAlgebra.IsKilling K submoduleInProof_23]
    [FiniteDimensional K submoduleInProof_23] {H : LieSubalgebra K submoduleInProof_23} [H.IsCartanSubalgebra] [IsTriangularizable K H submoduleInProof_23]
    (α β : Weight K H submoduleInProof_23) (hα : α.IsNonZero) : chainLength α β + 1 ≤ Module.finrank K submoduleInProof_23 := by
  classical
  let f : Finset.Icc (-(chainBotCoeff α β : ℤ)) (chainTopCoeff α β) → (H → K) := fun k => (k : ℤ) • (α : H → K) + β
  have hf : Function.Injective f := by
    intro a b hab
    obtain ⟨h, hh⟩ : ∃ h, α h ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hα (funext hc)
    have := congrFun hab h
    simp only [f, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, add_left_inj] at this
    have e : ((a : ℤ) : K) = (b : ℤ) := mul_right_cancel₀ hh this
    exact Subtype.ext (by exact_mod_cast e)
  have hind : iSupIndep fun k => ((genWeightSpace submoduleInProof_23 (f k) : LieSubmodule K H submoduleInProof_23) : Submodule K submoduleInProof_23) :=
    (LieSubmodule.iSupIndep_toSubmodule.2 (iSupIndep_genWeightSpace (R := K) (L := H) (M := submoduleInProof_23))).comp hf
  have hNeInProof : ∀ k, ((genWeightSpace submoduleInProof_23 (f k) : LieSubmodule K H submoduleInProof_23) : Submodule K submoduleInProof_23) ≠ ⊥ := by
    intro k
    have hk := Finset.mem_Icc.1 k.2
    have := (rootSpace_zsmul_add_ne_bot_iff α β hα k).2 ⟨hk.2, by omega⟩
    rwa [ne_eq, ← LieSubmodule.toSubmodule_eq_bot] at this
  have h1 := hind.subtype_ne_bot_le_finrank
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hNeInProof), Fintype.card_coe, Int.card_Icc] at h1
  rw [← chainTopCoeff_add_chainBotCoeff]
  omega

variable {n : ℕ} {L : LieLattice n} {T : Submodule ℂ (Fin n → ℂ)} {m : ℕ} {z : Fin m → Fin n → ℂ}
  {α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ}

theorem SubmoduleCenResData.inj (hd : SubmoduleCenResData L T m z α) (hk : (isKillingDistinct L ℂ).det ≠ 0) (i j : Fin m) (h : ∀ s ∈ T, α i s = α j s) :
    i = j := by
  haveI := FderivIdentityFiniteDimensional_2.lieAlgebraIsKilling_5 L hk
  haveI := hd.isCartanSubalgebraInProof
  by_contra hij
  have h1 := finrank_rootSpace_eq_one (hd.valuationInProof_2 i) (hd.valuationIsNonZero i)
  have hi : (FderivIdentityFiniteDimensional_2.v L).symm (z i) ∈ rootSpace (lieSubalgebra_7 hd.differentiableOnIdentity) (hd.valuationInProof_2 i) := hd.zModIff _ i fun _ => rfl
  have hj : (FderivIdentityFiniteDimensional_2.v L).symm (z j) ∈ rootSpace (lieSubalgebra_7 hd.differentiableOnIdentity) (hd.valuationInProof_2 i) :=
    hd.zModIff _ j fun x => by rw [SubmoduleCenResData.valuationIdentity_189]; exact h _ x.2
  have hi0Impl : (⟨_, hi⟩ : rootSpace (lieSubalgebra_7 hd.differentiableOnIdentity) (hd.valuationInProof_2 i)) ≠ 0 := by
    intro h0
    apply hd.valueNeZero_12 i
    have := congrArg (fun x : rootSpace (lieSubalgebra_7 hd.differentiableOnIdentity) (hd.valuationInProof_2 i) => FderivIdentityFiniteDimensional_2.v L (x : FderivIdentityFiniteDimensional_2 L)) h0
    simpa using this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hi0Impl).1 h1 ⟨_, hj⟩
  have e := congrArg (fun x : rootSpace (lieSubalgebra_7 hd.differentiableOnIdentity) (hd.valuationInProof_2 i) => FderivIdentityFiniteDimensional_2.v L (x : FderivIdentityFiniteDimensional_2 L)) hc
  simp only [LieSubmodule.coe_smul, map_smul, LinearEquiv.apply_symm_apply] at e
  have := hd.algebraicIndependentElim_2 hij c (-1) (by rw [e, neg_one_smul, add_neg_cancel]; exact T.zero_mem)
  exact one_ne_zero (neg_eq_zero.1 this.2)

theorem SubmoduleCenResData.mulMemToSubring (hd : SubmoduleCenResData L T m z α) (hk : (isKillingDistinct L ℂ).det ≠ 0) (i j : Fin m)
    (hneg : ∀ s ∈ T, α j s = -α i s) (hkf : z i ⬝ᵥ isKillingDistinct L ℂ *ᵥ z j ≠ 0) :
    α i (ad L ℂ (z i) *ᵥ z j) ≠ 0 ∧ ∀ k, ∃ a : ℤ, 2 * α k (ad L ℂ (z i) *ᵥ z j) = a * α i (ad L ℂ (z i) *ᵥ z j) ∧
      |a| ≤ n := by
  haveI := FderivIdentityFiniteDimensional_2.lieAlgebraIsKilling_5 L hk
  haveI := hd.isCartanSubalgebraInProof
  set H := lieSubalgebra_7 hd.differentiableOnIdentity
  have he : (FderivIdentityFiniteDimensional_2.v L).symm (z i) ∈ rootSpace H (hd.valuationInProof_2 i) := hd.zModIff _ i fun _ => rfl
  have hf : (FderivIdentityFiniteDimensional_2.v L).symm (z j) ∈ rootSpace H (-(hd.valuationInProof_2 i)) :=
    hd.zModIff _ j fun x => by rw [Pi.neg_apply, SubmoduleCenResData.valuationIdentity_189]; exact (hneg _ x.2).symm
  have hl := lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg he hf
  obtain ⟨t, ht⟩ : ∃ t : H, t = (cartanEquivDual H).symm (hd.valuationInProof_2 i) := ⟨_, rfl⟩
  rw [← ht] at hl
  have hc : ad L ℂ (z i) *ᵥ z j = (z i ⬝ᵥ isKillingDistinct L ℂ *ᵥ z j) • FderivIdentityFiniteDimensional_2.v L (t : FderivIdentityFiniteDimensional_2 L) := by
    have := congrArg (FderivIdentityFiniteDimensional_2.v L) hl
    rwa [FderivIdentityFiniteDimensional_2.colIdentity, map_smul, FderivIdentityFiniteDimensional_2.lamNeZero_2, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
  have hti : hd.valuationInProof_2 i t ≠ 0 := by rw [ht]; exact root_apply_cartanEquivDual_symm_ne_zero (hd.valuationIsNonZero i)
  have hvalImpl : ∀ k, α k (ad L ℂ (z i) *ᵥ z j) = (z i ⬝ᵥ isKillingDistinct L ℂ *ᵥ z j) * hd.valuationInProof_2 k t := by
    intro k; rw [hc, map_smul, smul_eq_mul, SubmoduleCenResData.valuationIdentity_189]
  refine ⟨by rw [hvalImpl]; exact mul_ne_zero hkf hti, fun k => ?_⟩
  refine ⟨(chainLength (hd.valuationInProof_2 i) (hd.valuationInProof_2 k) : ℤ) - 2 * chainTopCoeff (hd.valuationInProof_2 i) (hd.valuationInProof_2 k), ?_, ?_⟩
  · have hcoImpl := apply_coroot_eq_cast' (hd.valuationInProof_2 i) (hd.valuationInProof_2 k)
    have hAlgebraMapIdentity_28 : (hd.valuationInProof_2 k) (coroot (hd.valuationInProof_2 i)) = 2 * (hd.valuationInProof_2 i t)⁻¹ * hd.valuationInProof_2 k t := by
      have hcd : coroot (hd.valuationInProof_2 i) = 2 • ((hd.valuationInProof_2 i) t)⁻¹ • t := by rw [ht]; rfl
      have e1 : (hd.valuationInProof_2 k) (coroot (hd.valuationInProof_2 i)) = Weight.toLinear ℂ H (FderivIdentityFiniteDimensional_2 L) (hd.valuationInProof_2 k) (coroot (hd.valuationInProof_2 i)) := rfl
      have e2 : (hd.valuationInProof_2 k) t = Weight.toLinear ℂ H (FderivIdentityFiniteDimensional_2 L) (hd.valuationInProof_2 k) t := rfl
      rw [e1, e2, hcd, map_nsmul, map_smul, smul_eq_mul, nsmul_eq_mul]
      push_cast; ring
    rw [hvalImpl, hvalImpl, ← hcoImpl, hAlgebraMapIdentity_28]
    field_simp
  · have h1 := CardMonoCondition.chainLengthLeFinrank (hd.valuationInProof_2 i) (hd.valuationInProof_2 k) (hd.valuationIsNonZero i)
    have h2 := chainTopCoeff_le_chainLength (hd.valuationInProof_2 i) (hd.valuationInProof_2 k)
    have h3 : Module.finrank ℂ (FderivIdentityFiniteDimensional_2 L) = n := by
      show Module.finrank ℂ (Fin n → ℂ) = n
      simp
    rw [h3] at h1
    rw [abs_le]; constructor <;> omega

end Roots

section EndSubmoduleCondition
open Polynomial
variable {n : ℕ}

theorem CardMonoCondition.powIdentity_839 (Δ : FlipCondition n ℂ) {μ : ℂ} {v : Fin n → ℂ} (h : Δ *ᵥ v = μ • v) (k : ℕ) : (Δ ^ k) *ᵥ v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

theorem CardMonoCondition.aevalEqEval_81 (Δ : FlipCondition n ℂ) (p : ℂ[X]) {μ : ℂ} {v : Fin n → ℂ} (h : Δ *ᵥ v = μ • v) :
    aeval Δ p *ᵥ v = p.eval μ • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mulVec, hp, hq, eval_add, add_smul]
  | monomial k a =>
    rw [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mulVec,
      CardMonoCondition.powIdentity_839 Δ h, smul_smul]

def CardMonoCondition.inlGtInr (Δ : FlipCondition n ℂ) (S : Finset ℂ) (l : ℂ) : FlipCondition n ℂ := aeval Δ (Lagrange.basis S id l)

theorem CardMonoCondition.sumEqOne_8 (Δ : FlipCondition n ℂ) {S : Finset ℂ} (hS : S.Nonempty) : ∑ l ∈ S, CardMonoCondition.inlGtInr Δ S l = 1 := by
  simp only [CardMonoCondition.inlGtInr, ← map_sum]
  rw [Lagrange.sum_basis (Set.injOn_id _) hS, map_one]

theorem CardMonoCondition.mulEqZero_81 (Δ : FlipCondition n ℂ) {S : Finset ℂ} (hn : aeval Δ (Lagrange.nodal S id) = 0) {l : ℂ} (hl : l ∈ S) :
    (Δ - l • 1) * CardMonoCondition.inlGtInr Δ S l = 0 := by
  have e1 : Δ - l • 1 = aeval Δ (X - C l) := by
    rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  have e2 : (X - C l) * Lagrange.basis S id l = C (Lagrange.nodalWeight S id l) * Lagrange.nodal S id := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hl, Lagrange.nodal_eq_mul_nodal_erase hl]
    have hx : (X - C l : ℂ[X]) ≠ 0 := X_sub_C_ne_zero l
    simp only [id_eq]
    rw [mul_div_cancel_left₀ _ hx]
    ring
  rw [e1, CardMonoCondition.inlGtInr, ← map_mul, e2, map_mul, hn, mul_zero]

theorem CardMonoCondition.mulEqW (Δ : FlipCondition n ℂ) {S : Finset ℂ} {l μ : ℂ} (hl : l ∈ S) (hμ : μ ∈ S) {v : Fin n → ℂ}
    (h : Δ *ᵥ v = μ • v) : CardMonoCondition.inlGtInr Δ S l *ᵥ v = if μ = l then v else 0 := by
  rw [CardMonoCondition.inlGtInr, CardMonoCondition.aevalEqEval_81 Δ _ h]
  split_ifs with hm
  · subst hm
    have := Lagrange.eval_basis_self (s := S) (v := (id : ℂ → ℂ)) (Set.injOn_id _) hl
    simp only [id_eq] at this
    rw [this, one_smul]
  · have := Lagrange.eval_basis_of_ne (s := S) (v := id) (Ne.symm hm) hμ
    simp only [id] at this
    rw [this, zero_smul]

end EndSubmoduleCondition

section Delta
open Polynomial
variable {n : ℕ} (δ : FlipCondition n ℚ)

def CardMonoCondition.supportEqUpdate : FlipCondition n ℂ := δ.map (Rat.cast : ℚ → ℂ)
def CardMonoCondition.aevalIdentity_2 : Finset ℂ := ((minpoly ℚ δ).aroots ℂ).toFinset
def CardMonoCondition.E (l : ℂ) : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (CardMonoCondition.supportEqUpdate δ - l • 1).mulVecLin

theorem CardMonoCondition.stepIff {l : ℂ} {v : Fin n → ℂ} : v ∈ CardMonoCondition.E δ l ↔ CardMonoCondition.supportEqUpdate δ *ᵥ v = l • v := by
  rw [CardMonoCondition.E, LinearMap.mem_ker, Matrix.mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]

theorem CardMonoCondition.aevalCast_2 (p : ℚ[X]) : aeval (CardMonoCondition.supportEqUpdate δ) p = (aeval δ p).map (Rat.cast : ℚ → ℂ) := by
  have h := Polynomial.aeval_algHom_apply ((Algebra.ofId ℚ ℂ).mapMatrix (m := Fin n)) δ p
  have e : ∀ M : FlipCondition n ℚ, (Algebra.ofId ℚ ℂ).mapMatrix M = M.map (Rat.cast : ℚ → ℂ) := fun M => by
    ext i j; simp
  rw [e, e] at h
  exact h

theorem CardMonoCondition.int : IsIntegral ℚ δ := IsIntegral.of_finite ℚ δ

theorem CardMonoCondition.minpolyAlgebraMap_2 : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _

theorem CardMonoCondition.lagrangeEqMinpoly (hsep : (minpoly ℚ δ).Separable) :
    Lagrange.nodal (CardMonoCondition.aevalIdentity_2 δ) id = (minpoly ℚ δ).map (algebraMap ℚ ℂ) := by
  classical
  have hmonImpl := (minpoly.monic (CardMonoCondition.int δ)).map (algebraMap ℚ ℂ)
  have hcard := splits_iff_card_roots.1 (CardMonoCondition.minpolyAlgebraMap_2 δ)
  have hprodImpl := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonImpl hcard
  have hnd : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).roots.Nodup := nodup_roots hsep.map
  rw [Lagrange.nodal_eq, CardMonoCondition.aevalIdentity_2, aroots_def, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnd.dedup]
  simpa using hprodImpl

theorem CardMonoCondition.aevalEqZero_127 (hsep : (minpoly ℚ δ).Separable) : aeval (CardMonoCondition.supportEqUpdate δ) (Lagrange.nodal (CardMonoCondition.aevalIdentity_2 δ) id) = 0 := by
  rw [CardMonoCondition.lagrangeEqMinpoly δ hsep, aeval_map_algebraMap, CardMonoCondition.aevalCast_2, minpoly.aeval]
  ext i j; simp

theorem CardMonoCondition.aevalIdentityIffValuationBound {l : ℂ} : l ∈ CardMonoCondition.aevalIdentity_2 δ ↔ aeval l (minpoly ℚ δ) = 0 := by
  rw [CardMonoCondition.aevalIdentity_2, Multiset.mem_toFinset, mem_aroots]
  exact ⟨fun h => h.2, fun h => ⟨(minpoly.ne_zero (CardMonoCondition.int δ)), h⟩⟩

theorem CardMonoCondition.aevalIdentityEqMinpoly (hsep : (minpoly ℚ δ).Separable) : (CardMonoCondition.aevalIdentity_2 δ).card = (minpoly ℚ δ).natDegree := by
  classical
  rw [CardMonoCondition.aevalIdentity_2, aroots_def, Multiset.toFinset_card_of_nodup (nodup_roots hsep.map),
    splits_iff_card_roots.1 (CardMonoCondition.minpolyAlgebraMap_2 δ), natDegree_map]

theorem CardMonoCondition.aevalIdentityNeZero_3 (hsep : (minpoly ℚ δ).Separable) (hn : 0 < n) : (CardMonoCondition.aevalIdentity_2 δ).Nonempty := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [← Finset.card_pos, CardMonoCondition.aevalIdentityEqMinpoly δ hsep]
  exact minpoly.natDegree_pos (CardMonoCondition.int δ)

theorem CardMonoCondition.existsAevalCharpoly {l : ℂ} (hl : l ∈ CardMonoCondition.aevalIdentity_2 δ) : ∃ v ≠ 0, CardMonoCondition.supportEqUpdate δ *ᵥ v = l • v := by
  have h1 : aeval l δ.charpoly = 0 := by
    obtain ⟨q, hq⟩ := Matrix.minpoly_dvd_charpoly δ
    rw [hq, map_mul, (CardMonoCondition.aevalIdentityIffValuationBound δ).1 hl, zero_mul]
  have h2 : (CardMonoCondition.supportEqUpdate δ).charpoly.eval l = 0 := by
    have e : CardMonoCondition.supportEqUpdate δ = δ.map (Rat.castHom ℂ) := rfl
    have e2 : (Rat.castHom ℂ) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    rw [e, Matrix.charpoly_map, eval_map, e2, ← aeval_def]
    exact h1
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at h2
  obtain ⟨v, hvImpl, h⟩ := h2
  refine ⟨v, hvImpl, ?_⟩
  rw [sub_mulVec, sub_eq_zero] at h
  rw [← h]
  simp [Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]

theorem CardMonoCondition.aevalIdentityMembership_5 (hsep : (minpoly ℚ δ).Separable) {l : ℂ} (hl : l ∈ CardMonoCondition.aevalIdentity_2 δ) (y : Fin n → ℂ) :
    CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) l *ᵥ y ∈ CardMonoCondition.E δ l := by
  have h := congrArg (· *ᵥ y) (CardMonoCondition.mulEqZero_81 (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalEqZero_127 δ hsep) hl)
  simp only [← mulVec_mulVec, zero_mulVec] at h
  rw [CardMonoCondition.E, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact h

theorem CardMonoCondition.aevalIdentityEqV {l : ℂ} (hl : l ∈ CardMonoCondition.aevalIdentity_2 δ) {v : Fin n → ℂ} (hvImpl : v ∈ CardMonoCondition.E δ l) :
    CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) l *ᵥ v = v := by
  rw [CardMonoCondition.mulEqW _ hl hl ((CardMonoCondition.stepIff δ).1 hvImpl), if_pos rfl]

theorem CardMonoCondition.aevalIdentityEqZero_17 {l μ : ℂ} (hl : l ∈ CardMonoCondition.aevalIdentity_2 δ) (hμ : μ ∈ CardMonoCondition.aevalIdentity_2 δ) (hNeInProof : μ ≠ l) {v : Fin n → ℂ}
    (hvImpl : v ∈ CardMonoCondition.E δ μ) : CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) l *ᵥ v = 0 := by
  rw [CardMonoCondition.mulEqW _ hl hμ ((CardMonoCondition.stepIff δ).1 hvImpl), if_neg hNeInProof]

theorem CardMonoCondition.aevalIdentityEqFinrank (hsep : (minpoly ℚ δ).Separable) {l : ℂ} (hl : l ∈ CardMonoCondition.aevalIdentity_2 δ) :
    (CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) l).trace = (Module.finrank ℂ (CardMonoCondition.E δ l) : ℂ) := by
  have hp : LinearMap.IsProj (CardMonoCondition.E δ l) (Matrix.toLin' (CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) l)) :=
    ⟨fun y => by rw [Matrix.toLin'_apply]; exact CardMonoCondition.aevalIdentityMembership_5 δ hsep hl y,
     fun v hvImpl => by rw [Matrix.toLin'_apply]; exact CardMonoCondition.aevalIdentityEqV δ hl hvImpl⟩
  rw [← Matrix.trace_toLin'_eq, hp.trace]

theorem CardMonoCondition.aevalIdentityEqN (hsep : (minpoly ℚ δ).Separable) (hn : 0 < n) :
    ∑ l ∈ CardMonoCondition.aevalIdentity_2 δ, Module.finrank ℂ (CardMonoCondition.E δ l) = n := by
  have h := congrArg Matrix.trace (CardMonoCondition.sumEqOne_8 (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentityNeZero_3 δ hsep hn))
  rw [Matrix.trace_sum, Matrix.trace_one, Fintype.card_fin] at h
  rw [Finset.sum_congr rfl fun l hl => CardMonoCondition.aevalIdentityEqFinrank δ hsep hl] at h
  exact_mod_cast h

end Delta

section EncArrTopEncData
variable {n : ℕ}

def CardMonoCondition.idealEqFinrank (x : Fin n → ℚ) : Fin n → ℂ := fun i => ((x i : ℝ) : ℂ)

theorem CardMonoCondition.resEq_4 (x : Fin n → ℚ) (i : Fin n) : CardMonoCondition.idealEqFinrank x i = (x i : ℂ) := by
  simp [CardMonoCondition.idealEqFinrank]

theorem CardMonoCondition.mulIdentity_861 (q : ℚ) (z : ℂ) : (q : ℂ) * z = q • z := by
  rw [Rat.smul_def]

theorem CardMonoCondition.vMemSubmodule_5 {ι : Type} [Fintype ι] (M : Matrix ι (Fin n) ℚ) (v : Fin n → ℂ) (h : M.map (Rat.cast : ℚ → ℂ) *ᵥ v = 0) :
    v ∈ Submodule.span ℂ (CardMonoCondition.idealEqFinrank '' {a | M *ᵥ a = 0}) := by
  classical
  let b := Module.Free.chooseBasis ℚ ℂ
  let F := Finset.univ.biUnion fun i => (b.repr (v i)).support
  let w : _ → Fin n → ℚ := fun k i => b.repr (v i) k
  have hw : ∀ k, M *ᵥ w k = 0 := by
    intro k; funext q
    have := congrArg (fun u => b.repr (u q) k) h
    simp only [Pi.zero_apply, map_zero, Finsupp.coe_zero, Matrix.mulVec, dotProduct, Matrix.map_apply,
      CardMonoCondition.mulIdentity_861, map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul] at this
    exact this
  have hvImpl : v = ∑ k ∈ F, b k • CardMonoCondition.idealEqFinrank (w k) := by
    funext i
    have e := b.linearCombination_repr (v i)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (b.repr (v i)) (s := F)
      (fun k hk => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hk⟩) _ (fun k _ => zero_smul ℚ (b k))] at e
    rw [Finset.sum_apply]
    conv_lhs => rw [← e]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, CardMonoCondition.resEq_4, mul_comm, CardMonoCondition.mulIdentity_861]
  rw [hvImpl]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨w k, hw k, rfl⟩)

theorem CardMonoCondition.linearIndependentGt_13 {r : ℕ} (u : Fin r → Fin n → ℚ) (hu : LinearIndependent ℚ u) :
    LinearIndependent ℂ fun k => CardMonoCondition.idealEqFinrank (u k) := by
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro g hg k
  rw [← Module.forall_dual_apply_eq_zero_iff ℚ (g k)]
  intro φ
  refine hu (fun k => φ (g k)) ?_ k
  funext i
  have := congrArg (fun u => φ (u i)) hg
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, CardMonoCondition.resEq_4, Pi.zero_apply, map_zero, map_sum] at this
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm (g k), CardMonoCondition.mulIdentity_861, map_smul, smul_eq_mul, mul_comm]

theorem CardMonoCondition.finrankSubmodule_4 (W : Submodule ℚ (Fin n → ℚ)) :
    Module.finrank ℚ W ≤ Module.finrank ℂ (Submodule.span ℂ (CardMonoCondition.idealEqFinrank '' (W : Set (Fin n → ℚ)))) := by
  let rootsInProof_2 := Module.finBasis ℚ W
  have hli := CardMonoCondition.linearIndependentGt_13 (fun k => (rootsInProof_2 k : Fin n → ℚ)) (rootsInProof_2.linearIndependent.map' W.subtype W.ker_subtype)
  have h1 := finrank_span_eq_card hli
  rw [Fintype.card_fin] at h1
  rw [← h1]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨k, rfl⟩
  exact ⟨_, (rootsInProof_2 k).2, rfl⟩

end EncArrTopEncData

section Setup
open Polynomial
variable {n : ℕ} (L : LieLattice n) (δ : FlipCondition n ℚ) (𝔱 : Submodule ℚ (Fin n → ℚ))

structure CardMonoCondition.mvPolynomialInProof_2 : Prop where
  hk : (isKillingDistinct L ℚ).det ≠ 0
  hδ : ∀ x, δ * ad L ℚ x = ad L ℚ (δ *ᵥ x) * δ
  hdetImpl : δ.det ≠ 0
  ht : ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a
  hc : (⨅ x ∈ 𝔱, LinearMap.ker (ad L ℚ x).mulVecLin) = 𝔱
  hsep : (minpoly ℚ δ).Separable
  hreg : n ≤ (minpoly ℚ δ).natDegree - 1 + Module.finrank ℚ 𝔱
  hn : 0 < n

variable {L δ 𝔱}

def CardMonoCondition.T (𝔱 : Submodule ℚ (Fin n → ℚ)) : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ (CardMonoCondition.idealEqFinrank '' (𝔱 : Set (Fin n → ℚ)))

theorem CardMonoCondition.pairEqFilterCondition (x : Fin n → ℚ) : CardMonoCondition.idealEqFinrank x = fun i => (x i : ℂ) := funext fun i => CardMonoCondition.resEq_4 x i

theorem CardMonoCondition.castInProof_80 (x : Fin n → ℚ) : ad L ℂ (CardMonoCondition.idealEqFinrank x) = (ad L ℚ x).map (Rat.cast : ℚ → ℂ) := by
  ext i j
  simp [ad, CardMonoCondition.resEq_4, Matrix.sum_apply]

theorem CardMonoCondition.castHomMapMulVecEq_2 (x : Fin n → ℚ) : CardMonoCondition.supportEqUpdate δ *ᵥ CardMonoCondition.idealEqFinrank x = CardMonoCondition.idealEqFinrank (δ *ᵥ x) := by
  rw [CardMonoCondition.pairEqFilterCondition, CardMonoCondition.pairEqFilterCondition]
  funext i
  have h := (Rat.castHom ℂ).map_mulVec δ x i
  simpa [CardMonoCondition.supportEqUpdate, Function.comp_def] using h.symm

theorem CardMonoCondition.mulIdentity_1391 (hs : CardMonoCondition.mvPolynomialInProof_2 L δ 𝔱) (v : Fin n → ℂ) : CardMonoCondition.supportEqUpdate δ * ad L ℂ v = ad L ℂ (CardMonoCondition.supportEqUpdate δ *ᵥ v) * CardMonoCondition.supportEqUpdate δ := by
  let f : (Fin n → ℂ) →ₗ[ℂ] FlipCondition n ℂ := (LinearMap.mulLeft ℂ (CardMonoCondition.supportEqUpdate δ)).comp (matrixInProof_14 L ℂ)
  let g : (Fin n → ℂ) →ₗ[ℂ] FlipCondition n ℂ := (LinearMap.mulRight ℂ (CardMonoCondition.supportEqUpdate δ)).comp ((matrixInProof_14 L ℂ).comp (Matrix.toLin' (CardMonoCondition.supportEqUpdate δ)))
  have hfg : f = g := by
    apply (Pi.basisFun ℂ (Fin n)).ext
    intro i
    have e : (Pi.basisFun ℂ (Fin n)) i = CardMonoCondition.idealEqFinrank (Pi.single i 1) := by
      funext j; simp only [Pi.basisFun_apply, CardMonoCondition.resEq_4, Pi.single_apply]; split_ifs <;> simp
    simp only [f, g, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Matrix.toLin'_apply,
      e, ← matrixIdentity_13, CardMonoCondition.castHomMapMulVecEq_2, CardMonoCondition.castInProof_80]
    have h := congrArg (fun M : FlipCondition n ℚ => M.map (Rat.castHom ℂ)) (hs.hδ (Pi.single i 1))
    rw [Matrix.map_mul, Matrix.map_mul] at h
    simp only [Rat.coe_castHom] at h
    exact h
  have := LinearMap.congr_fun hfg v
  simpa [f, g, ← matrixIdentity_13] using this

theorem CardMonoCondition.mulMembership_73 (hs : CardMonoCondition.mvPolynomialInProof_2 L δ 𝔱) {a b : ℂ} {u w : Fin n → ℂ} (hu : u ∈ CardMonoCondition.E δ a) (hw : w ∈ CardMonoCondition.E δ b) :
    ad L ℂ u *ᵥ w ∈ CardMonoCondition.E δ (a * b) := by
  rw [CardMonoCondition.stepIff] at *
  rw [mulVec_mulVec, CardMonoCondition.mulIdentity_1391 hs, ← mulVec_mulVec, hw, hu, matrixMapSmulEq, mulVec_smul, smul_mulVec, smul_smul, mul_comm]

theorem CardMonoCondition.maxBound (hs : CardMonoCondition.mvPolynomialInProof_2 L δ 𝔱) : CardMonoCondition.T 𝔱 ≤ CardMonoCondition.E δ 1 := by
  rw [CardMonoCondition.T, Submodule.span_le]
  rintro _ ⟨a, ha, rfl⟩
  rw [SetLike.mem_coe, CardMonoCondition.stepIff, CardMonoCondition.castHomMapMulVecEq_2, (hs.ht a).1 ha, one_smul]

theorem CardMonoCondition.ackBound_10 (hs : CardMonoCondition.mvPolynomialInProof_2 L δ 𝔱) : CardMonoCondition.E δ 1 ≤ CardMonoCondition.T 𝔱 := by
  intro v hvImpl
  rw [CardMonoCondition.stepIff, one_smul] at hvImpl
  have h : (δ - 1).map (Rat.cast : ℚ → ℂ) *ᵥ v = 0 := by
    have e : (δ - 1).map (Rat.cast : ℚ → ℂ) = CardMonoCondition.supportEqUpdate δ - 1 := by
      ext i j; simp [CardMonoCondition.supportEqUpdate, Matrix.one_apply]; split_ifs <;> simp
    rw [e, sub_mulVec, hvImpl, one_mulVec, sub_self]
  have := CardMonoCondition.vMemSubmodule_5 (δ - 1) v h
  have e2 : {a | (δ - 1) *ᵥ a = 0} = (𝔱 : Set (Fin n → ℚ)) := by
    ext a; simp [sub_mulVec, sub_eq_zero, hs.ht a]
  rwa [e2] at this

theorem CardMonoCondition.leAntisymmAckBoundEq (hs : CardMonoCondition.mvPolynomialInProof_2 L δ 𝔱) : CardMonoCondition.E δ 1 = CardMonoCondition.T 𝔱 := le_antisymm (CardMonoCondition.ackBound_10 hs) (CardMonoCondition.maxBound hs)

theorem CardMonoCondition.aMemU_3 (hs : CardMonoCondition.mvPolynomialInProof_2 L δ 𝔱) {μ : ℂ} {v : Fin n → ℂ} (hvImpl : v ≠ 0) (h : CardMonoCondition.supportEqUpdate δ *ᵥ v = μ • v) :
    μ ∈ CardMonoCondition.aevalIdentity_2 δ := by
  have e := CardMonoCondition.aevalEqEval_81 (CardMonoCondition.supportEqUpdate δ) (Lagrange.nodal (CardMonoCondition.aevalIdentity_2 δ) id) h
  rw [CardMonoCondition.aevalEqZero_127 δ hs.hsep, zero_mulVec, eq_comm, smul_eq_zero] at e
  rcases e with e | e
  · rw [Lagrange.eval_nodal, Finset.prod_eq_zero_iff] at e
    obtain ⟨l, hl, e⟩ := e
    rw [id, sub_eq_zero] at e
    rwa [e]
  · exact absurd e hvImpl

theorem CardMonoCondition.detLogNeZero (hs : CardMonoCondition.mvPolynomialInProof_2 L δ 𝔱) : 𝔱 ≠ ⊥ := by
  intro h0
  have h1 := hs.hc
  rw [h0] at h1
  have : (⨅ x ∈ (⊥ : Submodule ℚ (Fin n → ℚ)), LinearMap.ker (ad L ℚ x).mulVecLin) = ⊤ := by
    apply eq_top_iff.2
    intro y _
    simp only [Submodule.mem_iInf, Submodule.mem_bot, LinearMap.mem_ker]
    rintro x rfl
    simp [valueEqZero]
  have e := h1.symm.trans this
  have hn := hs.hn
  have : (Pi.single ⟨0, hn⟩ 1 : Fin n → ℚ) ∈ (⊥ : Submodule ℚ (Fin n → ℚ)) := by rw [e]; trivial
  rw [Submodule.mem_bot] at this
  have := congrFun this ⟨0, hn⟩
  simp at this

theorem CardMonoCondition.pullMembership (hs : CardMonoCondition.mvPolynomialInProof_2 L δ 𝔱) : (1 : ℂ) ∈ CardMonoCondition.aevalIdentity_2 δ := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (CardMonoCondition.detLogNeZero hs)
  refine CardMonoCondition.aMemU_3 hs (v := CardMonoCondition.idealEqFinrank a) ?_ ?_
  · intro h0; apply ha0; funext i
    have := congrFun h0 i
    rw [CardMonoCondition.resEq_4] at this
    simpa using this
  · rw [CardMonoCondition.castHomMapMulVecEq_2, (hs.ht a).1 ha, one_smul]

theorem CardMonoCondition.finrankBound_31 (hs : CardMonoCondition.mvPolynomialInProof_2 L δ 𝔱) {l : ℂ} (hl : l ∈ CardMonoCondition.aevalIdentity_2 δ) : 1 ≤ Module.finrank ℂ (CardMonoCondition.E δ l) := by
  obtain ⟨v, hvImpl, h⟩ := CardMonoCondition.existsAevalCharpoly δ hl
  rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  intro h0
  apply hvImpl
  have : v ∈ CardMonoCondition.E δ l := (CardMonoCondition.stepIff δ).2 h
  rwa [h0, Submodule.mem_bot] at this

theorem CardMonoCondition.finrankEqOne_8 (hs : CardMonoCondition.mvPolynomialInProof_2 L δ 𝔱) {l : ℂ} (hl : l ∈ CardMonoCondition.aevalIdentity_2 δ) (h1 : l ≠ 1) :
    Module.finrank ℂ (CardMonoCondition.E δ l) = 1 := by
  classical
  have hsum := CardMonoCondition.aevalIdentityEqN δ hs.hsep hs.hn
  rw [← Finset.add_sum_erase _ _ (CardMonoCondition.pullMembership hs)] at hsum
  have hr : Module.finrank ℚ 𝔱 ≤ Module.finrank ℂ (CardMonoCondition.E δ 1) := by rw [CardMonoCondition.leAntisymmAckBoundEq hs]; exact CardMonoCondition.finrankSubmodule_4 𝔱
  have hcard := CardMonoCondition.aevalIdentityEqMinpoly δ hs.hsep
  have hce : ((CardMonoCondition.aevalIdentity_2 δ).erase 1).card = (CardMonoCondition.aevalIdentity_2 δ).card - 1 := Finset.card_erase_of_mem (CardMonoCondition.pullMembership hs)
  have hreg := hs.hreg
  have hle : ∑ μ ∈ (CardMonoCondition.aevalIdentity_2 δ).erase 1, Module.finrank ℂ (CardMonoCondition.E δ μ) ≤ ((CardMonoCondition.aevalIdentity_2 δ).erase 1).card := by omega
  by_contra hNeInProof
  have hlt : ((CardMonoCondition.aevalIdentity_2 δ).erase 1).card < ∑ μ ∈ (CardMonoCondition.aevalIdentity_2 δ).erase 1, Module.finrank ℂ (CardMonoCondition.E δ μ) := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_lt_sum (fun μ hμ => CardMonoCondition.finrankBound_31 hs (Finset.mem_of_mem_erase hμ)) ⟨l, Finset.mem_erase.2 ⟨h1, hl⟩, ?_⟩
    have := CardMonoCondition.finrankBound_31 hs hl
    omega
  omega

end Setup

section PrimeNeZeroCondition
open Polynomial
variable {n : ℕ} {L : LieLattice n} {δ : FlipCondition n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem CardMonoCondition.aevalIdentityNeZero_5 {l : ℂ} (hl : l ∈ CardMonoCondition.aevalIdentity_2 δ) : CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) l ≠ 0 := by
  obtain ⟨v, hvImpl, h⟩ := CardMonoCondition.existsAevalCharpoly δ hl
  intro h0; apply hvImpl
  rw [← CardMonoCondition.aevalIdentityEqV δ hl ((CardMonoCondition.stepIff δ).2 h), h0, zero_mulVec]

def CardMonoCondition.zzImpl (δ : FlipCondition n ℚ) (l : ℂ) : Fin n → ℂ :=
  if h : ∃ j, CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) l *ᵥ Pi.single j 1 ≠ 0 then CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) l *ᵥ Pi.single h.choose 1
  else 0

theorem CardMonoCondition.inlMembershipInjEqNe {l : ℂ} (hl : l ∈ CardMonoCondition.aevalIdentity_2 δ) : CardMonoCondition.zzImpl δ l ≠ 0 := by
  have h : ∃ j, CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) l *ᵥ Pi.single j 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply CardMonoCondition.aevalIdentityNeZero_5 hl
    ext i j
    have := congrFun (hc j) i
    simpa [Matrix.mulVec_single_one] using this
  rw [CardMonoCondition.zzImpl, dif_pos h]
  exact h.choose_spec

theorem CardMonoCondition.toREqZero (hsep : (minpoly ℚ δ).Separable) {l : ℂ} (hl : l ∈ CardMonoCondition.aevalIdentity_2 δ) : CardMonoCondition.zzImpl δ l ∈ CardMonoCondition.E δ l := by
  rw [CardMonoCondition.zzImpl]
  split_ifs with h
  · exact CardMonoCondition.aevalIdentityMembership_5 δ hsep hl _
  · exact (CardMonoCondition.E δ l).zero_mem

theorem CardMonoCondition.wIdentity_62 (hs : CardMonoCondition.mvPolynomialInProof_2 L δ 𝔱) {l : ℂ} (hl : l ∈ CardMonoCondition.aevalIdentity_2 δ) (h1 : l ≠ 1) {w : Fin n → ℂ} (hw : w ∈ CardMonoCondition.E δ l) :
    ∃ c : ℂ, w = c • CardMonoCondition.zzImpl δ l := by
  have hz : (⟨_, CardMonoCondition.toREqZero hs.hsep hl⟩ : CardMonoCondition.E δ l) ≠ 0 := fun h0 => CardMonoCondition.inlMembershipInjEqNe hl (congrArg Subtype.val h0)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hz).1 (CardMonoCondition.finrankEqOne_8 hs hl h1) ⟨w, hw⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

def CardMonoCondition.coeffGt (L : LieLattice n) (δ : FlipCondition n ℚ) (l : ℂ) : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  if h : ∃ k, CardMonoCondition.zzImpl δ l k ≠ 0 then
    { toFun := fun y => (ad L ℂ y *ᵥ CardMonoCondition.zzImpl δ l) h.choose / CardMonoCondition.zzImpl δ l h.choose
      map_add' := fun y y' => by simp only [addIdentity_2, add_mulVec, Pi.add_apply, add_div]
      map_smul' := fun c y => by simp only [matrixMapSmulEq, smul_mulVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_div_assoc] }
  else 0

theorem CardMonoCondition.filterIff_4 {l c : ℂ} (hl : l ∈ CardMonoCondition.aevalIdentity_2 δ) {y : Fin n → ℂ} (h : ad L ℂ y *ᵥ CardMonoCondition.zzImpl δ l = c • CardMonoCondition.zzImpl δ l) :
    CardMonoCondition.coeffGt L δ l y = c := by
  have h0 : ∃ k, CardMonoCondition.zzImpl δ l k ≠ 0 := by
    by_contra hc; push Not at hc; exact CardMonoCondition.inlMembershipInjEqNe hl (funext hc)
  rw [CardMonoCondition.coeffGt, dif_pos h0]
  show (ad L ℂ y *ᵥ CardMonoCondition.zzImpl δ l) h0.choose / CardMonoCondition.zzImpl δ l h0.choose = c
  rw [h, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self h0.choose_spec, mul_one]

theorem CardMonoCondition.neIffFIff (hs : CardMonoCondition.mvPolynomialInProof_2 L δ 𝔱) {l : ℂ} (hl : l ∈ CardMonoCondition.aevalIdentity_2 δ) (h1 : l ≠ 1) {s : Fin n → ℂ} (hs' : s ∈ CardMonoCondition.T 𝔱) :
    ad L ℂ s *ᵥ CardMonoCondition.zzImpl δ l = CardMonoCondition.coeffGt L δ l s • CardMonoCondition.zzImpl δ l := by
  have hm : ad L ℂ s *ᵥ CardMonoCondition.zzImpl δ l ∈ CardMonoCondition.E δ l := by
    have := CardMonoCondition.mulMembership_73 hs (a := 1) (b := l) (by rw [CardMonoCondition.leAntisymmAckBoundEq hs]; exact hs') (CardMonoCondition.toREqZero hs.hsep hl)
    rwa [one_mul] at this
  obtain ⟨c, hc⟩ := CardMonoCondition.wIdentity_62 hs hl h1 hm
  rw [CardMonoCondition.filterIff_4 hl hc, hc]

theorem CardMonoCondition.differentiableOnIdentity (hs : CardMonoCondition.mvPolynomialInProof_2 L δ 𝔱) {s s' : Fin n → ℂ} (h : s ∈ CardMonoCondition.T 𝔱) (h' : s' ∈ CardMonoCondition.T 𝔱) : ad L ℂ s *ᵥ s' = 0 := by
  have base : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0 := by
    intro a ha b hb
    have : b ∈ (⨅ x ∈ 𝔱, LinearMap.ker (ad L ℚ x).mulVecLin) := by rw [hs.hc]; exact hb
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
    exact this a ha
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    induction h' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      rw [CardMonoCondition.castInProof_80, CardMonoCondition.pairEqFilterCondition]
      funext i
      have := (Rat.castHom ℂ).map_mulVec (ad L ℚ a) b i
      rw [base a ha b hb] at this
      simpa [Function.comp_def] using this.symm
    | zero => exact mulVec_zero _
    | add y y' _ _ hy hy' => rw [mulVec_add, hy, hy', add_zero]
    | smul c y _ hy => rw [mulVec_smul, hy, smul_zero]
  | zero => rw [valueEqZero, zero_mulVec]
  | add x x' _ _ hx hx' => rw [addIdentity_2, add_mulVec, hx, hx', add_zero]
  | smul c x _ hx => rw [matrixMapSmulEq, smul_mulVec, hx, smul_zero]

end PrimeNeZeroCondition

section ProjectiveVarietiesCondition_5
open Polynomial
variable {n : ℕ} {L : LieLattice n} {δ : FlipCondition n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem CardMonoCondition.cenImpl (hs : CardMonoCondition.mvPolynomialInProof_2 L δ 𝔱) (y : Fin n → ℂ) (hy : ∀ s ∈ CardMonoCondition.T 𝔱, ad L ℂ s *ᵥ y = 0) : y ∈ CardMonoCondition.T 𝔱 := by
  classical
  let prodEvalIdentity := Module.finBasis ℚ 𝔱
  let M : Matrix (Fin (Module.finrank ℚ 𝔱) × Fin n) (Fin n) ℚ := Matrix.of fun p j => ad L ℚ (prodEvalIdentity p.1 : Fin n → ℚ) p.2 j
  have h1 : M.map (Rat.cast : ℚ → ℂ) *ᵥ y = 0 := by
    funext p
    have := congrFun (hy (CardMonoCondition.idealEqFinrank (prodEvalIdentity p.1)) (Submodule.subset_span ⟨_, (prodEvalIdentity p.1).2, rfl⟩)) p.2
    rw [CardMonoCondition.castInProof_80] at this
    simpa [M, Matrix.mulVec, dotProduct, Matrix.map_apply] using this
  have h2 := CardMonoCondition.vMemSubmodule_5 M y h1
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨a, ?_, rfl⟩
  have hk : ∀ k, ad L ℚ (prodEvalIdentity k : Fin n → ℚ) *ᵥ a = 0 := by
    intro k; funext i
    have := congrFun (show M *ᵥ a = 0 from ha) (k, i)
    simpa [M, Matrix.mulVec, dotProduct] using this
  show a ∈ 𝔱
  rw [← hs.hc]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  intro x hx
  have e : x = ∑ k, (prodEvalIdentity.repr ⟨x, hx⟩ k) • (prodEvalIdentity k : Fin n → ℚ) := by
    have := congrArg Subtype.val (prodEvalIdentity.sum_repr ⟨x, hx⟩)
    rw [Submodule.coe_sum] at this
    simp only [Submodule.coe_smul] at this
    exact this.symm
  rw [e, sumIdentity_2, sum_mulVec]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [matrixMapSmulEq, smul_mulVec, hk, smul_zero]

def CardMonoCondition.matrixInProof_59 (δ : FlipCondition n ℚ) : Finset ℂ := (CardMonoCondition.aevalIdentity_2 δ).erase 1
def CardMonoCondition.lam (δ : FlipCondition n ℚ) (i : Fin (CardMonoCondition.matrixInProof_59 δ).card) : ℂ := ((CardMonoCondition.matrixInProof_59 δ).equivFin.symm i : ℂ)

theorem CardMonoCondition.lamMemMatrix (i : Fin (CardMonoCondition.matrixInProof_59 δ).card) : CardMonoCondition.lam δ i ∈ CardMonoCondition.matrixInProof_59 δ := ((CardMonoCondition.matrixInProof_59 δ).equivFin.symm i).2
theorem CardMonoCondition.lamMemAevalIdentity (i : Fin (CardMonoCondition.matrixInProof_59 δ).card) : CardMonoCondition.lam δ i ∈ CardMonoCondition.aevalIdentity_2 δ := Finset.mem_of_mem_erase (CardMonoCondition.lamMemMatrix i)
theorem CardMonoCondition.lamNeOne_2 (i : Fin (CardMonoCondition.matrixInProof_59 δ).card) : CardMonoCondition.lam δ i ≠ 1 := Finset.ne_of_mem_erase (CardMonoCondition.lamMemMatrix i)
theorem CardMonoCondition.injectiveLam : Function.Injective (CardMonoCondition.lam δ) := fun i j h =>
  (CardMonoCondition.matrixInProof_59 δ).equivFin.symm.injective (Subtype.ext h)
theorem CardMonoCondition.lamEqL {l : ℂ} (hl : l ∈ CardMonoCondition.matrixInProof_59 δ) : ∃ i, CardMonoCondition.lam δ i = l :=
  ⟨(CardMonoCondition.matrixInProof_59 δ).equivFin ⟨l, hl⟩, by simp [CardMonoCondition.lam]⟩
theorem CardMonoCondition.lamEqMatrix_2 {V : Type} [AddCommMonoid V] (f : ℂ → V) : ∑ i, f (CardMonoCondition.lam δ i) = ∑ l ∈ CardMonoCondition.matrixInProof_59 δ, f l := by
  rw [← Finset.sum_coe_sort (CardMonoCondition.matrixInProof_59 δ)]
  exact Fintype.sum_equiv (CardMonoCondition.matrixInProof_59 δ).equivFin.symm _ _ (fun i => rfl)

theorem CardMonoCondition.lamIdentity_90 (hs : CardMonoCondition.mvPolynomialInProof_2 L δ 𝔱) (i : Fin (CardMonoCondition.matrixInProof_59 δ).card) :
    CardMonoCondition.supportEqUpdate δ *ᵥ CardMonoCondition.zzImpl δ (CardMonoCondition.lam δ i) = CardMonoCondition.lam δ i • CardMonoCondition.zzImpl δ (CardMonoCondition.lam δ i) :=
  (CardMonoCondition.stepIff δ).1 (CardMonoCondition.toREqZero hs.hsep (CardMonoCondition.lamMemAevalIdentity i))

theorem CardMonoCondition.mulEqSubring (hs : CardMonoCondition.mvPolynomialInProof_2 L δ 𝔱) : SubmoduleCenResData L (CardMonoCondition.T 𝔱) (CardMonoCondition.matrixInProof_59 δ).card (fun i => CardMonoCondition.zzImpl δ (CardMonoCondition.lam δ i))
    (fun i => CardMonoCondition.coeffGt L δ (CardMonoCondition.lam δ i)) where
  differentiableOnIdentity s h1 s' h2 := CardMonoCondition.differentiableOnIdentity hs h1 h2
  cenImpl y hy := CardMonoCondition.cenImpl hs y hy
  mulEqDiagonal_2 s h i := CardMonoCondition.neIffFIff hs (CardMonoCondition.lamMemAevalIdentity i) (CardMonoCondition.lamNeOne_2 i) h
  aevalEqSpan y := by
    have hc : ∀ i, ∃ c : ℂ, CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) (CardMonoCondition.lam δ i) *ᵥ y = c • CardMonoCondition.zzImpl δ (CardMonoCondition.lam δ i) := fun i =>
      CardMonoCondition.wIdentity_62 hs (CardMonoCondition.lamMemAevalIdentity i) (CardMonoCondition.lamNeOne_2 i) (CardMonoCondition.aevalIdentityMembership_5 δ hs.hsep (CardMonoCondition.lamMemAevalIdentity i) y)
    choose c hc using hc
    refine ⟨c, ?_⟩
    have h1 : y = CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) 1 *ᵥ y + ∑ l ∈ CardMonoCondition.matrixInProof_59 δ, CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) l *ᵥ y := by
      have := congrArg (· *ᵥ y) (CardMonoCondition.sumEqOne_8 (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentityNeZero_3 δ hs.hsep hs.hn))
      simp only [one_mulVec, sum_mulVec] at this
      rw [← Finset.add_sum_erase _ _ (CardMonoCondition.pullMembership hs)] at this
      exact this.symm
    have h2 : ∑ i, c i • CardMonoCondition.zzImpl δ (CardMonoCondition.lam δ i) = ∑ l ∈ CardMonoCondition.matrixInProof_59 δ, CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) l *ᵥ y := by
      rw [← CardMonoCondition.lamEqMatrix_2]
      exact Finset.sum_congr rfl fun i _ => (hc i).symm
    rw [h2, sub_eq_iff_eq_add.2 h1, ← CardMonoCondition.leAntisymmAckBoundEq hs]
    exact CardMonoCondition.aevalIdentityMembership_5 δ hs.hsep (CardMonoCondition.pullMembership hs) y
  ind c hc := by
    funext j
    have e1 : CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) (CardMonoCondition.lam δ j) *ᵥ ∑ i, c i • CardMonoCondition.zzImpl δ (CardMonoCondition.lam δ i) = c j • CardMonoCondition.zzImpl δ (CardMonoCondition.lam δ j) := by
      rw [mulVec_sum, Finset.sum_eq_single j]
      · rw [mulVec_smul, CardMonoCondition.mulEqW _ (CardMonoCondition.lamMemAevalIdentity j) (CardMonoCondition.lamMemAevalIdentity j) (CardMonoCondition.lamIdentity_90 hs j), if_pos rfl]
      · intro i _ hij
        rw [mulVec_smul, CardMonoCondition.mulEqW _ (CardMonoCondition.lamMemAevalIdentity j) (CardMonoCondition.lamMemAevalIdentity i) (CardMonoCondition.lamIdentity_90 hs i),
          if_neg (CardMonoCondition.injectiveLam.ne hij), smul_zero]
      · simp
    have e2 := CardMonoCondition.aevalIdentityEqZero_17 δ (CardMonoCondition.lamMemAevalIdentity j) (CardMonoCondition.pullMembership hs) (Ne.symm (CardMonoCondition.lamNeOne_2 j))
      (by rw [CardMonoCondition.leAntisymmAckBoundEq hs]; exact hc)
    rw [e1, smul_eq_zero] at e2
    exact e2.resolve_right (CardMonoCondition.inlMembershipInjEqNe (CardMonoCondition.lamMemAevalIdentity j))

end ProjectiveVarietiesCondition_5

section Pos
open Complex
variable {n : ℕ} {L : LieLattice n} {δ : FlipCondition n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem CardMonoCondition.starIdentity_61 (B : FlipCondition n ℝ) (z : Fin n → ℂ) :
    (star z ⬝ᵥ B.map ofReal *ᵥ z).re = (fun i => (z i).re) ⬝ᵥ B *ᵥ (fun i => (z i).re) +
      (fun i => (z i).im) ⬝ᵥ B *ᵥ (fun i => (z i).im) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib, Matrix.map_apply,
    Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.mul_im]

theorem CardMonoCondition.starPos (B : FlipCondition n ℝ) (hB : B.PosDef) {z : Fin n → ℂ} (hz : z ≠ 0) : 0 < (star z ⬝ᵥ B.map ofReal *ᵥ z).re := by
  rw [CardMonoCondition.starIdentity_61]
  have key : ∀ u : Fin n → ℝ, 0 ≤ u ⬝ᵥ B *ᵥ u ∧ (u ≠ 0 → 0 < u ⬝ᵥ B *ᵥ u) := by
    intro u
    have hp : u ≠ 0 → 0 < u ⬝ᵥ B *ᵥ u := fun hu => by simpa using hB.dotProduct_mulVec_pos hu
    refine ⟨?_, hp⟩
    by_cases hu : u = 0
    · simp [hu]
    · exact (hp hu).le
  by_cases hu : (fun i => (z i).re) = 0
  · have hvImpl : (fun i => (z i).im) ≠ 0 := by
      intro hvImpl; apply hz; funext i
      have h1 := congrFun hu i; have h2 := congrFun hvImpl i
      exact Complex.ext h1 h2
    linarith [(key (fun i => (z i).re)).1, (key _).2 hvImpl]
  · linarith [(key _).2 hu, (key (fun i => (z i).im)).1]

theorem CardMonoCondition.submoduleSubmodule_7 (hs : CardMonoCondition.mvPolynomialInProof_2 L δ 𝔱) (x : Fin n → ℝ) (hx : x ∈ pts L) (hfix : CardMonoCondition.supportEqUpdate δ *ᵥ comapIdentity x = comapIdentity x)
    {l : ℂ} {z : Fin n → ℂ} (hz : z ≠ 0) (h : CardMonoCondition.supportEqUpdate δ *ᵥ z = l • z) : ‖l‖ = 1 := by
  set B : FlipCondition n ℝ := -(isKillingDistinct L ℝ * (1 + (2 : ℝ) • ad L ℝ x ^ 2))
  set Δ := CardMonoCondition.supportEqUpdate δ
  set A := ad L ℂ (comapIdentity x)
  have hBc : B.map ofReal = -(isKillingDistinct L ℂ * (1 + (2 : ℂ) • A ^ 2)) := by
    have e : B.map ofReal = (Complex.ofRealHom).mapMatrix B := rfl
    rw [e, two_smul]
    simp only [B, two_smul, map_neg, map_mul, map_add, map_one, map_pow, RingHom.mapMatrix_apply]
    rw [ofRealIdentity_10, show A = (ad L ℝ x).map ofReal from comapIdentityEqOfRealHom x]
    rfl
  have hdetImpl : Δ.det ≠ 0 := by
    have : Δ.det = ((δ.det : ℚ) : ℂ) := by
      rw [show Δ = (Rat.castHom ℂ).mapMatrix δ from rfl, ← RingHom.map_det]; rfl
    rw [this]; exact_mod_cast hs.hdetImpl
  have hinv : Δ * Δ⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetImpl)
  have hk : Δᵀ * isKillingDistinct L ℂ * Δ = isKillingDistinct L ℂ := MvPolynomialIsHomogeneousCondition.isKillingDistinct (fun v => CardMonoCondition.mulIdentity_1391 hs v) hinv
  have hA : Δ * A = A * Δ := by rw [CardMonoCondition.mulIdentity_1391 hs, hfix]
  have hA2 : Δ * (1 + (2 : ℂ) • A ^ 2) = (1 + (2 : ℂ) • A ^ 2) * Δ := by
    rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, pow_two, ← mul_assoc, hA,
      mul_assoc, hA, ← mul_assoc]
  have hSubsetAdjoinIdentity_5 : Δᵀ * B.map ofReal * Δ = B.map ofReal := by
    rw [hBc, Matrix.mul_neg, Matrix.neg_mul]
    simp only [mul_assoc]
    rw [← hA2]
    simp only [← mul_assoc]
    rw [hk]
  set Q : (Fin n → ℂ) → ℂ := fun w => star w ⬝ᵥ B.map ofReal *ᵥ w
  have hstar : ∀ w, star (Δ *ᵥ w) = Δ *ᵥ star w := by
    intro w; funext i
    simp [Δ, CardMonoCondition.supportEqUpdate, mulVec, dotProduct, Matrix.map_apply]
  have hQ : Q (Δ *ᵥ z) = Q z := by
    simp only [Q]
    rw [hstar, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hSubsetAdjoinIdentity_5]
  have hQl : Q (Δ *ᵥ z) = (starRingEnd ℂ l * l) * Q z := by
    simp only [Q]
    rw [h, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    rw [← mul_assoc]
    rfl
  have hpos := CardMonoCondition.starPos B hx.2 hz
  have hAevalGtElim : Q z ≠ 0 := fun h0 => by simp only [Q] at h0; rw [h0, Complex.zero_re] at hpos; exact lt_irrefl _ hpos
  have e : starRingEnd ℂ l * l = 1 := by
    have := hQ.symm.trans hQl
    have := mul_right_cancel₀ hAevalGtElim (this.symm.trans (one_mul (Q z)).symm)
    exact this
  have e2 : Complex.normSq l = 1 := by
    have := congrArg Complex.re e
    rw [mul_comm, Complex.mul_conj] at this
    exact_mod_cast this
  rw [← Real.sqrt_one, ← e2, Complex.norm_def]

end Pos



section Pair
open PureShimura
variable {n : ℕ} {L : LieLattice n} {δ : FlipCondition n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem CardMonoCondition.aevalIdentityMembership_7 (σ : ℂ →+* ℂ) {l : ℂ} (hl : l ∈ CardMonoCondition.aevalIdentity_2 δ) : σ l ∈ CardMonoCondition.aevalIdentity_2 δ := by
  rw [CardMonoCondition.aevalIdentityIffValuationBound] at hl ⊢
  have := Polynomial.aeval_algHom_apply σ.toRatAlgHom l (minpoly ℚ δ)
  rw [hl, map_zero] at this
  exact this

theorem CardMonoCondition.mvPolynomialNeZero_2 {l : ℂ} (h : ‖l‖ = 1) : l ≠ 0 := by rintro rfl; simp at h

theorem CardMonoCondition.starIdentity_42 {l : ℂ} (h : ‖l‖ = 1) : star l = l⁻¹ := by
  refine (inv_eq_of_mul_eq_one_left ?_).symm
  rw [show star l = (starRingEnd ℂ) l from rfl, Complex.conj_mul', h]; norm_num

structure CardMonoCondition.filterInProof_5 (L : LieLattice n) (δ : FlipCondition n ℚ) (𝔱 : Submodule ℚ (Fin n → ℚ)) : Prop where
  hs : CardMonoCondition.mvPolynomialInProof_2 L δ 𝔱
  hDetNeZero : (isKillingDistinct L ℂ).det ≠ 0
  hu : ∀ l ∈ CardMonoCondition.aevalIdentity_2 δ, ‖l‖ = 1

theorem CardMonoCondition.starMemMatrix (hy : CardMonoCondition.filterInProof_5 L δ 𝔱) (i : Fin (CardMonoCondition.matrixInProof_59 δ).card) : star (CardMonoCondition.lam δ i) ∈ CardMonoCondition.matrixInProof_59 δ := by
  refine Finset.mem_erase.2 ⟨fun h => CardMonoCondition.lamNeOne_2 i ?_, CardMonoCondition.aevalIdentityMembership_7 (starRingEnd ℂ) (CardMonoCondition.lamMemAevalIdentity i)⟩
  have := congrArg star h; rwa [star_star, star_one] at this

def CardMonoCondition.valuationSubringInProof_2 (δ : FlipCondition n ℚ) (i : Fin (CardMonoCondition.matrixInProof_59 δ).card) : Fin (CardMonoCondition.matrixInProof_59 δ).card :=
  if h : star (CardMonoCondition.lam δ i) ∈ CardMonoCondition.matrixInProof_59 δ then (CardMonoCondition.lamEqL h).choose else i

theorem CardMonoCondition.lamEqStar (hy : CardMonoCondition.filterInProof_5 L δ 𝔱) (i : Fin (CardMonoCondition.matrixInProof_59 δ).card) : CardMonoCondition.lam δ (CardMonoCondition.valuationSubringInProof_2 δ i) = star (CardMonoCondition.lam δ i) := by
  rw [CardMonoCondition.valuationSubringInProof_2, dif_pos (CardMonoCondition.starMemMatrix hy i)]; exact (CardMonoCondition.lamEqL (CardMonoCondition.starMemMatrix hy i)).choose_spec

theorem CardMonoCondition.valuationSubringEqI (hy : CardMonoCondition.filterInProof_5 L δ 𝔱) (i : Fin (CardMonoCondition.matrixInProof_59 δ).card) : CardMonoCondition.valuationSubringInProof_2 δ (CardMonoCondition.valuationSubringInProof_2 δ i) = i :=
  CardMonoCondition.injectiveLam (by rw [CardMonoCondition.lamEqStar hy, CardMonoCondition.lamEqStar hy, star_star])

theorem CardMonoCondition.lamEqOne_2 (hy : CardMonoCondition.filterInProof_5 L δ 𝔱) (i : Fin (CardMonoCondition.matrixInProof_59 δ).card) : CardMonoCondition.lam δ i * CardMonoCondition.lam δ (CardMonoCondition.valuationSubringInProof_2 δ i) = 1 := by
  have h := hy.hu _ (CardMonoCondition.lamMemAevalIdentity i)
  rw [CardMonoCondition.lamEqStar hy, CardMonoCondition.starIdentity_42 h, mul_inv_cancel₀ (CardMonoCondition.mvPolynomialNeZero_2 h)]

theorem CardMonoCondition.mulIdentity_512 (hy : CardMonoCondition.filterInProof_5 L δ 𝔱) {i j : Fin (CardMonoCondition.matrixInProof_59 δ).card} (h : CardMonoCondition.lam δ i * CardMonoCondition.lam δ j = 1) : j = CardMonoCondition.valuationSubringInProof_2 δ i :=
  CardMonoCondition.injectiveLam (by rw [CardMonoCondition.lamEqStar hy, CardMonoCondition.starIdentity_42 (hy.hu _ (CardMonoCondition.lamMemAevalIdentity i))]; exact eq_inv_of_mul_eq_one_right h)

theorem CardMonoCondition.mulIdentity_1335 (hs : CardMonoCondition.mvPolynomialInProof_2 L δ 𝔱) {a b : ℂ} {u w : Fin n → ℂ} (hu : u ∈ CardMonoCondition.E δ a) (hw : w ∈ CardMonoCondition.E δ b) :
    (a * b) * (u ⬝ᵥ isKillingDistinct L ℂ *ᵥ w) = u ⬝ᵥ isKillingDistinct L ℂ *ᵥ w := by
  set Δ := CardMonoCondition.supportEqUpdate δ
  have hdetImpl : Δ.det ≠ 0 := by
    have : Δ.det = ((δ.det : ℚ) : ℂ) := by
      rw [show Δ = (Rat.castHom ℂ).mapMatrix δ from rfl, ← RingHom.map_det]; rfl
    rw [this]; exact_mod_cast hs.hdetImpl
  have hinv : Δ * Δ⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetImpl)
  have hk : Δᵀ * isKillingDistinct L ℂ * Δ = isKillingDistinct L ℂ := MvPolynomialIsHomogeneousCondition.isKillingDistinct (fun v => CardMonoCondition.mulIdentity_1391 hs v) hinv
  rw [CardMonoCondition.stepIff] at hu hw
  calc (a * b) * (u ⬝ᵥ isKillingDistinct L ℂ *ᵥ w) = (Δ *ᵥ u) ⬝ᵥ isKillingDistinct L ℂ *ᵥ (Δ *ᵥ w) := by
        rw [hu, hw]; simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
    _ = u ⬝ᵥ (Δᵀ * isKillingDistinct L ℂ * Δ) *ᵥ w := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
    _ = _ := by rw [hk]

theorem CardMonoCondition.valueEqZero_1024 (hs : CardMonoCondition.mvPolynomialInProof_2 L δ 𝔱) {a b : ℂ} {u w : Fin n → ℂ} (hu : u ∈ CardMonoCondition.E δ a) (hw : w ∈ CardMonoCondition.E δ b)
    (h : a * b ≠ 1) : u ⬝ᵥ isKillingDistinct L ℂ *ᵥ w = 0 := by
  have := CardMonoCondition.mulIdentity_1335 hs hu hw
  by_contra h0
  exact h (mul_right_cancel₀ h0 (this.trans (one_mul _).symm))

theorem CardMonoCondition.lamNeZero_2 (hy : CardMonoCondition.filterInProof_5 L δ 𝔱) (i : Fin (CardMonoCondition.matrixInProof_59 δ).card) :
    CardMonoCondition.zzImpl δ (CardMonoCondition.lam δ i) ⬝ᵥ isKillingDistinct L ℂ *ᵥ CardMonoCondition.zzImpl δ (CardMonoCondition.lam δ (CardMonoCondition.valuationSubringInProof_2 δ i)) ≠ 0 := by
  intro h0
  have hd := CardMonoCondition.mulEqSubring hy.hs
  have hallImpl : ∀ y, CardMonoCondition.zzImpl δ (CardMonoCondition.lam δ i) ⬝ᵥ isKillingDistinct L ℂ *ᵥ y = 0 := by
    intro y
    obtain ⟨c, hc⟩ := hd.aevalEqSpan y
    have ht : CardMonoCondition.zzImpl δ (CardMonoCondition.lam δ i) ⬝ᵥ isKillingDistinct L ℂ *ᵥ (y - ∑ j, c j • CardMonoCondition.zzImpl δ (CardMonoCondition.lam δ j)) = 0 := by
      apply CardMonoCondition.valueEqZero_1024 hy.hs (a := CardMonoCondition.lam δ i) (b := 1) (CardMonoCondition.toREqZero hy.hs.hsep (CardMonoCondition.lamMemAevalIdentity i))
      · rw [CardMonoCondition.leAntisymmAckBoundEq hy.hs]; exact hc
      · rw [mul_one]; exact CardMonoCondition.lamNeOne_2 i
    have hz : ∀ j, CardMonoCondition.zzImpl δ (CardMonoCondition.lam δ i) ⬝ᵥ isKillingDistinct L ℂ *ᵥ CardMonoCondition.zzImpl δ (CardMonoCondition.lam δ j) = 0 := by
      intro j
      by_cases hj : j = CardMonoCondition.valuationSubringInProof_2 δ i
      · subst hj; exact h0
      · exact CardMonoCondition.valueEqZero_1024 hy.hs (CardMonoCondition.toREqZero hy.hs.hsep (CardMonoCondition.lamMemAevalIdentity i)) (CardMonoCondition.toREqZero hy.hs.hsep (CardMonoCondition.lamMemAevalIdentity j))
          (fun e => hj (CardMonoCondition.mulIdentity_512 hy e))
    have e : y = (y - ∑ j, c j • CardMonoCondition.zzImpl δ (CardMonoCondition.lam δ j)) + ∑ j, c j • CardMonoCondition.zzImpl δ (CardMonoCondition.lam δ j) := by abel
    rw [e, mulVec_add, dotProduct_add, ht, zero_add, Matrix.mulVec_sum, dotProduct_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [mulVec_smul, dotProduct_smul, hz, smul_zero]
  have hvImpl : CardMonoCondition.zzImpl δ (CardMonoCondition.lam δ i) ᵥ* isKillingDistinct L ℂ = 0 := by
    funext k; have := hallImpl (Pi.single k 1); rw [dotProduct_mulVec, dotProduct_single, mul_one] at this; exact this
  exact CardMonoCondition.inlMembershipInjEqNe (CardMonoCondition.lamMemAevalIdentity i) (Matrix.eq_zero_of_vecMul_eq_zero hy.hDetNeZero hvImpl)

theorem CardMonoCondition.existsCharZeroIsAlgClosed (hy : CardMonoCondition.filterInProof_5 L δ 𝔱) (i : Fin (CardMonoCondition.matrixInProof_59 δ).card) :
    ∀ s ∈ CardMonoCondition.T 𝔱, CardMonoCondition.coeffGt L δ (CardMonoCondition.lam δ (CardMonoCondition.valuationSubringInProof_2 δ i)) s = -CardMonoCondition.coeffGt L δ (CardMonoCondition.lam δ i) s := by
  intro s hs'
  have e := vecMulTransposeDotProductMulVecEq (L := L) s (CardMonoCondition.zzImpl δ (CardMonoCondition.lam δ i)) (CardMonoCondition.zzImpl δ (CardMonoCondition.lam δ (CardMonoCondition.valuationSubringInProof_2 δ i)))
  rw [CardMonoCondition.neIffFIff hy.hs (CardMonoCondition.lamMemAevalIdentity i) (CardMonoCondition.lamNeOne_2 i) hs', CardMonoCondition.neIffFIff hy.hs (CardMonoCondition.lamMemAevalIdentity _) (CardMonoCondition.lamNeOne_2 _) hs',
    mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at e
  have mvPolynomialInProof := CardMonoCondition.lamNeZero_2 hy i
  have : (CardMonoCondition.coeffGt L δ (CardMonoCondition.lam δ (CardMonoCondition.valuationSubringInProof_2 δ i)) s + CardMonoCondition.coeffGt L δ (CardMonoCondition.lam δ i) s) *
      (CardMonoCondition.zzImpl δ (CardMonoCondition.lam δ i) ⬝ᵥ isKillingDistinct L ℂ *ᵥ CardMonoCondition.zzImpl δ (CardMonoCondition.lam δ (CardMonoCondition.valuationSubringInProof_2 δ i))) = 0 := by linear_combination e
  rcases mul_eq_zero.1 this with h | h
  · linear_combination h
  · exact absurd h mvPolynomialInProof

end Pair

section CharZeroIsAlgClosedCondition_9
open PureShimura
variable {n : ℕ} {L : LieLattice n} {δ : FlipCondition n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem CardMonoCondition.valuationSubringNeI_2 (hy : CardMonoCondition.filterInProof_5 L δ 𝔱) (i : Fin (CardMonoCondition.matrixInProof_59 δ).card) : CardMonoCondition.valuationSubringInProof_2 δ i ≠ i := by
  intro h
  obtain ⟨s, hs', hNeInProof⟩ := (CardMonoCondition.mulEqSubring hy.hs).nz i
  have hne' : CardMonoCondition.coeffGt L δ (CardMonoCondition.lam δ i) s ≠ 0 := hNeInProof
  have := CardMonoCondition.existsCharZeroIsAlgClosed hy i s hs'
  rw [h] at this
  exact hne' (by linear_combination this / 2)

def CardMonoCondition.coeffEqF (L : LieLattice n) (δ : FlipCondition n ℚ) (i : Fin (CardMonoCondition.matrixInProof_59 δ).card) : Fin n → ℂ :=
  ad L ℂ (CardMonoCondition.zzImpl δ (CardMonoCondition.lam δ i)) *ᵥ CardMonoCondition.zzImpl δ (CardMonoCondition.lam δ (CardMonoCondition.valuationSubringInProof_2 δ i))
def CardMonoCondition.aevalEqCoeff (L : LieLattice n) (δ : FlipCondition n ℚ) (i : Fin (CardMonoCondition.matrixInProof_59 δ).card) : ℂ := CardMonoCondition.coeffGt L δ (CardMonoCondition.lam δ i) (CardMonoCondition.coeffEqF L δ i)

theorem CardMonoCondition.ofRealEqOne (hy : CardMonoCondition.filterInProof_5 L δ 𝔱) (i : Fin (CardMonoCondition.matrixInProof_59 δ).card) :
    CardMonoCondition.aevalEqCoeff L δ i ≠ 0 ∧ ∀ k, ∃ a : ℤ, 2 * CardMonoCondition.coeffGt L δ (CardMonoCondition.lam δ k) (CardMonoCondition.coeffEqF L δ i) = a * CardMonoCondition.aevalEqCoeff L δ i ∧ |a| ≤ n :=
  (CardMonoCondition.mulEqSubring hy.hs).mulMemToSubring hy.hDetNeZero i (CardMonoCondition.valuationSubringInProof_2 δ i) (CardMonoCondition.existsCharZeroIsAlgClosed hy i) (CardMonoCondition.lamNeZero_2 hy i)

theorem CardMonoCondition.mulMembershipValuationSubringMem (hy : CardMonoCondition.filterInProof_5 L δ 𝔱) (i : Fin (CardMonoCondition.matrixInProof_59 δ).card) : CardMonoCondition.coeffEqF L δ i ∈ CardMonoCondition.T 𝔱 := by
  have := CardMonoCondition.mulMembership_73 hy.hs (CardMonoCondition.toREqZero hy.hs.hsep (CardMonoCondition.lamMemAevalIdentity i)) (CardMonoCondition.toREqZero hy.hs.hsep (CardMonoCondition.lamMemAevalIdentity (CardMonoCondition.valuationSubringInProof_2 δ i)))
  rw [CardMonoCondition.lamEqOne_2 hy, CardMonoCondition.leAntisymmAckBoundEq hy.hs] at this; exact this

theorem CardMonoCondition.valuationSubringIdentity_33 (hy : CardMonoCondition.filterInProof_5 L δ 𝔱) (i : Fin (CardMonoCondition.matrixInProof_59 δ).card) : CardMonoCondition.aevalEqCoeff L δ (CardMonoCondition.valuationSubringInProof_2 δ i) = CardMonoCondition.aevalEqCoeff L δ i := by
  have e : CardMonoCondition.coeffEqF L δ (CardMonoCondition.valuationSubringInProof_2 δ i) = -CardMonoCondition.coeffEqF L δ i := by
    simp only [CardMonoCondition.coeffEqF]; rw [CardMonoCondition.valuationSubringEqI hy, mulVecDotProductEq]
  simp only [CardMonoCondition.aevalEqCoeff]; rw [e, map_neg, CardMonoCondition.existsCharZeroIsAlgClosed hy i _ (CardMonoCondition.mulMembershipValuationSubringMem hy i), neg_neg]

def CardMonoCondition.aevalEqPolynomial_2 (L : LieLattice n) (δ : FlipCondition n ℚ) (i : Fin (CardMonoCondition.matrixInProof_59 δ).card) : ℂ :=
  if i < CardMonoCondition.valuationSubringInProof_2 δ i then 2 / CardMonoCondition.aevalEqCoeff L δ i else 1

theorem CardMonoCondition.mulEqMin (hy : CardMonoCondition.filterInProof_5 L δ 𝔱) (i : Fin (CardMonoCondition.matrixInProof_59 δ).card) :
    CardMonoCondition.aevalEqPolynomial_2 L δ i * CardMonoCondition.aevalEqPolynomial_2 L δ (CardMonoCondition.valuationSubringInProof_2 δ i) * CardMonoCondition.aevalEqCoeff L δ i = 2 := by
  have h0 := (CardMonoCondition.ofRealEqOne hy i).1
  by_cases h : i < CardMonoCondition.valuationSubringInProof_2 δ i
  · have h' : ¬ CardMonoCondition.valuationSubringInProof_2 δ i < CardMonoCondition.valuationSubringInProof_2 δ (CardMonoCondition.valuationSubringInProof_2 δ i) := by rw [CardMonoCondition.valuationSubringEqI hy]; exact lt_asymm h
    rw [CardMonoCondition.aevalEqPolynomial_2, if_pos h, CardMonoCondition.aevalEqPolynomial_2, if_neg h']; field_simp
  · have h' : CardMonoCondition.valuationSubringInProof_2 δ i < CardMonoCondition.valuationSubringInProof_2 δ (CardMonoCondition.valuationSubringInProof_2 δ i) := by
      rw [CardMonoCondition.valuationSubringEqI hy]; exact lt_of_le_of_ne (not_lt.1 h) (CardMonoCondition.valuationSubringNeI_2 hy i)
    rw [CardMonoCondition.aevalEqPolynomial_2, if_neg h, CardMonoCondition.aevalEqPolynomial_2, if_pos h', CardMonoCondition.valuationSubringIdentity_33 hy]; field_simp

theorem CardMonoCondition.valueNeZero_579 (hy : CardMonoCondition.filterInProof_5 L δ 𝔱) (i : Fin (CardMonoCondition.matrixInProof_59 δ).card) : CardMonoCondition.aevalEqPolynomial_2 L δ i ≠ 0 := by
  intro h; have := CardMonoCondition.mulEqMin hy i; rw [h] at this; simp at this

def CardMonoCondition.z (L : LieLattice n) (δ : FlipCondition n ℚ) (i : Fin (CardMonoCondition.matrixInProof_59 δ).card) : Fin n → ℂ := CardMonoCondition.aevalEqPolynomial_2 L δ i • CardMonoCondition.zzImpl δ (CardMonoCondition.lam δ i)

theorem CardMonoCondition.lamMembership (hy : CardMonoCondition.filterInProof_5 L δ 𝔱) (i : Fin (CardMonoCondition.matrixInProof_59 δ).card) : CardMonoCondition.z L δ i ∈ CardMonoCondition.E δ (CardMonoCondition.lam δ i) :=
  Submodule.smul_mem _ _ (CardMonoCondition.toREqZero hy.hs.hsep (CardMonoCondition.lamMemAevalIdentity i))

theorem CardMonoCondition.rangeIdentity_9 (i : Fin (CardMonoCondition.matrixInProof_59 δ).card) :
    ad L ℂ (CardMonoCondition.z L δ i) *ᵥ CardMonoCondition.z L δ (CardMonoCondition.valuationSubringInProof_2 δ i) = (CardMonoCondition.aevalEqPolynomial_2 L δ i * CardMonoCondition.aevalEqPolynomial_2 L δ (CardMonoCondition.valuationSubringInProof_2 δ i)) • CardMonoCondition.coeffEqF L δ i := by
  simp only [CardMonoCondition.z, CardMonoCondition.coeffEqF, matrixMapSmulEq, smul_mulVec, mulVec_smul, smul_smul]; rw [mul_comm]

def CardMonoCondition.A (hy : CardMonoCondition.filterInProof_5 L δ 𝔱) (i j : Fin (CardMonoCondition.matrixInProof_59 δ).card) : ℤ := Classical.choose ((CardMonoCondition.ofRealEqOne hy i).2 j)

theorem CardMonoCondition.coeffGtIdentity_11 (hy : CardMonoCondition.filterInProof_5 L δ 𝔱) (i j : Fin (CardMonoCondition.matrixInProof_59 δ).card) :
    CardMonoCondition.coeffGt L δ (CardMonoCondition.lam δ j) (ad L ℂ (CardMonoCondition.z L δ i) *ᵥ CardMonoCondition.z L δ (CardMonoCondition.valuationSubringInProof_2 δ i)) = CardMonoCondition.A hy i j ∧ |CardMonoCondition.A hy i j| ≤ n := by
  obtain ⟨e, hb⟩ := Classical.choose_spec ((CardMonoCondition.ofRealEqOne hy i).2 j)
  refine ⟨?_, hb⟩
  rw [CardMonoCondition.rangeIdentity_9, map_smul, smul_eq_mul]
  have hm := CardMonoCondition.mulEqMin hy i
  have h0 := (CardMonoCondition.ofRealEqOne hy i).1
  have e' : 2 * CardMonoCondition.coeffGt L δ (CardMonoCondition.lam δ j) (CardMonoCondition.coeffEqF L δ i) = (CardMonoCondition.A hy i j : ℂ) * CardMonoCondition.aevalEqCoeff L δ i := e
  linear_combination (CardMonoCondition.aevalEqPolynomial_2 L δ i * CardMonoCondition.aevalEqPolynomial_2 L δ (CardMonoCondition.valuationSubringInProof_2 δ i) / 2) * e' + ((CardMonoCondition.A hy i j : ℂ) / 2) * hm

theorem CardMonoCondition.mulRightCancelEq (hy : CardMonoCondition.filterInProof_5 L δ 𝔱) (i : Fin (CardMonoCondition.matrixInProof_59 δ).card) : CardMonoCondition.A hy i i = 2 := by
  obtain ⟨e, -⟩ := Classical.choose_spec ((CardMonoCondition.ofRealEqOne hy i).2 i)
  have h0 := (CardMonoCondition.ofRealEqOne hy i).1
  have : ((CardMonoCondition.A hy i i : ℤ) : ℂ) = 2 := by
    rw [CardMonoCondition.A]; apply mul_right_cancel₀ h0; rw [← e]; rfl
  exact_mod_cast this

def CardMonoCondition.R (hy : CardMonoCondition.filterInProof_5 L δ 𝔱) : MemLineSpanInclData L (K := ℂ) (CardMonoCondition.T 𝔱) where
  m := (CardMonoCondition.matrixInProof_59 δ).card
  z := CardMonoCondition.z L δ
  π i := CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) (CardMonoCondition.lam δ i)
  α i := CardMonoCondition.coeffGt L δ (CardMonoCondition.lam δ i)
  valuationSubringInProof_2 := CardMonoCondition.valuationSubringInProof_2 δ
  A := CardMonoCondition.A hy
  dec y := by
    have hs := hy.hs
    refine ⟨?_, fun i => ?_⟩
    · have h1 : y = CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) 1 *ᵥ y + ∑ l ∈ CardMonoCondition.matrixInProof_59 δ, CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) l *ᵥ y := by
        have := congrArg (· *ᵥ y) (CardMonoCondition.sumEqOne_8 (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentityNeZero_3 δ hs.hsep hs.hn))
        simp only [one_mulVec, sum_mulVec] at this
        rw [← Finset.add_sum_erase _ _ (CardMonoCondition.pullMembership hs)] at this
        exact this.symm
      have h2 : ∑ i, CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) (CardMonoCondition.lam δ i) *ᵥ y = ∑ l ∈ CardMonoCondition.matrixInProof_59 δ, CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) l *ᵥ y :=
        CardMonoCondition.lamEqMatrix_2 (fun l => CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) l *ᵥ y)
      rw [h2]
      have e : y - ∑ l ∈ CardMonoCondition.matrixInProof_59 δ, CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) l *ᵥ y = CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) 1 *ᵥ y := by
        rw [sub_eq_iff_eq_add]; exact h1
      rw [e, ← CardMonoCondition.leAntisymmAckBoundEq hs]; exact CardMonoCondition.aevalIdentityMembership_5 δ hs.hsep (CardMonoCondition.pullMembership hs) y
    · obtain ⟨c, hc⟩ := CardMonoCondition.wIdentity_62 hs (CardMonoCondition.lamMemAevalIdentity i) (CardMonoCondition.lamNeOne_2 i) (CardMonoCondition.aevalIdentityMembership_5 δ hs.hsep (CardMonoCondition.lamMemAevalIdentity i) y)
      rw [hc, show CardMonoCondition.z L δ i = CardMonoCondition.aevalEqPolynomial_2 L δ i • CardMonoCondition.zzImpl δ (CardMonoCondition.lam δ i) from rfl,
        Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (CardMonoCondition.valueNeZero_579 hy i))]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  continuousLinearMapProj i := by
    have hs := hy.hs
    refine ⟨smul_ne_zero (CardMonoCondition.valueNeZero_579 hy i) (CardMonoCondition.inlMembershipInjEqNe (CardMonoCondition.lamMemAevalIdentity i)), CardMonoCondition.aevalIdentityEqV δ (CardMonoCondition.lamMemAevalIdentity i) (CardMonoCondition.lamMembership hy i),
      fun j hj => CardMonoCondition.aevalIdentityEqZero_17 δ (CardMonoCondition.lamMemAevalIdentity j) (CardMonoCondition.lamMemAevalIdentity i) (fun e => hj (CardMonoCondition.injectiveLam e.symm)) (CardMonoCondition.lamMembership hy i),
      fun s h => CardMonoCondition.aevalIdentityEqZero_17 δ (CardMonoCondition.lamMemAevalIdentity i) (CardMonoCondition.pullMembership hs) (CardMonoCondition.lamNeOne_2 i).symm (by rw [CardMonoCondition.leAntisymmAckBoundEq hs]; exact h)⟩
  mulEqDiagonal_2 s h := by
    refine ⟨fun s' h' => CardMonoCondition.differentiableOnIdentity hy.hs h h', fun i => ⟨?_, CardMonoCondition.existsCharZeroIsAlgClosed hy i s h⟩⟩
    simp only [CardMonoCondition.z, mulVec_smul]
    rw [CardMonoCondition.neIffFIff hy.hs (CardMonoCondition.lamMemAevalIdentity i) (CardMonoCondition.lamNeOne_2 i) h, smul_comm]
  inj i j h := (CardMonoCondition.mulEqSubring hy.hs).inj hy.hDetNeZero i j h
  co i := ⟨by rw [CardMonoCondition.rangeIdentity_9]; exact Submodule.smul_mem _ _ (CardMonoCondition.mulMembershipValuationSubringMem hy i), CardMonoCondition.mulRightCancelEq hy i,
    fun j => CardMonoCondition.coeffGtIdentity_11 hy i j⟩

end CharZeroIsAlgClosedCondition_9

section Maps
open PureShimura Polynomial
variable {n : ℕ} {L : LieLattice n} {δ : FlipCondition n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem CardMonoCondition.aevalIdentityMemAdjoin (l : ℂ) : CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) l ∈ Algebra.adjoin ℂ {InvariantKernel.matrixInProof_8 δ} :=
  Polynomial.aeval_mem_adjoin_singleton ℂ (CardMonoCondition.supportEqUpdate δ)

theorem CardMonoCondition.ringHomMapMulVecEq (σ : ℂ →+* ℂ) (M : FlipCondition n ℂ) (w : Fin n → ℂ) : M.map σ *ᵥ (σ ∘ w) = σ ∘ (M *ᵥ w) :=
  funext fun i => (RingHom.map_mulVec σ M w i).symm

theorem CardMonoCondition.resEq_3 (σ : ℂ →+* ℂ) : (CardMonoCondition.supportEqUpdate δ).map σ = CardMonoCondition.supportEqUpdate δ := by
  ext i j; simp [CardMonoCondition.supportEqUpdate]

theorem CardMonoCondition.stepIffMem (σ : ℂ →+* ℂ) {l : ℂ} {w : Fin n → ℂ} (hw : w ∈ CardMonoCondition.E δ l) : σ ∘ w ∈ CardMonoCondition.E δ (σ l) := by
  rw [CardMonoCondition.stepIff] at hw ⊢
  rw [← CardMonoCondition.resEq_3 (δ := δ) σ, CardMonoCondition.ringHomMapMulVecEq, hw]
  funext i; simp

theorem CardMonoCondition.mEqAevalIdentity (hs : CardMonoCondition.mvPolynomialInProof_2 L δ 𝔱) {l : ℂ} (hl : l ∈ CardMonoCondition.aevalIdentity_2 δ) (M : FlipCondition n ℂ) (h1 : ∀ v ∈ CardMonoCondition.E δ l, M *ᵥ v = v)
    (h0 : ∀ μ ∈ CardMonoCondition.aevalIdentity_2 δ, μ ≠ l → ∀ v ∈ CardMonoCondition.E δ μ, M *ᵥ v = 0) : M = CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) l := by
  have key : ∀ N : FlipCondition n ℂ, (∀ v ∈ CardMonoCondition.E δ l, N *ᵥ v = v) → (∀ μ ∈ CardMonoCondition.aevalIdentity_2 δ, μ ≠ l → ∀ v ∈ CardMonoCondition.E δ μ, N *ᵥ v = 0) →
      ∀ y, N *ᵥ y = CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) l *ᵥ y := by
    intro N g1 g0Impl y
    have hy : y = ∑ μ ∈ CardMonoCondition.aevalIdentity_2 δ, CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) μ *ᵥ y := by
      have := congrArg (· *ᵥ y) (CardMonoCondition.sumEqOne_8 (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentityNeZero_3 δ hs.hsep hs.hn))
      simp only [one_mulVec, sum_mulVec] at this
      exact this.symm
    conv_lhs => rw [hy]
    rw [Matrix.mulVec_sum, ← Finset.add_sum_erase _ _ hl, g1 _ (CardMonoCondition.aevalIdentityMembership_5 δ hs.hsep hl y)]
    rw [Finset.sum_eq_zero fun μ hμ => g0Impl μ (Finset.mem_of_mem_erase hμ) (Finset.ne_of_mem_erase hμ) _
      (CardMonoCondition.aevalIdentityMembership_5 δ hs.hsep (Finset.mem_of_mem_erase hμ) y), add_zero]
  have e := key M h1 h0
  ext i j
  have := congrFun (e (Pi.single j 1)) i
  simpa [mulVec_single] using this

theorem CardMonoCondition.aevalIdentityIdentity_47 (hs : CardMonoCondition.mvPolynomialInProof_2 L δ 𝔱) (σ : ℂ ≃+* ℂ) {l : ℂ} (hl : l ∈ CardMonoCondition.aevalIdentity_2 δ) :
    (CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) l).map σ = CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) (σ l) := by
  have hslImpl : σ l ∈ CardMonoCondition.aevalIdentity_2 δ := CardMonoCondition.aevalIdentityMembership_7 σ.toRingHom hl
  have back : ∀ {μ : ℂ} {v : Fin n → ℂ}, v ∈ CardMonoCondition.E δ μ → σ.symm ∘ v ∈ CardMonoCondition.E δ (σ.symm μ) ∧ v = σ ∘ (σ.symm ∘ v) :=
    fun hvImpl => ⟨CardMonoCondition.stepIffMem σ.symm.toRingHom hvImpl, by funext i; simp⟩
  apply CardMonoCondition.mEqAevalIdentity hs hslImpl
  · intro v hvImpl
    obtain ⟨hw, e⟩ := back hvImpl
    rw [σ.symm_apply_apply] at hw
    have h := CardMonoCondition.ringHomMapMulVecEq σ.toRingHom (CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) l) (σ.symm ∘ v)
    rw [CardMonoCondition.aevalIdentityEqV δ hl hw] at h
    have e2 : (σ.toRingHom : ℂ → ℂ) ∘ (σ.symm ∘ v) = v := by funext i; simp
    rw [e2] at h; exact h
  · intro μ hμ hNeInProof v hvImpl
    obtain ⟨hw, e⟩ := back hvImpl
    have h2 : σ.symm μ ≠ l := fun h => hNeInProof (by rw [← h, σ.apply_symm_apply])
    have h := CardMonoCondition.ringHomMapMulVecEq σ.toRingHom (CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) l) (σ.symm ∘ v)
    rw [CardMonoCondition.aevalIdentityEqZero_17 δ hl (CardMonoCondition.aevalIdentityMembership_7 σ.symm.toRingHom hμ) h2 hw] at h
    have e2 : (σ.toRingHom : ℂ → ℂ) ∘ (σ.symm ∘ v) = v := by funext i; simp
    have e3Impl : (σ.toRingHom : ℂ → ℂ) ∘ (0 : Fin n → ℂ) = 0 := by funext i; simp
    rw [e2, e3Impl] at h; exact h

end Maps

section FieldOfModuli
open PureShimura Polynomial
variable {n : ℕ} {L : LieLattice n} {δ : FlipCondition n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem CardMonoCondition.aevalMemAdjoin (S : Subring ℂ) (M : FlipCondition n ℂ) (hM : ∀ k i j, (M ^ k) i j ∈ S) (p : ℂ[X])
    (hp : ∀ k, p.coeff k ∈ S) (i j : Fin n) : aeval M p i j ∈ S := by
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  exact S.sum_mem fun k _ => by rw [Matrix.smul_apply, smul_eq_mul]; exact S.mul_mem (hp k) (hM k i j)

theorem CardMonoCondition.powIdentity_587 (k : ℕ) (i j : Fin n) : (CardMonoCondition.supportEqUpdate δ ^ k) i j = ((δ ^ k) i j : ℂ) := by
  rw [show CardMonoCondition.supportEqUpdate δ = (Rat.castHom ℂ).mapMatrix δ from rfl, ← map_pow]; rfl

theorem CardMonoCondition.lagrangeMemK (K : Subfield ℂ) {S : Finset ℂ} (hS : ∀ μ ∈ S, μ ∈ K) (l : ℂ) (hl : l ∈ K) (k : ℕ) :
    (Lagrange.basis S id l).coeff k ∈ K := by
  have hC : ∀ c ∈ K, C c ∈ liftsRing K.subtype := fun c hc => by
    rw [← lifts_iff_liftsRing]; exact ⟨C ⟨c, hc⟩, by simp⟩
  have hX : (X : ℂ[X]) ∈ liftsRing K.subtype := by rw [← lifts_iff_liftsRing]; exact X_mem_lifts _
  have : Lagrange.basis S id l ∈ liftsRing K.subtype := by
    unfold Lagrange.basis
    refine Subring.prod_mem _ fun μ hμ => ?_
    have hμ' := hS μ (Finset.mem_of_mem_erase hμ)
    unfold Lagrange.basisDivisor
    exact Subring.mul_mem _ (hC _ (K.inv_mem (K.sub_mem hl hμ'))) (Subring.sub_mem _ hX (hC _ hμ'))
  rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts] at this
  obtain ⟨c, hc⟩ := this k
  rw [← hc]; exact c.2

theorem CardMonoCondition.aevalIdentityMemK (K : Subfield ℂ) (hK : ∀ μ ∈ CardMonoCondition.aevalIdentity_2 δ, μ ∈ K) {l : ℂ} (hl : l ∈ CardMonoCondition.aevalIdentity_2 δ) (i j : Fin n) :
    CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) l i j ∈ K :=
  CardMonoCondition.aevalMemAdjoin K.toSubring _ (fun k i j => by rw [CardMonoCondition.powIdentity_587]; exact SubfieldClass.ratCast_mem K _) _
    (CardMonoCondition.lagrangeMemK K hK l (hK l hl)) i j

theorem CardMonoCondition.kMembership_25 (K : Subfield ℂ) {M : FlipCondition n ℂ} {v : Fin n → ℂ} (hM : ∀ i j, M i j ∈ K) (hvImpl : ∀ j, v j ∈ K)
    (i : Fin n) : (M *ᵥ v) i ∈ K := by
  simp only [mulVec, dotProduct]; exact K.sum_mem fun j _ => K.mul_mem (hM i j) (hvImpl j)

theorem CardMonoCondition.kMembership_16 (K : Subfield ℂ) (hK : ∀ μ ∈ CardMonoCondition.aevalIdentity_2 δ, μ ∈ K) {l : ℂ} (hl : l ∈ CardMonoCondition.aevalIdentity_2 δ) (k : Fin n) :
    CardMonoCondition.zzImpl δ l k ∈ K := by
  unfold CardMonoCondition.zzImpl; split_ifs with h
  · exact CardMonoCondition.kMembership_25 K (CardMonoCondition.aevalIdentityMemK K hK hl) (fun j => by rw [Pi.single_apply]; split_ifs; exacts [K.one_mem, K.zero_mem]) k
  · exact K.zero_mem

theorem CardMonoCondition.kMembership_24 (K : Subfield ℂ) {v : Fin n → ℂ} (hvImpl : ∀ j, v j ∈ K) (i j : Fin n) : ad L ℂ v i j ∈ K := by
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact K.sum_mem fun k _ => K.mul_mem (hvImpl k) (intCast_mem K _)

theorem CardMonoCondition.coeffGtMemK (K : Subfield ℂ) (hK : ∀ μ ∈ CardMonoCondition.aevalIdentity_2 δ, μ ∈ K) {l : ℂ} (hl : l ∈ CardMonoCondition.aevalIdentity_2 δ) {y : Fin n → ℂ}
    (hy : ∀ j, y j ∈ K) : CardMonoCondition.coeffGt L δ l y ∈ K := by
  unfold CardMonoCondition.coeffGt; split_ifs with h
  · show (ad L ℂ y *ᵥ CardMonoCondition.zzImpl δ l) h.choose / CardMonoCondition.zzImpl δ l h.choose ∈ K
    exact K.div_mem (CardMonoCondition.kMembership_25 K (CardMonoCondition.kMembership_24 K hy) (CardMonoCondition.kMembership_16 K hK hl) _) (CardMonoCondition.kMembership_16 K hK hl _)
  · simp only [LinearMap.zero_apply]; exact K.zero_mem

theorem CardMonoCondition.kMembership_9 (K : Subfield ℂ) (hK : ∀ μ ∈ CardMonoCondition.aevalIdentity_2 δ, μ ∈ K) (i : Fin (CardMonoCondition.matrixInProof_59 δ).card) (k : Fin n) :
    CardMonoCondition.z L δ i k ∈ K := by
  have hz := fun j => CardMonoCondition.kMembership_16 K hK (CardMonoCondition.lamMemAevalIdentity (δ := δ) j)
  have hscImpl : CardMonoCondition.aevalEqPolynomial_2 L δ i ∈ K := by
    unfold CardMonoCondition.aevalEqPolynomial_2; split_ifs
    · have h2 : (2 : ℂ) ∈ K := by simpa [one_add_one_eq_two] using K.add_mem K.one_mem K.one_mem
      exact K.div_mem h2 (CardMonoCondition.coeffGtMemK K hK (CardMonoCondition.lamMemAevalIdentity i) (CardMonoCondition.kMembership_25 K (CardMonoCondition.kMembership_24 K (hz i)) (hz (CardMonoCondition.valuationSubringInProof_2 δ i))))
    · exact K.one_mem
  simp only [CardMonoCondition.z, Pi.smul_apply, smul_eq_mul]
  exact K.mul_mem hscImpl (hz i k)

theorem CardMonoCondition.intermediateFieldMembership_3 (μ : ℂ) (h : μ ∈ CardMonoCondition.aevalIdentity_2 δ) : μ ∈ (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)).toSubfield :=
  IntermediateField.subset_adjoin ℚ _ ((mem_rootSet).2 ⟨minpoly.ne_zero (CardMonoCondition.int δ), (CardMonoCondition.aevalIdentityIffValuationBound δ).1 h⟩)

end FieldOfModuli

section resInProof_31
open PureShimura Polynomial
variable {n : ℕ} {δ : FlipCondition n ℚ} {N : ℕ} {A : FlipCondition n ℤ}

theorem CardMonoCondition.isIntegralMemCoeff {s : Finset ℂ} {r : ℂ → ℂ} (h : ∀ l ∈ s, IsIntegral ℤ (r l)) (k : ℕ) :
    IsIntegral ℤ ((∏ l ∈ s, (X - C (r l))).coeff k) := by
  have : (∏ l ∈ s, (X - C (r l))) ∈ liftsRing (integralClosure ℤ ℂ).toSubring.subtype := by
    refine Subring.prod_mem _ fun l hl => Subring.sub_mem _ ?_ ?_
    · rw [← lifts_iff_liftsRing]; exact X_mem_lifts _
    · rw [← lifts_iff_liftsRing]; exact ⟨C ⟨r l, h l hl⟩, by simp only [coe_mapRingHom, map_C]; rfl⟩
  rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts] at this
  obtain ⟨c, hc⟩ := this k
  rw [← hc]; exact c.2

theorem CardMonoCondition.castInProof_2 (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) : A.map (Int.cast : ℤ → ℂ) = (N : ℂ) • CardMonoCondition.supportEqUpdate δ := by
  ext i j
  have := congrFun (congrFun hA i) j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
  simp only [CardMonoCondition.supportEqUpdate, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  exact_mod_cast this

theorem CardMonoCondition.isIntegralInProof_38 (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) {l : ℂ} (hl : l ∈ CardMonoCondition.aevalIdentity_2 δ) :
    IsIntegral ℤ ((N : ℂ) * l) := by
  obtain ⟨v, hv0Impl, hvImpl⟩ := CardMonoCondition.existsAevalCharpoly δ hl
  have hAv : A.map (Int.castRingHom ℂ) *ᵥ v = ((N : ℂ) * l) • v := by
    rw [show A.map (Int.castRingHom ℂ) = A.map (Int.cast : ℤ → ℂ) from rfl, CardMonoCondition.castInProof_2 hA, smul_mulVec, hvImpl, smul_smul]
  have h1 := Matrix.aeval_self_charpoly (A.map (Int.castRingHom ℂ))
  rw [Matrix.charpoly_map] at h1
  have h2 := CardMonoCondition.aevalEqEval_81 _ (A.charpoly.map (Int.castRingHom ℂ)) hAv
  rw [h1, zero_mulVec] at h2
  have h3 : aeval ((N : ℂ) * l) (A.charpoly.map (Int.castRingHom ℂ)) = 0 := by
    rcases smul_eq_zero.1 h2.symm with h | h
    · exact h
    · exact absurd h hv0Impl
  refine ⟨A.charpoly, A.charpoly_monic, ?_⟩
  rw [aeval_def, eval₂_map] at h3
  rw [← h3]; congr 1

theorem CardMonoCondition.minpolyEqAevalIdentity (hsep : (minpoly ℚ δ).Separable) :
    (minpoly ℚ δ).map (algebraMap ℚ ℂ) = ∏ l ∈ CardMonoCondition.aevalIdentity_2 δ, (X - C l) := by
  have hm : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).Monic := (minpoly.monic (CardMonoCondition.int δ)).map _
  have hc := (splits_iff_card_roots).1 (CardMonoCondition.minpolyAlgebraMap_2 δ)
  have hnd : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).roots.Nodup := nodup_roots (hsep.map)
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hc]
  rw [Finset.prod_eq_multiset_prod]
  congr 2
  rw [CardMonoCondition.aevalIdentity_2, aroots, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]

theorem CardMonoCondition.aevalIdentityIdentity_6 (hN : 0 < N) (hsep : (minpoly ℚ δ).Separable) :
    ∏ l ∈ CardMonoCondition.aevalIdentity_2 δ, (X - C ((N : ℂ) * l)) =
      (C ((N : ℚ) ^ (CardMonoCondition.aevalIdentity_2 δ).card) * (minpoly ℚ δ).comp (C ((N : ℚ)⁻¹) * X)).map (algebraMap ℚ ℂ) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Polynomial.map_mul, map_C, Polynomial.map_comp, CardMonoCondition.minpolyEqAevalIdentity hsep, prod_comp, Polynomial.map_mul, map_C, map_X]
  simp only [sub_comp, X_comp, C_comp, map_pow, map_natCast, map_inv₀, C_pow]
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [show ((N : ℂ[X])) = C (N : ℂ) from (map_natCast C N).symm, mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hN', C_1, one_mul, ← C_mul]

theorem CardMonoCondition.aevalIdentityIdentity_115 (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) (hN : 0 < N) (hsep : (minpoly ℚ δ).Separable) (k : ℕ) :
    ∃ z : ℤ, (∏ l ∈ CardMonoCondition.aevalIdentity_2 δ, (X - C ((N : ℂ) * l))).coeff k = (z : ℂ) := by
  have hi := CardMonoCondition.isIntegralMemCoeff (r := fun l => (N : ℂ) * l) (fun l hl => CardMonoCondition.isIntegralInProof_38 hA hl) k
  rw [CardMonoCondition.aevalIdentityIdentity_6 hN hsep, coeff_map] at hi ⊢
  have hq := (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ ℂ) (algebraMap ℚ ℂ).injective).1 hi
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hq
  exact ⟨z, by rw [← hz]; simp⟩

theorem CardMonoCondition.castRingHomEqAevalIdentity (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) (hN : 0 < N) (hsep : (minpoly ℚ δ).Separable) :
    ∃ G : ℤ[X], G.map (Int.castRingHom ℂ) = ∏ l ∈ CardMonoCondition.aevalIdentity_2 δ, (X - C ((N : ℂ) * l)) ∧
      G.natDegree = (CardMonoCondition.aevalIdentity_2 δ).card := by
  have hl : (∏ l ∈ CardMonoCondition.aevalIdentity_2 δ, (X - C ((N : ℂ) * l))) ∈ lifts (Int.castRingHom ℂ) := by
    rw [lifts_iff_coeff_lifts]; intro k
    obtain ⟨z, hz⟩ := CardMonoCondition.aevalIdentityIdentity_115 hA hN hsep k
    exact ⟨z, by rw [hz]; simp⟩
  have hm : (∏ l ∈ CardMonoCondition.aevalIdentity_2 δ, (X - C ((N : ℂ) * l))).Monic := monic_prod_of_monic _ _ fun l _ => monic_X_sub_C _
  obtain ⟨G, hG, hd, -⟩ := lifts_and_natDegree_eq_and_monic hl hm
  refine ⟨G, hG, ?_⟩
  rw [hd, natDegree_prod_of_monic _ _ (fun l _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

end resInProof_31

section Res
open PureShimura Polynomial
variable {n : ℕ} {δ : FlipCondition n ℚ} {N : ℕ} {A : FlipCondition n ℤ}

theorem CardMonoCondition.aevalIdentityIdentity_49 (δ : FlipCondition n ℚ) (N : ℕ) : ∏ μ ∈ CardMonoCondition.aevalIdentity_2 δ, (X - C ((N : ℂ) * μ)) =
    (((CardMonoCondition.aevalIdentity_2 δ).val.map (fun μ => (N : ℂ) * μ)).map (fun a => X - C a)).prod := by
  rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl

theorem CardMonoCondition.evalEqAevalIdentity_2 (hN : 0 < N) {l : ℂ} (hl : l ∈ CardMonoCondition.aevalIdentity_2 δ) :
    eval ((N : ℂ) * l) (derivative (∏ μ ∈ CardMonoCondition.aevalIdentity_2 δ, (X - C ((N : ℂ) * μ)))) =
      ∏ μ ∈ (CardMonoCondition.aevalIdentity_2 δ).erase l, ((N : ℂ) * l - N * μ) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hinj : Function.Injective (fun μ : ℂ => (N : ℂ) * μ) := mul_right_injective₀ hN'
  rw [CardMonoCondition.aevalIdentityIdentity_49, eval_multiset_prod_X_sub_C_derivative (Multiset.mem_map_of_mem _ hl),
    ← Multiset.map_erase _ hinj, Multiset.map_map, Finset.prod_eq_multiset_prod, Finset.erase_val]
  rfl

theorem CardMonoCondition.evalEqZero_137 {l : ℂ} (hl : l ∈ CardMonoCondition.aevalIdentity_2 δ) : eval ((N : ℂ) * l) (∏ μ ∈ CardMonoCondition.aevalIdentity_2 δ, (X - C ((N : ℂ) * μ))) = 0 := by
  rw [eval_prod]; exact Finset.prod_eq_zero hl (by simp)

theorem CardMonoCondition.evalNeZero_4 (hN : 0 < N) {l : ℂ} (hl : l ∈ CardMonoCondition.aevalIdentity_2 δ) :
    eval ((N : ℂ) * l) (derivative (∏ μ ∈ CardMonoCondition.aevalIdentity_2 δ, (X - C ((N : ℂ) * μ)))) ≠ 0 := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [CardMonoCondition.evalEqAevalIdentity_2 hN hl, Finset.prod_ne_zero_iff]
  intro μ hμ
  rw [sub_ne_zero]
  exact fun e => Finset.ne_of_mem_erase hμ (mul_left_cancel₀ hN' e).symm

theorem CardMonoCondition.evalLeAevalIdentity (hu : ∀ l ∈ CardMonoCondition.aevalIdentity_2 δ, ‖l‖ = 1) (hN : 0 < N) {l : ℂ} (hl : l ∈ CardMonoCondition.aevalIdentity_2 δ) :
    ‖eval ((N : ℂ) * l) (derivative (∏ μ ∈ CardMonoCondition.aevalIdentity_2 δ, (X - C ((N : ℂ) * μ))))‖ ≤ (2 * N : ℝ) ^ (CardMonoCondition.aevalIdentity_2 δ).card := by
  rw [CardMonoCondition.evalEqAevalIdentity_2 hN hl, norm_prod]
  have h1 : (1 : ℝ) ≤ 2 * N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  calc ∏ μ ∈ (CardMonoCondition.aevalIdentity_2 δ).erase l, ‖(N : ℂ) * l - N * μ‖ ≤ ∏ _μ ∈ (CardMonoCondition.aevalIdentity_2 δ).erase l, (2 * N : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun μ hμ => ?_
        calc ‖(N : ℂ) * l - N * μ‖ ≤ ‖(N : ℂ) * l‖ + ‖(N : ℂ) * μ‖ := norm_sub_le _ _
          _ = 2 * N := by
            rw [norm_mul, norm_mul, hu l hl, hu μ (Finset.mem_of_mem_erase hμ), Complex.norm_natCast]; ring
    _ = (2 * N : ℝ) ^ ((CardMonoCondition.aevalIdentity_2 δ).erase l).card := Finset.prod_const _
    _ ≤ (2 * N : ℝ) ^ (CardMonoCondition.aevalIdentity_2 δ).card := pow_le_pow_right₀ h1 (Finset.card_erase_le)

theorem CardMonoCondition.prodMemAevalIdentity_2 (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) (hN : 0 < N) {l : ℂ} (hl : l ∈ CardMonoCondition.aevalIdentity_2 δ) :
    CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) l = (eval ((N : ℂ) * l) (derivative (∏ μ ∈ CardMonoCondition.aevalIdentity_2 δ, (X - C ((N : ℂ) * μ)))))⁻¹ •
      aeval (A.map (Int.cast : ℤ → ℂ)) (∏ μ ∈ (CardMonoCondition.aevalIdentity_2 δ).erase l, (X - C ((N : ℂ) * μ))) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set S := (CardMonoCondition.aevalIdentity_2 δ).erase l
  have hb : Lagrange.basis (CardMonoCondition.aevalIdentity_2 δ) id l = C (∏ μ ∈ S, (l - μ))⁻¹ * ∏ μ ∈ S, (X - C μ) := by
    unfold Lagrange.basis Lagrange.basisDivisor
    rw [Finset.prod_mul_distrib, ← map_prod C, Finset.prod_inv_distrib]; rfl
  have hc : (∏ μ ∈ S, (X - C ((N : ℂ) * μ))).comp (C (N : ℂ) * X) = C ((N : ℂ) ^ S.card) * ∏ μ ∈ S, (X - C μ) := by
    rw [prod_comp]; simp only [sub_comp, X_comp, C_comp]
    rw [C_pow, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun μ _ => ?_
    rw [mul_sub, ← C_mul]
  have hd : eval ((N : ℂ) * l) (derivative (∏ μ ∈ CardMonoCondition.aevalIdentity_2 δ, (X - C ((N : ℂ) * μ)))) = (N : ℂ) ^ S.card * ∏ μ ∈ S, (l - μ) := by
    rw [CardMonoCondition.evalEqAevalIdentity_2 hN hl, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun μ _ => by ring
  have hP : ∏ μ ∈ S, (l - μ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun μ hμ => sub_ne_zero.2 (Finset.ne_of_mem_erase hμ).symm
  have hq : aeval (CardMonoCondition.supportEqUpdate δ) (C (N : ℂ) * X) = A.map (Int.cast : ℤ → ℂ) := by
    rw [map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, CardMonoCondition.castInProof_2 hA]
  have hbasis : Lagrange.basis (CardMonoCondition.aevalIdentity_2 δ) id l = C ((N : ℂ) ^ S.card * ∏ μ ∈ S, (l - μ))⁻¹ *
      (∏ μ ∈ S, (X - C ((N : ℂ) * μ))).comp (C (N : ℂ) * X) := by
    rw [hb, hc, ← mul_assoc, ← C_mul]
    congr 2
    rw [mul_inv, mul_comm ((N : ℂ) ^ S.card)⁻¹, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hN'), mul_one]
  rw [CardMonoCondition.inlGtInr, hbasis, map_mul, aeval_C, aeval_comp, hq, hd, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

theorem CardMonoCondition.prodMemAevalIdentity (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) {l : ℂ} (i j : Fin n) :
    IsIntegral ℤ (aeval (A.map (Int.cast : ℤ → ℂ)) (∏ μ ∈ (CardMonoCondition.aevalIdentity_2 δ).erase l, (X - C ((N : ℂ) * μ))) i j) :=
  CardMonoCondition.aevalMemAdjoin (integralClosure ℤ ℂ).toSubring _
    (fun k i j => by
      rw [show A.map (Int.cast : ℤ → ℂ) = (Int.castRingHom ℂ).mapMatrix A from rfl, ← map_pow]
      exact isIntegral_algebraMap)
    _ (CardMonoCondition.isIntegralMemCoeff (r := fun μ => (N : ℂ) * μ) fun μ hμ => CardMonoCondition.isIntegralInProof_38 hA (Finset.mem_of_mem_erase hμ)) i j

end Res

section resInProof_33
open PureShimura Polynomial
variable {n : ℕ} {δ : FlipCondition n ℚ} {N : ℕ} {A : FlipCondition n ℤ}

theorem CardMonoCondition.finrankBound (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) (hN : 0 < N) (hsep : (minpoly ℚ δ).Separable)
    (hn : 0 < n) (hu : ∀ l ∈ CardMonoCondition.aevalIdentity_2 δ, ‖l‖ = 1) :
    ∃ r : ℕ, 0 < r ∧ (r : ℝ) ≤ (2 * N : ℝ) ^ ((CardMonoCondition.aevalIdentity_2 δ).card * (CardMonoCondition.aevalIdentity_2 δ).card) ∧
      ∀ l ∈ CardMonoCondition.aevalIdentity_2 δ, ∀ i j, IsIntegral ℤ ((r : ℂ) * CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) l i j) := by
  obtain ⟨G, hG, differentiableAtInProof_33⟩ := CardMonoCondition.castRingHomEqAevalIdentity hA hN hsep
  have hd0Impl : (CardMonoCondition.aevalIdentity_2 δ).card ≠ 0 := (Finset.card_pos.2 (CardMonoCondition.aevalIdentityNeZero_3 δ hsep hn)).ne'
  have hG' : (derivative G).natDegree ≤ (CardMonoCondition.aevalIdentity_2 δ).card - 1 := by rw [← differentiableAtInProof_33]; exact natDegree_derivative_le G
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant G (derivative G) differentiableAtInProof_33.le hG' (Or.inl hd0Impl)
  have hmapImpl := congrArg (Polynomial.map (Int.castRingHom ℂ)) hpq
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, ← derivative_map, hG] at hmapImpl
  have hkeyImpl : ∀ l ∈ CardMonoCondition.aevalIdentity_2 δ, ((G.resultant (derivative G) (CardMonoCondition.aevalIdentity_2 δ).card ((CardMonoCondition.aevalIdentity_2 δ).card - 1) : ℤ) : ℂ) =
      eval ((N : ℂ) * l) (derivative (∏ μ ∈ CardMonoCondition.aevalIdentity_2 δ, (X - C ((N : ℂ) * μ)))) *
        eval ((N : ℂ) * l) (q.map (Int.castRingHom ℂ)) := by
    intro l hl
    have := congrArg (eval ((N : ℂ) * l)) hmapImpl
    rw [eval_add, eval_mul, eval_mul, CardMonoCondition.evalEqZero_137 hl, zero_mul, zero_add, eval_C] at this
    rw [this, eq_intCast]
  have hmonImpl : (∏ μ ∈ CardMonoCondition.aevalIdentity_2 δ, (X - C ((N : ℂ) * μ))).Monic := monic_prod_of_monic _ _ fun l _ => monic_X_sub_C _
  have hgd : (∏ μ ∈ CardMonoCondition.aevalIdentity_2 δ, (X - C ((N : ℂ) * μ))).natDegree = (CardMonoCondition.aevalIdentity_2 δ).card := by
    rw [natDegree_prod_of_monic _ _ (fun l _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have hprodImpl : ((G.resultant (derivative G) (CardMonoCondition.aevalIdentity_2 δ).card ((CardMonoCondition.aevalIdentity_2 δ).card - 1) : ℤ) : ℂ) =
      ∏ l ∈ CardMonoCondition.aevalIdentity_2 δ, eval ((N : ℂ) * l) (derivative (∏ μ ∈ CardMonoCondition.aevalIdentity_2 δ, (X - C ((N : ℂ) * μ)))) := by
    have e1 := resultant_map_map G (derivative G) (CardMonoCondition.aevalIdentity_2 δ).card ((CardMonoCondition.aevalIdentity_2 δ).card - 1) (Int.castRingHom ℂ)
    rw [← derivative_map, hG, eq_intCast] at e1
    have e2 := resultant_eq_prod_eval (∏ μ ∈ CardMonoCondition.aevalIdentity_2 δ, (X - C ((N : ℂ) * μ)))
      (derivative (∏ μ ∈ CardMonoCondition.aevalIdentity_2 δ, (X - C ((N : ℂ) * μ)))) ((CardMonoCondition.aevalIdentity_2 δ).card - 1)
      (by have := natDegree_derivative_le (∏ μ ∈ CardMonoCondition.aevalIdentity_2 δ, (X - C ((N : ℂ) * μ))); rwa [hgd] at this)
      (IsAlgClosed.splits _)
    rw [hgd, hmonImpl.leadingCoeff, one_pow, one_mul] at e2
    rw [← e1, e2]
    have hroots : (∏ μ ∈ CardMonoCondition.aevalIdentity_2 δ, (X - C ((N : ℂ) * μ))).roots = (CardMonoCondition.aevalIdentity_2 δ).val.map (fun μ => (N : ℂ) * μ) := by
      rw [CardMonoCondition.aevalIdentityIdentity_49, roots_multiset_prod_X_sub_C]
    rw [hroots, Multiset.map_map]
    exact Finset.prod_map_val _ _
  set Res := G.resultant (derivative G) (CardMonoCondition.aevalIdentity_2 δ).card ((CardMonoCondition.aevalIdentity_2 δ).card - 1)
  have hR0Impl : (Res : ℂ) ≠ 0 := by
    rw [hprodImpl, Finset.prod_ne_zero_iff]; exact fun l hl => CardMonoCondition.evalNeZero_4 hN hl
  refine ⟨Res.natAbs, Int.natAbs_pos.2 (by exact_mod_cast hR0Impl), ?_, ?_⟩
  · have e : (Res.natAbs : ℝ) = ‖(Res : ℂ)‖ := by rw [Complex.norm_intCast]; push_cast [Nat.cast_natAbs]; rfl
    rw [e, hprodImpl, norm_prod, pow_mul]
    calc ∏ l ∈ CardMonoCondition.aevalIdentity_2 δ, ‖eval ((N : ℂ) * l) (derivative (∏ μ ∈ CardMonoCondition.aevalIdentity_2 δ, (X - C ((N : ℂ) * μ))))‖
        ≤ ∏ _l ∈ CardMonoCondition.aevalIdentity_2 δ, (2 * N : ℝ) ^ (CardMonoCondition.aevalIdentity_2 δ).card :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l hl => CardMonoCondition.evalLeAevalIdentity hu hN hl
      _ = _ := Finset.prod_const _
  · intro l hl i j
    have hQ : IsIntegral ℤ (eval ((N : ℂ) * l) (q.map (Int.castRingHom ℂ))) := by
      have h : IsIntegral ℤ ((integralClosure ℤ ℂ).val (aeval (⟨_, CardMonoCondition.isIntegralInProof_38 hA hl⟩ : integralClosure ℤ ℂ) q)) :=
        (aeval (⟨_, CardMonoCondition.isIntegralInProof_38 hA hl⟩ : integralClosure ℤ ℂ) q).2
      rw [← algebraMap_int_eq, eval_map_algebraMap]
      have e := Polynomial.aeval_algHom_apply (integralClosure ℤ ℂ).val (⟨_, CardMonoCondition.isIntegralInProof_38 hA hl⟩ : integralClosure ℤ ℂ) q
      rw [← e] at h
      exact h
    have hmainImpl : IsIntegral ℤ ((Res : ℂ) * CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) l i j) := by
      have key : ∀ a b c : ℂ, a ≠ 0 → a * b * (a⁻¹ * c) = b * c := fun a b c ha => by field_simp
      rw [CardMonoCondition.prodMemAevalIdentity_2 hA hN hl, Matrix.smul_apply, smul_eq_mul, hkeyImpl l hl, key _ _ _ (CardMonoCondition.evalNeZero_4 hN hl)]
      exact hQ.mul (CardMonoCondition.prodMemAevalIdentity hA i j)
    have e : ((Res.natAbs : ℕ) : ℂ) = ((|Res| : ℤ) : ℂ) := by rw [← Int.natCast_natAbs, Int.cast_natCast]
    rcases abs_choice Res with h | h
    · rw [e, h]; exact hmainImpl
    · rw [e, h, Int.cast_neg, neg_mul]; exact hmainImpl.neg

end resInProof_33

section submoduleCompletion
open PureShimura
variable {n : ℕ} {L : LieLattice n} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem CardMonoCondition.pushNegEnd (R : MemLineSpanInclData L (K := ℂ) (CardMonoCondition.T 𝔱)) {c : ℕ} {a : Fin n → ℂ} (ha : a ∈ CardMonoCondition.T 𝔱) (hz : Zd L c a)
    (i : Fin R.m) : ∃ k : ℤ, R.α i a = k := by
  by_contra h
  push_neg at h
  have hvImpl : R.z i ∈ Module.End.eigenspace (ad L ℂ a).mulVecLin (R.α i a) := by
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]; exact ((R.mulEqDiagonal_2 a ha).2 i).1
  have htop : R.z i ∈ ⨆ k ∈ Set.Icc (-c : ℤ) c, wt L a k := by rw [hz]; exact Submodule.mem_top
  have hle : (⨆ k ∈ Set.Icc (-c : ℤ) c, wt L a k) ≤
      ⨆ μ, ⨆ (_ : μ ≠ R.α i a), Module.End.eigenspace (ad L ℂ a).mulVecLin μ :=
    iSup₂_le fun k _ => le_iSup₂_of_le (k : ℂ) (fun e => h k e.symm) le_rfl
  have hdis := Module.End.eigenspaces_iSupIndep (ad L ℂ a).mulVecLin (R.α i a)
  exact (R.continuousLinearMapProj i).1 (Submodule.disjoint_def.1 hdis _ hvImpl (hle htop))

theorem CardMonoCondition.singleIdentity_3 (R : MemLineSpanInclData L (K := ℂ) (CardMonoCondition.T 𝔱)) {a : Fin n → ℂ} (ha : a ∈ CardMonoCondition.T 𝔱) :
    ad L ℂ a = ∑ i, R.α i a • R.π i := by
  have key : ∀ y, ad L ℂ a *ᵥ y = (∑ i, R.α i a • R.π i) *ᵥ y := by
    intro y
    obtain ⟨ht, hs⟩ := R.dec y
    have e : y = (y - ∑ i, R.π i *ᵥ y) + ∑ i, R.π i *ᵥ y := by abel
    rw [sum_mulVec]
    conv_lhs => rw [e]
    rw [mulVec_add, (R.mulEqDiagonal_2 a ha).1 _ ht, zero_add, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (hs i)
    rw [smul_mulVec, ← hb, mulVec_smul, ((R.mulEqDiagonal_2 a ha).2 i).1, smul_comm]
  ext i j
  have := congrFun (key (Pi.single j 1)) i
  simpa [mulVec_single] using this

theorem CardMonoCondition.starIdentity_18 (a : Fin n → ℂ) : ad L ℂ (star a) = (ad L ℂ a).map star := by
  ext i j
  simp [ad, Matrix.sum_apply]

theorem CardMonoCondition.detIdentity_3 (hp : (isKillingDistinct L ℚ).det ≠ 0) : (isKillingDistinct L ℂ)⁻¹ = ((isKillingDistinct L ℚ)⁻¹).map (Rat.cast : ℚ → ℂ) := by
  apply Matrix.inv_eq_right_inv
  have hk : isKillingDistinct L ℂ = (Rat.castHom ℂ).mapMatrix (isKillingDistinct L ℚ) := by ext i j; simp [isKillingDistinct]
  rw [hk, show ((isKillingDistinct L ℚ)⁻¹).map (Rat.cast : ℚ → ℂ) = (Rat.castHom ℂ).mapMatrix (isKillingDistinct L ℚ)⁻¹ from rfl, ← map_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hp), map_one]

theorem CardMonoCondition.grImpl (R : MemLineSpanInclData L (K := ℂ) (CardMonoCondition.T 𝔱)) {J : Fin n → ℝ} (hp : J ∈ pts L) (hinv : Function.Involutive R.valuationSubringInProof_2)
    (hst : ∀ i, (R.π i).map star = R.π (R.valuationSubringInProof_2 i)) (K : Subfield ℂ) (hK : ∀ i j k, R.π i j k ∈ K)
    (c : ℕ) (a : Fin n → ℂ) (ha : a ∈ CardMonoCondition.T 𝔱) (hz : Zd L c a) : star a = -a ∧ ∀ j, a j ∈ K := by
  choose k hk using CardMonoCondition.pushNegEnd R ha hz
  have hByIdentity_825 : ∀ p r, ad L ℂ a p r ∈ K := by
    intro p r
    rw [CardMonoCondition.singleIdentity_3 R ha, Matrix.sum_apply]
    exact K.sum_mem fun i _ => by rw [Matrix.smul_apply, smul_eq_mul, hk]; exact K.mul_mem (intCast_mem K _) (hK i p r)
  refine ⟨?_, ?_⟩
  · apply injectiveLieAlgebra hp
    rw [CardMonoCondition.starIdentity_18, matrixMapNegEq, CardMonoCondition.singleIdentity_3 R ha]
    have e2 : ∀ i, ((k (R.valuationSubringInProof_2 i) : ℤ) : ℂ) = -(k i : ℂ) := fun i => by
      rw [← hk, ← hk, ((R.mulEqDiagonal_2 a ha).2 i).2]
    have term : ∀ i, (starRingEnd ℂ).mapMatrix (R.α i a • R.π i) = ((k i : ℤ) : ℂ) • R.π (R.valuationSubringInProof_2 i) := by
      intro i; rw [← hst i, hk i]; ext p r
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        smul_eq_mul, map_mul, map_intCast]; rfl
    have rhs : -(∑ i, R.α i a • R.π i) = ∑ i, ((k i : ℤ) : ℂ) • R.π (R.valuationSubringInProof_2 i) := by
      simp_rw [hk]
      rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp hinv.toPerm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Function.Involutive.coe_toPerm, e2, neg_smul, neg_neg]
    rw [rhs, show (∑ i, R.α i a • R.π i).map star = (starRingEnd ℂ).mapMatrix (∑ i, R.α i a • R.π i) from rfl, map_sum]
    exact Finset.sum_congr rfl fun i _ => term i
  · have hdetImpl : (isKillingDistinct L ℚ).det ≠ 0 := detNeZero hp
    have hC : (isKillingDistinct L ℂ).det ≠ 0 := detNeZero hp
    have e : a = (isKillingDistinct L ℂ)⁻¹ *ᵥ (isKillingDistinct L ℂ *ᵥ a) := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hC), one_mulVec]
    have hvImpl : ∀ q, (isKillingDistinct L ℂ *ᵥ a) q ∈ K := by
      intro q
      have h1 : (isKillingDistinct L ℂ *ᵥ a) q = Pi.single q 1 ⬝ᵥ isKillingDistinct L ℂ *ᵥ a := by rw [single_dotProduct, one_mul]
      rw [h1, traceIdentity, Matrix.trace]
      refine K.sum_mem fun j _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine K.sum_mem fun k _ => K.mul_mem (CardMonoCondition.kMembership_24 K (fun m => ?_) j k) (hByIdentity_825 k j)
      rw [Pi.single_apply]; split_ifs; exacts [K.one_mem, K.zero_mem]
    intro j
    rw [e]
    refine CardMonoCondition.kMembership_25 K (fun p r => ?_) hvImpl j
    rw [CardMonoCondition.detIdentity_3 hdetImpl, Matrix.map_apply]; exact SubfieldClass.ratCast_mem K _

end submoduleCompletion

section FiniteDimensionalStarCondition
open PureShimura Polynomial
variable {n : ℕ} {L : LieLattice n} {δ : FlipCondition n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem CardMonoCondition.minpolyEqAevalIdentity_2 (δ : FlipCondition n ℚ) : (minpoly ℚ δ).rootSet ℂ = ↑(CardMonoCondition.aevalIdentity_2 δ) := by
  ext l; rw [Finset.mem_coe, CardMonoCondition.aevalIdentityIffValuationBound, mem_rootSet]
  exact ⟨fun h => h.2, fun h => ⟨minpoly.ne_zero (CardMonoCondition.int δ), h⟩⟩

theorem CardMonoCondition.matrixPos_2 (hy : CardMonoCondition.filterInProof_5 L δ 𝔱) {J : Fin n → ℝ} (hp : J ∈ pts L) : 0 < (CardMonoCondition.matrixInProof_59 δ).card := by
  by_contra h0
  have hm : (CardMonoCondition.matrixInProof_59 δ).card = 0 := by omega
  have hd := CardMonoCondition.mulEqSubring hy.hs
  have hallImpl : ∀ y, y ∈ CardMonoCondition.T 𝔱 := by
    intro y
    obtain ⟨c, hc⟩ := hd.aevalEqSpan y
    have : ∑ i, c i • CardMonoCondition.zzImpl δ (CardMonoCondition.lam δ i) = 0 := by
      apply Finset.sum_eq_zero; intro i _; exact absurd i.2 (by omega)
    rwa [this, sub_zero] at hc
  have hn := hy.hs.hn
  have h1 : ad L ℂ (Pi.single ⟨0, hn⟩ 1) = 0 := by
    ext i j
    have := congrFun (CardMonoCondition.differentiableOnIdentity hy.hs (hallImpl (Pi.single ⟨0, hn⟩ 1)) (hallImpl (Pi.single j 1))) i
    simpa [mulVec_single] using this
  have := congrFun (xEqZero_2 hp h1) ⟨0, hn⟩
  simp at this

theorem CardMonoCondition.lamDistinct (hy : CardMonoCondition.filterInProof_5 L δ 𝔱) (i : Fin (CardMonoCondition.matrixInProof_59 δ).card) : CardMonoCondition.lam δ i ≠ -1 := by
  intro h
  apply CardMonoCondition.valuationSubringNeI_2 hy i
  apply CardMonoCondition.injectiveLam
  rw [CardMonoCondition.lamEqStar hy, h, star_neg, star_one]

theorem CardMonoCondition.lamNeZero_4 (hy : CardMonoCondition.filterInProof_5 L δ 𝔱) (i : Fin (CardMonoCondition.matrixInProof_59 δ).card) : (CardMonoCondition.lam δ i).im ≠ 0 := by
  intro h0
  have hn := hy.hu _ (CardMonoCondition.lamMemAevalIdentity i)
  have h2 := Complex.normSq_eq_norm_sq (CardMonoCondition.lam δ i)
  rw [hn, Complex.normSq_apply, h0, mul_zero, add_zero, one_pow] at h2
  have : (CardMonoCondition.lam δ i).re = 1 ∨ (CardMonoCondition.lam δ i).re = -1 := by
    have : ((CardMonoCondition.lam δ i).re - 1) * ((CardMonoCondition.lam δ i).re + 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  rcases this with h | h
  · exact CardMonoCondition.lamNeOne_2 i (Complex.ext (by simpa using h) (by simpa using h0))
  · exact CardMonoCondition.lamDistinct hy i (Complex.ext (by simpa using h) (by simpa using h0))

theorem CardMonoCondition.comapIffValuation_2 (hy : CardMonoCondition.filterInProof_5 L δ 𝔱) {J : Fin n → ℝ} (hp : J ∈ pts L) :
    Lie.FiniteDimensionalStarCondition (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
    rw [mem_rootSet] at hx
    exact ⟨minpoly ℚ δ, minpoly.monic (CardMonoCondition.int δ), by rw [← aeval_def]; exact hx.2⟩
  · obtain i : Fin (CardMonoCondition.matrixInProof_59 δ).card := ⟨0, CardMonoCondition.matrixPos_2 hy hp⟩
    exact ⟨CardMonoCondition.lam δ i, CardMonoCondition.intermediateFieldMembership_3 _ (CardMonoCondition.lamMemAevalIdentity i), CardMonoCondition.lamNeZero_4 hy i⟩
  · intro σ a ha
    refine ⟨?_, ?_⟩
    · have hle : IntermediateField.map σ.toRingHom.toRatAlgHom (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)) ≤
          IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) := by
        rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
        rintro _ ⟨l, hl, rfl⟩
        apply IntermediateField.subset_adjoin
        rw [CardMonoCondition.minpolyEqAevalIdentity_2] at hl ⊢
        exact CardMonoCondition.aevalIdentityMembership_7 σ.toRingHom hl
      exact hle ((IntermediateField.mem_map _).2 ⟨a, ha, rfl⟩)
    · let E : Subfield ℂ := (σ.toRingHom.comp (starRingEnd ℂ)).eqLocusField ((starRingEnd ℂ).comp σ.toRingHom)
      have hE : IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) ≤ E.toIntermediateField (fun q => by
          show σ (star (q : ℂ)) = star (σ (q : ℂ)); simp) := by
        rw [IntermediateField.adjoin_le_iff]
        intro l hl
        rw [CardMonoCondition.minpolyEqAevalIdentity_2] at hl
        have h1 := hy.hu l hl
        have h2 := hy.hu _ (CardMonoCondition.aevalIdentityMembership_7 σ.toRingHom hl)
        show σ (star l) = star (σ l)
        rw [CardMonoCondition.starIdentity_42 h1, map_inv₀]
        exact (CardMonoCondition.starIdentity_42 h2).symm
      exact hE ha

end FiniteDimensionalStarCondition

section Main
open PureShimura Polynomial

theorem CardMonoCondition.comapIdentityIdentity_14 {n : ℕ} (u v : Fin n → ℝ) : comapIdentity (u + v) = comapIdentity u + comapIdentity v := by funext i; simp [comapIdentity]
theorem CardMonoCondition.comapIdentityIdentity_23 {n : ℕ} (a : ℝ) (v : Fin n → ℝ) : comapIdentity (a • v) = (a : ℂ) • comapIdentity v := by funext i; simp [comapIdentity]

theorem CardMonoCondition.aevalEqU {n : ℕ} {δ : FlipCondition n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)} (ht : ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a)
    {x : Fin n → ℝ} (hx : x ∈ submoduleInProof_2 𝔱) : CardMonoCondition.supportEqUpdate δ *ᵥ comapIdentity x = comapIdentity x := by
  induction hx using Submodule.span_induction with
  | mem v hvImpl =>
    obtain ⟨a, ha, rfl⟩ := hvImpl
    have e : comapIdentity (isAdicCompleteIdeal a) = CardMonoCondition.idealEqFinrank a := rfl
    rw [e, CardMonoCondition.castHomMapMulVecEq_2, (ht a).1 ha]
  | zero =>
    have e : comapIdentity (0 : Fin n → ℝ) = 0 := by funext i; simp [comapIdentity]
    rw [e, mulVec_zero]
  | add u v _ _ hu hvImpl => rw [CardMonoCondition.comapIdentityIdentity_14, mulVec_add, hu, hvImpl]
  | smul a v _ hvImpl => rw [CardMonoCondition.comapIdentityIdentity_23, mulVec_smul, hvImpl]

theorem posOfNeZeroAbsurd : PolynomialIsIntegralCondition := by
  intro D hS
  refine ⟨2 * D.n ^ 2 + 1, ?_⟩
  intro y U t E x 𝔱 δ hT
  obtain ⟨⟨hadm, hcen, hIsRealIff⟩, ⟨hhom, ⟨N, intermediateFieldInProof_132, hDn⟩, hsep, hreg⟩, -⟩ := hT
  have hn : 0 < D.n := Nat.pos_of_ne_zero fun h => hS.1 (funext fun i => absurd i.2 (by omega))
  have hk : (isKillingDistinct D.L ℚ).det ≠ 0 := detNeZero D.mem
  have hDetNeZero : (isKillingDistinct D.L ℂ).det ≠ 0 := detNeZero D.mem
  obtain ⟨inlInr, hdetImpl, A, -, hA, -⟩ := hDn
  have hs : CardMonoCondition.mvPolynomialInProof_2 D.L δ 𝔱 := ⟨hk, hhom.1, hdetImpl, hIsRealIff, hcen, hsep, hreg, hn⟩
  have hxp : x ∈ pts D.L := connectedComponentIn_subset _ _ hadm.1
  have hfix := CardMonoCondition.aevalEqU hIsRealIff hadm.2.2
  have hu : ∀ l ∈ CardMonoCondition.aevalIdentity_2 δ, ‖l‖ = 1 := fun l hl => by
    obtain ⟨v, hv0Impl, hvImpl⟩ := CardMonoCondition.existsAevalCharpoly δ hl
    exact CardMonoCondition.submoduleSubmodule_7 hs x hxp hfix hv0Impl hvImpl
  have hy : CardMonoCondition.filterInProof_5 D.L δ 𝔱 := ⟨hs, hDetNeZero, hu⟩
  obtain ⟨r, hr0, hrle, hIsIntegralIdentity_14⟩ := CardMonoCondition.finrankBound hA inlInr hsep hn hu
  have hdegImpl : (minpoly ℚ δ).natDegree ≤ D.n := by
    have hd := minpoly.dvd ℚ δ (Matrix.aeval_self_charpoly δ)
    have := natDegree_le_of_dvd hd (Matrix.charpoly_monic δ).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  have hK : ∀ μ ∈ CardMonoCondition.aevalIdentity_2 δ, μ ∈ (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)).toSubfield :=
    fun μ h => CardMonoCondition.intermediateFieldMembership_3 μ h
  have hst : ∀ i, (CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) (CardMonoCondition.lam δ i)).map star =
      CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) (CardMonoCondition.lam δ (CardMonoCondition.valuationSubringInProof_2 δ i)) := by
    intro i
    rw [show (CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) (CardMonoCondition.lam δ i)).map star =
      (CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) (CardMonoCondition.lam δ i)).map (starRingAut : ℂ ≃+* ℂ) from rfl, CardMonoCondition.aevalIdentityIdentity_47 hs _ (CardMonoCondition.lamMemAevalIdentity i),
      CardMonoCondition.lamEqStar hy]
    rfl
  refine ⟨CardMonoCondition.R hy, N * r, ?_, ⟨⟨hadm, Nat.mul_pos inlInr hr0, CardMonoCondition.comapIffValuation_2 hy D.mem⟩, fun i => ?_, ?_⟩, hdegImpl, ?_⟩
  · have hr' : r ≤ (2 * N) ^ ((CardMonoCondition.aevalIdentity_2 δ).card * (CardMonoCondition.aevalIdentity_2 δ).card) := by exact_mod_cast hrle
    have hd : (CardMonoCondition.aevalIdentity_2 δ).card ≤ D.n := by rw [CardMonoCondition.aevalIdentityEqMinpoly δ hsep]; exact     hdegImpl
    have h2 : 2 * N ≤ (E + 2) ^ 2 := by nlinarith
    have h3 : (2 * N) ^ ((CardMonoCondition.aevalIdentity_2 δ).card * (CardMonoCondition.aevalIdentity_2 δ).card) ≤ ((E + 2) ^ 2) ^ (D.n * D.n) :=
      le_trans (Nat.pow_le_pow_left h2 _) (Nat.pow_le_pow_right (by positivity)           (Nat.mul_le_mul hd hd))
    calc N * r ≤ (E + 2) * ((E + 2) ^ 2) ^ (D.n * D.n) := Nat.mul_le_mul                  (by omega) (hr'.trans h3)
      _ = (E + 2) ^ (2 * D.n ^ 2 + 1) := by rw [← pow_mul, pow_succ'];                    ring_nf
  · refine ⟨CardMonoCondition.aevalIdentityMemAdjoin _, fun p j => ?_, fun p j => CardMonoCondition.aevalIdentityMemK _ hK (CardMonoCondition.lamMemAevalIdentity i) p j, fun j => CardMonoCondition.kMembership_9 _ hK i j, hst i,
      fun σ => ?_⟩
    · show IsIntegral ℤ ((((N * r : ℕ) : ℂ) • CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) (CardMonoCondition.lam δ i)) p j)
      rw [Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc]
      have hNi : IsIntegral ℤ (N : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (N : ℤ)))
      exact hNi.mul (hIsIntegralIdentity_14 _ (CardMonoCondition.lamMemAevalIdentity i) p j)
    · have hσ : σ (CardMonoCondition.lam δ i) ∈ CardMonoCondition.matrixInProof_59 δ := by
        refine Finset.mem_erase.2 ⟨fun h => CardMonoCondition.lamNeOne_2 i (σ.injective (h.trans (map_one σ).symm)), ?_⟩
        exact CardMonoCondition.aevalIdentityMembership_7 σ.toRingHom (CardMonoCondition.lamMemAevalIdentity i)
      obtain ⟨j, hj⟩ := CardMonoCondition.lamEqL hσ
      refine ⟨j, ?_⟩
      show (CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) (CardMonoCondition.lam δ i)).map σ = CardMonoCondition.inlGtInr (CardMonoCondition.supportEqUpdate δ) (CardMonoCondition.aevalIdentity_2 δ) (CardMonoCondition.lam δ j)
      rw [CardMonoCondition.aevalIdentityIdentity_47 hs σ (CardMonoCondition.lamMemAevalIdentity i), ← hj]
  · intro c a ha hz
    exact CardMonoCondition.grImpl (CardMonoCondition.R hy) D.mem (fun i => CardMonoCondition.valuationSubringEqI hy i) hst _ (fun i p j => CardMonoCondition.aevalIdentityMemK _ hK (CardMonoCondition.lamMemAevalIdentity i) p j) c a ha hz
  · intro χ hχ
    rw [CardMonoCondition.minpolyEqAevalIdentity_2, Finset.mem_coe] at hχ
    refine ⟨?_, hu χ hχ⟩
    rw [Nat.cast_mul, mul_comm (N : ℂ), mul_assoc]
    have hri : IsIntegral ℤ (r : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (r : ℤ)))
    exact hri.mul (CardMonoCondition.isIntegralInProof_38 hA hχ)

end Main

end PureShimura.AdicIndexBounds
