import Mathlib
import P.SpecialClosureComplexity.AdicGaloisRepresentations.ArtinLSeries

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.GaloisRepresentations
open Matrix LieModule LieAlgebra PureShimura.L
open AdicIndexBounds (subringInProof_5 MemLineSpanInclData)
open SpecialClosureComplexity (adjoinFiniteDimensional inlEqMvPolynomial)
open LieAlgebra.IsKilling

section corootInProof_5
variable {n : ℕ} (L : LieLattice n)

def FderivIdentityFiniteDimensional (_L : LieLattice n) : Type := Fin n → ℂ
instance FderivIdentityFiniteDimensional.instAddCommGroupInProof : AddCommGroup (FderivIdentityFiniteDimensional L) := inferInstanceAs (AddCommGroup (Fin n → ℂ))
instance FderivIdentityFiniteDimensional.isIntegralIdeal : Module ℂ (FderivIdentityFiniteDimensional L) := inferInstanceAs (Module ℂ (Fin n → ℂ))
instance FderivIdentityFiniteDimensional.fderivIdentity_3 : FiniteDimensional ℂ (FderivIdentityFiniteDimensional L) := inferInstanceAs (FiniteDimensional ℂ (Fin n → ℂ))
def FderivIdentityFiniteDimensional.v : FderivIdentityFiniteDimensional L ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.refl ℂ (Fin n → ℂ)
instance FderivIdentityFiniteDimensional.mulMemToSubmodule : LieRing (FderivIdentityFiniteDimensional L) :=
  { FderivIdentityFiniteDimensional.instAddCommGroupInProof L with
    bracket := fun x y => (FderivIdentityFiniteDimensional.v L).symm (ad L ℂ (FderivIdentityFiniteDimensional.v L x) *ᵥ FderivIdentityFiniteDimensional.v L y)
    add_lie := fun x y z => by
      apply (FderivIdentityFiniteDimensional.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply, addIdentity_2, add_mulVec]
    lie_add := fun x y z => by
      apply (FderivIdentityFiniteDimensional.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply, mulVec_add]
    lie_self := fun x => by
      apply (FderivIdentityFiniteDimensional.v L).injective
      simp only [map_zero, valueEqZero_5]
    leibniz_lie := fun x y z => by
      apply (FderivIdentityFiniteDimensional.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply]
      exact arithmeticEqMvPolynomial (L := L) _ _ _ }
instance FderivIdentityFiniteDimensional.la : LieAlgebra ℂ (FderivIdentityFiniteDimensional L) :=
  { FderivIdentityFiniteDimensional.isIntegralIdeal L with
    lie_smul := fun c x y => by
      apply (FderivIdentityFiniteDimensional.v L).injective
      show FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm (ad L ℂ (FderivIdentityFiniteDimensional.v L x) *ᵥ FderivIdentityFiniteDimensional.v L (c • y))) =
        FderivIdentityFiniteDimensional.v L (c • (FderivIdentityFiniteDimensional.v L).symm (ad L ℂ (FderivIdentityFiniteDimensional.v L x) *ᵥ FderivIdentityFiniteDimensional.v L y))
      simp only [map_smul, LinearEquiv.apply_symm_apply, mulVec_smul] }

theorem FderivIdentityFiniteDimensional.colIdentity (x y : FderivIdentityFiniteDimensional L) : FderivIdentityFiniteDimensional.v L ⁅x, y⁆ = ad L ℂ (FderivIdentityFiniteDimensional.v L x) *ᵥ FderivIdentityFiniteDimensional.v L y :=
  LinearEquiv.apply_symm_apply _ _

variable {L}
def lieSubalgebra_11 (e : FlipCondition n ℂ) (he : ∀ a, e *ᵥ a = a → ad L ℂ a * e = e * ad L ℂ a) : LieSubalgebra ℂ (FderivIdentityFiniteDimensional L) where
  carrier := {x | e *ᵥ FderivIdentityFiniteDimensional.v L x = FderivIdentityFiniteDimensional.v L x}
  add_mem' := fun {a b} ha hb => by
    show e *ᵥ FderivIdentityFiniteDimensional.v L (a + b) = FderivIdentityFiniteDimensional.v L (a + b)
    rw [map_add, mulVec_add, ha, hb]
  zero_mem' := by
    show e *ᵥ FderivIdentityFiniteDimensional.v L 0 = FderivIdentityFiniteDimensional.v L 0
    rw [map_zero, mulVec_zero]
  smul_mem' := fun c x hx => by
    show e *ᵥ FderivIdentityFiniteDimensional.v L (c • x) = FderivIdentityFiniteDimensional.v L (c • x)
    rw [map_smul, mulVec_smul, hx]
  lie_mem' := fun {a b} ha hb => by
    show e *ᵥ FderivIdentityFiniteDimensional.v L ⁅a, b⁆ = FderivIdentityFiniteDimensional.v L ⁅a, b⁆
    rw [FderivIdentityFiniteDimensional.colIdentity, mulVec_mulVec, ← he _ ha, ← mulVec_mulVec, hb]

theorem lieSubalgebra_11.zModIff {e : FlipCondition n ℂ} (he : ∀ a, e *ᵥ a = a → ad L ℂ a * e = e * ad L ℂ a) (x : FderivIdentityFiniteDimensional L) :
    x ∈ lieSubalgebra_11 e he ↔ e *ᵥ FderivIdentityFiniteDimensional.v L x = FderivIdentityFiniteDimensional.v L x := Iff.rfl

theorem ArithmeticBoundConditionCondition.xIdentity_172 {e : FlipCondition n ℂ} (h2 : e * e = e) {x : Fin n → ℂ} (hx : x ∈ LinearMap.range e.mulVecLin) :
    e *ᵥ x = x := by
  obtain ⟨y, rfl⟩ := hx
  simp only [Matrix.mulVecLin_apply, mulVec_mulVec, h2]

theorem ArithmeticBoundConditionCondition.xMemLinearMap_2 {e : FlipCondition n ℂ} {x : Fin n → ℂ} (hx : e *ᵥ x = x) : x ∈ LinearMap.range e.mulVecLin :=
  ⟨x, hx⟩

theorem lieSubalgebra_11.aevalIdentity_17 {e : FlipCondition n ℂ} (hs : subringInProof_5 L e) : LieAlgebra.IsSimple ℂ (lieSubalgebra_11 e hs.2.2.1) := by
  obtain ⟨h1, -, h3, ⟨a, ha⟩, h5⟩ := hs
  refine ⟨fun I => ?_, ?_⟩
  · let V : Submodule ℂ (Fin n → ℂ) := (I : Submodule ℂ (lieSubalgebra_11 e h3)).map ((FderivIdentityFiniteDimensional.v L).toLinearMap ∘ₗ (lieSubalgebra_11 e h3).toSubmodule.subtype)
    have hV : V ≤ LinearMap.range e.mulVecLin := by
      rintro _ ⟨x, -, rfl⟩
      exact ArithmeticBoundConditionCondition.xMemLinearMap_2 x.2
    have hinv : ∀ b, ∀ y ∈ V, ad L ℂ (e *ᵥ b) *ᵥ y ∈ V := by
      rintro b _ ⟨x, hx, rfl⟩
      have hb : (FderivIdentityFiniteDimensional.v L).symm (e *ᵥ b) ∈ lieSubalgebra_11 e h3 := by
        show e *ᵥ FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm (e *ᵥ b)) = FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm (e *ᵥ b))
        rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, h1]
      refine ⟨⁅(⟨_, hb⟩ : lieSubalgebra_11 e h3), x⁆, I.lie_mem hx, ?_⟩
      show FderivIdentityFiniteDimensional.v L ⁅(FderivIdentityFiniteDimensional.v L).symm (e *ᵥ b), (x : FderivIdentityFiniteDimensional L)⁆ = _
      rw [FderivIdentityFiniteDimensional.colIdentity, LinearEquiv.apply_symm_apply]
      rfl
    rcases h5 V hV hinv with h | h
    · left
      rw [eq_bot_iff]
      intro x hx
      have : FderivIdentityFiniteDimensional.v L x.1 ∈ V := ⟨x, hx, rfl⟩
      rw [h, Submodule.mem_bot] at this
      rw [LieSubmodule.mem_bot]
      exact Subtype.ext ((FderivIdentityFiniteDimensional.v L).injective (by simpa using this))
    · right
      rw [eq_top_iff]
      intro x _
      have : FderivIdentityFiniteDimensional.v L x.1 ∈ V := by rw [h]; exact ArithmeticBoundConditionCondition.xMemLinearMap_2 x.2
      obtain ⟨y, hy, hxy⟩ := this
      have : y = x := Subtype.ext ((FderivIdentityFiniteDimensional.v L).injective hxy)
      exact this ▸ hy
  · intro hab
    apply ha
    have key : ∀ u : Fin n → ℂ, ad L ℂ (e *ᵥ a) *ᵥ (e *ᵥ u) = 0 := by
      intro u
      have hx : (FderivIdentityFiniteDimensional.v L).symm (e *ᵥ a) ∈ lieSubalgebra_11 e h3 := by
        show e *ᵥ FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm (e *ᵥ a)) = _
        rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, h1]
      have hy : (FderivIdentityFiniteDimensional.v L).symm (e *ᵥ u) ∈ lieSubalgebra_11 e h3 := by
        show e *ᵥ FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm (e *ᵥ u)) = _
        rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, h1]
      have := congrArg (fun z : lieSubalgebra_11 e h3 => FderivIdentityFiniteDimensional.v L z.1) (hab.trivial ⟨_, hx⟩ ⟨_, hy⟩)
      simp only [LieSubalgebra.coe_bracket, FderivIdentityFiniteDimensional.colIdentity, LinearEquiv.apply_symm_apply] at this
      simpa using this
    refine Matrix.toLin'.injective (LinearMap.ext fun u => ?_)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, key u, zero_mulVec]

theorem ArithmeticBoundConditionCondition.ssImpl {A : FlipCondition n ℂ} (hA : (minpoly ℂ A).Separable) {x : Fin n → ℂ} (h : A *ᵥ (A *ᵥ x) = 0) :
    A *ᵥ x = 0 := by
  have hf : Module.End.IsSemisimple (Matrix.toLin' A) := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hA.squarefree
    have := minpoly.aeval ℂ (Matrix.toLin' A)
    rwa [Matrix.minpoly_toLin'] at this
  have hx : x ∈ Module.End.genEigenspace (Matrix.toLin' A) 0 ((2 : ℕ) : ℕ∞) := by
    rw [Module.End.mem_genEigenspace_nat]
    simpa [pow_two, Matrix.toLin'_apply] using h
  rw [hf.isFinitelySemisimple.genEigenspace_eq_eigenspace 0 (by exact_mod_cast (two_pos : 0 < 2)), Module.End.mem_eigenspace_iff] at hx
  simpa [Matrix.toLin'_apply] using hx

end corootInProof_5

section corootInProof_8
variable {n : ℕ} {L : LieLattice n} {e : FlipCondition n ℂ} {𝔰 : adjoinFiniteDimensional n ℂ}

abbrev lieSubalgebra_10 (hs : subringInProof_5 L e) : LieSubalgebra ℂ (FderivIdentityFiniteDimensional L) := lieSubalgebra_11 e hs.2.2.1

theorem ArithmeticBoundConditionCondition.bIdentity_34 (hc : TwoNegPosLieSubalgebraData L e 𝔰) {b : Fin n → ℂ} (hb : b ∈ 𝔰) : e *ᵥ b = b := ((hc.1 b).1 hb).1

def lieSubalgebraLieSubalgebra (hs : subringInProof_5 L e) (hc : TwoNegPosLieSubalgebraData L e 𝔰) : LieSubalgebra ℂ (lieSubalgebra_10 hs) where
  carrier := {x | FderivIdentityFiniteDimensional.v L x.1 ∈ 𝔰}
  add_mem' := fun {a b} ha hb => by
    change FderivIdentityFiniteDimensional.v L (a.1 + b.1) ∈ 𝔰
    rw [map_add]; exact 𝔰.add_mem ha hb
  zero_mem' := by
    change FderivIdentityFiniteDimensional.v L (0 : FderivIdentityFiniteDimensional L) ∈ 𝔰
    rw [map_zero]; exact 𝔰.zero_mem
  smul_mem' := fun c x hx => by
    change FderivIdentityFiniteDimensional.v L (c • x.1) ∈ 𝔰
    rw [map_smul]; exact 𝔰.smul_mem c hx
  lie_mem' := fun {a b} ha hb => by
    change FderivIdentityFiniteDimensional.v L ⁅a.1, b.1⁆ ∈ 𝔰
    rw [FderivIdentityFiniteDimensional.colIdentity, ((hc.1 _).1 hb).2 _ ha]; exact 𝔰.zero_mem

theorem lieSubalgebraLieSubalgebra.zModIff (hs : subringInProof_5 L e) (hc : TwoNegPosLieSubalgebraData L e 𝔰) (x : lieSubalgebra_10 hs) : x ∈ lieSubalgebraLieSubalgebra hs hc ↔ FderivIdentityFiniteDimensional.v L x.1 ∈ 𝔰 := Iff.rfl

instance lieSubalgebraLieSubalgebra.differentiableOnIdentity (hs : subringInProof_5 L e) (hc : TwoNegPosLieSubalgebraData L e 𝔰) : IsLieAbelian (lieSubalgebraLieSubalgebra hs hc) :=
  ⟨fun a b => by
    apply Subtype.ext; apply Subtype.ext
    change ⁅a.1.1, b.1.1⁆ = (0 : FderivIdentityFiniteDimensional L)
    apply (FderivIdentityFiniteDimensional.v L).injective
    rw [FderivIdentityFiniteDimensional.colIdentity, ((hc.1 _).1 (show FderivIdentityFiniteDimensional.v L b.1.1 ∈ 𝔰 from b.2)).2 _ (show FderivIdentityFiniteDimensional.v L a.1.1 ∈ 𝔰 from a.2), map_zero]⟩

theorem lieSubalgebraLieSubalgebra.isCartanSubalgebraInProof (hs : subringInProof_5 L e) (hc : TwoNegPosLieSubalgebraData L e 𝔰) : (lieSubalgebraLieSubalgebra hs hc).IsCartanSubalgebra := by
  refine ⟨inferInstance, le_antisymm ?_ (LieSubalgebra.le_normalizer _)⟩
  intro x hx
  rw [LieSubalgebra.mem_normalizer_iff] at hx
  change FderivIdentityFiniteDimensional.v L x.1 ∈ 𝔰
  have hxf : e *ᵥ FderivIdentityFiniteDimensional.v L x.1 = FderivIdentityFiniteDimensional.v L x.1 := x.2
  refine (hc.1 _).2 ⟨hxf, fun s hs' => ?_⟩
  have hsfImpl : e *ᵥ s = s := ArithmeticBoundConditionCondition.bIdentity_34 hc hs'
  let y : lieSubalgebra_10 hs := ⟨(FderivIdentityFiniteDimensional.v L).symm s, by
    change e *ᵥ FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm s) = FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm s)
    rw [LinearEquiv.apply_symm_apply]; exact hsfImpl⟩
  have hy : y ∈ lieSubalgebraLieSubalgebra hs hc := by
    change FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm s) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact hs'
  have h1 : ad L ℂ s *ᵥ FderivIdentityFiniteDimensional.v L x.1 ∈ 𝔰 := by
    have := hx y hy
    change FderivIdentityFiniteDimensional.v L ⁅x.1, (FderivIdentityFiniteDimensional.v L).symm s⁆ ∈ 𝔰 at this
    rw [FderivIdentityFiniteDimensional.colIdentity, LinearEquiv.apply_symm_apply, mulVecDotProductEq] at this
    simpa using 𝔰.neg_mem this
  have hA : ∀ v, (ad L ℂ s * e) *ᵥ v = ad L ℂ s *ᵥ (e *ᵥ v) := fun v => (mulVec_mulVec _ _ _).symm
  have h2 : (ad L ℂ s * e) *ᵥ ((ad L ℂ s * e) *ᵥ FderivIdentityFiniteDimensional.v L x.1) = 0 := by
    rw [hA, hA, hxf, ArithmeticBoundConditionCondition.bIdentity_34 hc h1, ((hc.1 _).1 h1).2 s hs']
  have h3 := ArithmeticBoundConditionCondition.ssImpl (hc.2 s hs') h2
  rwa [hA, hxf] at h3

theorem ArithmeticBoundConditionCondition.mulEqDiagonal_2 (hs : subringInProof_5 L e) (hc : TwoNegPosLieSubalgebraData L e 𝔰) (h : lieSubalgebraLieSubalgebra hs hc) (z : ℂ) (W : lieSubalgebra_10 hs) (hW : W ≠ 0)
    (hz : ⁅(h : lieSubalgebra_10 hs), W⁆ = z • W) : ∃ χ : Weight ℂ (lieSubalgebraLieSubalgebra hs hc) (lieSubalgebra_10 hs), χ h = z := by
  haveI := lieSubalgebra_11.aevalIdentity_17 hs
  haveI := lieSubalgebraLieSubalgebra.isCartanSubalgebraInProof hs hc
  by_contra hNeInProof
  push Not at hNeInProof
  have hmem : W ∈ genWeightSpaceOf (lieSubalgebra_10 hs) z h := by
    rw [mem_genWeightSpaceOf]
    refine ⟨1, ?_⟩
    rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply, LinearMap.smul_apply, Module.End.one_apply,
      LieSubalgebra.coe_bracket_of_module, hz, sub_self]
  have htop : (⊤ : LieSubmodule ℂ (lieSubalgebraLieSubalgebra hs hc) (lieSubalgebra_10 hs)) ≤
      ⨆ μ, ⨆ (_ : μ ≠ z), genWeightSpaceOf (lieSubalgebra_10 hs) μ h := by
    rw [← iSup_genWeightSpace_eq_top']
    exact iSup_le fun χ => le_trans (genWeightSpace_le_genWeightSpaceOf (lieSubalgebra_10 hs) h χ)
      (le_iSup₂_of_le (χ h) (hNeInProof χ) le_rfl)
  have hd := iSupIndep_genWeightSpaceOf (R := ℂ) (L := lieSubalgebraLieSubalgebra hs hc) (M := lieSubalgebra_10 hs) h z
  have h0 : W ∈ (⊥ : LieSubmodule ℂ (lieSubalgebraLieSubalgebra hs hc) (lieSubalgebra_10 hs)) :=
    hd.le_bot ((LieSubmodule.mem_inf _ _ _).2 ⟨hmem, htop (LieSubmodule.mem_top W)⟩)
  exact hW ((LieSubmodule.mem_bot W).1 h0)

theorem ArithmeticBoundConditionCondition.corootMembership (hs : subringInProof_5 L e) (hc : TwoNegPosLieSubalgebraData L e 𝔰) [LieAlgebra.IsSimple ℂ (lieSubalgebra_10 hs)] [(lieSubalgebraLieSubalgebra hs hc).IsCartanSubalgebra]
    (α : Weight ℂ (lieSubalgebraLieSubalgebra hs hc) (lieSubalgebra_10 hs)) :
    FderivIdentityFiniteDimensional.v L ((coroot α : lieSubalgebraLieSubalgebra hs hc) : lieSubalgebra_10 hs).1 ∈ sNeMass L e 𝔰 := by
  refine ⟨(coroot α).2, fun z hz => ?_⟩
  have hcf : e *ᵥ FderivIdentityFiniteDimensional.v L ((coroot α : lieSubalgebraLieSubalgebra hs hc) : lieSubalgebra_10 hs).1 = FderivIdentityFiniteDimensional.v L ((coroot α : lieSubalgebraLieSubalgebra hs hc) : lieSubalgebra_10 hs).1 :=
    ((coroot α : lieSubalgebraLieSubalgebra hs hc) : lieSubalgebra_10 hs).2
  set c := FderivIdentityFiniteDimensional.v L ((coroot α : lieSubalgebraLieSubalgebra hs hc) : lieSubalgebra_10 hs).1 with hCEqAdd
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨w, hw⟩ := hz.exists_hasEigenvector
  have hw1 : (ad L ℂ c * e) *ᵥ w = z • w := by simpa [Matrix.toLin'_apply] using hw.apply_eq_smul
  by_cases hz0Impl : z = 0
  · exact ⟨0, by simp [hz0Impl]⟩
  have hwe : e *ᵥ w = w := by
    have hww : w = z⁻¹ • ((ad L ℂ c * e) *ᵥ w) := by rw [hw1, smul_smul, inv_mul_cancel₀ hz0Impl, one_smul]
    rw [hww, mulVec_smul, mulVec_mulVec, ← mul_assoc, ← hs.2.2.1 c hcf, mul_assoc, hs.1]
  let W : lieSubalgebra_10 hs := ⟨(FderivIdentityFiniteDimensional.v L).symm w, by
    change e *ᵥ FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm w) = FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm w)
    rw [LinearEquiv.apply_symm_apply]; exact hwe⟩
  have hW : W ≠ 0 := by
    intro h0
    apply hw.2
    have := congrArg (fun x : lieSubalgebra_10 hs => FderivIdentityFiniteDimensional.v L x.1) h0
    simpa [W] using this
  have hb : ⁅((coroot α : lieSubalgebraLieSubalgebra hs hc) : lieSubalgebra_10 hs), W⁆ = z • W := by
    apply Subtype.ext
    apply (FderivIdentityFiniteDimensional.v L).injective
    change FderivIdentityFiniteDimensional.v L ⁅((coroot α : lieSubalgebraLieSubalgebra hs hc) : lieSubalgebra_10 hs).1, (FderivIdentityFiniteDimensional.v L).symm w⁆ = FderivIdentityFiniteDimensional.v L (z • (FderivIdentityFiniteDimensional.v L).symm w)
    rw [FderivIdentityFiniteDimensional.colIdentity, map_smul, LinearEquiv.apply_symm_apply, ← hCEqAdd, ← hw1, ← mulVec_mulVec, hwe]
  obtain ⟨χ, hχ⟩ := ArithmeticBoundConditionCondition.mulEqDiagonal_2 hs hc (coroot α) z W hW hb
  refine ⟨(chainLength α χ - 2 * chainTopCoeff α χ : ℤ), ?_⟩
  rw [← hχ, apply_coroot_eq_cast']
  push_cast; rfl

theorem ArithmeticBoundConditionCondition.isUnitGtElim (hs : subringInProof_5 L e) (hc : TwoNegPosLieSubalgebraData L e 𝔰) : 𝔰 ≤ Submodule.span ℂ (sNeMass L e 𝔰) := by
  haveI := lieSubalgebra_11.aevalIdentity_17 hs
  haveI := lieSubalgebraLieSubalgebra.isCartanSubalgebraInProof hs hc
  intro t ht
  have htf : e *ᵥ t = t := ArithmeticBoundConditionCondition.bIdentity_34 hc ht
  let t' : lieSubalgebraLieSubalgebra hs hc := ⟨⟨(FderivIdentityFiniteDimensional.v L).symm t, by
    change e *ᵥ FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm t) = FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm t)
    rw [LinearEquiv.apply_symm_apply]; exact htf⟩, by
    change FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm t) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact ht⟩
  have h1 : t' ∈ Submodule.span ℂ (Set.range (rootSystem (lieSubalgebraLieSubalgebra hs hc)).coroot) := by
    rw [RootPairing.IsRootSystem.span_coroot_eq_top]; exact Submodule.mem_top
  let f : lieSubalgebraLieSubalgebra hs hc →ₗ[ℂ] Fin n → ℂ :=
    (FderivIdentityFiniteDimensional.v L).toLinearMap ∘ₗ (lieSubalgebra_10 hs).toSubmodule.subtype ∘ₗ (lieSubalgebraLieSubalgebra hs hc).toSubmodule.subtype
  have h2 := Submodule.apply_mem_span_image_of_mem_span f h1
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨_, ⟨α, rfl⟩, rfl⟩
  exact ArithmeticBoundConditionCondition.corootMembership hs hc α.1

end corootInProof_8

section corootInProof_6
variable {n : ℕ} {L : LieLattice n} {e : FlipCondition n ℂ} {𝔰 : adjoinFiniteDimensional n ℂ}

def IsUnitCondition_3 (L : LieLattice n) (e g : FlipCondition n ℂ) : Prop := IsUnit g ∧ g * e = e * g ∧
  ∀ a b : Fin n → ℂ, e *ᵥ a = a → e *ᵥ b = b → g *ᵥ (ad L ℂ a *ᵥ b) = ad L ℂ (g *ᵥ a) *ᵥ (g *ᵥ b)

theorem IsUnitCondition_3.mulVecMulVec_2 {g : FlipCondition n ℂ} (hg : IsUnitSubmonoidCondition L e g) : IsUnitCondition_3 L e g := by
  refine ⟨hg.1, hg.2.1, fun a b ha hb => ?_⟩
  have := congrArg (· *ᵥ b) (hg.2.2 a)
  simp only [← mulVec_mulVec] at this
  rwa [ha, hb] at this

theorem IsUnitCondition_3.ackMembership : IsUnitCondition_3 L e 1 := ⟨isUnit_one, by rw [one_mul, mul_one], fun a b _ _ => by simp only [one_mulVec]⟩

theorem IsUnitCondition_3.mul {g g' : FlipCondition n ℂ} (h : IsUnitCondition_3 L e g) (h' : IsUnitCondition_3 L e g') : IsUnitCondition_3 L e (g * g') := by
  refine ⟨h.1.mul h'.1, by rw [mul_assoc, h'.2.1, ← mul_assoc, h.2.1, mul_assoc], fun a b ha hb => ?_⟩
  have ha' : e *ᵥ (g' *ᵥ a) = g' *ᵥ a := by rw [mulVec_mulVec, ← h'.2.1, ← mulVec_mulVec, ha]
  have hb' : e *ᵥ (g' *ᵥ b) = g' *ᵥ b := by rw [mulVec_mulVec, ← h'.2.1, ← mulVec_mulVec, hb]
  calc (g * g') *ᵥ (ad L ℂ a *ᵥ b) = g *ᵥ (g' *ᵥ (ad L ℂ a *ᵥ b)) := (mulVec_mulVec _ _ _).symm
    _ = g *ᵥ (ad L ℂ (g' *ᵥ a) *ᵥ (g' *ᵥ b)) := by rw [h'.2.2 a b ha hb]
    _ = ad L ℂ (g *ᵥ (g' *ᵥ a)) *ᵥ (g *ᵥ (g' *ᵥ b)) := h.2.2 _ _ ha' hb'
    _ = ad L ℂ ((g * g') *ᵥ a) *ᵥ ((g * g') *ᵥ b) := by
      rw [← mulVec_mulVec (M := g) (N := g') a, ← mulVec_mulVec (M := g) (N := g') b]

theorem IsUnitCondition_3.submonoidClosureInduction_4 {g : FlipCondition n ℂ} (hg : g ∈ submonoidInProof_4 L e) : IsUnitCondition_3 L e g := by
  induction hg using Submonoid.closure_induction with
  | mem x hx => exact IsUnitCondition_3.mulVecMulVec_2 hx.1
  | one => exact IsUnitCondition_3.ackMembership
  | mul x y _ _ hx hy => exact hx.mul hy

theorem IsUnitCondition_3.fderivIdentity {g : FlipCondition n ℂ} (h : IsUnitCondition_3 L e g) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 ∧ g⁻¹ * e = e * g⁻¹ := by
  have hd := (Matrix.isUnit_iff_isUnit_det g).1 h.1
  have h1 : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hd
  have h2 : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hd
  refine ⟨h1, h2, ?_⟩
  calc g⁻¹ * e = g⁻¹ * e * (g * g⁻¹) := by rw [h1, mul_one]
    _ = g⁻¹ * (g * e) * g⁻¹ := by rw [h.2.1]; simp only [mul_assoc]
    _ = e * g⁻¹ := by rw [← mul_assoc g⁻¹ g e, h2, one_mul]

theorem ArithmeticBoundConditionCondition.centerInvariant {g : FlipCondition n ℂ} (hp : IsUnitCondition_3 L e g) {a b : Fin n → ℂ} (ha : e *ᵥ a = a) (hb : e *ᵥ b = b) :
    ad L ℂ a *ᵥ (g⁻¹ *ᵥ b) = g⁻¹ *ᵥ (ad L ℂ (g *ᵥ a) *ᵥ b) := by
  obtain ⟨h1, h2, h3⟩ := hp.fderivIdentity
  have hb' : e *ᵥ (g⁻¹ *ᵥ b) = g⁻¹ *ᵥ b := by rw [mulVec_mulVec, ← h3, ← mulVec_mulVec, hb]
  have := hp.2.2 a _ ha hb'
  rw [mulVec_mulVec (M := g) (N := g⁻¹), h1, one_mulVec] at this
  rw [← this, mulVec_mulVec (M := g⁻¹) (N := g), h2, one_mulVec]

def ArithmeticBoundConditionCondition.mvPolynomialIsHomogeneous_2 (hs : subringInProof_5 L e) (hc : TwoNegPosLieSubalgebraData L e 𝔰) (ω : FlipCondition n ℂ) (hω : ∀ t ∈ 𝔰, ω *ᵥ t ∈ 𝔰) (h : lieSubalgebraLieSubalgebra hs hc) : lieSubalgebraLieSubalgebra hs hc :=
  ⟨⟨(FderivIdentityFiniteDimensional.v L).symm (ω *ᵥ FderivIdentityFiniteDimensional.v L h.1.1), by
    change e *ᵥ FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm (ω *ᵥ FderivIdentityFiniteDimensional.v L h.1.1)) = FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm (ω *ᵥ FderivIdentityFiniteDimensional.v L h.1.1))
    rw [LinearEquiv.apply_symm_apply]; exact ArithmeticBoundConditionCondition.bIdentity_34 hc (hω _ h.2)⟩, by
    change FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm (ω *ᵥ FderivIdentityFiniteDimensional.v L h.1.1)) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact hω _ h.2⟩

theorem ArithmeticBoundConditionCondition.linearEquivApplySymmApplyEq (hs : subringInProof_5 L e) (hc : TwoNegPosLieSubalgebraData L e 𝔰) (ω : FlipCondition n ℂ) (hω : ∀ t ∈ 𝔰, ω *ᵥ t ∈ 𝔰) (h : lieSubalgebraLieSubalgebra hs hc) :
    FderivIdentityFiniteDimensional.v L (ArithmeticBoundConditionCondition.mvPolynomialIsHomogeneous_2 hs hc ω hω h).1.1 = ω *ᵥ FderivIdentityFiniteDimensional.v L h.1.1 := LinearEquiv.apply_symm_apply _ _

def ArithmeticBoundConditionCondition.valGt (hs : subringInProof_5 L e) (g : FlipCondition n ℂ) (hg : g * e = e * g) : lieSubalgebra_10 hs →ₗ[ℂ] lieSubalgebra_10 hs where
  toFun x := ⟨(FderivIdentityFiniteDimensional.v L).symm (g *ᵥ FderivIdentityFiniteDimensional.v L x.1), by
    change e *ᵥ FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm (g *ᵥ FderivIdentityFiniteDimensional.v L x.1)) = FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm (g *ᵥ FderivIdentityFiniteDimensional.v L x.1))
    rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, ← hg, ← mulVec_mulVec,
      (show e *ᵥ FderivIdentityFiniteDimensional.v L x.1 = FderivIdentityFiniteDimensional.v L x.1 from x.2)]⟩
  map_add' x y := by
    apply Subtype.ext
    change (FderivIdentityFiniteDimensional.v L).symm (g *ᵥ FderivIdentityFiniteDimensional.v L (x.1 + y.1)) =
      (FderivIdentityFiniteDimensional.v L).symm (g *ᵥ FderivIdentityFiniteDimensional.v L x.1) + (FderivIdentityFiniteDimensional.v L).symm (g *ᵥ FderivIdentityFiniteDimensional.v L y.1)
    rw [map_add, mulVec_add, map_add]
  map_smul' c x := by
    apply Subtype.ext
    change (FderivIdentityFiniteDimensional.v L).symm (g *ᵥ FderivIdentityFiniteDimensional.v L (c • x.1)) = c • (FderivIdentityFiniteDimensional.v L).symm (g *ᵥ FderivIdentityFiniteDimensional.v L x.1)
    rw [map_smul, mulVec_smul, map_smul]

theorem ArithmeticBoundConditionCondition.valGtIdentity_3 (hs : subringInProof_5 L e) (g : FlipCondition n ℂ) (hg : g * e = e * g) (x : lieSubalgebra_10 hs) :
    FderivIdentityFiniteDimensional.v L (ArithmeticBoundConditionCondition.valGt hs g hg x).1 = g *ᵥ FderivIdentityFiniteDimensional.v L x.1 := LinearEquiv.apply_symm_apply _ _

def ArithmeticBoundConditionCondition.weightInProof (hs : subringInProof_5 L e) (hc : TwoNegPosLieSubalgebraData L e 𝔰) [(lieSubalgebraLieSubalgebra hs hc).IsCartanSubalgebra] (g : FlipCondition n ℂ) (hp : IsUnitCondition_3 L e g)
    (hω : ∀ t ∈ 𝔰, g *ᵥ t ∈ 𝔰) (χ : Weight ℂ (lieSubalgebraLieSubalgebra hs hc) (lieSubalgebra_10 hs)) : Weight ℂ (lieSubalgebraLieSubalgebra hs hc) (lieSubalgebra_10 hs) where
  toFun h := χ (ArithmeticBoundConditionCondition.mvPolynomialIsHomogeneous_2 hs hc g hω h)
  genWeightSpace_ne_bot' := by
    obtain ⟨v, hvImpl, hv0Impl⟩ := χ.exists_ne_zero
    obtain ⟨h1, h2, h3⟩ := hp.fderivIdentity
    intro hbot
    have hmem : ArithmeticBoundConditionCondition.valGt hs g⁻¹ h3 v ∈ genWeightSpace (lieSubalgebra_10 hs) (fun h => χ (ArithmeticBoundConditionCondition.mvPolynomialIsHomogeneous_2 hs hc g hω h)) := by
      rw [mem_genWeightSpace]
      intro h
      obtain ⟨k, hk⟩ := (mem_genWeightSpace _ _ _).1 hvImpl (ArithmeticBoundConditionCondition.mvPolynomialIsHomogeneous_2 hs hc g hω h)
      refine ⟨k, ?_⟩
      have hcomm : (toEnd ℂ (lieSubalgebraLieSubalgebra hs hc) (lieSubalgebra_10 hs) h - χ (ArithmeticBoundConditionCondition.mvPolynomialIsHomogeneous_2 hs hc g hω h) • 1) ∘ₗ ArithmeticBoundConditionCondition.valGt hs g⁻¹ h3 =
          ArithmeticBoundConditionCondition.valGt hs g⁻¹ h3 ∘ₗ (toEnd ℂ (lieSubalgebraLieSubalgebra hs hc) (lieSubalgebra_10 hs) (ArithmeticBoundConditionCondition.mvPolynomialIsHomogeneous_2 hs hc g hω h) - χ (ArithmeticBoundConditionCondition.mvPolynomialIsHomogeneous_2 hs hc g hω h) • 1) := by
        refine LinearMap.ext fun x => Subtype.ext ?_
        change ad L ℂ (FderivIdentityFiniteDimensional.v L h.1.1) *ᵥ (g⁻¹ *ᵥ FderivIdentityFiniteDimensional.v L x.1) - χ (ArithmeticBoundConditionCondition.mvPolynomialIsHomogeneous_2 hs hc g hω h) • (g⁻¹ *ᵥ FderivIdentityFiniteDimensional.v L x.1) =
          g⁻¹ *ᵥ (ad L ℂ (g *ᵥ FderivIdentityFiniteDimensional.v L h.1.1) *ᵥ FderivIdentityFiniteDimensional.v L x.1 - χ (ArithmeticBoundConditionCondition.mvPolynomialIsHomogeneous_2 hs hc g hω h) • FderivIdentityFiniteDimensional.v L x.1)
        rw [mulVec_sub, mulVec_smul, ArithmeticBoundConditionCondition.centerInvariant hp (show e *ᵥ FderivIdentityFiniteDimensional.v L h.1.1 = FderivIdentityFiniteDimensional.v L h.1.1 from h.1.2)
          (show e *ᵥ FderivIdentityFiniteDimensional.v L x.1 = FderivIdentityFiniteDimensional.v L x.1 from x.2)]
      have := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hcomm k) v
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hk, map_zero] at this
      exact this
    rw [hbot, LieSubmodule.mem_bot] at hmem
    apply hv0Impl
    have hh : g *ᵥ FderivIdentityFiniteDimensional.v L (ArithmeticBoundConditionCondition.valGt hs g⁻¹ h3 v).1 = g *ᵥ FderivIdentityFiniteDimensional.v L (0 : lieSubalgebra_10 hs).1 := by rw [hmem]
    rw [ArithmeticBoundConditionCondition.valGtIdentity_3, mulVec_mulVec, h1, one_mulVec] at hh
    apply Subtype.ext
    apply (FderivIdentityFiniteDimensional.v L).injective
    rw [hh]
    change g *ᵥ FderivIdentityFiniteDimensional.v L (0 : FderivIdentityFiniteDimensional L) = FderivIdentityFiniteDimensional.v L (0 : FderivIdentityFiniteDimensional L)
    rw [map_zero, mulVec_zero]

theorem ArithmeticBoundConditionCondition.det (hs : subringInProof_5 L e) (hc : TwoNegPosLieSubalgebraData L e 𝔰) [LieAlgebra.IsSimple ℂ (lieSubalgebra_10 hs)] [(lieSubalgebraLieSubalgebra hs hc).IsCartanSubalgebra]
    (ω₁ ω₂ : FlipCondition n ℂ) (h₁ : ∀ t ∈ 𝔰, ω₁ *ᵥ t ∈ 𝔰) (h₂ : ∀ t ∈ 𝔰, ω₂ *ᵥ t ∈ 𝔰)
    (h : ∀ (χ : Weight ℂ (lieSubalgebraLieSubalgebra hs hc) (lieSubalgebra_10 hs)) (t : lieSubalgebraLieSubalgebra hs hc), χ (ArithmeticBoundConditionCondition.mvPolynomialIsHomogeneous_2 hs hc ω₁ h₁ t) = χ (ArithmeticBoundConditionCondition.mvPolynomialIsHomogeneous_2 hs hc ω₂ h₂ t)) :
    ∀ b ∈ 𝔰, ω₁ *ᵥ b = ω₂ *ᵥ b := by
  intro b hb
  have hbf : e *ᵥ b = b := ArithmeticBoundConditionCondition.bIdentity_34 hc hb
  let t : lieSubalgebraLieSubalgebra hs hc := ⟨⟨(FderivIdentityFiniteDimensional.v L).symm b, by
    change e *ᵥ FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm b) = FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm b)
    rw [LinearEquiv.apply_symm_apply]; exact hbf⟩, by
    change FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm b) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact hb⟩
  have hallImpl : ∀ f : Module.Dual ℂ (lieSubalgebraLieSubalgebra hs hc), f (ArithmeticBoundConditionCondition.mvPolynomialIsHomogeneous_2 hs hc ω₁ h₁ t - ArithmeticBoundConditionCondition.mvPolynomialIsHomogeneous_2 hs hc ω₂ h₂ t) = 0 := by
    intro f
    have hf : f ∈ Submodule.span ℂ (Set.range (Weight.toLinear ℂ (lieSubalgebraLieSubalgebra hs hc) (lieSubalgebra_10 hs))) := by
      rw [span_weight_eq_top]; exact Submodule.mem_top
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨χ, rfl⟩ := hx
      rw [map_sub, Weight.toLinear_apply, Weight.toLinear_apply, h χ t, sub_self]
    | zero => exact LinearMap.zero_apply _
    | add x y _ _ hx hy => rw [LinearMap.add_apply, hx, hy, add_zero]
    | smul a x _ hx => rw [LinearMap.smul_apply, hx, smul_zero]
  have hd := (Module.forall_dual_apply_eq_zero_iff ℂ _).1 hallImpl
  have := congrArg (fun x : lieSubalgebraLieSubalgebra hs hc => FderivIdentityFiniteDimensional.v L x.1.1) (sub_eq_zero.1 hd)
  simp only [ArithmeticBoundConditionCondition.linearEquivApplySymmApplyEq] at this
  rwa [show FderivIdentityFiniteDimensional.v L t.1.1 = b from LinearEquiv.apply_symm_apply _ _] at this

theorem ArithmeticBoundConditionCondition.powBoundInProof_1723 {k m : ℕ} (h : k ≤ m) : k ^ k ≤ m ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Nat.le_zero.1 h]
  · exact (Nat.pow_le_pow_left h k).trans (Nat.pow_le_pow_right hm h)

theorem ArithmeticBoundConditionCondition.card (hs : subringInProof_5 L e) (hc : TwoNegPosLieSubalgebraData L e 𝔰) [LieAlgebra.IsSimple ℂ (lieSubalgebra_10 hs)] [(lieSubalgebraLieSubalgebra hs hc).IsCartanSubalgebra] :
    Fintype.card (Weight ℂ (lieSubalgebraLieSubalgebra hs hc) (lieSubalgebra_10 hs)) ≤ n := by
  classical
  have hind : iSupIndep fun χ : Weight ℂ (lieSubalgebraLieSubalgebra hs hc) (lieSubalgebra_10 hs) =>
      (genWeightSpace (lieSubalgebra_10 hs) χ : Submodule ℂ (lieSubalgebra_10 hs)) :=
    LieSubmodule.iSupIndep_toSubmodule.2 (iSupIndep_genWeightSpace' ℂ (lieSubalgebraLieSubalgebra hs hc) (lieSubalgebra_10 hs))
  have h1 := hind.subtype_ne_bot_le_finrank
  have h2 : Fintype.card (Weight ℂ (lieSubalgebraLieSubalgebra hs hc) (lieSubalgebra_10 hs)) ≤
      Fintype.card {χ : Weight ℂ (lieSubalgebraLieSubalgebra hs hc) (lieSubalgebra_10 hs) // (genWeightSpace (lieSubalgebra_10 hs) χ : Submodule ℂ (lieSubalgebra_10 hs)) ≠ ⊥} :=
    Fintype.card_le_of_injective (fun χ => ⟨χ, by simpa using χ.genWeightSpace_ne_bot⟩)
      (fun a b hab => by simpa using congrArg Subtype.val hab)
  have h3 : Module.finrank ℂ (lieSubalgebra_10 hs) ≤ n :=
    calc Module.finrank ℂ (lieSubalgebra_10 hs) ≤ Module.finrank ℂ (FderivIdentityFiniteDimensional L) := Submodule.finrank_le (lieSubalgebra_10 hs).toSubmodule
      _ = n := Module.finrank_fin_fun ℂ
  omega

theorem ArithmeticBoundConditionCondition.fin (hs : subringInProof_5 L e) (hc : TwoNegPosLieSubalgebraData L e 𝔰) : ∃ s : Finset (FlipCondition n ℂ), s.card ≤ n ^ n ∧ ↑s ⊆ rangeFilter L e 𝔰 ∧
    ∀ ω ∈ rangeFilter L e 𝔰, ∃ ω' ∈ s, ∀ b ∈ 𝔰, ω *ᵥ b = ω' *ᵥ b := by
  classical
  haveI := lieSubalgebra_11.aevalIdentity_17 hs
  haveI := lieSubalgebraLieSubalgebra.isCartanSubalgebraInProof hs hc
  have hmaps : ∀ ω ∈ rangeFilter L e 𝔰, ∀ t ∈ 𝔰, ω *ᵥ t ∈ 𝔰 := fun ω hω t ht => by
    rw [← hω.2]; exact Submodule.mem_map_of_mem ht
  let R : {ω // ω ∈ rangeFilter L e 𝔰} → (Weight ℂ (lieSubalgebraLieSubalgebra hs hc) (lieSubalgebra_10 hs) → Weight ℂ (lieSubalgebraLieSubalgebra hs hc) (lieSubalgebra_10 hs)) := fun ω =>
    ArithmeticBoundConditionCondition.weightInProof hs hc ω.1 (IsUnitCondition_3.submonoidClosureInduction_4 ω.2.1) (hmaps ω.1 ω.2)
  let pick : (Weight ℂ (lieSubalgebraLieSubalgebra hs hc) (lieSubalgebra_10 hs) → Weight ℂ (lieSubalgebraLieSubalgebra hs hc) (lieSubalgebra_10 hs)) → FlipCondition n ℂ := fun τ =>
    if hτ : ∃ ω, R ω = τ then hτ.choose.1 else 1
  have h1 : (1 : FlipCondition n ℂ) ∈ rangeFilter L e 𝔰 := ⟨(submonoidInProof_4 L e).one_mem, by rw [Matrix.mulVecLin_one, Submodule.map_id]⟩
  have hMonomialIdentity : ∀ τ, pick τ ∈ rangeFilter L e 𝔰 := fun τ => by
    simp only [pick]
    split_ifs with hτ
    exacts [hτ.choose.2, h1]
  refine ⟨Finset.univ.image pick, ?_, ?_, ?_⟩
  · calc (Finset.univ.image pick).card
        ≤ (Finset.univ : Finset (Weight ℂ (lieSubalgebraLieSubalgebra hs hc) (lieSubalgebra_10 hs) → Weight ℂ (lieSubalgebraLieSubalgebra hs hc) (lieSubalgebra_10 hs))).card :=
          Finset.card_image_le
      _ = Fintype.card (Weight ℂ (lieSubalgebraLieSubalgebra hs hc) (lieSubalgebra_10 hs)) ^ Fintype.card (Weight ℂ (lieSubalgebraLieSubalgebra hs hc) (lieSubalgebra_10 hs)) := by
          rw [Finset.card_univ, Fintype.card_fun]
      _ ≤ n ^ n := ArithmeticBoundConditionCondition.powBoundInProof_1723 (ArithmeticBoundConditionCondition.card hs hc)
  · intro ω hω
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hω
    exact hMonomialIdentity τ
  · intro ω hω
    refine ⟨pick (R ⟨ω, hω⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have hex : ∃ ω', R ω' = R ⟨ω, hω⟩ := ⟨⟨ω, hω⟩, rfl⟩
    have hp : pick (R ⟨ω, hω⟩) = hex.choose.1 := by
      simp only [pick]
      rw [dif_pos hex]
    have hR : R hex.choose = R ⟨ω, hω⟩ := hex.choose_spec
    rw [hp]
    exact ArithmeticBoundConditionCondition.det hs hc ω hex.choose.1 (hmaps ω hω) (hmaps _ hex.choose.2)
      (fun χ t => (congrArg (fun f => (f χ : Weight ℂ (lieSubalgebraLieSubalgebra hs hc) (lieSubalgebra_10 hs)) t) hR).symm)

end corootInProof_6

section corootInProof_4
variable {n : ℕ} {L : LieLattice n} {e : FlipCondition n ℂ}

instance FderivIdentityFiniteDimensional.evalMemN (L : LieLattice n) : Module ℚ (FderivIdentityFiniteDimensional L) := inferInstanceAs (Module ℚ (Fin n → ℂ))
instance FderivIdentityFiniteDimensional.tow (L : LieLattice n) : IsScalarTower ℚ ℂ (FderivIdentityFiniteDimensional L) := inferInstanceAs (IsScalarTower ℚ ℂ (Fin n → ℂ))

theorem ArithmeticBoundConditionCondition.isNilpotentEqRange_2 {N : FlipCondition n ℂ} {k j : ℕ} (hN : N ^ k = 0) {v : Fin n → ℂ} (hvImpl : (N ^ j) *ᵥ v = 0) :
    IsNilpotent.exp N *ᵥ v = ∑ i ∈ Finset.range j, ((i.factorial : ℚ)⁻¹ • (N ^ i *ᵥ v)) := by
  have hK : N ^ (k + j) = 0 := by rw [pow_add, hN, zero_mul]
  rw [IsNilpotent.exp_eq_sum hK, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.le_add_left j k)) fun i _ hi => ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [← Nat.sub_add_cancel hi, pow_add, ← mulVec_mulVec, hvImpl, mulVec_zero, smul_zero]

theorem ArithmeticBoundConditionCondition.aevalIdentity_185 {N : FlipCondition n ℂ} {k : ℕ} (hN : N ^ k = 0) {v : Fin n → ℂ} (hvImpl : N *ᵥ (N *ᵥ v) = 0) :
    IsNilpotent.exp N *ᵥ v = v + N *ᵥ v := by
  rw [ArithmeticBoundConditionCondition.isNilpotentEqRange_2 hN (j := 2) (by rw [pow_two, ← mulVec_mulVec, hvImpl])]
  simp [Finset.sum_range_succ]

theorem ArithmeticBoundConditionCondition.mulMemOfReal (x : Fin n → ℂ) : ((2 : ℚ)⁻¹) • x = (1 / 2 : ℂ) • x := by
  rw [← Rat.cast_smul_eq_qsmul ℂ]; norm_num

theorem ArithmeticBoundConditionCondition.isNilpotentEqAdd {N : FlipCondition n ℂ} {k : ℕ} (hN : N ^ k = 0) {v : Fin n → ℂ} (hvImpl : N *ᵥ (N *ᵥ (N *ᵥ v)) = 0) :
    IsNilpotent.exp N *ᵥ v = v + N *ᵥ v + (1 / 2 : ℂ) • (N *ᵥ (N *ᵥ v)) := by
  rw [ArithmeticBoundConditionCondition.isNilpotentEqRange_2 hN (j := 3) (by rw [pow_succ, pow_two, ← mulVec_mulVec, ← mulVec_mulVec, hvImpl])]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, one_mulVec, pow_two,
    ← mulVec_mulVec]
  rw [← ArithmeticBoundConditionCondition.mulMemOfReal]
  norm_num [Nat.factorial]

theorem ArithmeticBoundConditionCondition.isNilpotentIdentity_2 {N : FlipCondition n ℂ} (h : N * e = e * N) : IsNilpotent.exp N * e = e * IsNilpotent.exp N := by
  unfold IsNilpotent.exp
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, (Commute.pow_left h i).eq]

theorem ArithmeticBoundConditionCondition.isNilpotentExp_4 {N : FlipCondition n ℂ} (hN : IsNilpotent N) : CharZeroModelCondition_2 (IsNilpotent.exp N) := by
  have hspImpl : ∀ z ∈ spectrum ℂ (IsNilpotent.exp N), z = 1 := by
    intro z hz
    by_contra h1
    rw [spectrum.mem_iff] at hz
    apply hz
    have hn : IsNilpotent (-(IsNilpotent.exp N - 1)) := (IsNilpotent.isNilpotent_exp_sub_one hN).neg
    have heq : algebraMap ℂ (FlipCondition n ℂ) z - IsNilpotent.exp N =
        algebraMap ℂ (FlipCondition n ℂ) (z - 1) + -(IsNilpotent.exp N - 1) := by
      rw [map_sub, map_one]; abel
    rw [heq]
    exact hn.isUnit_add_left_of_commute ((isUnit_iff_ne_zero.2 (sub_ne_zero.2 h1)).map _)
      (Algebra.commutes (z - 1) _).symm
  intro z hz _
  have hle : Subgroup.closure {u : ℂˣ | u.1 ∈ spectrum ℂ (IsNilpotent.exp N)} ≤ ⊥ := by
    rw [Subgroup.closure_le]
    intro u hu
    rw [SetLike.mem_coe, Subgroup.mem_bot]
    exact Units.ext (by simpa using hspImpl _ hu)
  exact Subgroup.mem_bot.1 (hle hz)

theorem ArithmeticBoundConditionCondition.matrixToLin {g : FlipCondition n ℂ} (he : e * e = e) (hp : IsUnitCondition_3 L e g) : IsUnitSubmonoidCondition L e g := by
  refine ⟨hp.1, hp.2.1, fun x => ?_⟩
  refine Matrix.toLin'.injective (LinearMap.ext fun u => ?_)
  simp only [Matrix.toLin'_apply, ← mulVec_mulVec]
  have h1 : e *ᵥ (e *ᵥ x) = e *ᵥ x := by rw [mulVec_mulVec, he]
  have h2 : e *ᵥ (e *ᵥ u) = e *ᵥ u := by rw [mulVec_mulVec, he]
  exact hp.2.2 _ _ h1 h2

end corootInProof_4

section corootInProof_13
variable {n : ℕ} {L : LieLattice n} {e : FlipCondition n ℂ}

def ArithmeticBoundConditionCondition.aevalEqPolynomial (hs : subringInProof_5 L e) (x : lieSubalgebra_10 hs) : LieDerivation ℂ (lieSubalgebra_10 hs) (lieSubalgebra_10 hs) :=
  { toLinearMap := LieAlgebra.ad ℂ (lieSubalgebra_10 hs) x
    leibniz' := fun a b => by
      simp only [LieAlgebra.ad_apply]
      rw [leibniz_lie, ← lie_skew ⁅x, a⁆ b]
      abel }

theorem ArithmeticBoundConditionCondition.finrankEqSubmodule (hs : subringInProof_5 L e) (x w : lieSubalgebra_10 hs) (i : ℕ) :
    (ad L ℂ (FderivIdentityFiniteDimensional.v L x.1) * e) ^ i *ᵥ FderivIdentityFiniteDimensional.v L w.1 = FderivIdentityFiniteDimensional.v L (((LieAlgebra.ad ℂ (lieSubalgebra_10 hs) x) ^ i) w).1 := by
  induction i generalizing w with
  | zero => simp
  | succ i ih =>
    have h1 : (ad L ℂ (FderivIdentityFiniteDimensional.v L x.1) * e) *ᵥ FderivIdentityFiniteDimensional.v L w.1 = FderivIdentityFiniteDimensional.v L ((LieAlgebra.ad ℂ (lieSubalgebra_10 hs) x) w).1 := by
      rw [← mulVec_mulVec, (show e *ᵥ FderivIdentityFiniteDimensional.v L w.1 = FderivIdentityFiniteDimensional.v L w.1 from w.2), LieAlgebra.ad_apply]
      exact (FderivIdentityFiniteDimensional.colIdentity L x.1 w.1).symm
    rw [pow_succ, ← mulVec_mulVec, h1, ih, pow_succ, Module.End.mul_apply]

theorem ArithmeticBoundConditionCondition.isNilpotentInProof_16 (hs : subringInProof_5 L e) (x : lieSubalgebra_10 hs) (hx : IsNilpotent (LieAlgebra.ad ℂ (lieSubalgebra_10 hs) x)) :
    IsNilpotent (ad L ℂ (FderivIdentityFiniteDimensional.v L x.1) * e) := by
  obtain ⟨k, hk⟩ := hx
  refine ⟨k + 1, Matrix.toLin'.injective (LinearMap.ext fun u => ?_)⟩
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, zero_mulVec, pow_succ, ← mulVec_mulVec]
  have hmem : e *ᵥ ((ad L ℂ (FderivIdentityFiniteDimensional.v L x.1) * e) *ᵥ u) = (ad L ℂ (FderivIdentityFiniteDimensional.v L x.1) * e) *ᵥ u := by
    rw [mulVec_mulVec, ← mul_assoc, ← hs.2.2.1 _ x.2, mul_assoc, hs.1]
  let w : lieSubalgebra_10 hs := ⟨(FderivIdentityFiniteDimensional.v L).symm ((ad L ℂ (FderivIdentityFiniteDimensional.v L x.1) * e) *ᵥ u), by
    change e *ᵥ FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm _) = FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm _)
    rw [LinearEquiv.apply_symm_apply]; exact hmem⟩
  have := ArithmeticBoundConditionCondition.finrankEqSubmodule hs x w k
  rw [hk, LinearMap.zero_apply,
    show FderivIdentityFiniteDimensional.v L w.1 = (ad L ℂ (FderivIdentityFiniteDimensional.v L x.1) * e) *ᵥ u from LinearEquiv.apply_symm_apply _ _] at this
  rw [this]
  change FderivIdentityFiniteDimensional.v L (0 : FderivIdentityFiniteDimensional L) = 0
  exact map_zero _

theorem ArithmeticBoundConditionCondition.isNilpotentIdentity (hs : subringInProof_5 L e) (x w : lieSubalgebra_10 hs) (hx : IsNilpotent (LieAlgebra.ad ℂ (lieSubalgebra_10 hs) x)) :
    IsNilpotent.exp (ad L ℂ (FderivIdentityFiniteDimensional.v L x.1) * e) *ᵥ FderivIdentityFiniteDimensional.v L w.1 =
      FderivIdentityFiniteDimensional.v L ((IsNilpotent.exp (LieAlgebra.ad ℂ (lieSubalgebra_10 hs) x)) w).1 := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨m, hm⟩ := ArithmeticBoundConditionCondition.isNilpotentInProof_16 hs x ⟨k, hk⟩
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_left m k) hm),
    IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_right m k) hk), Matrix.sum_mulVec, LinearMap.sum_apply]
  let ι : lieSubalgebra_10 hs →ₗ[ℂ] Fin n → ℂ := (FderivIdentityFiniteDimensional.v L).toLinearMap ∘ₗ (lieSubalgebra_10 hs).toSubmodule.subtype
  change _ = ι _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mulVec, ArithmeticBoundConditionCondition.finrankEqSubmodule, LinearMap.smul_apply, map_rat_smul]
  rfl

theorem ArithmeticBoundConditionCondition.isNilpotentExp_5 (hs : subringInProof_5 L e) (x : lieSubalgebra_10 hs) (hx : IsNilpotent (LieAlgebra.ad ℂ (lieSubalgebra_10 hs) x)) :
    IsUnitCondition_3 L e (IsNilpotent.exp (ad L ℂ (FderivIdentityFiniteDimensional.v L x.1) * e)) := by
  have hN := ArithmeticBoundConditionCondition.isNilpotentInProof_16 hs x hx
  have hc : (ad L ℂ (FderivIdentityFiniteDimensional.v L x.1) * e) * e = e * (ad L ℂ (FderivIdentityFiniteDimensional.v L x.1) * e) := by
    rw [mul_assoc, hs.1, ← mul_assoc, ← hs.2.2.1 _ x.2, mul_assoc, hs.1]
  refine ⟨IsNilpotent.isUnit_exp hN, ArithmeticBoundConditionCondition.isNilpotentIdentity_2 hc, fun a b ha hb => ?_⟩
  let a' : lieSubalgebra_10 hs := ⟨(FderivIdentityFiniteDimensional.v L).symm a, by
    change e *ᵥ FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm a) = FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm a)
    rw [LinearEquiv.apply_symm_apply]; exact ha⟩
  let b' : lieSubalgebra_10 hs := ⟨(FderivIdentityFiniteDimensional.v L).symm b, by
    change e *ᵥ FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm b) = FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm b)
    rw [LinearEquiv.apply_symm_apply]; exact hb⟩
  have singleIdentity : FderivIdentityFiniteDimensional.v L a'.1 = a := LinearEquiv.apply_symm_apply _ _
  have evalIdentity : FderivIdentityFiniteDimensional.v L b'.1 = b := LinearEquiv.apply_symm_apply _ _
  have e1 : ad L ℂ a *ᵥ b = FderivIdentityFiniteDimensional.v L ⁅a', b'⁆.1 := by
    rw [← singleIdentity, ← evalIdentity]; exact (FderivIdentityFiniteDimensional.colIdentity L a'.1 b'.1).symm
  have key : IsNilpotent.exp (LieAlgebra.ad ℂ (lieSubalgebra_10 hs) x) ⁅a', b'⁆ =
      ⁅IsNilpotent.exp (LieAlgebra.ad ℂ (lieSubalgebra_10 hs) x) a', IsNilpotent.exp (LieAlgebra.ad ℂ (lieSubalgebra_10 hs) x) b'⁆ := by
    have := (LieDerivation.exp (ArithmeticBoundConditionCondition.aevalEqPolynomial hs x) hx).map_lie a' b'
    exact this
  rw [e1, ArithmeticBoundConditionCondition.isNilpotentIdentity hs x _ hx, key]
  conv_rhs => rw [← singleIdentity, ← evalIdentity, ArithmeticBoundConditionCondition.isNilpotentIdentity hs x _ hx, ArithmeticBoundConditionCondition.isNilpotentIdentity hs x _ hx]
  exact FderivIdentityFiniteDimensional.colIdentity L _ _

end corootInProof_13

section corootInProof_12
variable {n : ℕ} {L : LieLattice n} {e : FlipCondition n ℂ} {𝔰 : adjoinFiniteDimensional n ℂ}

theorem ArithmeticBoundConditionCondition.isNilpotentEqSub {N₁ N₂ : FlipCondition n ℂ} {k₁ k₂ : ℕ} (h₁ : N₁ ^ k₁ = 0) (h₂ : N₂ ^ k₂ = 0) {t E F h : Fin n → ℂ} (a : ℂ)
    (p₁ : N₁ *ᵥ t = -(a • E)) (p₂ : N₁ *ᵥ E = 0) (p₃ : N₁ *ᵥ h = -(2 • E))
    (q₁ : N₂ *ᵥ t = -(a • F)) (q₂ : N₂ *ᵥ F = 0) (q₃ : N₂ *ᵥ E = h) (hEqInProof_50 : N₂ *ᵥ h = -(2 • F)) :
    (IsNilpotent.exp N₁ * IsNilpotent.exp N₂ * IsNilpotent.exp N₁) *ᵥ t = t - a • h := by
  rw [two_nsmul] at p₃ hEqInProof_50
  have hIsNilpotentEqSub_2 : IsNilpotent.exp N₁ *ᵥ t = t - a • E := by
    rw [ArithmeticBoundConditionCondition.aevalIdentity_185 h₁ (by rw [p₁, mulVec_neg, mulVec_smul, p₂, smul_zero, neg_zero]), p₁]; module
  have hIsNilpotentIdentity_2 : IsNilpotent.exp N₁ *ᵥ E = E := by
    rw [ArithmeticBoundConditionCondition.aevalIdentity_185 h₁ (by rw [p₂, mulVec_zero]), p₂, add_zero]
  have hAddEqFieldSimp_2 : IsNilpotent.exp N₁ *ᵥ h = h - 2 • E := by
    rw [ArithmeticBoundConditionCondition.aevalIdentity_185 h₁ (by rw [p₃, mulVec_neg, mulVec_add, p₂, add_zero, neg_zero]), p₃]; module
  have hIsNilpotentEqSub : IsNilpotent.exp N₂ *ᵥ t = t - a • F := by
    rw [ArithmeticBoundConditionCondition.aevalIdentity_185 h₂ (by rw [q₁, mulVec_neg, mulVec_smul, q₂, smul_zero, neg_zero]), q₁]; module
  have hIsNilpotentEqAdd : IsNilpotent.exp N₂ *ᵥ E = E + h - F := by
    rw [ArithmeticBoundConditionCondition.isNilpotentEqAdd h₂ (by rw [q₃, hEqInProof_50, mulVec_neg, mulVec_add, q₂, add_zero, neg_zero]), q₃, hEqInProof_50]; module
  rw [← mulVec_mulVec, ← mulVec_mulVec, hIsNilpotentEqSub_2, mulVec_sub, mulVec_smul, hIsNilpotentEqSub, hIsNilpotentEqAdd]
  have : t - a • F - a • (E + h - F) = t - a • E - a • h := by module
  rw [this, mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul, hIsNilpotentEqSub_2, hIsNilpotentIdentity_2, hAddEqFieldSimp_2]
  module

theorem ArithmeticBoundConditionCondition.reflImpl (hs : subringInProof_5 L e) (hc : TwoNegPosLieSubalgebraData L e 𝔰) [LieAlgebra.IsSimple ℂ (lieSubalgebra_10 hs)] [(lieSubalgebraLieSubalgebra hs hc).IsCartanSubalgebra]
    (α : Weight ℂ (lieSubalgebraLieSubalgebra hs hc) (lieSubalgebra_10 hs)) (hα : α.IsNonZero) :
    ∃ g ∈ rangeFilter L e 𝔰, ∀ t' : lieSubalgebraLieSubalgebra hs hc, g *ᵥ FderivIdentityFiniteDimensional.v L t'.1.1 =
      FderivIdentityFiniteDimensional.v L (t' - α t' • coroot α : lieSubalgebraLieSubalgebra hs hc).1.1 := by
  obtain ⟨h, E, F, ht, hE, hF⟩ := exists_isSl2Triple_of_weight_isNonZero hα
  have hContDiffOnIdentity : h = ((coroot α : lieSubalgebraLieSubalgebra hs hc) : lieSubalgebra_10 hs) := ht.h_eq_coroot hα hE hF
  have hα0 : (α : lieSubalgebraLieSubalgebra hs hc → ℂ) ≠ 0 := hα
  have hα1 : ((-α : Weight ℂ (lieSubalgebraLieSubalgebra hs hc) (lieSubalgebra_10 hs)) : lieSubalgebraLieSubalgebra hs hc → ℂ) ≠ 0 := by
    intro h0; apply hα0; funext x; have := congrFun h0 x; simpa using this
  have hNLtE : IsNilpotent (LieAlgebra.ad ℂ (lieSubalgebra_10 hs) E) := isNilpotent_ad_of_mem_rootSpace (lieSubalgebraLieSubalgebra hs hc) hα0 hE
  have hF' : -F ∈ rootSpace (lieSubalgebraLieSubalgebra hs hc) (-α : Weight ℂ (lieSubalgebraLieSubalgebra hs hc) (lieSubalgebra_10 hs)) := neg_mem hF
  have hAddBound_16 : IsNilpotent (LieAlgebra.ad ℂ (lieSubalgebra_10 hs) (-F)) := isNilpotent_ad_of_mem_rootSpace (lieSubalgebraLieSubalgebra hs hc) hα1 hF'
  let ι : lieSubalgebra_10 hs →ₗ[ℂ] Fin n → ℂ := (FderivIdentityFiniteDimensional.v L).toLinearMap ∘ₗ (lieSubalgebra_10 hs).toSubmodule.subtype
  have hN : ∀ x y : lieSubalgebra_10 hs, (ad L ℂ (FderivIdentityFiniteDimensional.v L x.1) * e) *ᵥ ι y = ι ⁅x, y⁆ := fun x y => by
    have := ArithmeticBoundConditionCondition.finrankEqSubmodule hs x y 1
    rw [pow_one, pow_one, LieAlgebra.ad_apply] at this
    exact this
  have hg₁ : IsNilpotent.exp (ad L ℂ (FderivIdentityFiniteDimensional.v L E.1) * e) ∈ submonoidInProof_4 L e :=
    Submonoid.subset_closure ⟨ArithmeticBoundConditionCondition.matrixToLin hs.1 (ArithmeticBoundConditionCondition.isNilpotentExp_5 hs E hNLtE), ArithmeticBoundConditionCondition.isNilpotentExp_4 (ArithmeticBoundConditionCondition.isNilpotentInProof_16 hs E hNLtE)⟩
  have hg₂ : IsNilpotent.exp (ad L ℂ (FderivIdentityFiniteDimensional.v L (-F).1) * e) ∈ submonoidInProof_4 L e :=
    Submonoid.subset_closure ⟨ArithmeticBoundConditionCondition.matrixToLin hs.1 (ArithmeticBoundConditionCondition.isNilpotentExp_5 hs (-F) hAddBound_16), ArithmeticBoundConditionCondition.isNilpotentExp_4 (ArithmeticBoundConditionCondition.isNilpotentInProof_16 hs (-F) hAddBound_16)⟩
  obtain ⟨k₁, hk₁⟩ := ArithmeticBoundConditionCondition.isNilpotentInProof_16 hs E hNLtE
  obtain ⟨k₂, hk₂⟩ := ArithmeticBoundConditionCondition.isNilpotentInProof_16 hs (-F) hAddBound_16
  have hact : ∀ t' : lieSubalgebraLieSubalgebra hs hc, (IsNilpotent.exp (ad L ℂ (FderivIdentityFiniteDimensional.v L E.1) * e) *
      IsNilpotent.exp (ad L ℂ (FderivIdentityFiniteDimensional.v L (-F).1) * e) * IsNilpotent.exp (ad L ℂ (FderivIdentityFiniteDimensional.v L E.1) * e)) *ᵥ
        FderivIdentityFiniteDimensional.v L t'.1.1 = FderivIdentityFiniteDimensional.v L (t' - α t' • coroot α : lieSubalgebraLieSubalgebra hs hc).1.1 := by
    intro t'
    have hres := ArithmeticBoundConditionCondition.isNilpotentEqSub hk₁ hk₂ (t := ι (t' : lieSubalgebra_10 hs)) (E := ι E) (F := ι F) (h := ι h) (α t')
      (by rw [hN, ← lie_skew, ← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace hE t',
        map_neg, map_smul])
      (by rw [hN, lie_self, map_zero])
      (by rw [hN, ← lie_skew, ht.lie_h_e_nsmul, map_neg, map_nsmul])
      (by
        rw [hN]
        have : ⁅-F, (t' : lieSubalgebra_10 hs)⁆ = -(α t' • F) := by
          rw [neg_lie, ← lie_skew, ← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace hF t']
          simp
        rw [this, map_neg, map_smul])
      (by rw [hN, neg_lie, lie_self, neg_zero, map_zero])
      (by rw [hN, neg_lie, lie_skew, ht.lie_e_f])
      (by rw [hN, neg_lie, lie_skew, ht.lie_h_f_nsmul, map_neg, map_nsmul])
    refine hres.trans ?_
    rw [hContDiffOnIdentity]
    rfl
  refine ⟨_, ⟨mul_mem (mul_mem hg₁ hg₂) hg₁, ?_⟩, hact⟩
  have hr2Impl : (α : lieSubalgebraLieSubalgebra hs hc → ℂ) (coroot α) = 2 := root_apply_coroot hα
  have hmem : ∀ t' : lieSubalgebraLieSubalgebra hs hc, FderivIdentityFiniteDimensional.v L t'.1.1 ∈ 𝔰 := fun t' => t'.2
  apply le_antisymm
  · rintro _ ⟨t, ht, rfl⟩
    have htf : e *ᵥ t = t := ArithmeticBoundConditionCondition.bIdentity_34 hc ht
    let t' : lieSubalgebraLieSubalgebra hs hc := ⟨⟨(FderivIdentityFiniteDimensional.v L).symm t, by
      change e *ᵥ FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm t) = FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm t)
      rw [LinearEquiv.apply_symm_apply]; exact htf⟩, by
      change FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm t) ∈ 𝔰
      rw [LinearEquiv.apply_symm_apply]; exact ht⟩
    have := hact t'
    rw [show FderivIdentityFiniteDimensional.v L t'.1.1 = t from LinearEquiv.apply_symm_apply _ _] at this
    change _ *ᵥ t ∈ 𝔰
    rw [this]
    exact hmem _
  · intro t ht
    have htf : e *ᵥ t = t := ArithmeticBoundConditionCondition.bIdentity_34 hc ht
    let t' : lieSubalgebraLieSubalgebra hs hc := ⟨⟨(FderivIdentityFiniteDimensional.v L).symm t, by
      change e *ᵥ FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm t) = FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm t)
      rw [LinearEquiv.apply_symm_apply]; exact htf⟩, by
      change FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm t) ∈ 𝔰
      rw [LinearEquiv.apply_symm_apply]; exact ht⟩
    let t₂ : lieSubalgebraLieSubalgebra hs hc := t' - α t' • coroot α
    refine ⟨FderivIdentityFiniteDimensional.v L t₂.1.1, hmem t₂, ?_⟩
    change _ *ᵥ FderivIdentityFiniteDimensional.v L t₂.1.1 = t
    rw [hact t₂]
    have h2 : t₂ - α t₂ • coroot α = t' := by
      have : α t₂ = -(α t') := by
        simp only [t₂, map_sub, map_smul, hr2Impl, smul_eq_mul]
        ring
      rw [this]
      simp only [t₂]
      module
    rw [h2]
    exact LinearEquiv.apply_symm_apply _ _

theorem ArithmeticBoundConditionCondition.vanishingIdealEqIdeal (hs : subringInProof_5 L e) (hc : TwoNegPosLieSubalgebraData L e 𝔰) : ∀ ν ∈ 𝔰, ν ≠ 0 →
    𝔰 ≤ Submodule.span ℂ ((· *ᵥ ν) '' rangeFilter L e 𝔰) := by
  haveI := lieSubalgebra_11.aevalIdentity_17 hs
  haveI := lieSubalgebraLieSubalgebra.isCartanSubalgebraInProof hs hc
  intro ν hν realInProof_32
  set Q := Submodule.span ℂ ((· *ᵥ ν) '' rangeFilter L e 𝔰) with hQEqAdd
  let complexInProof_34 : lieSubalgebraLieSubalgebra hs hc →ₗ[ℂ] Fin n → ℂ :=
    (FderivIdentityFiniteDimensional.v L).toLinearMap ∘ₗ (lieSubalgebra_10 hs).toSubmodule.subtype ∘ₗ (lieSubalgebraLieSubalgebra hs hc).toSubmodule.subtype
  let q : Submodule ℂ (lieSubalgebraLieSubalgebra hs hc) := Q.comap complexInProof_34
  have h1 : (1 : FlipCondition n ℂ) ∈ rangeFilter L e 𝔰 := ⟨(submonoidInProof_4 L e).one_mem, by rw [Matrix.mulVecLin_one, Submodule.map_id]⟩
  have hmul : ∀ g ∈ rangeFilter L e 𝔰, ∀ ω ∈ rangeFilter L e 𝔰, g * ω ∈ rangeFilter L e 𝔰 := fun g hg ω hω =>
    ⟨mul_mem hg.1 hω.1, by rw [Matrix.mulVecLin_mul, Submodule.map_comp, hω.2, hg.2]⟩
  have hQ : ∀ g ∈ rangeFilter L e 𝔰, ∀ y ∈ Q, g *ᵥ y ∈ Q := by
    intro g hg y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ω, hω, rfl⟩ := hx
      exact Submodule.subset_span ⟨g * ω, hmul g hg ω hω, (mulVec_mulVec _ _ _).symm⟩
    | zero => rw [mulVec_zero]; exact Q.zero_mem
    | add x y _ _ hx hy => rw [mulVec_add]; exact Q.add_mem hx hy
    | smul a x _ hx => rw [mulVec_smul]; exact Q.smul_mem a hx
  have hνf : e *ᵥ ν = ν := ArithmeticBoundConditionCondition.bIdentity_34 hc hν
  let ν' : lieSubalgebraLieSubalgebra hs hc := ⟨⟨(FderivIdentityFiniteDimensional.v L).symm ν, by
    change e *ᵥ FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm ν) = FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm ν)
    rw [LinearEquiv.apply_symm_apply]; exact hνf⟩, by
    change FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm ν) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact hν⟩
  have hq : q = ⊤ := by
    refine RootPairing.IsIrreducible.eq_top_of_invtSubmodule_coreflection (P := rootSystem (lieSubalgebraLieSubalgebra hs hc)) q
      (fun i => ?_) ?_
    · rw [Module.End.mem_invtSubmodule]
      intro t' ht'
      obtain ⟨g, hg, hact⟩ := ArithmeticBoundConditionCondition.reflImpl hs hc i.1 (LieSubalgebra.isNonZero_coe_root i)
      change complexInProof_34 (t' - i.1 t' • coroot i.1) ∈ Q
      have := hact t'
      change g *ᵥ complexInProof_34 t' = complexInProof_34 (t' - i.1 t' • coroot i.1) at this
      rw [← this]
      exact hQ g hg _ ht'
    · intro hbot
      have onePoint_30 : ν' ∈ q := by
        change complexInProof_34 ν' ∈ Q
        rw [show complexInProof_34 ν' = ν from LinearEquiv.apply_symm_apply (FderivIdentityFiniteDimensional.v L) ν]
        exact Submodule.subset_span ⟨1, h1, one_mulVec ν⟩
      rw [hbot, Submodule.mem_bot] at onePoint_30
      apply realInProof_32
      have := congrArg complexInProof_34 onePoint_30
      rwa [map_zero, show complexInProof_34 ν' = ν from LinearEquiv.apply_symm_apply (FderivIdentityFiniteDimensional.v L) ν] at this
  intro t ht
  have htf : e *ᵥ t = t := ArithmeticBoundConditionCondition.bIdentity_34 hc ht
  let t' : lieSubalgebraLieSubalgebra hs hc := ⟨⟨(FderivIdentityFiniteDimensional.v L).symm t, by
    change e *ᵥ FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm t) = FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm t)
    rw [LinearEquiv.apply_symm_apply]; exact htf⟩, by
    change FderivIdentityFiniteDimensional.v L ((FderivIdentityFiniteDimensional.v L).symm t) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact ht⟩
  have : t' ∈ q := hq ▸ Submodule.mem_top
  have h2 : complexInProof_34 t' ∈ Q := this
  rwa [show complexInProof_34 t' = t from LinearEquiv.apply_symm_apply (FderivIdentityFiniteDimensional.v L) t] at h2

end corootInProof_12

theorem finInProof_11 : ArithmeticBoundConditionCondition := by
  intro n
  exact ⟨n ^ n, fun L e 𝔰 _ hs hc => ⟨ArithmeticBoundConditionCondition.fin hs hc, ArithmeticBoundConditionCondition.vanishingIdealEqIdeal hs hc, ArithmeticBoundConditionCondition.isUnitGtElim hs hc⟩⟩

end PureShimura.GaloisRepresentations
