import P.PureShimuraVarieties.RootsAndWeights.IsAddTorsionFreeOfIsTorsionFree
import P.PureShimuraVarieties.RootsAndWeights.LieSmulLie
import P.PureShimuraVarieties.HermitianSymmetricDomains.OfRealAmToLinearMap
import P.PureShimuraVarieties.RootsAndWeights.StarMulVecLin

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.M
open Matrix Complex PureShimura.Lie PureShimura.L PureShimura.Top PureShimura.Top.U
open scoped ComplexOrder
variable {n r : ℕ} {L : LieLattice n} {J : MatrixMvPolynomialCondition n ℝ} {E : dualNumber} {A : Matrix (Fin r) (Fin r) ℤ}

structure InlCondition (L : LieLattice n) (J : MatrixMvPolynomialCondition n ℝ) (E : dualNumber) (ι : Type) [Fintype ι] [DecidableEq ι] where
  ρ : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] Matrix ι ι ℂ
  h : ι → ℂ
  lie : ∀ x y, ρ (ad L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x
  tr : ∀ x, (ρ x).trace = 0
  existsNeZeroInjective : ∀ k p q, ρ (Pi.single k 1) p q ∈ E
  hm : ∀ p, h p ∈ E ∧ star (h p) = h p
  equivPerm_3 : ∀ x, (ρ x)ᴴ * diagonal h + diagonal h * ρ (star x) = 0
  inj : ∀ x : MatrixMvPolynomialCondition n ℂ, (∀ σ : ℂ ≃+* ℂ, ρ (σ ∘ x) = 0) → x = 0
  torsionPoints : ∀ σ : ℂ ≃+* ℂ, ∃ (a η : ℝ) (ε : ι → ℝ), η ≠ 0 ∧ (∀ p, (ε p = 1 ∨ ε p = -1) ∧ 0 < η * ε p * (σ (h p)).re) ∧
    (2 : ℂ) • (ρ (σ.symm ∘ comapIdentity J)).map σ = diagonal fun p => I * (a + ε p)

def G (_ : LieLattice n) := MatrixMvPolynomialCondition n ℂ
instance : LieRing (G L) := mulMemToSubmodule L ℂ
instance : LieAlgebra ℂ (G L) := la L ℂ
instance : FiniteDimensional ℂ (G L) := inferInstanceAs (FiniteDimensional ℂ (MatrixMvPolynomialCondition n ℂ))
variable (L) in
def starRingEndInProof_3 : G L →ₛₗ[starRingEnd ℂ] G L := (starLinearEquiv ℂ : MatrixMvPolynomialCondition n ℂ ≃ₗ⋆[ℂ] MatrixMvPolynomialCondition n ℂ).toLinearMap
section
variable (σ : ℂ ≃+* ℂ) (x z : MatrixMvPolynomialCondition n ℂ)
theorem mulVecDotProductEq_6 : σ ∘ (ad L ℂ x *ᵥ z) = ad L ℂ (σ ∘ x) *ᵥ σ ∘ z := funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem mapMulApplySymmApplyEq (c : ℂ) : σ ∘ (c • x) = σ c • σ ∘ x := funext fun _ => map_mul σ _ _
theorem xIdentity_37 : σ ∘ σ.symm ∘ x = x := funext fun _ => σ.apply_symm_apply _
theorem xIdentity_34 : σ.symm ∘ σ ∘ x = x := funext fun _ => σ.symm_apply_apply _
theorem submoduleInProof_50 : σ ∘ (0 : MatrixMvPolynomialCondition n ℂ) = 0 := funext fun _ => map_zero σ
theorem starEqComapIdentity_2 (y : MatrixMvPolynomialCondition n ℝ) : star (comapIdentity y) = comapIdentity y := funext fun _ => conj_ofReal _
variable {σ x z} in
theorem xIdentitySubgroupEq {l : ℂ} (h : ad L ℂ x *ᵥ σ ∘ z = l • σ ∘ z) : ad L ℂ (σ.symm ∘ x) *ᵥ z = σ.symm l • z := by
  simpa only [mulVecDotProductEq_6, mapMulApplySymmApplyEq, xIdentity_34] using congrArg (σ.symm ∘ ·) h
end
theorem subgroupInProof_5 (x y : G L) : starRingEndInProof_3 L ⁅x, y⁆ = ⁅starRingEndInProof_3 L x, starRingEndInProof_3 L y⁆ := mulVecDotProductEq_6 starRingAut x y
theorem xIdentity_43 (x : G L) : starRingEndInProof_3 L (starRingEndInProof_3 L x) = x := star_star (R := MatrixMvPolynomialCondition n ℂ) x
theorem detNeZero_3 (h : TwoNegPosLieSubalgebraData A) : A.det ≠ 0 := fun z => by
  obtain ⟨d, -, p⟩ := h.pos
  obtain ⟨v, a, b⟩ := exists_vecMul_eq_zero_iff.2 z
  have := p.dotProduct_mulVec_pos a
  rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, b, zero_dotProduct] at this
  exact this.false
theorem addIdentity_233 {ι : Type} [Finite ι] {ν : ι → ℤ} (h : ∀ p q, ν p - ν q ≤ 1) : ∃ k, ∀ p, ν p = k ∨ ν p = k + 1 := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, isEmptyElim⟩
  · obtain ⟨q, a⟩ := Finite.exists_min ν
    exact ⟨ν q, fun p => by have := a p; have := h p q; omega⟩
theorem castHomIdentity_2 (φ : ℂ →ₗ[E] ℂ) {κ : Type} [Fintype κ] {a : κ → ℂ} (h : ∀ k, a k ∈ E) (x : κ → ℂ) :
    φ (∑ k, a k * x k) = ∑ k, a k * φ (x k) :=
  (map_sum φ _ _).trans (Finset.sum_congr rfl fun k _ => φ.map_smul ⟨_, h k⟩ _)
theorem matrixIdentityMapNegEq (φ : ℂ →ₗ[E] ℂ) {y : MatrixMvPolynomialCondition n ℂ} (h : ∀ k, y k ∈ E) (x : MatrixMvPolynomialCondition n ℂ) : φ ∘ (ad L ℂ y *ᵥ x) = ad L ℂ y *ᵥ φ ∘ x :=
  funext fun i => castHomIdentity_2 φ (fun j => by
    rw [ad, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (h k) (intCast_mem E _)) x
theorem prodEqSum_3 {ι : Type} [DecidableEq ι] (s : Finset ι) (a : ι → ℤ) : ∏ i ∈ s, (-1 : ℝ) ^ a i = (-1) ^ ∑ i ∈ s, a i := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s m ih => rw [Finset.prod_insert m, Finset.sum_insert m, ih, zpow_add₀ (by norm_num)]

namespace PullBindCondition
variable (P : IntermediateFieldMatrixSubmoduleData L J E A ⊤)
include P
theorem gen (W : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)) (a : Lie.Sub L W) (b : ∀ (σ : ℂ ≃+* ℂ) i, σ ∘ P.e i ∈ W) (x) : x ∈ W :=
  P.gen.2 ⟨a, b⟩ (submoduleIff_3.2 fun _ => trivial)
theorem subalgebraMatrixOfReal (cm : FiniteDimensionalStarCondition E) (i) : P.c i ∈ E := by
  obtain ⟨k, a⟩ := Function.ne_iff.1 (P.mem i).1
  have b : star (P.e i k) = P.c i * P.f i k := congrFun (P.mem i).2.2 k
  rw [eq_div_of_mul_eq (right_ne_zero_of_mul (b ▸ star_ne_zero.2 a)) b.symm]
  exact div_mem (cm.2.2 starRingAut _ ((P.mem i).2.1 k).1).1 ((P.mem i).2.1 k).2
theorem starIdentity_2 (cm : FiniteDimensionalStarCondition E) (σ : ℂ ≃+* ℂ) (i) : star (σ ∘ P.e i) = σ (P.c i) • σ ∘ P.f i := by
  rw [← mapMulApplySymmApplyEq, ← (P.mem i).2.2]
  exact funext fun k => (cm.2.2 σ _ ((P.mem i).2.1 k).1).2.symm
theorem pderivGt (cm : FiniteDimensionalStarCondition E) (σ : ℂ ≃+* ℂ) : (∀ i, σ (P.c i) ≠ 0 ∧ star (σ (P.c i)) = σ (P.c i) ∧
    starRingEndInProof_3 L (σ ∘ P.f i) = (σ (P.c i))⁻¹ • σ ∘ P.e i) ∧ ValuationSubmonoidCondition (L := G L) A (fun i => σ ∘ P.e i) fun i => σ ∘ P.f i :=
  isNonarchimedeanIff (starRingEndInProof_3 L) subgroupInProof_5 xIdentity_43 (starIdentity_2 P cm σ) P.aevalIff_3.1.two (U.PullBindCondition.evalIffFilter P σ) (fun i j => by
    have := congrArg (σ ∘ ·) (P.rel i j).1
    simp only [colIdentity, mulVecDotProductEq_6] at this
    exact this.trans (funext fun k => map_zsmul σ _ _)) fun i j d =>
    (mulVecDotProductEq_6 σ _ _).symm.trans ((congrArg (σ ∘ ·) ((P.rel i j).2 d)).trans (submoduleInProof_50 σ))
theorem relIndexIdentity (cm : FiniteDimensionalStarCondition E) (σ : ℂ ≃+* ℂ) (i) : ad L ℂ (comapIdentity J) *ᵥ σ ∘ P.f i = -(I * P.μ σ i) • σ ∘ P.f i :=
  smulRightInjectiveMapSmulEq (starRingEndInProof_3 L) subgroupInProof_5 (starIdentity_2 P cm σ) (pderivGt P cm σ).1 (starEqComapIdentity_2 J) (by simp) (P.torsionPoints σ i)
variable (hJImpl : J ∈ pts L) (cm : FiniteDimensionalStarCondition E)
include hJImpl cm
theorem top (x : G L) : ∃ y ∈ aevalIdentity_2 (L := G L) P.e P.f, x - y ∈ zeroLocusGt (L := G L) P.e P.f := by
  have : LieAlgebra.IsKilling ℂ (G L) := letIInProof_2 L ℂ hJImpl
  have k := P.colLeSpan (aevalIdentity_2 (L := G L) P.e P.f).toSubmodule (fun x a y b => LieSubalgebra.lie_mem (L := G L) _ a b) (auxData (L := G L))
  refine adjoinEqTop_3 (L := G L) (gen P (aevalIdentity_2 (L := G L) P.e P.f).normalizer.toSubmodule (fun x a y b => LieSubalgebra.lie_mem (L := G L) _ a b) fun σ i =>
    idealEqLog (L := G L) fun j => ⟨k σ i j, ?_⟩) x
  have s := (pderivGt P cm (RingEquiv.refl ℂ)).1
  have := aevalIdentityMembership_13 (starRingEndInProof_3 L) subgroupInProof_5 (fun i => (P.mem i).2.2) s (k (σ.trans starRingAut) i j)
  replace this : ad L ℂ (star (star (σ ∘ P.e i))) *ᵥ star (P.e j) ∈ (aevalIdentity_2 (L := G L) P.e P.f).toSubmodule := (subgroupInProof_5 _ _ ▸ this :)
  rw [star_star, (P.mem j).2.2, mulVec_smul] at this
  exact (Submodule.smul_mem_iff _ (s j).1).1 this
theorem mvPolynomialPolynomial_3 (σ : ℂ ≃+* ℂ) (i) : 0 < (-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i := by
  have q : (-(isKillingDistinct L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))).map ofReal = -(isKillingDistinct L ℂ * (1 + (2 : ℂ) • ad L ℂ (comapIdentity J) ^ 2)) := by
    rw [ofRealIdentity_10, comapIdentityEqOfRealHom, two_smul, two_smul]
    change ofRealHom.mapMatrix _ = -(ofRealHom.mapMatrix _ * (1 + (ofRealHom.mapMatrix _ ^ 2 + ofRealHom.mapMatrix _ ^ 2)))
    simp only [map_neg, map_mul, map_add, map_one, map_pow]
  have a := mulEqSubmonoid (starRingEndInProof_3 L) subgroupInProof_5 (starIdentity_2 P cm σ) (pderivGt P cm σ).1 (pderivGt P cm σ).2 P.aevalIff_3.1.two (U.PullBindCondition.evalIffFilter P σ) (starEqComapIdentity_2 J) (killingForm ℂ (G L))
    (LieModule.traceForm_apply_lie_apply ℂ _ _) (fun (y : MatrixMvPolynomialCondition n ℂ) d => by
      have := (q ▸ ofRealPosDef hJImpl.2).dotProduct_mulVec_pos d
      rw [neg_mulVec, dotProduct_neg, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec] at this
      exact this.trans_eq (congrArg _ (letIInProof_13 L ℂ _ _).symm)) (P.torsionPoints σ i)
  have b := congrArg (· *ᵥ σ ∘ P.e i) (comapIdentityIdentity hJImpl)
  simp only [pow_three, ← mulVec_mulVec, show ad L ℂ (comapIdentity J) *ᵥ _ = _ from P.torsionPoints σ i, mulVec_smul, neg_mulVec, smul_smul,
    ← neg_smul] at b
  have d : ((P.μ σ i * ((P.μ σ i - 1) * (P.μ σ i + 1)) : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination I * smul_left_injective ℂ (U.PullBindCondition.evalIffFilter P σ i) b - ((P.μ σ i : ℂ) ^ 3 * (I * I - 1) + P.μ σ i) * I_mul_I
  have := (pos_iff.1 a).1
  simp only [Int.cast_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at d
  rcases d with d | d | d <;> rw [d] at this ⊢ <;> norm_num at this ⊢ <;> simpa using this
end PullBindCondition

theorem singleSubmodule {κ : Type} [Fintype κ] {e f : Fin r → MatrixMvPolynomialCondition n ℂ} (ρ : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (lie : ∀ x y, ρ (ad L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x)
    (m : ∀ i, (∀ k, e i k ∈ E ∧ f i k ∈ E) ∧ (∀ p q, ρ (e i) p q ∈ E) ∧ ∀ p q, ρ (f i) p q ∈ E)
    (z : ∀ x, (∀ i, ad L ℂ x *ᵥ e i = 0 ∧ ad L ℂ x *ᵥ f i = 0) → ρ x = 0)
    (top : ∀ x : G L, ∃ y ∈ aevalIdentity_2 (L := G L) e f, x - y ∈ zeroLocusGt (L := G L) e f) (l p q) : ρ (Pi.single l 1) p q ∈ E := by
  let W : Submodule ℂ (MatrixMvPolynomialCondition n ℂ) := ⟨⟨⟨{x | ∀ φ : ℂ →ₗ[E] ℂ, ρ (φ ∘ x) = (ρ x).map φ}, fun {x y} u v φ => by
    rw [map_add, Matrix.map_add _ φ.map_add, ← u, ← v, ← map_add]; exact congrArg ρ (funext fun k => φ.map_add _ _)⟩, fun φ => by
    rw [map_zero, Matrix.map_zero _ φ.map_zero, ← ρ.map_zero]; exact congrArg ρ (funext fun k => φ.map_zero)⟩, fun c x u φ => by
    rw [map_smul]; exact u (φ ∘ₗ LinearMap.mul E ℂ c)⟩
  have k : ∀ y : MatrixMvPolynomialCondition n ℂ, (∀ k, y k ∈ E) → (∀ p q, ρ y p q ∈ E) → y ∈ W ∧ ∀ x ∈ W, ad L ℂ y *ᵥ x ∈ W := fun y b c => by
    have u : ∀ φ : ℂ →ₗ[E] ℂ, ∀ v ∈ E, φ v = φ 1 * v := fun φ v m => by
      simpa [mul_comm] using castHomIdentity_2 φ (κ := Unit) (fun _ => m) 1
    refine ⟨fun φ => ((congrArg ρ (funext fun k => u φ _ (b k))).trans (ρ.map_smul (φ 1) y)).trans
      (Matrix.ext fun p q => (u φ _ (c p q)).symm), fun x m φ => ?_⟩
    rw [matrixIdentityMapNegEq φ b, lie, m, lie]
    ext p q
    simp only [Matrix.sub_apply, map_apply, map_sub, mul_apply, mul_comm (ρ x _ _), mul_comm (φ _), castHomIdentity_2 φ (c p),
      castHomIdentity_2 φ fun k => c k q]
  have k1Impl := fun i => k _ (fun l => ((m i).1 l).1) (m i).2.1
  have k2Impl := fun i => k _ (fun l => ((m i).1 l).2) (m i).2.2
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap E ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have := all (L := G L) top W (fun (x : MatrixMvPolynomialCondition n ℂ) a φ => by
    have u : ∀ y : MatrixMvPolynomialCondition n ℂ, (∀ k, y k ∈ E) → ad L ℂ x *ᵥ y = 0 → ad L ℂ (φ ∘ x) *ᵥ y = 0 := fun y b c => by
      rw [mulVecDotProductEq, neg_eq_zero] at c ⊢
      rw [← matrixIdentityMapNegEq φ b, c]; exact funext fun _ => φ.map_zero
    rw [z x a, Matrix.map_zero _ φ.map_zero]
    exact z _ fun i => ⟨u _ (fun l => ((m i).1 l).1) (a i).1, u _ (fun l => ((m i).1 l).2) (a i).2⟩)
    (fun i => ⟨(k1Impl i).1, (k2Impl i).1⟩) (fun i x a => ⟨(k1Impl i).2 x a, (k2Impl i).2 x a⟩) (Pi.single l 1 : MatrixMvPolynomialCondition n ℂ) (Algebra.linearMap E ℂ ∘ₗ φ)
  have q1Impl : (Algebra.linearMap E ℂ ∘ₗ φ) ∘ (Pi.single l 1 : MatrixMvPolynomialCondition n ℂ) = (Pi.single l 1 : MatrixMvPolynomialCondition n ℂ) := funext fun j => by
    rw [Function.comp, Pi.single_apply]; split_ifs
    exacts [congrArg Subtype.val (LinearMap.congr_fun hφ 1), map_zero _]
  exact Set.mem_of_eq_of_mem (congrFun₂ ((congrArg ρ q1Impl).symm.trans this) p q) (φ _).2

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem rep (P : IntermediateFieldMatrixSubmoduleData L J E A ⊤) (hJImpl : J ∈ pts L) (cm : FiniteDimensionalStarCondition E) (differentiableOnIdentity : Ab A (Set.range P.μ)) :
    ∃ s : Finset (Fin r → ℤ), s.Nonempty ∧ Nonempty (InlCondition L J E s) := by
  have : LieAlgebra.IsKilling ℂ (G L) := letIInProof_2 L ℂ hJImpl
  obtain ⟨ϖ, ⟨finsuppStrictBound, w⟩, mapDomainEqDegree⟩ := differentiableOnIdentity
  have d := detNeZero_3 P.aevalIff_3.1
  have t := P.aevalIff_3.1.two
  obtain ⟨s, a, ratFuncEqTop, valuationLePow⟩ := rangeLePow_2 d w
  have r' := matrixGt_14 t P.aevalIff_3.1.neg ratFuncEqTop valuationLePow
  have top := PullBindCondition.top P hJImpl cm
  obtain ⟨sf, pderivGt⟩ : _ ∧ ValuationSubmonoidCondition (L := G L) A P.e P.f := PullBindCondition.pderivGt P cm (RingEquiv.refl ℂ)
  have ne := fun i => (P.mem i).1
  obtain ⟨ρ, lie, val, z⟩ := pderivGt.mulEqZero_4 d t ne r' matrixIdentity_163 top
  have o := (a 0).2 .z
  have ne' : ∀ i, matrixInProof_97 s i ≠ 0 := fun i => (P.aevalIff_3.1.con {i | matrixInProof_97 s i ≠ 0} ((Function.ne_iff.1 finsuppStrictBound).imp fun i b q => b (by
      simpa [q] using (congrFun₂ (matrixEqDiagonal t ratFuncEqTop valuationLePow i) ⟨0, o⟩ ⟨0, o⟩).symm)) fun i b j c q => b (by
      have := r'.he i j
      rw [q, zero_lie, zero_lie, ← Int.cast_smul_eq_zsmul ℂ] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (Int.cast_ne_zero.2 c))).ge trivial
  have matrixSumApply : ∀ i p q, matrixInProof_97 s i p q ∈ E := fun i p q => by rw [matrixInProof_97, of_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  refine ⟨s, ⟨0, o⟩, ⟨⟨ρ, _, lie, dDvdT (L := G L) top lie val z, singleSubmodule ρ lie (fun i => ⟨(P.mem i).2.1, fun p q =>
    Set.mem_of_eq_of_mem (congrFun₂ (val i).1 p q) (matrixSumApply i p q), fun p q => 
    Set.mem_of_eq_of_mem (congrFun₂ (val i).2 p q) (matrixSumApply i q p)⟩) z top, fun p => ⟨prod_mem fun i _ => zpow_mem
    (inv_mem (neg_mem (PullBindCondition.subalgebraMatrixOfReal P cm i))) _, ?_⟩, equivPerm_3 (starRingEndInProof_3 L) subgroupInProof_5 xIdentity_43 (fun i => (P.mem i).2.2) top lie val z sf,
    fun x b => xEqZero_2 hJImpl (ext_of_mulVec_single fun l => (PullBindCondition.gen P (LinearMap.ker (ad L ℂ x).mulVecLin) (fun x u y v => ?_)
      (fun σ i => ?_) _).trans (zero_mulVec _).symm), fun σ => ?_⟩⟩⟩
  · simp only [star_prod, star_zpow₀, star_inv₀, star_neg, show ∀ i, star (P.c i) = P.c i from fun i => (sf i).2.1]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [colIdentity, arithmeticEqMvPolynomial, u, v, valueEqZero, zero_mulVec, mulVec_zero, add_zero]
  · have : σ ∘ (ad L ℂ (σ.symm ∘ x) *ᵥ P.e i) = σ ∘ (0 : MatrixMvPolynomialCondition n ℂ) := congrArg (fun w : MatrixMvPolynomialCondition n ℂ => σ ∘ w)
      (cardEqLinearMap (L := G L) top lie val pderivGt r' d t ne ne' (b σ.symm) i).1
    rwa [mulVecDotProductEq_6, xIdentity_37, submoduleInProof_50] at this
  obtain ⟨q, hq⟩ := wittVector_3 (L := G L) (x := σ.symm ∘ comapIdentity J) lie val z pderivGt d (matrixEqDiagonal t ratFuncEqTop valuationLePow) (γ := σ.symm I) (μ := P.μ σ) fun i =>
    ⟨(xIdentitySubgroupEq (P.torsionPoints σ i)).trans (congrArg (· • P.e i) (by rw [map_mul, map_intCast])),
      (xIdentitySubgroupEq (PullBindCondition.relIndexIdentity P cm σ i)).trans (congrArg (· • P.f i) (by rw [map_neg, map_mul, map_intCast]))⟩
  obtain ⟨j, hj⟩ := addIdentity_233 (ν := fun m : s => m.1 ⬝ᵥ P.μ σ) fun m m' =>
    (sub_dotProduct _ _ _).symm.trans_le (mapDomainEqDegree _ ⟨σ, rfl⟩ _ _ ((a _).1 m.2) ((a _).1 m'.2))
  refine ⟨2 * q - 2 * j - 1, (-1) ^ j, fun m => 2 * j + 1 - 2 * (m.1 ⬝ᵥ P.μ σ : ℤ), zpow_ne_zero _ (by norm_num), fun m => ?_, ?_⟩
  · have u : 0 < ∏ i, ((-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i) ^ m.1 i := Finset.prod_pos fun i _ => zpow_pos (PullBindCondition.mvPolynomialPolynomial_3 P hJImpl cm σ i) _
    have v : σ (∏ i, (-P.c i)⁻¹ ^ m.1 i) = (∏ i, (-(σ (P.c i)).re)⁻¹ ^ m.1 i : ℝ) := by
      push_cast
      simp only [map_prod, map_zpow₀, map_inv₀, map_neg, conj_eq_iff_re.1 ((PullBindCondition.pderivGt P cm σ).1 _).2.1]
    simp only [mul_zpow, Finset.prod_mul_distrib, ← _root_.zpow_mul, prodEqSum_3, mul_comm (P.μ σ _)] at u
    rw [v, ofReal_re]
    rcases hj m with g | g <;> rw [show ∑ i, _ = _ from g] at u <;> simp only [g]
    · exact ⟨.inl (by ring), u.trans_eq (by ring)⟩
    · exact ⟨.inr (by push_cast; ring), u.trans_eq (by rw [zpow_add_one₀ (by norm_num)]; push_cast; ring)⟩
  · refine (congrArg (fun M : Matrix s s ℂ => (2 : ℂ) • M.map σ) hq).trans ?_
    refine (congrArg _ (diagonal_map (map_zero σ))).trans ((diagonal_smul _ _).symm.trans (congrArg diagonal (funext fun m => ?_)))
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_sub, map_ratCast, map_intCast, RingEquiv.apply_symm_apply]
    push_cast; ring
end PureShimura.LT.M
