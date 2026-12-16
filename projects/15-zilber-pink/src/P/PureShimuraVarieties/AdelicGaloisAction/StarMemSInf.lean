import P.PureShimuraVarieties.ShimuraDatumOperations.Coord

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.A
open Matrix PureShimura.L PureShimura.Lie Complex
variable {n m r : ℕ} {L : LieLattice n} {L' : LieLattice m} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}

abbrev valuationSubringArithmeticAction := ℂ ≃+* ℂ
def cjImpl : valuationSubringArithmeticAction := starRingAut
theorem polynomialMemIdeal (a : ℂ) : cjImpl a = star a := rfl
variable (L) in
def B : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] MatrixMvPolynomialCondition n ℂ := LinearMap.mk₂ ℂ (fun x y => ad L ℂ x *ᵥ y) (fun x y z => by rw [addIdentity_2, add_mulVec])
  (fun c x y => by rw [matrixMapSmulEq, smul_mulVec]) (fun _ _ _ => mulVec_add _ _ _) fun _ _ _ => mulVec_smul _ _ _
def S (σ : valuationSubringArithmeticAction) : MatrixMvPolynomialCondition n ℂ →ₛₗ[σ.toRingHom] MatrixMvPolynomialCondition n ℂ :=
  ⟨⟨fun x => σ ∘ x, fun _ _ => funext fun _ => map_add σ _ _⟩, fun _ _ => funext fun _ => map_mul σ _ _⟩
def subalgebraInProof (E : IntermediateField ℚ ℂ) (x : MatrixMvPolynomialCondition n ℂ) : Prop := ∀ k, x k ∈ E
def valuationSubringInProof (E : IntermediateField ℚ ℂ) (σ ρ : valuationSubringArithmeticAction) : Prop := ∀ a ∈ E, star a = a → σ a = ρ a
section
variable (σ ρ : valuationSubringArithmeticAction) (x y z : MatrixMvPolynomialCondition n ℂ)
theorem fderivIdentityEvalEq : B L x y = ad L ℂ x *ᵥ y := rfl
theorem evalEqCoeff_2 : B L x y = -B L y x := mulVecDotProductEq x y
theorem fderivIdentity_5 : B L x x = 0 := valueEqZero_5 x
theorem evalInProof : B L x (B L y z) = B L (B L x y) z + B L y (B L x z) := arithmeticEqMvPolynomial x y z
theorem mapMulMulVecEq (c : ℂ) : S σ (c • x) = σ c • S σ x := funext fun _ => map_mul σ _ _
theorem mulVecDotProductEq_2 : S σ (B L x y) = B L (S σ x) (S σ y) := funext fun i =>
  show σ ((ad L ℂ x *ᵥ y) i) = (ad L ℂ (σ ∘ x) *ᵥ σ ∘ y) i by simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem mulVecDotProductEq_5 (M : Matrix (Fin m) (Fin n) ℂ) : S σ (M *ᵥ x) = M.map σ *ᵥ S σ x := funext fun i =>
  show σ ((M *ᵥ x) i) = (M.map σ *ᵥ σ ∘ x) i by simp [mulVec, dotProduct]
theorem symmApplyApplyApplySymmApplyEq : S σ (S ρ x) = S (ρ.trans σ) x := rfl
theorem xIdentity_12 : S σ.symm (S σ x) = x := funext fun _ => σ.symm_apply_apply _
theorem xIdentity_8 : S σ (S σ.symm x) = x := funext fun _ => σ.apply_symm_apply _
theorem xIdentity_31 : S cjImpl (S cjImpl x) = x := funext fun _ => star_star _
theorem comapIdentityIdentity_9 (y : MatrixMvPolynomialCondition n ℝ) : S cjImpl (comapIdentity y) = comapIdentity y := funext fun _ => conj_ofReal _
theorem comapIdentityIdentity_3 (u v : MatrixMvPolynomialCondition n ℝ) : comapIdentity (ad L ℝ u *ᵥ v) = B L (comapIdentity u) (comapIdentity v) := by rw [fderivIdentityEvalEq, comapIdentityEqOfRealHom, comapIdentityEqOfReal]
theorem injectiveComapIdentity : Function.Injective (comapIdentity (n := n)) := fun _ _ e => funext fun i => ofReal_injective (congrFun e i)
variable {σ ρ x y z}
theorem valueNeZero_22 (h : x ≠ 0) : S σ x ≠ 0 := fun e => h (by rw [← xIdentity_12 σ x, e, map_zero])
theorem isNonarchimedeanIff (h : S cjImpl x = x) : ∃ y, comapIdentity y = x := ⟨fun i => (x i).re, funext fun i => conj_eq_iff_re.1 (congrFun h i)⟩
theorem subalgebraInProof.congr (h : subalgebraInProof E x) (a : ∀ a ∈ E, ρ a = σ a) : S ρ x = S σ x := funext fun k => a _ (h k)
theorem subalgebraInProof.conj (h : subalgebraInProof E x) (a : ∀ a ∈ E, ρ a = star (σ a)) : S ρ x = S cjImpl (S σ x) := funext fun k => a _ (h k)
theorem subalgebraInProof.equivPerm (h : subalgebraInProof E x) (cm : FiniteDimensionalStarCondition E) (σ : valuationSubringArithmeticAction) : S cjImpl (S σ x) = S σ (S cjImpl x) := funext fun k => (cm.2.2 σ _ (h k)).2.symm
theorem subalgebraInProof.add (h : subalgebraInProof E x) (h' : subalgebraInProof E y) : subalgebraInProof E (x + y) := fun k => add_mem (h k) (h' k)
theorem subalgebraInProof.smul {c : ℂ} (a : c ∈ E) (h : subalgebraInProof E x) : subalgebraInProof E (c • x) := fun k => mul_mem a (h k)
theorem subalgebraInProof.colIdentity (h : subalgebraInProof E x) (h' : subalgebraInProof E y) : subalgebraInProof E (B L x y) := fun i =>
  show ∑ k, ad L ℂ x i k * y k ∈ E from sum_mem fun k _ => mul_mem (by
    rw [ad, Matrix.sum_apply]
    exact sum_mem fun l _ => mul_mem (h l) (intCast_mem E _)) (h' k)
theorem comapIdentityEqMul_2 {J : MatrixMvPolynomialCondition n ℝ} {μ : ℤ} (h : B L (comapIdentity J) x = (I * μ) • x) : B L (comapIdentity J) (S cjImpl x) = (I * (-μ : ℤ)) • S cjImpl x := by
  rw [← comapIdentityIdentity_9 J, ← mulVecDotProductEq_2, h, mapMulMulVecEq, polynomialMemIdeal]; simp
theorem endIdentity {μ ν : ℤ} (h : (I * μ) • x = (I * ν) • x) (d : x ≠ 0) : μ = ν :=
  Int.cast_injective (mul_left_cancel₀ I_ne_zero (smul_left_injective ℂ d h))
theorem yMemSubmoduleMatrix (cm : FiniteDimensionalStarCondition E) {a : ℂ} (h : a ∈ E) : star a ∈ E := (cm.2.2 cjImpl a h).1
theorem valuationSubringInProof.symm (h : valuationSubringInProof E σ ρ) : valuationSubringInProof E ρ σ := fun u v w => (h u v w).symm
theorem valuationSubringInProof.starIdentity (cm : FiniteDimensionalStarCondition E) (h : valuationSubringInProof E σ ρ) : (∀ a ∈ E, ρ a = σ a) ∨ ∀ a ∈ E, ρ a = star (σ a) := by
  obtain ⟨b, b1Impl, b2Impl⟩ := cm.2.1
  obtain ⟨d, d1, d2, d3⟩ : ∃ d ∈ E, d ≠ 0 ∧ star d = -d := ⟨b - star b, sub_mem b1Impl (yMemSubmoduleMatrix cm b1Impl),
    fun e => b2Impl (conj_eq_iff_im.1 (sub_eq_zero.1 e).symm), by simp⟩
  have k := h (d * d) (mul_mem d1 d1) (by simp [d3])
  have u : ∀ a ∈ E, σ a + star (σ a) = ρ a + ρ (star a) ∧ σ d * (σ a - star (σ a)) = ρ d * (ρ a - ρ (star a)) := fun a m => by
    rw [← (cm.2.2 σ a m).2, ← map_add, ← map_add, ← map_sub, ← map_sub, ← map_mul, ← map_mul]
    exact ⟨h _ (add_mem m (yMemSubmoduleMatrix cm m)) (by simp [add_comm]), h _ (mul_mem d1 (sub_mem m (yMemSubmoduleMatrix cm m))) (by
      rw [star_mul', d3, star_sub, star_star]; ring)⟩
  have z : (2 : ℂ) * ρ d ≠ 0 := mul_ne_zero two_ne_zero ((map_ne_zero ρ).2 d2)
  rw [map_mul, map_mul] at k
  refine (mul_self_eq_mul_self_iff.1 k).imp (fun e a m => mul_left_cancel₀ z ?_) fun e a m => mul_left_cancel₀ z ?_
  · linear_combination -(ρ d * (u a m).1) - (u a m).2 + (σ a - star (σ a)) * e
  · linear_combination -(ρ d * (u a m).1) - (u a m).2 + (σ a - star (σ a)) * e
end

theorem mvPolynomialIffValuation (cm : FiniteDimensionalStarCondition E) : ∃ θ ∈ E, IsIntegral ℤ θ ∧ star θ = θ ∧ (∀ σ ρ : valuationSubringArithmeticAction, σ θ = ρ θ → valuationSubringInProof E σ ρ) ∧
    ∃ T : Finset valuationSubringArithmeticAction, (∀ ρ : valuationSubringArithmeticAction, ∃ σ ∈ T, σ θ = ρ θ) ∧ ∀ σ ∈ T, ∀ ρ ∈ T, σ θ = ρ θ → σ = ρ := by
  have := cm.1
  let K : IntermediateField ℚ ℂ := E ⊓ (cjImpl.toRingHom.eqLocusField (RingHom.id ℂ)).toIntermediateField
    fun q => map_ratCast cjImpl q
  have : FiniteDimensional ℚ K := .of_injective (IntermediateField.inclusion (inf_le_left : K ≤ E)).toLinearMap
    (IntermediateField.inclusion_injective inf_le_left)
  obtain ⟨t, ht⟩ := Field.exists_primitive_element ℚ K
  have al : IsAlgebraic ℤ (t : ℂ) := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) t).algebraMap (A := ℂ))
  obtain ⟨N, inlInr_2, hN⟩ := al.exists_integral_multiple
  have t2 : star (t : ℂ) = t := t.2.2
  refine ⟨N • t, zsmul_mem t.2.1 N, hN, by rw [star_zsmul, t2], fun σ ρ e a a1 a2 => ?_, ?_⟩
  · rw [map_zsmul, map_zsmul] at e
    have : K ≤ (σ.toRingHom.eqLocusField ρ.toRingHom).toIntermediateField fun q =>
        (map_ratCast σ q).trans (map_ratCast ρ q).symm := by
      rw [← IntermediateField.lift_top ℚ K, ← ht, IntermediateField.lift_adjoin_simple, IntermediateField.adjoin_simple_le_iff]
      exact smul_right_injective ℂ inlInr_2 e
    exact this ⟨a1, a2⟩
  · obtain ⟨p, p1, p2⟩ := hN
    generalize N • (t : ℂ) = θ at *
    have f : (Set.range fun σ : valuationSubringArithmeticAction => σ θ).Finite := (p.rootSet_finite ℂ).subset (by
      rintro _ ⟨σ, rfl⟩
      exact (Polynomial.mem_rootSet_of_ne p1.ne_zero).2 ((Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom θ p).trans
        ((congrArg _ p2).trans (map_zero _))))
    obtain ⟨s, hs⟩ := (Set.surjOn_image (fun σ : valuationSubringArithmeticAction => σ θ) Set.univ).exists_bijOn_subset
    have g := (f.subset (Set.image_subset_range _ s)).of_finite_image hs.2.injOn
    exact ⟨g.toFinset, fun ρ => (hs.2.surjOn ⟨ρ, trivial, rfl⟩).imp fun σ a => ⟨g.mem_toFinset.2 a.1, a.2⟩,
      fun σ a ρ b => hs.2.injOn (g.mem_toFinset.1 a) (g.mem_toFinset.1 b)⟩

section
variable {V W : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} {e f : Fin r → MatrixMvPolynomialCondition n ℂ} {c : Fin r → ℂ} {x y : MatrixMvPolynomialCondition n ℂ} {σ ρ : valuationSubringArithmeticAction}
variable (L V W) in
def algebraicIndependentEqZero : Submodule ℂ (MatrixMvPolynomialCondition n ℂ) := ⨅ v ∈ V, W.comap ((B L).flip v)
theorem iffSubmoduleMemIInf_3 : x ∈ algebraicIndependentEqZero L V W ↔ ∀ v ∈ V, B L x v ∈ W := by simp [algebraicIndependentEqZero, Submodule.mem_iInf]
theorem lieSub_5 (h : W ≤ V) : Lie.Sub L (algebraicIndependentEqZero L V W) := fun x a y b => iffSubmoduleMemIInf_3.2 fun v m => by
  rw [show B L (colIdentity L ℂ x y) v = _ from eq_sub_of_add_eq (evalInProof x y v).symm]
  exact sub_mem (iffSubmoduleMemIInf_3.1 a _ (h (iffSubmoduleMemIInf_3.1 b v m))) (iffSubmoduleMemIInf_3.1 b _ (h (iffSubmoduleMemIInf_3.1 a v m)))
theorem aevalEqPolynomial (s : Lie.Sub L V) (h : ∀ v ∈ V, ∀ w ∈ W, B L v w ∈ W) (x : MatrixMvPolynomialCondition n ℂ) : Lie.Sub L (V ⊓ W.comap (B L x)) :=
  fun u a v b => ⟨s u a.1 v b.1, show B L x (B L u v) ∈ W by
    rw [evalInProof, evalEqCoeff_2]; exact add_mem (neg_mem (h v b.1 _ a.2)) (h u a.1 _ b.2)⟩
theorem lieSub_7 (s : Lie.Sub L V) (σ : valuationSubringArithmeticAction) : Lie.Sub L (V.comap (S σ)) := fun u a v b =>
  show S σ (B L u v) ∈ V by rw [mulVecDotProductEq_2]; exact s _ a _ b
theorem lieSub_6 {g : MatrixMvPolynomialCondition m ℂ →ₗ[ℂ] MatrixMvPolynomialCondition n ℂ} (h : ∀ u v, g (B L' u v) = B L (g u) (g v)) (s : Lie.Sub L V) :
    Lie.Sub L' (V.comap g) := fun u a v b => show g (B L' u v) ∈ V by rw [h]; exact s _ a _ b
variable (L e f) in
def submoduleInProof_24 : Submodule ℂ (MatrixMvPolynomialCondition n ℂ) := sInf {W | Lie.Sub L W ∧ ∀ i, e i ∈ W ∧ f i ∈ W}
theorem lieSub_3 : Lie.Sub L (submoduleInProof_24 L e f) := fun x a y b => Submodule.mem_sInf.2 fun W h =>
  h.1 x (Submodule.mem_sInf.1 a W h) y (Submodule.mem_sInf.1 b W h)
theorem submoduleMembership_11 (a : x ∈ submoduleInProof_24 L e f) (b : y ∈ submoduleInProof_24 L e f) : B L x y ∈ submoduleInProof_24 L e f := lieSub_3 x a y b
theorem submoduleMembership_5 (i : Fin r) : e i ∈ submoduleInProof_24 L e f := Submodule.mem_sInf.2 fun _ h => (h.2 i).1
theorem submoduleMembership_9 (i : Fin r) : f i ∈ submoduleInProof_24 L e f := Submodule.mem_sInf.2 fun _ h => (h.2 i).2
theorem powBoundInProof_71 (s : Lie.Sub L W) (h : ∀ i, e i ∈ W ∧ f i ∈ W) : submoduleInProof_24 L e f ≤ W := sInf_le ⟨s, h⟩
theorem valueNonneg_61 (h : ∀ v ∈ submoduleInProof_24 L e f, ∀ w ∈ W, B L v w ∈ W) (a : ∀ i, B L x (e i) ∈ W ∧ B L x (f i) ∈ W) : x ∈ algebraicIndependentEqZero L (submoduleInProof_24 L e f) W :=
  iffSubmoduleMemIInf_3.2 fun _ m => (powBoundInProof_71 (aevalEqPolynomial lieSub_3 h x) (fun i => ⟨⟨submoduleMembership_5 i, (a i).1⟩, submoduleMembership_9 i, (a i).2⟩) m).2
theorem wMembership_8 (s : Lie.Sub L W) (h : ∀ i, S σ (e i) ∈ W ∧ S σ (f i) ∈ W) (a : x ∈ submoduleInProof_24 L e f) : S σ x ∈ W := powBoundInProof_71 (lieSub_7 s σ) h a
theorem submoduleMembership_18 : ∀ v ∈ V, ∀ w ∈ (⊥ : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)), B L v w ∈ (⊥ : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)) := fun v _ w z => by
  rw [show w = 0 from z, map_zero]; exact zero_mem _

variable (L E A e f c) in
structure ConstVarSaturationData : Prop where
  two : ∀ i, A i i = 2
  e0 : ∀ i, e i ≠ 0
  toSubmoduleInProof_2 : ∀ i, subalgebraInProof E (e i)
  memSupportIffCoeffSum : ∀ i, subalgebraInProof E (f i)
  starIdentity_2 : ∀ i, S cjImpl (e i) = c i • f i
  he : ∀ i j, B L (B L (e j) (f j)) (e i) = (A i j : ℂ) • e i
  efImpl : ∀ i j, i ≠ j → B L (e i) (f j) = 0
variable (L E e f) in
def BaseBaseInjAckData : Prop := ∀ σ : valuationSubringArithmeticAction, valuationSubringInProof E σ (.refl ℂ) ∨ ∀ i j, B L (S σ (e i)) (e j) = 0 ∧ B L (S σ (e i)) (f j) = 0
namespace ConstVarSaturationData
variable (t : ConstVarSaturationData L E A e f c) (i j : Fin r)
include t
theorem coeffEqF : c i ≠ 0 := left_ne_zero_of_smul (t.starIdentity_2 i ▸ valueNeZero_22 (t.e0 i))
theorem pairIdentity : f i ≠ 0 := right_ne_zero_of_smul (t.starIdentity_2 i ▸ valueNeZero_22 (t.e0 i))
theorem evalIdentity_22 : B L (B L (e i) (f i)) (e i) = (2 : ℂ) • e i := by rw [t.he, t.two]; simp
theorem canonicalHeights_2 : B L (e i) (f i) ≠ 0 := fun z => smul_ne_zero two_ne_zero (t.e0 i) ((t.evalIdentity_22 i).symm.trans (by rw [z]; simp))
theorem fderivEqZero : star (c i) = c i := by
  have a : star (c i) • S cjImpl (f i) = e i := by rw [← polynomialMemIdeal, ← mapMulMulVecEq, ← t.starIdentity_2, xIdentity_31]
  have b : star (c i) • S cjImpl (B L (e i) (f i)) = -c i • B L (e i) (f i) := by
    rw [mulVecDotProductEq_2, ← map_smul, a, t.starIdentity_2, map_smul, LinearMap.smul_apply, evalEqCoeff_2, smul_neg, neg_smul]
  have d := congrArg (fun v => star (c i) • B L (e i) (S cjImpl v)) (t.evalIdentity_22 i)
  have k := evalInProof (L := L) (B L (e i) (f i)) (e i) (f i)
  rw [fderivIdentity_5, t.evalIdentity_22, map_smul, LinearMap.smul_apply] at k
  beta_reduce at d
  rw [mulVecDotProductEq_2, ← map_smul, ← LinearMap.smul_apply, ← map_smul, b, mapMulMulVecEq, t.starIdentity_2, map_ofNat] at d
  simp only [map_smul, LinearMap.smul_apply] at d
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (t.coeffEqF i)) (smul_left_injective ℂ (t.canonicalHeights_2 i) (by
    beta_reduce; linear_combination (norm := module) (c i * c i) • k - d))
theorem sf : S cjImpl (f i) = (c i)⁻¹ • e i := by
  rw [eq_inv_smul_iff₀ (t.coeffEqF i), ← t.fderivEqZero, ← polynomialMemIdeal, ← mapMulMulVecEq, ← t.starIdentity_2, xIdentity_31]
theorem mvPolynomialPolynomial_2 : S cjImpl (B L (e i) (f i)) = -B L (e i) (f i) := by
  rw [mulVecDotProductEq_2, t.starIdentity_2, t.sf, map_smul, map_smul, LinearMap.smul_apply, inv_smul_smul₀ (t.coeffEqF i), evalEqCoeff_2]
theorem relIndexIdentity : B L (B L (e j) (f j)) (f i) = -(A i j : ℂ) • f i := by
  have d := congrArg (S cjImpl) (t.he i j)
  rw [mulVecDotProductEq_2, t.mvPolynomialPolynomial_2, mapMulMulVecEq, t.starIdentity_2, map_intCast, map_smul, map_neg, LinearMap.neg_apply, smul_comm] at d
  rw [neg_smul, ← smul_right_injective _ (t.coeffEqF i) d, neg_neg]
theorem prodMemF : B L (B L (e i) (f i)) (B L (e j) (f j)) = 0 := by rw [evalInProof, t.he, t.relIndexIdentity]; simp
theorem subalgebraMatrixOfReal (cm : FiniteDimensionalStarCondition E) : c i ∈ E := by
  obtain ⟨k, a⟩ := Function.ne_iff.1 (t.pairIdentity i)
  rw [(eq_div_iff a).2 (congrFun (t.starIdentity_2 i) k).symm]
  exact div_mem (yMemSubmoduleMatrix cm (t.toSubmoduleInProof_2 i k)) (t.memSupportIffCoeffSum i k)
theorem SubringMonoCondition (σ : valuationSubringArithmeticAction) : S σ (f i) = (σ (c i))⁻¹ • S (cjImpl.trans σ) (e i) := by
  rw [← symmApplyApplyApplySymmApplyEq, t.starIdentity_2, mapMulMulVecEq, inv_smul_smul₀ ((map_ne_zero σ).2 (t.coeffEqF i))]
theorem submoduleMembership_60 (a : x ∈ submoduleInProof_24 L e f) : S cjImpl x ∈ submoduleInProof_24 L e f := wMembership_8 lieSub_3 (fun i =>
  ⟨by rw [t.starIdentity_2]; exact Submodule.smul_mem _ _ (submoduleMembership_9 i), by rw [t.sf]; exact Submodule.smul_mem _ _ (submoduleMembership_5 i)⟩) a
theorem submoduleMembership_20 (cm : FiniteDimensionalStarCondition E) (p : valuationSubringInProof E σ (.refl ℂ)) (a : x ∈ submoduleInProof_24 L e f) : S σ x ∈ submoduleInProof_24 L e f := by
  have : ∀ v ∈ submoduleInProof_24 L e f, subalgebraInProof E v → S σ v ∈ submoduleInProof_24 L e f := fun v a b => (valuationSubringInProof.starIdentity cm p.symm).elim
    (fun k => by rw [b.congr k]; exact a) fun k => by rw [b.conj k]; exact t.submoduleMembership_60 a
  exact wMembership_8 lieSub_3 (fun i => ⟨this _ (submoduleMembership_5 i) (t.toSubmoduleInProof_2 i), this _ (submoduleMembership_9 i) (t.memSupportIffCoeffSum i)⟩) a
theorem mvPolynomialNeAeval (F : BaseBaseInjAckData L E e f) (p : ¬ valuationSubringInProof E σ ρ) (a : x ∈ submoduleInProof_24 L e f) (b : y ∈ submoduleInProof_24 L e f) : B L (S σ x) (S ρ y) = 0 := by
  have k : ∀ τ : valuationSubringArithmeticAction, valuationSubringInProof E τ (σ.trans ρ.symm) → ∀ i, S τ (e i) ∈ algebraicIndependentEqZero L (submoduleInProof_24 L e f) ⊥ := fun τ q i =>
    valueNonneg_61 submoduleMembership_18 ((F τ).resolve_left (fun s => p fun u v w =>
      ρ.symm_apply_eq.1 ((q u v w).symm.trans (s u v w))) i)
  have := iffSubmoduleMemIInf_3.1 (wMembership_8 (σ := σ.trans ρ.symm) (lieSub_5 bot_le) (fun i => ⟨k _ (fun _ _ _ => rfl) i, by
    rw [t.SubringMonoCondition]; exact Submodule.smul_mem _ _ (k _ (fun u _ w => (congrArg (σ.trans ρ.symm) w :)) i)⟩) a) y b
  rw [← xIdentity_8 ρ (S σ x), ← mulVecDotProductEq_2, symmApplyApplyApplySymmApplyEq, show B L _ y = 0 from this, map_zero]
theorem mk' (cm : FiniteDimensionalStarCondition E) (aevalIff_3 : TwoNegPosLieSubalgebraData A ∧ 0 < r) (F : BaseBaseInjAckData L E e f) {J : MatrixMvPolynomialCondition n ℝ} {μ : valuationSubringArithmeticAction → Fin r → ℤ}
    (h : ∀ σ i, B L (comapIdentity J) (S σ (e i)) = (I * μ σ i) • S σ (e i))
    (g : ∀ W, Lie.Sub L W → (∀ σ, ∀ x ∈ submoduleInProof_24 L e f, S σ x ∈ W) → ⊤ ≤ W) : ∃ P : IntermediateFieldMatrixSubmoduleData L J E A ⊤, P.FullImpl ∧ P.μ = μ := by
  have evalEqSuccAbove : ∀ x, x ∈ integralBound (⊤ : CoeffConstantZeroCondition n) := fun x => toCMemIntegralBound.2 fun _ => trivial
  refine ⟨⟨e, f, c, μ, aevalIff_3, fun i => ⟨t.e0 i, fun k => ⟨t.toSubmoduleInProof_2 i k, t.memSupportIffCoeffSum i k⟩, t.starIdentity_2 i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.efImpl i j⟩, h, fun σ i j => ?_, ⟨⟨fun _ _ _ _ => evalEqSuccAbove _, fun _ _ => evalEqSuccAbove _⟩,
    fun W w => le_top.trans (g W w.1 fun σ x a => wMembership_8 w.1 (fun i => ⟨w.2 σ i, by
      rw [t.SubringMonoCondition]; exact W.smul_mem _ (w.2 _ i)⟩) a)⟩, fun W w1Impl w2Impl σ i j => (F σ).elim
    (fun p => powBoundInProof_71 w1Impl w2Impl (submoduleMembership_11 (t.submoduleMembership_20 cm p (submoduleMembership_5 i)) (submoduleMembership_5 j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : valuationSubringInProof E σ (.refl ℂ)
  · rcases valuationSubringInProof.starIdentity cm p.symm with k | k
    · rw [((t.toSubmoduleInProof_2 i).colIdentity (t.memSupportIffCoeffSum i)).congr k]; exact t.prodMemF i j
    · rw [((t.toSubmoduleInProof_2 i).colIdentity (t.memSupportIffCoeffSum i)).conj k, show S cjImpl (S (.refl ℂ) (B L (e i) (f i))) = _ from t.mvPolynomialPolynomial_2 i, map_neg, LinearMap.neg_apply, t.prodMemF, neg_zero]
  · exact t.mvPolynomialNeAeval F p (submoduleMembership_11 (submoduleMembership_5 i) (submoduleMembership_9 i)) (submoduleMembership_11 (submoduleMembership_5 j) (submoduleMembership_9 j))
end ConstVarSaturationData
end

variable {J : MatrixMvPolynomialCondition n ℝ} {U : CoeffConstantZeroCondition n} (P : IntermediateFieldMatrixSubmoduleData L J E A U) {σ ρ : valuationSubringArithmeticAction}
theorem triImpl : ConstVarSaturationData L E A P.e P.f P.c := ⟨P.aevalIff_3.1.two, fun i => (P.mem i).1, fun i k => ((P.mem i).2.1 k).1,
  fun i k => ((P.mem i).2.1 k).2, fun i => (P.mem i).2.2, fun i j => (P.rel i j).1.trans (Int.cast_smul_eq_zsmul ℂ _ _).symm,
  fun i j => (P.rel i j).2⟩
theorem torsionPoints (σ : valuationSubringArithmeticAction) (i : Fin r) : B L (comapIdentity J) (S σ (P.e i)) = (I * P.μ σ i) • S σ (P.e i) := P.torsionPoints σ i
theorem finsuppIdentity_13 (h : ∀ a ∈ E, ρ a = σ a) : P.μ ρ = P.μ σ := funext fun i => endIdentity
  (by rw [← torsionPoints, ((triImpl P).toSubmoduleInProof_2 i).congr h, torsionPoints]) (valueNeZero_22 (σ := ρ) ((triImpl P).e0 i))
theorem endIdentityTorsionPointsEq (h : ∀ a ∈ E, ρ a = star (σ a)) : P.μ ρ = -P.μ σ := funext fun i => endIdentity
  (by rw [← torsionPoints, ((triImpl P).toSubmoduleInProof_2 i).conj h, comapIdentityEqMul_2 (torsionPoints P σ i)]; rfl) (valueNeZero_22 (σ := ρ) ((triImpl P).e0 i))
theorem hdfImpl (cm : FiniteDimensionalStarCondition E) (σ : valuationSubringArithmeticAction) (i : Fin r) : B L (comapIdentity J) (S σ (P.f i)) = -(I * P.μ σ i) • S σ (P.f i) := by
  rw [(triImpl P).SubringMonoCondition, map_smul, torsionPoints, endIdentityTorsionPointsEq P (σ := σ) fun a m => (cm.2.2 σ a m).2, smul_comm]; simp
theorem gen {W : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} (s : Lie.Sub L W) (h : ∀ σ i, S σ (P.e i) ∈ W) : integralBound U ≤ W := P.gen.2 ⟨s, h⟩
theorem submoduleLeIntegralBound : submoduleInProof_24 L P.e P.f ≤ integralBound U := powBoundInProof_71 P.gen.1.1 fun i => ⟨P.gen.1.2 (.refl ℂ) i,
  show S (.refl ℂ) _ ∈ _ from (triImpl P).SubringMonoCondition i _ ▸ Submodule.smul_mem _ _ (P.gen.1.2 _ i)⟩
theorem colLeSpan {x y : MatrixMvPolynomialCondition n ℂ} (a : x ∈ integralBound U) (b : y ∈ submoduleInProof_24 L P.e P.f) : B L x y ∈ submoduleInProof_24 L P.e P.f := by
  have k : ∀ σ i j, B L (S σ (P.e i)) (P.e j) ∈ submoduleInProof_24 L P.e P.f := P.colLeSpan _ lieSub_3 fun i => ⟨submoduleMembership_5 i, submoduleMembership_9 i⟩
  refine iffSubmoduleMemIInf_3.1 (gen P (lieSub_5 le_rfl) (fun σ i => valueNonneg_61 lieSub_3 fun j => ⟨k σ i j, ?_⟩) a) y b
  have := (triImpl P).submoduleMembership_60 (k (σ.trans cjImpl) i j)
  rwa [mulVecDotProductEq_2, ← symmApplyApplyApplySymmApplyEq cjImpl σ, xIdentity_31, (triImpl P).starIdentity_2, map_smul, Submodule.smul_mem_iff _ ((triImpl P).coeffEqF j)] at this

end PureShimura.LT.A
