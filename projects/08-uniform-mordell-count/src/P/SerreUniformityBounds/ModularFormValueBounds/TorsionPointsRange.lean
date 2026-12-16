module
public import P.SerreUniformityBounds.ModularFormValueBounds.ArithmeticVariantsCondition2

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open AbcStatement Corollaries Matrix
open scoped MatrixGroups Classical

namespace NumberFieldWeierstrassCurveCondition_46

variable {p : ℕ} [Fact p.Prime]

theorem zModIdentity_45 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (n g : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : zMod_13 ρ n (zMod_13 ρ g φ) = zMod_13 ρ (n * g) φ := by
  funext x
  simp only [zMod_13, map_mul, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

theorem mulMemZMod_3 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {a b : SL(2, ZMod p)}
    (ha : a ∈ zMod_21 J) (hb : b ∈ zMod_21 J) : a * b ∈ zMod_21 J := by
  simp only [zMod_21, Finset.mem_filter, Finset.mem_univ, true_and,
    Matrix.SpecialLinearGroup.coe_mul] at *
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · left; rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
  · right; rw [Matrix.mul_assoc, hb, Matrix.mul_neg, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
  · right; rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.neg_mul, Matrix.mul_assoc]
  · left; rw [Matrix.mul_assoc, hb, Matrix.mul_neg, ← Matrix.mul_assoc, ha, Matrix.neg_mul, neg_neg,
      Matrix.mul_assoc]

theorem zModMembership_11 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {a : SL(2, ZMod p)}
    (ha : a ∈ zMod_21 J) : a⁻¹ ∈ zMod_21 J := by
  have h1 : (a⁻¹ : SL(2, ZMod p)).1 * a.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have h2 : a.1 * (a⁻¹ : SL(2, ZMod p)).1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  simp only [zMod_21, Finset.mem_filter, Finset.mem_univ, true_and] at *
  have e1 : (a⁻¹ : SL(2, ZMod p)).1 * J = (a⁻¹ : SL(2, ZMod p)).1 * (J * a.1) * (a⁻¹ : SL(2, ZMod p)).1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
  rcases ha with ha | ha
  · left
    rw [e1, ← ha, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  · right
    rw [e1, neg_eq_iff_eq_neg.mp ha.symm, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, h1,
      Matrix.one_mul]

theorem univIdentity_40 {M : Type*} [AddCommMonoid M] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {g : SL(2, ZMod p)} (hg : g ∈ zMod_21 J) (h : SL(2, ZMod p) → M) :
    ∑ n ∈ zMod_21 J, h (n * g) = ∑ n ∈ zMod_21 J, h n :=
  Finset.sum_nbij' (fun n => n * g) (fun n => n * g⁻¹)
    (fun _ hn => mulMemZMod_3 hn hg)
    (fun _ hn => mulMemZMod_3 hn (zModMembership_11 hg))
    (fun n _ => by simp [mul_assoc]) (fun n _ => by simp [mul_assoc]) (fun _ _ => rfl)


theorem mulIdentity_1356 {M : Type*} [AddCommGroup M] (e : (Fin 2 → ZMod p) →+ M)
    (he : Function.Injective e) (A : M →+ M) (g J : Matrix (Fin 2) (Fin 2) (ZMod p)) (s : ℤˣ)
    (hg : ∀ u, A (e u) = e (u ᵥ* g)) (hJImpl : ∀ u, A (e (u ᵥ* J)) = (s : ℤ) • e ((u ᵥ* g) ᵥ* J)) :
    g * J = J * g ∨ g * J = -(J * g) := by
  have key : J * g = (s : ℤ) • (g * J) := by
    refine Matrix.ext_of_single_vecMul fun i => ?_
    have h := hJImpl (Pi.single i 1)
    rw [hg, ← map_zsmul] at h
    rw [← Matrix.vecMul_vecMul, he h, Matrix.vecMul_vecMul, Matrix.vecMul_smul]
  rcases Int.units_eq_one_or s with rfl | rfl
  · left; simpa using key.symm
  · right; simp only [Units.val_neg, Units.val_one, neg_smul, one_smul] at key; rw [key, neg_neg]

theorem matrixZMod_31 {J P Q : Matrix (Fin 2) (Fin 2) (ZMod p)} (hPQ : P * Q = 1) (hJImpl : TraceZModCondition J) :
    TraceZModCondition (Q * J * P) := by
  have hdetImpl : (Q * J * P).det = J.det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul, hPQ, Matrix.det_one,
      one_mul]
  refine ⟨?_, fun a => hdetImpl ▸ hJImpl.2 a⟩
  rw [Matrix.trace_mul_cycle, hPQ, Matrix.one_mul]
  exact hJImpl.1

theorem zModIdentity_299 {M : Type*} [AddCommGroup M] (e e₀ : (Fin 2 → ZMod p) →+ M)
    (he : Function.Injective e) (he₀ : Function.Injective e₀) (hr : ∀ a, e₀ a ∈ e.range) :
    ∃ φ : (Fin 2 → ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p), ∀ a, e₀ a = e (φ a) := by
  choose φ hφ using hr
  let ψ : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) := AddMonoidHom.mk' φ fun a b => he (by
    rw [map_add, hφ, hφ, hφ, map_add])
  have hinj : Function.Injective (ψ.toZModLinearMap p) := fun a b hab => he₀ (by
    rw [← hφ, ← hφ]; exact congrArg e hab)
  exact ⟨LinearEquiv.ofInjectiveEndo _ hinj, fun a => (hφ a).symm⟩

theorem isPrimitiveRoot_6 {K : Type*} [Field K] (ι : K →+* ℂ) (ζ : K)
    (hζ : ι ζ = ZMod.stdAddChar (1 : ZMod p)) : IsPrimitiveRoot ζ p := by
  refine IsPrimitiveRoot.of_map_of_injective (f := ι) ?_ ι.injective
  rw [hζ, ← Int.cast_one, ZMod.stdAddChar_coe, Int.cast_one, mul_one]
  exact Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero

theorem tEqOne {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) {t : ZMod p}
    (h : ζ = ζ ^ t.val) : t = 1 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have := hζ.pow_inj (ZMod.val_lt t) hp (by rw [pow_one]; exact h.symm)
  exact (ZMod.val_eq_one hp t).mp this

theorem derivationEqAlgebraMap {F K : Type*} [Field F] [Field K] [Algebra F K] (ι : K →+* ℂ) (ζ : K)
    (hζ : ι ζ = ZMod.stdAddChar (1 : ZMod p)) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (hρ : SubringZModCondition ρ) (g : SL(2, ZMod p)) (x y : ZMod p) :
    ∃ c ∈ IntermediateField.adjoin F {ζ}, ι c = ρ g x y := by
  have hmem := hρ.2.1 g x y
  rw [subringInProof_6, ← hζ, ← Set.image_singleton, ← RingHom.map_closure] at hmem
  obtain ⟨d, hd, hAevalIdentity_80⟩ := hmem
  have hp : (p : K) ≠ 0 := by
    intro h0
    have : ((p : ℂ)) = 0 := by rw [← map_natCast ι, h0, map_zero]
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) this
  refine ⟨d / (p : K) ^ 2, ?_, ?_⟩
  · refine div_mem ?_ (pow_mem (natCast_mem _ _) _)
    have hle : Subring.closure {ζ} ≤ (IntermediateField.adjoin F {ζ}).toSubalgebra.toSubring :=
      Subring.closure_le.mpr (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self F ζ))
    exact hle hd
  · have hPowLeJ_6 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [map_div₀, map_pow, map_natCast, hAevalIdentity_80]
    field_simp

end NumberFieldWeierstrassCurveCondition_46

open NumberFieldWeierstrassCurveCondition_46 in
theorem torsionPointsRange : NumberFieldWeierstrassCurveCondition_46 := by
  intro hpreimageSub_5 F _ _ W p n s k _ κ ρ ι τ μ hΔ hPBound_4 hT hS hW hM hNN
  obtain ⟨e, f, ζ, ⟨he, torsionPoints_2⟩, hf, hζ, hσ⟩ := hpreimageSub_5 F W p n s k κ ρ ι τ μ hΔ hPBound_4 hT hS hW hM
  obtain ⟨e₀, J₀, ⟨he₀, -⟩, hJ₀, hN⟩ := hNN
  have hr : ∀ a, e₀ a ∈ e.range := fun a => torsionPoints_2 _ (by
    rw [← map_nsmul, show p • a = 0 from funext fun i => by simp [nsmul_eq_mul], map_zero])
  obtain ⟨φ, hφ⟩ := zModIdentity_299 e e₀ he he₀ hr
  set P := (LinearMap.toMatrix' (φ : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p)))ᵀ with hPdef
  set Q := (LinearMap.toMatrix' (φ.symm : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p)))ᵀ with hQEqAdd
  have hP : ∀ a, a ᵥ* P = φ a := fun a => by
    rw [hPdef, Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]; rfl
  have hQ : ∀ a, a ᵥ* Q = φ.symm a := fun a => by
    rw [hQEqAdd, Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]; rfl
  have hPQ : P * Q = 1 := Matrix.ext_of_single_vecMul fun i => by
    rw [← Matrix.vecMul_vecMul, hP, hQ, φ.symm_apply_apply, Matrix.vecMul_one]
  have hQP : ∀ u, (u ᵥ* Q) ᵥ* P = u := fun u => by rw [hQ, hP, φ.apply_symm_apply]
  have hExtOfSingleVecMul : ∀ a, e₀ a = e (a ᵥ* P) := fun a => by rw [hP, hφ]
  set J := Q * J₀ * P with hJdef
  have hJImpl : TraceZModCondition J := matrixZMod_31 hPQ hJ₀
  have hprim : IsPrimitiveRoot ζ p := isPrimitiveRoot_6 ι ζ hζ
  set K := IntermediateField.adjoin F {ζ} with hLogIdentity_4
  choose c hcKImpl hc using derivationEqAlgebraMap (F := F) ι ζ hζ ρ hW
  let Z : ((Fin 3 → ZMod p) → AlgebraicClosure F) → (Fin 3 → ZMod p) → AlgebraicClosure F :=
    fun h x => ∑ m ∈ zMod_21 J, ∑ y, (∏ i, c m (x i) (y i)) * h y
  have hZImpl : ∀ h x, ι (Z h x) = ∑ m ∈ zMod_21 J, zMod_13 ρ m (fun y => ι (h y)) x := by
    intro h x
    simp only [Z, zMod_13, map_sum, map_mul, map_prod, hc]
  have hfix : ∀ σ ∈ K.fixingSubgroup, ∀ x, σ (Z f x) = Z f x := by
    intro σ hRingHomIdentity_4 x
    have cardInProof_127 : ∀ a ∈ K, σ a = a := fun a ha => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hRingHomIdentity_4 a ha
    obtain ⟨t, g, hLatticeIdentity, hg, hfg⟩ := hσ σ
    rw [cardInProof_127 ζ (IntermediateField.mem_adjoin_simple_self F ζ)] at hLatticeIdentity
    obtain rfl : t = 1 := tEqOne hprim hLatticeIdentity
    have hg' : ∀ u, pointsAlgebraicClosure W σ (e u) = e (u ᵥ* g.1) := fun u => by
      rw [hg]; congr 2; funext i; fin_cases i <;> simp
    obtain ⟨sg, hsg⟩ := hN σ
    have formallyUnramifiedInProof_5 : ∀ u, pointsAlgebraicClosure W σ (e (u ᵥ* J)) = (sg : ℤ) • e ((u ᵥ* g.1) ᵥ* J) := by
      intro u
      have h := hsg (u ᵥ* Q) ((u ᵥ* g.1) ᵥ* Q) (by rw [hExtOfSingleVecMul, hExtOfSingleVecMul, hQP, hQP, hg'])
      rw [hExtOfSingleVecMul, hExtOfSingleVecMul] at h
      simpa only [hJdef, ← Matrix.vecMul_vecMul] using h
    have hCoeffLeN : g ∈ zMod_21 J := by
      simp only [zMod_21, Finset.mem_filter, Finset.mem_univ, true_and]
      exact mulIdentity_1356 e he (pointsAlgebraicClosure W σ) g.1 J sg hg' formallyUnramifiedInProof_5
    have hLocEqZ : σ (Z f x) = Z (fun y => σ (f y)) x := by
      simp only [Z, map_sum, map_mul, map_prod]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => ?_
      congr 1
      exact Finset.prod_congr rfl fun i _ => cardInProof_127 _ (hcKImpl _ _ _)
    apply ι.injective
    rw [hLocEqZ, hZImpl, hZImpl]
    simp_rw [hfg]
    rw [show (fun y => zMod_13 ρ g (fun y => ι (f y)) y) = zMod_13 ρ g (fun y => ι (f y)) from rfl]
    simp_rw [zModIdentity_45]
    exact univIdentity_40 hCoeffLeN (fun m => zMod_13 ρ m (fun y => ι (f y)) x)
  have hmem : ∀ x, Z f x ∈ K := by
    intro x
    rw [← InfiniteGalois.fixedField_fixingSubgroup K]
    exact (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ' => hfix σ hσ' x
  have : FiniteDimensional F K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  refine ⟨J, K, inferInstance, NumberField.of_module_finite F K, inferInstance,
    ι.comp (algebraMap K (AlgebraicClosure F)), fun x => ⟨Z f x, hmem x⟩,
    hprim.intermediateField_adjoin_isCyclotomicExtension F, hJImpl, fun a => rfl, fun x => ?_⟩
  show ι (Z f x) = _
  rw [hZImpl]
  simp only [hf, zMod_28, zMod_13, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => ?_
  ring


end Arithmetic.Variants.ModularFormHeights
