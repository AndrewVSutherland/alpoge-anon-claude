import P.PureShimuraVarieties.RootsAndWeights.ProductSubmodules
import P.PureShimuraVarieties.LieLattices.Pair

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.E.TraceCompCommExtIffMulVecTheory
open Matrix Module PureShimura.L PureShimura.Top.U NumberField
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem linearMapEqTrace (A : FlipCondition n F) : LinearMap.trace ℚ (MatrixMvPolynomialCondition n F) (A.mulVecLin.restrictScalars ℚ) = Algebra.trace ℚ F A.trace := by
  have e : A.mulVecLin.restrictScalars ℚ = ∑ i, LinearMap.single ℚ (fun _ => F) i ∘ₗ
      (LinearMap.proj i ∘ₗ A.mulVecLin.restrictScalars ℚ) := LinearMap.ext fun v => by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.single_apply, LinearMap.proj_apply]
    exact (Finset.univ_sum_single _).symm
  rw [e, map_sum, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_comp_comm', Algebra.trace_apply]
  exact congrArg _ (LinearMap.ext fun t => by simp [mulVec, dotProduct, Pi.single_apply])
theorem countableLeIntermediateField {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (T : Matrix ι ι ℤ) (x : ι → R) :
    (T.det : R) • x = T.adjugate.map (Int.cast : ℤ → R) *ᵥ (T.map (Int.cast : ℤ → R) *ᵥ x) := by
  have : T.adjugate.map (Int.cast : ℤ → R) * T.map (Int.cast : ℤ → R) = (T.det : R) • 1 :=
    (Matrix.map_mul (f := Int.castRingHom R)).symm.trans (by
      rw [adjugate_mul]; ext i j
      simp only [map_apply, Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, apply_ite (Int.castRingHom R),
        map_zero, eq_intCast])
  rw [mulVec_mulVec, this, smul_mulVec, one_mulVec]
open scoped Classical in
theorem isIntegralFinrank {t : F} (h : ∀ b : 𝓞 F, ∃ z : ℤ, Algebra.trace ℚ F (t * b) = z) : ∃ b : 𝓞 F, (discr F : F) * t = b := by
  choose z hz using fun i => h (RingOfIntegers.basis F i)
  have hT : Algebra.traceMatrix ℚ (integralBasis F) = (Algebra.traceMatrix ℤ (RingOfIntegers.basis F)).map (Int.cast : ℤ → ℚ) :=
    Algebra.traceMatrix_localizationLocalization ℤ _ F (RingOfIntegers.basis F)
  have e := countableLeIntermediateField (Algebra.traceMatrix ℤ (RingOfIntegers.basis F)) ((integralBasis F).equivFun t)
  rw [← hT, Algebra.traceMatrix_of_basis_mulVec] at e
  have m : (discr F : F) * t ∈ Submodule.span ℤ (Set.range (integralBasis F)) := by
    rw [← (integralBasis F).sum_equivFun t, Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    have k : (discr F : ℚ) * (integralBasis F).equivFun t i =
        (((Algebra.traceMatrix ℤ (RingOfIntegers.basis F)).adjugate *ᵥ z) i : ℤ) := (congrFun e i).trans (by
      simp only [integralBasis_apply, mulVec, dotProduct, map_apply, Int.cast_sum, Int.cast_mul]
      exact Finset.sum_congr rfl fun k _ => congrArg _ (hz k))
    rw [← Rat.cast_intCast, ← Rat.smul_def, smul_smul, k, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨b, hb⟩ := (mem_span_integralBasis F).1 m
  exact ⟨b, hb.symm⟩
theorem algebraMapIdentity_35 (φ : F →ₗ[ℚ] ℚ) (x : F) (a : ℚ) : φ (a * x) = a * φ x := by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem mvPolynomialEqMul_4 (φ : F →ₗ[ℚ] ℚ) (X : FlipCondition n F) (A : FlipCondition n ℚ) : (X * mvPolynomialInProof_5 F A).map φ = X.map φ * A := Matrix.ext fun i k => by
  simp only [map_apply, mul_apply, mvPolynomialInProof_5, map_sum, mul_comm (X i _), algebraMapIdentity_35, mul_comm (φ _)]
theorem mvPolynomialEqMul_3 (φ : F →ₗ[ℚ] ℚ) (X : FlipCondition n F) (A : FlipCondition n ℚ) : (mvPolynomialInProof_5 F A * X).map φ = A * X.map φ := Matrix.ext fun i k => by
  simp only [map_apply, mul_apply, mvPolynomialInProof_5, map_sum, algebraMapIdentity_35]
theorem mulEqSubring (X : FlipCondition n F) : X = ∑ k, finBasis ℚ F k • mvPolynomialInProof_5 F (X.map ((finBasis ℚ F).coord k)) := Matrix.ext fun i j => by
  simp only [Matrix.sum_apply, Matrix.smul_apply, mvPolynomialInProof_5, map_apply, smul_eq_mul, mul_comm (finBasis ℚ F _), ← Rat.smul_def]
  exact ((finBasis ℚ F).sum_repr _).symm

section
variable (L : LieLattice n) (R : Type) [Field R]
def prodGt : Subalgebra R (FlipCondition n R) := Subalgebra.centralizer R (Set.range (ad L R))
variable {L R} {X Y : FlipCondition n R}
theorem mvPolynomialIff_2 : X ∈ prodGt L R ↔ ∀ x, X * ad L R x = ad L R x * X :=
  (Subalgebra.mem_centralizer_iff R).trans (Set.forall_mem_range.trans (forall_congr' fun _ => eq_comm))
theorem polynomialEqCastHom (h : X ∈ prodGt L R) (x : MatrixMvPolynomialCondition n R) : ad L R (X *ᵥ x) = X * ad L R x := ext_iff_mulVec.2 fun y => by
  rw [mulVecDotProductEq, mulVec_mulVec, ← mvPolynomialIff_2.1 h, ← mulVec_mulVec, mulVecDotProductEq y, mulVec_neg, neg_neg, mulVec_mulVec]
theorem traceIdentityMulAssocEq (h : X ∈ prodGt L R) (u v : MatrixMvPolynomialCondition n R) : (X *ᵥ u) ⬝ᵥ isKillingDistinct L R *ᵥ v = u ⬝ᵥ isKillingDistinct L R *ᵥ X *ᵥ v := by
  rw [traceIdentity, traceIdentity, polynomialEqCastHom h, polynomialEqCastHom h, mvPolynomialIff_2.1 h u, mul_assoc]
variable [CharZero R]
theorem mulIdentity_40 {J : MatrixMvPolynomialCondition n ℝ} (p : J ∈ pts L) (h : X ∈ prodGt L R) (h' : Y ∈ prodGt L R) : X * Y = Y * X :=
  ext_iff_mulVec.2 fun x => injectiveLieAlgebra p (by
    rw [← mulVec_mulVec, ← mulVec_mulVec, polynomialEqCastHom h, polynomialEqCastHom h' x, mvPolynomialIff_2.1 h' x, polynomialEqCastHom h', mvPolynomialIff_2.1 h' (X *ᵥ x), polynomialEqCastHom h, mul_assoc])
theorem singleIdentity_27 (i : Fin n) : subIffIdeal R (Pi.single i 1) = Pi.single i 1 := funext fun k => by
  by_cases h : k = i <;> simp [subIffIdeal, Pi.single_apply, h]
theorem xMemProdGt (h : ∀ x, X * mvPolynomialInProof_5 R (ad L ℚ x) = mvPolynomialInProof_5 R (ad L ℚ x) * X) : X ∈ prodGt L R := mvPolynomialIff_2.2 fun y => by
  have e : ∀ i, X * matrixInProof_14 L R (Pi.single i 1) = matrixInProof_14 L R (Pi.single i 1) * X := fun i => by
    rw [← matrixIdentity_13, ← singleIdentity_27, mvPolynomialIdentity_24, h]
  rw [matrixIdentity_13, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem mvPolynomialMemProdGt {a : FlipCondition n ℚ} (h : a ∈ prodGt L ℚ) : mvPolynomialInProof_5 R a ∈ prodGt L R := xMemProdGt fun x => by rw [← mvPolynomialIdentity_15, mvPolynomialIff_2.1 h, mvPolynomialIdentity_15]
end
theorem prodGtMembership {L : LieLattice n} {X : FlipCondition n F} (h : X ∈ prodGt L F) (φ : F →ₗ[ℚ] ℚ) : X.map φ ∈ prodGt L ℚ := mvPolynomialIff_2.2 fun x => by
  rw [← mvPolynomialEqMul_4, ← mvPolynomialEqMul_3, ← mvPolynomialIdentity_24, mvPolynomialIff_2.1 h]

variable {D : Dt}
theorem detEqMatrix_2 (s : W.IsStarProjectionCondition D) {a : FlipCondition D.n ℚ} (h : a ∈ prodGt D.L ℚ) (z : a ≠ 0) : ∃ b ∈ prodGt D.L ℚ, a * b = 1 := by
  have k := (s.2 (LinearMap.ker a.mulVecLin) fun x y (e : a *ᵥ y = 0) => show a *ᵥ _ = 0 by
    rw [mulVec_mulVec, mvPolynomialIff_2.1 h, ← mulVec_mulVec, e, mulVec_zero]).resolve_right fun t =>
      z (ext_iff_mulVec.2 fun v => (show a *ᵥ v = 0 from t.ge (Submodule.mem_top (x := v))).trans (zero_mulVec v).symm)
  have u := (isUnit_iff_isUnit_det a).1 (mulVec_injective_iff_isUnit.1 (LinearMap.ker_eq_bot.1 k))
  refine ⟨a⁻¹, mvPolynomialIff_2.2 fun x => ?_, mul_nonsing_inv a u⟩
  rw [← mul_nonsing_inv_cancel_right a (a⁻¹ * _) u, mul_assoc a⁻¹, ← mvPolynomialIff_2.1 h, nonsing_inv_mul_cancel_left a _ u]
theorem mulEqZero (s : W.IsStarProjectionCondition D) {a : FlipCondition D.n ℚ} (h : a ∈ prodGt D.L ℚ) (t : ∀ b ∈ prodGt D.L ℚ, (a * b).trace = 0) : a = 0 := by_contra fun z => by
  obtain ⟨b, c, e⟩ := detEqMatrix_2 s h z
  have := t b c
  rw [e, trace_one, Nat.cast_eq_zero, Fintype.card_eq_zero_iff] at this
  exact s.1 (Subsingleton.elim _ _)
theorem traceLeCard (s : W.IsStarProjectionCondition D) (j : FlipCondition D.n ℚ → F) (j1Impl : j 1 = 1)
    (aevalIdentity_62 : ∀ a ∈ prodGt D.L ℚ, ∀ b ∈ prodGt D.L ℚ, j (a + b) = j a + j b ∧ j (a * b) = j a * j b) :
    ∃ ε ∈ prodGt D.L F, ε * ε = ε ∧ ε ≠ 0 ∧ (∀ a ∈ prodGt D.L ℚ, mvPolynomialInProof_5 F a * ε = j a • ε) ∧ ∀ X ∈ prodGt D.L F, ∃ t : F, X * ε = t • ε := by
  let Z := Subalgebra.toSubmodule (prodGt D.L ℚ)
  let J : Z →ₗ[ℚ] F := (AddMonoidHom.mk' (fun a : Z => j a.1) fun a b => (aevalIdentity_62 _ a.2 _ b.2).1).toRatLinearMap
  let B : Z →ₗ[ℚ] Module.Dual ℚ Z := LinearMap.mk₂ ℚ (fun a b : Z => (a.1 * b.1).trace)
    (fun a a' b => by rw [Submodule.coe_add, add_mul, trace_add]) (fun c a b => by rw [Submodule.coe_smul, smul_mul_assoc, trace_smul])
    (fun a b b' => by rw [Submodule.coe_add, mul_add, trace_add]) fun c a b => by rw [Submodule.coe_smul, mul_smul_comm, trace_smul]
  have sj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B) Subspace.dual_finrank_eq.symm).1
    ((injective_iff_map_eq_zero B).2 fun a e => Subtype.ext (mulEqZero s a.2 fun b c => LinearMap.congr_fun e ⟨b, c⟩))
  choose η hη using fun k => sj ((finBasis ℚ F).coord k ∘ₗ J)
  obtain ⟨H, m, t⟩ : ∃ H ∈ prodGt D.L F, ∀ a ∈ prodGt D.L ℚ, (H * mvPolynomialInProof_5 F a).trace = j a := by
    refine ⟨∑ k, finBasis ℚ F k • mvPolynomialInProof_5 F (η k).1, sum_mem fun k _ => Subalgebra.smul_mem _ (mvPolynomialMemProdGt (η k).2) _, fun a c => ?_⟩
    rw [← (finBasis ℚ F).sum_repr (j a), Matrix.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ((η k).1 * a).trace = (finBasis ℚ F).repr (j a) k := LinearMap.congr_fun (hη k) ⟨a, c⟩
    rw [smul_mul_assoc, ← mvPolynomialIdentity_15, trace_smul, ← this, Rat.smul_def, smul_eq_mul, mul_comm]
    exact congrArg (· * _) (by simp [mvPolynomialInProof_5, trace])
  have z : ∀ X ∈ prodGt D.L F, (∀ b ∈ prodGt D.L ℚ, (X * mvPolynomialInProof_5 F b).trace = 0) → X = 0 := fun X c e => by
    rw [mulEqSubring X]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [mulEqZero s (prodGtMembership c _) fun b d => ?_, mvPolynomialEqZero_4, smul_zero]
    rw [← mvPolynomialEqMul_4, ← map_zero ((finBasis ℚ F).coord k), ← e b d, trace, trace, map_sum]
    rfl
  have e1 : ∀ a ∈ prodGt D.L ℚ, mvPolynomialInProof_5 F a * H = j a • H := fun a c => sub_eq_zero.1 (z _
    (sub_mem (mul_mem (mvPolynomialMemProdGt c) m) (Subalgebra.smul_mem _ m _)) fun b d => by
      rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, t b d, mulIdentity_40 D.mem (mvPolynomialMemProdGt c) m, mul_assoc, ← mvPolynomialIdentity_15,
        t _ (mul_mem c d), (aevalIdentity_62 a c b d).2, smul_eq_mul, sub_self])
  have e2 : ∀ X ∈ prodGt D.L F, ∃ t : F, X * H = t • H := fun X c =>
    ⟨∑ k, finBasis ℚ F k * j (X.map ((finBasis ℚ F).coord k)), by
      conv_lhs => rw [mulEqSubring X]
      rw [Matrix.sum_mul, Finset.sum_smul]
      exact Finset.sum_congr rfl fun k _ => by rw [smul_mul_assoc, e1 _ (prodGtMembership c _), smul_smul]⟩
  have t1 : H.trace = 1 := by rw [← j1Impl, ← t 1 (one_mem _), mvPolynomialEqOne, mul_one]
  obtain ⟨r, hr⟩ := e2 H m
  have tendstoGtAtTop : r ≠ 0 := fun e => not_isNilpotent_one (R := F) (t1 ▸ isNilpotent_trace_of_isNilpotent ⟨2, by rw [pow_two, hr, e, zero_smul]⟩)
  refine ⟨r⁻¹ • H, Subalgebra.smul_mem _ m _, ?_, fun e => ?_, fun a c => by rw [mul_smul_comm, e1 a c, smul_comm], fun X c => ?_⟩
  · rw [smul_mul_smul_comm, hr, smul_smul, inv_mul_cancel_right₀ tendstoGtAtTop]
  · have := congrArg trace e
    rw [trace_smul, t1, trace_zero, smul_eq_mul, mul_one] at this
    exact inv_ne_zero tendstoGtAtTop this
  · obtain ⟨u, hu⟩ := e2 X c
    exact ⟨u, by rw [mul_smul_comm, hu, smul_comm]⟩

end PureShimura.E.TraceCompCommExtIffMulVecTheory
