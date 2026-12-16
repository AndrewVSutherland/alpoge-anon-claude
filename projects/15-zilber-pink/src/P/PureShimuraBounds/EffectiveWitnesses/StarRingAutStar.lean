import P.PureShimuraBounds.EffectiveWitnesses.LieTop
import P.PureShimuraBounds.ZariskiClosureBounds.MatrixEqSpan
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight
import P.PureShimuraVarieties.RootsAndWeights.ValueEqZero
import P.PureShimuraVarieties.AdelicGaloisAction.DiagonalConstMulVecMemRootSetOfNe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ComplexityBounds.AutLinTheory
open PureShimura Matrix Complex PureShimura.L PureShimura.Lie PureShimura.LT.A PureShimuraBounds.AckLeAckLtAckRightTheory Submodule
variable {F G : Sc} {R R' k n r : ℕ} {L : LieLattice n} {J : MatrixMvPolynomialCondition n ℝ} {E : Top.dualNumber} {M : ElimZeroCondition r} {U : CoeffConstantZeroCondition n} {x y : MatrixMvPolynomialCondition n ℂ} {z : ℂ}

theorem b2Impl (b : ContainsSpecialLinearImpl R) (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b
theorem relIntermediateField (g : submoduleCompletion F) (R : ℕ) : A 1 R ≤ F R := (monotoneInProof_5 (by omega) R).trans (g.le R)
theorem le1Impl (g : submoduleCompletion F) (R : ℕ) : R ≤ F R := (rBound_3 1 R).trans (relIntermediateField g R)
theorem morGt_2 (g : submoduleCompletion F) (b : ContainsSpecialLinearImpl R) (k : ℕ) (h : k ≤ 16384 := by omega) : finrankEqSubmodule^[k] R ≤ F R := (powBoundUnfold b h).trans (relIntermediateField g R)
theorem up (g : submoduleCompletion F) (R j k : ℕ) (h : j ≤ k := by omega) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le (le1Impl g) h R
theorem submoduleInProof_660 {σ K : Type} [CommRing K] {x : σ → K} (h : submoduleInProof_32 R x) (l : R ≤ R') : submoduleInProof_32 R' x := fun i => subringMono (h i) l
theorem submoduleInProof_269 (h : submoduleInProof_25 R L) (l : R ≤ R') : submoduleInProof_25 R' L := ⟨h.1.trans l, h.2.1.trans l, fun i j k => (h.2.2 i j k).trans (Int.ofNat_le.2 l)⟩
theorem iffExistsCongrPolynomial {K : Type} [CommRing K] (f : K →+* ℂ) (i : Function.Injective f) {x : K} : IsAlgebraicSubringCondition R (f x) ↔ IsAlgebraicSubringCondition R x :=
  exists_congr fun P => by rw [show Polynomial.aeval (f x) P = f _ from Polynomial.aeval_algHom_apply f.toIntAlgHom x P, map_eq_zero_iff f i]
theorem isAlgebraicInProof_13 (σ : valuationSubringArithmeticAction) (h : IsAlgebraicSubringCondition R z) : IsAlgebraicSubringCondition R (σ z) := (iffExistsCongrPolynomial σ.toRingHom σ.injective).2 h
open Polynomial in
theorem natNonnegativeGt (l : 2 ≤ R) : IsAlgebraicSubringCondition R I := by
  refine ⟨.X ^ 2 + .C 1, (monic_X_pow_add_C (1 : ℤ) two_ne_zero).ne_zero, by rwa [natDegree_X_pow_add_C], fun i => ?_, by simp⟩
  rw [coeff_add, coeff_X_pow, coeff_C, abs_le]
  split_ifs <;> omega
theorem inlIdentity_2 {u v : Fin n → ℂ} (l : 2 ≤ R) (c : n ≤ R) (h : submoduleInProof_32 R u) (h' : submoduleInProof_32 R v) : IsAlgebraicSubringCondition (finrankEqSubmodule^[8] R) (∑ a, u a * v a) :=
  sumMembership_3 (R := finrankEqSubmodule^[4] R) (((Finset.card_fin n).trans_le c).trans (xLePow_2 4 R)) fun a _ => subringCard_2 (h a) (h' a) l
theorem subringInProof_156 (s : submoduleInProof_25 R L) (h : submoduleInProof_32 R x) : subringInProof_5 (finrankEqSubmodule^[8] R) (ad L ℂ x) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact inlIdentity_2 (b2Impl s.1) s.2.1 h fun a => subringInProof_14 (s.2.2 a i j) (b2Impl s.1)
theorem submoduleInProof_258 (s : submoduleInProof_25 R L) (h : submoduleInProof_32 R x) (h' : submoduleInProof_32 R y) : submoduleInProof_32 (finrankEqSubmodule^[16] R) (B L x y) := fun i =>
  inlIdentity_2 (R := finrankEqSubmodule^[8] R) ((b2Impl s.1).trans (xLePow_2 8 R)) (s.2.1.trans (xLePow_2 8 R)) (subringInProof_156 s h i) (submoduleInProof_660 h' (xLePow_2 8 R))
theorem aevalEqSpan (s : submoduleInProof_25 R L) {W : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} (w : Lie.Sub L W) : ∃ k ≤ n, Lie.Sub L (span ℂ {x ∈ W | submoduleInProof_32 (finrankEqSubmodule^[16 * k] R) x}) := by
  by_contra! c
  have : ∀ k ≤ n + 1, k ≤ Module.finrank ℂ (span ℂ {x ∈ W | submoduleInProof_32 (finrankEqSubmodule^[16 * k] R) x}) := fun k => by
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ k ih =>
      refine fun l => (ih (by omega)).trans_lt (finrank_lt_finrank_of_lt (lt_of_le_of_ne (span_mono fun x a =>
        ⟨a.1, submoduleInProof_660 a.2 (powBoundInProof_27 (by omega) R)⟩) fun e => c k (by omega) fun x a y b => e.ge ?_))
      refine (span_le (p := comap ((B L).flip y) (span ℂ {x ∈ W | submoduleInProof_32 (finrankEqSubmodule^[16 * (k + 1)] R) x}))).2 (fun x a => ?_) a
      refine (span_le (p := comap (B L x) (span ℂ {x ∈ W | submoduleInProof_32 (finrankEqSubmodule^[16 * (k + 1)] R) x}))).2
        (fun y b => subset_span ⟨w x a.1 y b.1, ?_⟩) b
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply]
      exact submoduleInProof_258 (submoduleInProof_269 s (xLePow_2 _ R)) a.2 b.2
  exact absurd (((this _ le_rfl).trans (finrank_le _)).trans_eq (Module.finrank_fin_fun ℂ)) (by omega)
theorem matrixNeZero_6 (c : TwoNegPosLieSubalgebraData M) : M.det ≠ 0 := fun z => by
  obtain ⟨d, -, p⟩ := c.pos
  obtain ⟨v, a, e⟩ := exists_vecMul_eq_zero_iff.2 z
  exact (p.dotProduct_mulVec_pos a).ne' (by rw [star_trivial, dotProduct_mulVec, ← vecMul_vecMul, e, zero_vecMul, zero_dotProduct])
variable (P : IntermediateFieldMatrixSubmoduleData L J E M U)
include P
theorem heightBound_7 : r ≤ n := by
  have t := triImpl P
  have li : LinearIndependent ℂ fun j => B L (P.e j) (P.f j) := Fintype.linearIndependent_iff.2 fun c z => congrFun
    (eq_zero_of_mulVec_eq_zero (M := (Int.castRingHom ℂ).mapMatrix M)
      (by rw [← RingHom.map_det]; exact Int.cast_ne_zero.2 (matrixNeZero_6 P.aevalIff_3.1)) (funext fun i => by
        have := congrArg (B L · (P.e i)) z
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, t.he, smul_smul, ← Finset.sum_smul, map_zero,
          LinearMap.zero_apply] at this
        exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans ((smul_eq_zero.1 this).resolve_right (t.e0 i))))
  simpa using li.fintype_card_le_finrank
theorem xEqZero_4 (h : J ∈ pts L) (a : x ∈ integralBound U) (b : ∀ σ i, B L x (S σ (P.e i)) = 0) : x = 0 := by
  have s : Lie.Sub L (integralBound U) := P.gen.1.1
  have toSubmoduleInProof_2 := fun σ i => integralBoundMembership_3 σ _ (submoduleLeIntegralBound P (submoduleMembership_5 i))
  refine mulEqZero h (integralBoundMembership_3 cjImpl) (fun w a => (gen P (aevalEqPolynomial s s (comapIdentity J)) (fun σ i => ⟨toSubmoduleInProof_2 σ i,
    mem_comap.2 (by rw [torsionPoints]; exact smul_mem _ _ (toSubmoduleInProof_2 σ i))⟩) a).2) x a fun u c => ?_
  have k : ∀ u ∈ integralBound U, ∀ y, toBilin' (isKillingDistinct L ℂ) x (B L u y) = 0 := fun u c y => by
    rw [toBilin'_apply', fderivIdentityEvalEq, ← neg_eq_zero, ← vecMulTransposeDotProductMulVecEq, ← fderivIdentityEvalEq, evalEqCoeff_2,
      show B L x u = 0 from (gen P (aevalEqPolynomial s submoduleMembership_18 x) (fun σ i => ⟨toSubmoduleInProof_2 σ i, b σ i⟩) c).2, neg_zero, zero_dotProduct]
  refine (toBilin'_apply' _ _ _).symm.trans (gen P (W := integralBound U ⊓ LinearMap.ker (toBilin' (isKillingDistinct L ℂ) x))
    (fun u d v e => ⟨s u d.1 v e.1, k u d.1 v⟩) (fun σ i => ⟨toSubmoduleInProof_2 σ i, ?_⟩) c).2
  have := k _ (integralBoundMembership_3 σ _ (submoduleLeIntegralBound P (submoduleMembership_11 (submoduleMembership_5 i) (submoduleMembership_9 i)))) (S σ (P.e i))
  rw [← mulVecDotProductEq_2, (triImpl P).evalIdentity_22, mapMulMulVecEq, map_smul, map_ofNat] at this
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero
theorem oneBound_155 (h : J ∈ pts L) (σ : valuationSubringArithmeticAction) (i : Fin r) : |P.μ σ i| ≤ 1 := by
  obtain ⟨m, a, b⟩ := LT.mulEqDiagonal_2 h (valueNeZero_22 ((triImpl P).e0 i)) (torsionPoints P σ i)
  rwa [Int.cast_injective (mul_left_cancel₀ I_ne_zero b)]
theorem submoduleInProof_661 (s : submoduleInProof_25 R L) {i : Fin r} (h : submoduleInProof_32 R (P.e i)) : submoduleInProof_32 (finrankEqSubmodule^[40] R) (P.f i) := fun k => by
  have t := triImpl P
  have l : ∀ j, 2 ≤ finrankEqSubmodule^[j] R := fun j => (b2Impl s.1).trans (xLePow_2 j R)
  have c : submoduleInProof_32 R (S cjImpl (P.e i)) := fun k => isAlgebraicInProof_13 cjImpl (h k)
  obtain ⟨j, a⟩ := Function.ne_iff.1 (t.e0 i)
  have := subringCard_2 (subringCard_2 (subringMono (subringCard_3 (h j) (h j) (l 0)) (powBoundInProof_27 (l := 32) (by omega) R))
    (subringFderivIdentity (submoduleInProof_258 (submoduleInProof_269 s (xLePow_2 16 R)) (submoduleInProof_258 s h c) (submoduleInProof_660 h (xLePow_2 16 R)) j)) (l 32)) (subringMono (c k) (xLePow_2 36 R)) (l 36)
  rw [t.starIdentity_2, map_smul, map_smul, LinearMap.smul_apply, t.evalIdentity_22] at this
  have e : P.f i k = (P.e i j + P.e i j) * (P.c i * (2 * P.e i j))⁻¹ * (P.c i * P.f i k) := by
    have := t.coeffEqF i
    replace a : P.e i j ≠ 0 := a
    field_simp <;> ring
  exact (congrArg (IsAlgebraicSubringCondition _) e).mpr this
omit P

theorem triPts (g : submoduleCompletion F) (h : ∀ R, casesZero F R ≤ G R) (lin : CardCondition_2 F) (ssImpl : SSImpl F) : MvPolynomialMulIdentityCondition G := fun D R J E r M U P s hJImpl _ p => by
  have t := triImpl P
  have hp : J ∈ pts D.L := connectedComponentIn_subset _ _ hJImpl
  have hPowLeG : ∀ k, k ≤ 99 → F^[k] R ≤ G R := fun k l => (up g R k 99).trans (h R)
  have sl := fun k => submoduleInProof_269 s (up g R 0 k)
  have starIdentity_2 : ∀ σ i, submoduleInProof_32 R (S σ (P.e i)) := fun σ i k => isAlgebraicInProof_13 σ ((p.2 i).1 k)
  obtain ⟨k, k1Impl, k2Impl⟩ := aevalEqSpan s (W := integralBound U) P.gen.1.1
  have l2Impl : finrankEqSubmodule^[16 * k] R ≤ F^[2] R := ((monotoneInProof.iterate _ (le1Impl g R)).trans (powBoundInProof_211 (((mul_assoc 4 16 k).ge.trans
    (mulLeMax (b2Impl s.1) (k1Impl.trans s.2.1))).trans (morGt_2 g s.1 1)))).trans (relIntermediateField g _)
  have sp : integralBound U ≤ span ℂ {x ∈ integralBound U | submoduleInProof_32 (F^[2] R) x} := (gen P k2Impl fun σ i => subset_span
    ⟨integralBoundMembership_3 σ _ (submoduleLeIntegralBound P (submoduleMembership_5 i)), submoduleInProof_660 (starIdentity_2 σ i) (xLePow_2 _ R)⟩).trans (span_mono fun _ a => ⟨a.1, submoduleInProof_660 a.2 l2Impl⟩)
  refine ⟨heightBound_7 P, fun i => ?_, le_trans ((ssImpl D _ U U (sl 2)).1 sp) (span_mono fun _ a => ⟨a.1, submoduleInProof_660 a.2 (hPowLeG 3 (by omega))⟩), fun hj => ?_⟩
  · obtain ⟨k, a⟩ := Function.ne_iff.1 (t.pairIdentity i)
    rw [(eq_mul_inv_iff_mul_eq₀ a).2 (congrFun (t.starIdentity_2 i) k).symm]
    exact subringMono (subringCard_2 (starIdentity_2 cjImpl i k) (subringFderivIdentity ((p.2 i).2 k)) (b2Impl s.1)) ((morGt_2 g s.1 4).trans (hPowLeG 1 (by omega)))
  obtain ⟨u, u1, primrecGtUnpair, -⟩ := exists_fun_fin_finrank_span_eq ℂ {x ∈ integralBound U | submoduleInProof_32 (F^[2] R) x}
  have c := ((finrank_le (span ℂ {x ∈ integralBound U | submoduleInProof_32 (F^[2] R) x})).trans_eq (Module.finrank_fin_fun ℂ)).trans s.2.1
  obtain ⟨w, hw⟩ := (mem_span_range_iff_exists_fun ℂ).1 (primrecGtUnpair.ge (sp (comapIdentityIffSubmodule.2 hj)))
  have mv : ∀ w (q : valuationSubringArithmeticAction × Fin r × Fin D.n), (of (fun (q : valuationSubringArithmeticAction × Fin r × Fin D.n) a => B D.L (u a) (S q.1 (P.e q.2.1)) q.2.2) *ᵥ w) q =
      B D.L (∑ a, w a • u a) (S q.1 (P.e q.2.1)) q.2.2 := fun w q => by
    simp only [mulVec, dotProduct, of_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  obtain ⟨v, v1, v2, -⟩ := ((lin (F^[3] R) _ _ _ (fun q : valuationSubringArithmeticAction × Fin r × Fin D.n => B D.L (comapIdentity J) (S q.1 (P.e q.2.1)) q.2.2) ⊤ (sl 3).1
    (((Fintype.card_fin _).trans_le c).trans (up g R 0 3))
    (fun q a => subringMono (submoduleInProof_258 (sl 2) (u1 a).2 (submoduleInProof_660 (starIdentity_2 _ _) (up g R 0 2)) q.2.2) (morGt_2 g (sl 2).1 16)) fun q => by
      beta_reduce
      rw [torsionPoints P]
      exact subringMono (subringCard_2 (subringCard_2 (natNonnegativeGt (b2Impl s.1)) (subringInProof_14 ((oneBound_155 P hp _ _).trans (Int.ofNat_le.2 (b2Impl s.1 (k := 1)))) (b2Impl s.1)) (b2Impl s.1))
        (subringMono (starIdentity_2 _ _ _) (xLePow_2 4 R)) ((b2Impl s.1).trans (xLePow_2 4 R))) ((morGt_2 g s.1 8).trans (up g R 1 3))).1
    fun _ => ⟨trivial, fun _ => trivial⟩).2 w (funext fun q => (mv w q).trans (by rw [hw]))
  have e := sub_eq_zero.1 (xEqZero_4 P hp (sub_mem (comapIdentityIffSubmodule.2 hj) (sum_mem fun a (_ : a ∈ Finset.univ) => smul_mem _ (v a) (u1 a).1)) fun σ i => by
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact funext fun l => ((mv v (σ, i, l)).symm.trans (congrFun v1 _)).symm)
  refine fun l => (iffExistsCongrPolynomial ofRealHom ofReal_injective).1 ?_
  rw [show ofRealHom (J l) = ∑ a, v a * u a l from (congrFun e l).trans (Finset.sum_apply _ _ _)]
  exact subringMono (inlIdentity_2 (b2Impl (sl 4).1) (c.trans (up g R 0 4)) v2 fun a => subringMono ((u1 a).2 l) (up g R 2 4))
    ((morGt_2 g (sl 4).1 8).trans (hPowLeG 5 (by omega)))

theorem subgroupInProof_35 (b : ContainsSpecialLinearImpl R) : ∃ E, FiniteDimensionalStarCondition E ∧ SubringMonoCondition R E ∧ ∀ l, IsAlgebraicSubringCondition R l → (∀ σ : valuationSubringArithmeticAction, star (σ l) = -σ l) → l ∈ E := by
  have m : ∀ l, IsAlgebraicSubringCondition R l → (∀ σ : valuationSubringArithmeticAction, star (σ l) = -σ l) → l ∈ IntermediateField.adjoin ℚ {l : ℂ | IsAlgebraicSubringCondition R l ∧ ∀ σ : valuationSubringArithmeticAction, star (σ l) = -σ l} :=
    fun l a c => IntermediateField.subset_adjoin ℚ _ (by exact ⟨a, c⟩)
  have : Finite {l : ℂ | IsAlgebraicSubringCondition R l ∧ ∀ σ : valuationSubringArithmeticAction, star (σ l) = -σ l} := (K.ForAllDataInProof.detIdentity_2 R _ b fun _ a => a.1).1
  refine ⟨IntermediateField.adjoin ℚ {l : ℂ | IsAlgebraicSubringCondition R l ∧ ∀ σ : valuationSubringArithmeticAction, star (σ l) = -σ l}, ⟨IntermediateField.finiteDimensional_adjoin fun l ⟨⟨P, k⟩, _⟩ => (IsAlgebraic.extendScalars (R := ℤ) Int.cast_injective
    ⟨P, k.1, k.2.2.2⟩).isIntegral, ⟨I, m I (natNonnegativeGt (b2Impl b)) fun σ => ?_, by simp⟩, fun σ a k => ?_⟩,
    IntermediateField.adjoin.mono _ _ _ fun l a => ⟨m l a.1 a.2, a.1⟩, m⟩
  · obtain e | e := sq_eq_sq_iff_eq_or_eq_neg.1 (show σ I ^ 2 = I ^ 2 by rw [← map_pow, I_sq, map_neg, map_one]) <;> simp [e]
  induction k using IntermediateField.adjoin_induction with
  | mem a k => exact ⟨m _ (isAlgebraicInProof_13 σ k.1) fun τ => k.2 (σ.trans τ), by rw [k.2 σ, show star a = -a from k.2 (.refl ℂ), map_neg]⟩
  | algebraMap a => simp
  | add _ _ _ _ u v => exact ⟨map_add σ _ _ ▸ add_mem u.1 v.1, by simp only [star_add, map_add, u.2, v.2]⟩
  | inv _ _ u => exact ⟨map_inv₀ σ _ ▸ inv_mem u.1, by simp only [star_inv₀, map_inv₀, u.2]⟩
  | mul _ _ _ _ u v => exact ⟨map_mul σ _ _ ▸ mul_mem u.1 v.1, by simp only [star_mul', map_mul, u.2, v.2]⟩
end PureShimuraBounds.ComplexityBounds.AutLinTheory

namespace PureShimuraBounds.ComplexityBounds.AutLinTheory
open PureShimura Matrix Complex PureShimura.L PureShimura.Lie PureShimura.LT PureShimuraBounds.AckLeAckLtAckRightTheory Module
variable {F G : Sc} {R n : ℕ} {L : LieLattice n} {y : MatrixMvPolynomialCondition n ℝ} {E : Top.dualNumber}
def ContainsSpecialLinearSubring_3 (F : Sc) : Prop := ∀ R n (M : FlipCondition n ℂ) (l : ℂ) x, ContainsSpecialLinearImpl R → n ≤ R → subringInProof_5 R M → x ≠ 0 → M *ᵥ x = l • x → IsAlgebraicSubringCondition (F R) l
variable (L y E) in
def inrInl (H : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)) (Q : MatrixMvPolynomialCondition n ℂ → Prop) : Prop := comapIdentity y ∈ H ∧ (∀ σ : ℂ ≃+* ℂ, ∀ x ∈ H, σ ∘ x ∈ H) ∧
  (∀ x ∈ H, ∀ z ∈ H, ad L ℂ x *ᵥ z = 0) ∧ (∀ z, (∀ x ∈ H, ad L ℂ x *ᵥ ad L ℂ x *ᵥ z = 0) → z ∈ H) ∧
  ∀ (β : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] ℂ) z, z ≠ 0 → (∀ x ∈ H, ad L ℂ x *ᵥ z = β x • z) → ∃ w : MatrixMvPolynomialCondition n ℂ, w ≠ 0 ∧ (∀ k, w k ∈ E) ∧ Q w ∧
    ∀ x ∈ H, ad L ℂ x *ᵥ w = β x • w ∧ ad L ℂ x *ᵥ star w = -β x • star w
theorem existsInrInlSubmodule (g : submoduleCompletion F) (ln : CardCondition_2 F) (ev : ContainsSpecialLinearSubring_3 F) (s : submoduleInProof_25 R L) (h : y ∈ pts L) {a : CoeffConstantZeroCondition n} (a0 : SubringCoeffCondition R a) (a1 : y ∈ submoduleInProof_2 a)
    (a2 : ∀ z, z ∈ a ↔ ∀ x ∈ a, ad L ℚ x *ᵥ z = 0) : ∃ H E, FiniteDimensionalStarCondition E ∧ SubringMonoCondition (F^[2] R) E ∧ inrInl L y E H (submoduleInProof_32 (F^[4] R)) := by
  have hc : ∀ x, x ∈ Submodule.span ℂ (linearMapCompLeft n '' a) ↔ ∀ t ∈ a, ad L ℂ (linearMapCompLeft n t) *ᵥ x = 0 := fun x =>
    (submoduleIff_3 (R := ℂ)).trans ⟨fun k t u => funext fun i => (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ =>
      congrFun ((algebraMapIdentity_14 t ▸ algebraMapIdentity_49 φ _ x :).trans ((a2 _).1 (k φ) t u)) i, fun k φ => (a2 _).2 fun t u => by
      rw [← algebraMapIdentity_49, ← algebraMapIdentity_14, k t u]; exact funext fun _ => φ.map_zero⟩
  have lin : ∀ (T : Set (MatrixMvPolynomialCondition n ℚ)) (β : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] ℂ) z, (∀ t ∈ T, ad L ℂ (linearMapCompLeft n t) *ᵥ z = β (linearMapCompLeft n t) • z) →
      ∀ x ∈ Submodule.span ℂ (linearMapCompLeft n '' T), ad L ℂ x *ᵥ z = β x • z := fun T β z k x u => (mulVecDotProductEq x z).trans
    ((Submodule.span_le (p := LinearMap.eqLocus (-(ad L ℂ z).mulVecLin) (β.smulRight z))).2
      (Set.image_subset_iff.2 fun t v => (mulVecDotProductEq _ z).symm.trans (k t v)) u)
  have ty : ∀ t ∈ a, ad L ℝ (isAdicCompleteIdeal t) *ᵥ y = 0 := fun t u => wMembership (W := ⊥) (fun x v => by
    rw [matrixIdentityMapNegEq_2, (a2 x).1 v t u]; exact funext fun _ => Rat.cast_zero) y a1
  have sk := fun t u x l => equivPerm_3 (x := x) (l := l) h ((mulVecDotProductEq _ _).trans (neg_eq_zero.2 (ty t u)))
  simp only [← comapIdentityIdentity_6] at sk
  have sl := fun k => submoduleInProof_269 s (up g R 0 k)
  obtain ⟨E, cm, sf, m⟩ := subgroupInProof_35 (sl 2).1
  refine ⟨_, E, cm, sf, (hc _).2 fun t u => by rw [comapIdentityIdentity_6, comapIdentityEqOfRealHom, ← comapIdentityEqOfReal, ty t u]; exact funext fun _ => ofReal_zero,
    fun σ x u => (hc _).2 fun t v => by rw [← mapRatCastApplySymmApplyEq σ, ← mulVecDotProductEq_9, (hc x).1 u t v]; exact funext fun _ => map_zero σ,
    fun x u z v => (lin _ 0 z (fun t k => ((hc z).1 v t k).trans (zero_smul ℂ z).symm) x u).trans (zero_smul ℂ z),
    fun z k => (hc z).2 fun t u => (sk t u z 0).2 (k _ (Submodule.subset_span ⟨t, u, rfl⟩)), fun β z d k => ?_⟩
  replace k := fun t u => k _ (Submodule.subset_span ⟨t, u, rfl⟩)
  have mulBoundInProof : ∀ t, submoduleInProof_32 R t → subringInProof_5 (F R) (ad L ℂ (linearMapCompLeft n t)) := fun t u i =>
    submoduleInProof_660 (subringInProof_156 s (fun j => (iffExistsCongrPolynomial (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).2 (u j)) i) (morGt_2 g s.1 8)
  have constantCoeffEqAdd : ∀ t ∈ a, submoduleInProof_32 R t → IsAlgebraicSubringCondition (F^[2] R) (β (linearMapCompLeft n t)) := fun t u v => ev _ _ _ _ _ (sl 1).1 (sl 1).2.1 (mulBoundInProof t v) d (k t u)
  have e : ∀ t w, (ad L ℂ (linearMapCompLeft n t) + diagonal fun _ => -β (linearMapCompLeft n t)) *ᵥ w = 0 ↔ ad L ℂ (linearMapCompLeft n t) *ᵥ w = β (linearMapCompLeft n t) • w := fun t w => by
    rw [add_mulVec, diagonal_const_mulVec, neg_smul, add_neg_eq_zero]
  let N : Matrix ({t // t ∈ a ∧ submoduleInProof_32 R t} × Fin n) (Fin n) ℂ := of fun q j => ad L ℂ (linearMapCompLeft n q.1) q.2 j + diagonal (fun _ => -β (linearMapCompLeft n q.1)) q.2 j
  have mv : ∀ w, N *ᵥ w = 0 ↔ ∀ t ∈ {t | t ∈ a ∧ submoduleInProof_32 R t}, ad L ℂ (linearMapCompLeft n t) *ᵥ w = β (linearMapCompLeft n t) • w := fun w =>
    ⟨fun o t v => (e t w).1 (funext fun i => by exact congrFun o (⟨t, v⟩, i)),
      fun o => funext fun q => by exact congrFun ((e _ w).2 (o _ q.1.2)) q.2⟩
  have n1 : subringInProof_5 (F^[3] R) N := fun q j => by
    refine subringMono (subringCard_3 (R := F^[2] R) (subringMono (mulBoundInProof _ q.1.2.2 q.2 j) (up g R 1 2)) ?_ (b2Impl (sl 2).1)) (morGt_2 g (sl 2).1 4)
    rw [diagonal_apply]
    split_ifs
    · rw [← (sk _ q.1.2.1 z _).1 d (k _ q.1.2.1)]
      exact isAlgebraicInProof_13 starRingAut (constantCoeffEqAdd _ q.1.2.1 q.1.2.2)
    · exact subringCard (b2Impl (sl 2).1)
  have n2Impl : ∀ q j, N q j ∈ E := fun q j => by
    refine add_mem (eMembership_4 (fun _ => E.algebraMap_mem _) _ j) ?_
    rw [diagonal_apply]
    split_ifs
    · refine neg_mem (m _ (constantCoeffEqAdd _ q.1.2.1 q.1.2.2) fun σ => (sk _ q.1.2.1 _ _).1 (coeffReverseNe σ d) (powIdentityMatrixEq σ ?_))
      rw [mapRatCastApplySymmApplyEq]
      exact k _ q.1.2.1
    · exact zero_mem E
  have sp := ((ln (F^[3] R) (Fin n) _ N 0 E (sl 3).1 ((Fintype.card_fin n).trans_le (sl 3).2.1) n1 fun _ => subringCard (b2Impl (sl 3).1)).1
    fun q => ⟨zero_mem E, n2Impl q⟩).1 z ((mv z).2 fun t v => k t v.1)
  obtain ⟨w, finsuppStrictBound⟩ := not_forall.1 (mt Submodule.span_eq_bot.2 fun q => d (q.le sp))
  obtain ⟨⟨finsuppStrictBound, submoduleInProof_20, w2Impl⟩, w1Impl⟩ := Classical.not_imp.1 finsuppStrictBound
  have submoduleExpSym : ∀ t ∈ a, ad L ℂ (linearMapCompLeft n t) *ᵥ w = β (linearMapCompLeft n t) • w := fun t u => lin _ β w ((mv w).1 finsuppStrictBound) _ ((Submodule.span_le
    (p := ((Submodule.span ℂ (linearMapCompLeft n '' {t | t ∈ a ∧ submoduleInProof_32 R t})).restrictScalars ℚ).comap (linearMapCompLeft n))).2
    (fun t v => Submodule.subset_span ⟨t, v, rfl⟩) (a0 u))
  exact ⟨w, w1Impl, w2Impl, submoduleInProof_20, fun x u => ⟨lin _ β w submoduleExpSym x u, lin _ (-β) _ (fun t v => (powIdentityMatrixEq starRingAut ((mapRatCastApplySymmApplyEq _ t).symm ▸ submoduleExpSym t v)).trans
    (congrArg (· • star w) ((sk t v w _).1 w1Impl (submoduleExpSym t v)))) x u⟩⟩

theorem existsAevalIffSubgroup (aut : SiegelModularVarieties.F.SubfieldCountableCondition) (p : y ∈ pts L) (hcAnd : SubmoduleColIdentityCondition L) (cm : FiniteDimensionalStarCondition E) {H Q} (t : inrInl L y E H Q) :
    ∃ r A, ∃ P : IntermediateFieldMatrixSubmoduleData L y E (r := r) A ⊤, (∀ σ, TwoNegCondition_2 A (P.μ σ)) ∧ ∀ i, Q (P.e i) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := t
  obtain ⟨r, A, e, f, α, S, aevalIff_3, g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog⟩ : ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (e f : Fin r → MatrixMvPolynomialCondition n ℂ)
      (α : Fin r → MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] ℂ) (s : Set (MatrixMvPolynomialCondition n ℂ)), (TwoNegPosLieSubalgebraData A ∧ 0 < r) ∧
      (∀ i, e i ≠ 0 ∧ e i ∈ s ∧ ad L ℂ (e i) *ᵥ f i ∈ H ∧ (∀ x ∈ H, ad L ℂ x *ᵥ e i = α i x • e i) ∧
        (∀ y, (∀ x ∈ H, ad L ℂ x *ᵥ y = α i x • y) → ∃ c : ℂ, c • e i = y) ∧
        ∀ y, (∀ x ∈ H, ad L ℂ x *ᵥ y = -α i x • y) → ∃ c : ℂ, c • f i = y) ∧
      (∀ i j, ad L ℂ (ad L ℂ (e j) *ᵥ f j) *ᵥ e i = A i j • e i ∧ (i ≠ j → ad L ℂ (e i) *ᵥ f j = 0)) ∧
      (∀ x, ∀ y ∈ s, ad L ℂ x *ᵥ y ∈ s) ∧ (∀ W, Sub L W → (∀ i, e i ∈ W ∧ f i ∈ W) → s ⊆ W) ∧
      ∀ v, SubmonoidMatrixSubmoduleIdealData A v → ∃ y : MatrixMvPolynomialCondition n ℂ, y ≠ 0 ∧ ∀ x ∈ H, ad L ℂ x *ᵥ y = (∑ k, v k * α k x) • y := by
    letI := mulMemToSubmodule L ℂ; letI := la L ℂ
    have := letIInProof_2 L ℂ p
    have := Fin.pos_iff_nonempty.1 hcAnd.1
    exact yDistinct_2 (H := ⟨H, fun u v => Set.mem_of_eq_of_mem (h3 _ u _ v) (zero_mem H)⟩) h3 h4
  choose w w1Impl w2Impl submoduleInProof_20 submoduleExpSym using fun i => h5 _ _ (g1 i).1 (g1 i).2.2.2.1
  choose s hs using fun i => (g1 i).2.2.2.2.1 _ fun x u => (submoduleExpSym i x u).1
  choose c hc using fun i => (g1 i).2.2.2.2.2 _ fun x u => (submoduleExpSym i x u).2
  have s0 : ∀ i, s i ≠ 0 := fun i => left_ne_zero_of_smul (hs i ▸ w1Impl i)
  have c0 : ∀ i, c i ≠ 0 := fun i => left_ne_zero_of_smul (hc i ▸ star_ne_zero.2 (w1Impl i))
  have b1Impl : ∀ i j, ad L ℂ (w i) *ᵥ (s j)⁻¹ • f j = (s i / s j) • ad L ℂ (e i) *ᵥ f j := fun i j => by
    rw [← hs, matrixMapSmulEq, smul_mulVec, mulVec_smul, smul_smul, div_eq_mul_inv]
  have b2Impl : ∀ i, ad L ℂ (w i) *ᵥ (s i)⁻¹ • f i = ad L ℂ (e i) *ᵥ f i := fun i => by rw [b1Impl, div_self (s0 i), one_smul]
  have b3Impl : ∀ i j, ad L ℂ (ad L ℂ (e j) *ᵥ f j) *ᵥ w i = A i j • w i := fun i j => by
    rw [← hs, mulVec_smul, (g2 i j).1, smul_comm]
  have b4Impl : ∀ i, star (w i) = (c i * s i) • (s i)⁻¹ • f i := fun i => by rw [mul_smul, smul_inv_smul₀ (s0 i), hc]
  have mapDomainEqDegree := fun (σ : ℂ ≃+* ℂ) i => powIdentityMatrixEq σ (submoduleExpSym i _ (h2 σ.symm _ h1)).1
  choose μ _ hμ using fun σ i => mulEqDiagonal_2 p (coeffReverseNe σ (w1Impl i)) (mapDomainEqDegree σ i)
  have constantCoeffEqAdd : ∀ W, Sub L W → (∀ i, w i ∈ W ∧ (s i)⁻¹ • f i ∈ W) → S ⊆ W := fun W u v => subgroupInProof_2 W u fun i =>
    ⟨(W.smul_mem_iff (s0 i)).1 (hs i ▸ (v i).1), (W.smul_mem_iff (inv_ne_zero (s0 i))).1 (v i).2⟩
  refine ⟨r, A, ⟨w, fun i => (s i)⁻¹ • f i, fun i => c i * s i, μ, aevalIff_3, fun i => ⟨w1Impl i, fun k => ⟨w2Impl i k, ?_⟩, b4Impl i⟩,
    fun i j => ⟨(congrArg (ad L ℂ · *ᵥ _) (b2Impl j)).trans (b3Impl i j), fun d => (b1Impl i j).trans (smul_eq_zero_of_right _ ((g2 i j).2 d))⟩,
    fun σ i => hμ σ i ▸ mapDomainEqDegree σ i, fun σ i j => h3 _ (h2 σ _ ((b2Impl i).symm ▸ (g1 i).2.2.1 :)) _ ((b2Impl j).symm ▸ (g1 j).2.2.1 :),
    ⟨⟨fun _ _ _ _ => submoduleIff_3.2 fun _ => trivial, fun _ _ => submoduleIff_3.2 fun _ => trivial⟩, fun W u => ?_⟩,
    fun W u v σ i j => ?_⟩, fun σ v k => ?_, submoduleInProof_20⟩
  · have st : ∀ k, star (w i) k ∈ E := fun k => (cm.2.2 starRingAut _ (w2Impl i k)).1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (w1Impl i)
    have := div_mem (eMembership_5 (L := L) (eMembership_5 (L := L) (w2Impl i) st) (w2Impl i) j) (add_mem (w2Impl i j) (w2Impl i j))
    rw [b4Impl, mulVec_smul, b2Impl, matrixMapSmulEq, smul_mulVec, b3Impl, aevalIff_3.1.two, two_smul, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      mul_div_cancel_right₀ _ (add_self_eq_zero.not.2 hj)] at this
    have := div_mem (st k) this
    rwa [b4Impl, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ (mul_ne_zero (c0 i) (s0 i))] at this
  · let V := Submodule.span ℂ {z | ∃ σ : ℂ ≃+* ℂ, ∃ x ∈ S, z = σ ∘ x}
    have le : V ≤ W := Submodule.span_le.2 fun _ ⟨σ, x, m, q⟩ => q ▸ constantCoeffEqAdd ⟨⟨⟨{x | ∀ σ : ℂ ≃+* ℂ, σ ∘ x ∈ W}, fun a b σ =>
      Set.mem_of_eq_of_mem (funext fun _ => map_add σ _ _) (add_mem (a σ) (b σ))⟩, fun σ => Set.mem_of_eq_of_mem
      (funext fun _ => map_zero σ) W.zero_mem⟩, fun c x a σ => powIdentity_23 σ c x ▸ W.smul_mem _ (a σ)⟩
      (fun x a z b σ => Set.mem_of_eq_of_mem (mulVecDotProductEq_9 σ x z) (u.1 _ (a σ) _ (b σ))) (fun i => ⟨fun σ => u.2 σ i,
        (Submodule.smul_mem_iff _ (mul_ne_zero (c0 i) (s0 i))).1 (b4Impl i ▸ fun σ => u.2 (starRingAut.trans σ) i)⟩) m σ
    have := cm.1
    obtain ⟨t, t0, t1⟩ := xEqAlgebraMap aut (w1Impl ⟨0, aevalIff_3.2⟩) (w2Impl _) (W := V) fun σ => by
      rw [← hs, powIdentity_23]; exact V.smul_mem _ (Submodule.subset_span ⟨σ, _, (g1 _).2.1, rfl⟩)
    refine Submodule.span_le.2 (Set.image_subset_iff.2 fun x _ => le (((hcAnd.2 ((V.restrictScalars ℚ).comap (linearMapCompLeft n))
      fun x z m => ?_).resolve_left fun q => t0 (q.le t1)).ge (Submodule.mem_top (x := x))))
    change linearMapCompLeft n (ad L ℚ x *ᵥ z) ∈ V
    rw [algebraMapMapMulVecEq]
    refine (Submodule.span_le (p := V.comap (ad L ℂ (linearMapCompLeft n x)).mulVecLin)).2 ?_ m
    rintro _ ⟨σ, v, k, rfl⟩
    exact Submodule.subset_span ⟨σ, _, continuousLinearMapInProof (linearMapCompLeft n x) v k, by rw [mulVecDotProductEq_9, mapRatCastApplySymmApplyEq]; rfl⟩
  · rw [colIdentity, ← hs j, mulVec_smul]
    exact W.smul_mem _ (constantCoeffEqAdd W u v (continuousLinearMapInProof _ _ (g1 j).2.1))
  · obtain ⟨z, z0, z1Impl⟩ := decayLog v k
    obtain ⟨m, m1, prodEqMul⟩ := mulEqDiagonal_2 p (coeffReverseNe σ z0) (powIdentityMatrixEq σ (z1Impl _ (h2 σ.symm _ h1)))
    simp only [map_sum, map_mul, map_intCast, hμ, mul_left_comm _ I, ← Finset.mul_sum, mul_right_inj' I_ne_zero] at prodEqMul
    exact (show v ⬝ᵥ μ σ = m by exact_mod_cast prodEqMul) ▸ m1

theorem ptsCondition_3 (aut : SiegelModularVarieties.F.SubfieldCountableCondition) (g : submoduleCompletion F) (h : ∀ R, casesZero F R ≤ G R) (ln : CardCondition_2 F) (ev : ContainsSpecialLinearSubring_3 F) (tor : TorsionPointsIsOfFinAddOrder F) : PtsCondition G := fun D R s hcAnd => by
  have hPowLeG : ∀ k, k ≤ 99 → F^[k] R ≤ G R := fun k l => (up g R k 99).trans (h R)
  have sl := fun k => submoduleInProof_269 (L := D.L) ⟨s.1, s.2.1⟩ (up g R 0 k)
  obtain ⟨y, -, a, y1Impl, a2, a0, y2⟩ := tor D R Set.univ s isOpen_univ (fun _ _ _ _ _ _ => trivial)
    ⟨D.y₀, trivial, mem_connectedComponentIn D.4⟩
  have p : y ∈ pts D.L := connectedComponentIn_subset _ _ y1Impl.1
  obtain ⟨H, E, cm, sf, t⟩ := existsInrInlSubmodule g ln ev (sl 1) p a0 y1Impl.2.2 fun z => (SetLike.ext_iff.1 a2 z).symm.trans cenIff
  obtain ⟨r, M, P, m, q⟩ := existsAevalIffSubgroup aut p hcAnd cm t
  exact ⟨y, y1Impl.1, E, r, M, cm, P, m, ⟨le_trans sf (IntermediateField.adjoin.mono _ _ _ fun _ a => ⟨a.1, subringMono a.2 (hPowLeG 3 (by omega))⟩),
    fun i => ⟨submoduleInProof_660 (q i) (hPowLeG 5 (by omega)), submoduleInProof_660 (submoduleInProof_661 P (sl 5) (q i)) ((morGt_2 g (sl 5).1 40).trans (hPowLeG 6 (by omega)))⟩⟩, submoduleInProof_660 y2 (hPowLeG 1 (by omega))⟩
end PureShimuraBounds.ComplexityBounds.AutLinTheory
