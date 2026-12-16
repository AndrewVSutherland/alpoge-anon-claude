import P.SpecialClosureComplexity.AdicGaloisRepresentations.ArtinLSeries
import P.SpecialClosureComplexity.Eigenspaces.EndMemEigenspaceIff
import P.SpecialClosureComplexity.Eigenspaces.BaseSupportEquivBaseSupp

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.GaloisRepresentations.subgroupInProof
open Matrix Finset NumberField
open E (snocLast)
open SpecialClosureComplexity (adjoinFiniteDimensional wt rangeIdentity_2)
open AdicIndexBounds (subringInProof_5 valuationSubringInProof)
variable {n : ℕ} {L : LieLattice n} {e g ω : FlipCondition n ℂ} {𝔰 : adjoinFiniteDimensional n ℂ} {h x y : MatrixMvPolynomialCondition n ℂ} {S : Finset ℤ} {π : ℤ → FlipCondition n ℂ} {f f' : ℤ → ℂ}

theorem wMembership (s : subringInProof_5 L e) (a : e *ᵥ x = x) (b : e *ᵥ y = y) : e *ᵥ ad L ℂ x *ᵥ y = ad L ℂ x *ᵥ y := by
  rw [mulVec_mulVec, ← s.2.2.1 x a, ← mulVec_mulVec, b]
theorem existsLieRingLieAlgebra (s : subringInProof_5 L e) : ∃ (𝔤 : Type) (_ : LieRing 𝔤) (_ : LieAlgebra ℂ 𝔤) (_ : FiniteDimensional ℂ 𝔤) (_ : LieAlgebra.IsKilling ℂ 𝔤)
    (j : 𝔤 →ₗ[ℂ] MatrixMvPolynomialCondition n ℂ) (p : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] 𝔤), (∀ x, p (j x) = x) ∧ (∀ v, j (p v) = e *ᵥ v) ∧ ∀ x y, j ⁅x, y⁆ = ad L ℂ (j x) *ᵥ j y := by
  letI := LT.mulMemToSubmodule L ℂ
  letI := LT.la L ℂ
  obtain ⟨H, hH⟩ : ∃ H : LieSubalgebra ℂ (MatrixMvPolynomialCondition n ℂ), ∀ x, x ∈ H ↔ e *ᵥ x = x :=
    ⟨⟨LinearMap.eqLocus e.mulVecLin .id, fun a b => wMembership s a b⟩, fun _ => Iff.rfl⟩
  have m : ∀ v, e *ᵥ v ∈ H := fun v => (hH _).2 (by rw [mulVec_mulVec, s.1])
  haveI : LieAlgebra.IsSimple ℂ H := ⟨fun I => (s.2.2.2.2 ((I : LieSubmodule ℂ H H).toSubmodule.map H.toSubmodule.subtype)
      (by rintro _ ⟨y, -, rfl⟩; exact ⟨y, (hH _).1 y.2⟩) (by rintro a _ ⟨y, b, rfl⟩; exact ⟨⁅(⟨_, m a⟩ : H), y⁆, I.lie_mem b, rfl⟩)).imp
      (fun c => eq_bot_iff.2 fun y b => Subtype.ext (c.le ⟨y, b, rfl⟩)) fun c => eq_top_iff.2 fun y _ =>
        let ⟨_, b, d⟩ := c.ge ⟨y, (hH _).1 y.2⟩; Subtype.ext d ▸ b,
    fun c => s.2.2.2.1.elim fun a n => n (ext_of_mulVec_single fun i => by
      rw [zero_mulVec, ← mulVec_mulVec]
      exact congrArg Subtype.val (c.trivial ⟨_, m a⟩ ⟨_, m _⟩))⟩
  exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, H.toSubmodule.subtype, e.mulVecLin.codRestrict _ m,
    fun x => Subtype.ext ((hH _).1 x.2), fun _ => rfl, fun _ _ => rfl⟩
theorem isUnitIff_9 (s : subringInProof_5 L e) : IsUnitSubmonoidCondition L e g ↔ IsUnit g ∧ g * e = e * g ∧ ∀ x, e *ᵥ x = x → g * (ad L ℂ x * e) = ad L ℂ (g *ᵥ x) * e * g :=
  and_congr_right fun _ => and_congr_right fun c => ⟨fun a x m => by
    have := a x
    rwa [m, mul_assoc, mul_assoc, c, ← mul_assoc _ e] at this,
    fun a x => by rw [mul_assoc, a _ (by rw [mulVec_mulVec, s.1]), mul_assoc, mul_assoc, c]⟩
theorem subgroupMemAdd (c : g * e = e * g) (a : e *ᵥ x = x) : e *ᵥ g *ᵥ x = g *ᵥ x := by rw [mulVec_mulVec, ← c, ← mulVec_mulVec, a]
theorem submonoidClosureInduction_5 (s : subringInProof_5 L e) (m : g ∈ submonoidInProof_4 L e) : IsUnitSubmonoidCondition L e g := by
  induction m using Submonoid.closure_induction with
  | mem g a => exact a.1
  | one => exact ⟨isUnit_one, Commute.one_left e, fun x => by simp⟩
  | mul g g' _ _ a b =>
    rw [isUnitIff_9 s] at a b ⊢
    exact ⟨a.1.mul b.1, Commute.mul_left a.2.1 b.2.1, fun x m => by
      rw [mul_assoc, b.2.2 x m, ← mul_assoc, a.2.2 _ (subgroupMemAdd b.2.1 m), mulVec_mulVec, mul_assoc]⟩
theorem mulVecMulVecEq (s : subringInProof_5 L e) (c : IsUnitSubmonoidCondition L e g) (a : e *ᵥ x = x) (b : e *ᵥ y = y) : g *ᵥ ad L ℂ x *ᵥ y = ad L ℂ (g *ᵥ x) *ᵥ g *ᵥ y := by
  simpa only [← mulVec_mulVec, a, b] using congrArg (· *ᵥ y) (c.2.2 x)

variable (L e h S π) in
structure IsSymmSubCondition : Prop where
  mem : e *ᵥ h = h
  sum : ∑ k ∈ S, π k = e
  mulEqDiagonal_2 : ∀ k ∈ S, ad L ℂ h * π k = (k : ℂ) • π k ∧ π k * e = π k ∧ e * π k = π k ∧ ∀ l ∈ S, k ≠ l → π k * π l = 0
variable (S π f) in
def matrixDep_2 : FlipCondition n ℂ := ∑ k ∈ S, f k • π k
theorem isPrimitiveRootIdentity (wf : ArithmeticBoundConditionCondition) (d : (isKillingDistinct L ℂ).det ≠ 0) (s : subringInProof_5 L e) (c : TwoNegPosLieSubalgebraData L e 𝔰) (w : ω ∈ rangeFilter L e 𝔰) : ∃ (m : ℕ) (ζ : ℂ) (h : _) (S : _) (π : _),
    0 < m ∧ IsPrimitiveRoot ζ m ∧ IsSymmSubCondition L e h S π ∧ ∀ b ∈ 𝔰, matrixDep_2 S π (ζ ^ ·) *ᵥ b = ω *ᵥ b := by
  obtain ⟨𝔤, _, _, _, _, j, p, p1, p2, p3Impl⟩ := existsLieRingLieAlgebra s
  have argInProof : ∀ x, e *ᵥ j x = j x := fun x => by rw [← p2, p1]
  have inj : Function.Injective j := Function.LeftInverse.injective p1
  obtain ⟨ρ, hρ⟩ : ∃ ρ : FlipCondition n ℂ → Module.End ℂ 𝔤, ∀ g, g * e = e * g → ∀ x, j (ρ g x) = g *ᵥ j x :=
    ⟨fun g => p ∘ₗ g.mulVecLin ∘ₗ j, fun g c x => (p2 _).trans (subgroupMemAdd c (argInProof x))⟩
  have powIdentity_6 : ∀ g, g * e = e * g → IsUnit g → IsUnit (ρ g) := fun g c u => (LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot.2
    fun x y a => inj (mulVec_injective_iff_isUnit.2 u ((hρ g c x).symm.trans ((congrArg j a).trans (hρ g c y)))))
  have comapIffValuation : ∀ g ∈ submonoidInProof_4 L e, ρ g ∈ submonoidEnd_2 𝔤 := fun g m => by
    induction m using Submonoid.closure_induction with
    | mem g a =>
      refine detNePow (fun x => LinearMap.ext fun y => inj ?_) (powIdentity_6 g a.1.2.1 a.1.1) fun z b => a.2 z (Subgroup.closure_mono (fun μ t => ?_) b)
      · change j (ρ g ⁅x, y⁆) = j ⁅ρ g x, ρ g y⁆
        simp only [hρ g a.1.2.1, p3Impl, mulVecMulVecEq s a.1 (argInProof x) (argInProof y)]
      · obtain ⟨x, x1, x2Impl⟩ := Module.End.HasEigenvalue.exists_hasEigenvector t
        refine fun u => x2Impl (inj (mulVec_injective_iff_isUnit.2 u ?_))
        rw [map_zero, mulVec_zero, sub_mulVec, ← hρ g a.1.2.1, Module.End.mem_eigenspace_iff.1 x1, map_smul, Algebra.algebraMap_eq_smul_one,
          smul_mulVec, one_mulVec, sub_self]
    | one => exact Set.mem_of_eq_of_mem (LinearMap.ext fun x => inj ((hρ 1 (Commute.one_left e) x).trans (one_mulVec _))) (one_mem _)
    | mul g g' u v a b =>
      refine Set.mem_of_eq_of_mem (LinearMap.ext fun x => inj ?_) (mul_mem a b)
      rw [Module.End.mul_apply, hρ _ (submonoidClosureInduction_5 s u).2.1, hρ _ (submonoidClosureInduction_5 s v).2.1, hρ _ (submonoidClosureInduction_5 s (mul_mem u v)).2.1, mulVec_mulVec]
  have a := submonoidClosureInduction_5 s w.1
  obtain ⟨N, inlInr_2, hN⟩ : ∃ N, 0 < N ∧ ∀ b ∈ 𝔰, ω ^ N *ᵥ b = b := by
    obtain ⟨t, -, -, t1⟩ := ((wf n).choose_spec L e 𝔰 d s c).1
    choose F hcoordEach NumberFieldLamCondition using fun i : ℕ => t1 (ω ^ i) ⟨pow_mem w.1 i, by
      induction i with
      | zero => simp
      | succ i k => rw [pow_succ, mulVecLin_mul, Submodule.map_comp, w.2, k]⟩
    obtain ⟨i, k, l, q⟩ := t.finite_toSet.exists_lt_map_eq_of_forall_mem hcoordEach
    refine ⟨k - i, Nat.sub_pos_of_lt l, fun b m => mulVec_injective_iff_isUnit.2 (a.1.pow i) ?_⟩
    rw [mulVec_mulVec, pow_mul_pow_sub _ l.le, NumberFieldLamCondition k b m, NumberFieldLamCondition i b m, q]
  obtain ⟨m, ζ, x, S, π, m0, z, t1, t2, t3Impl⟩ := sumIdentity_78 (comapIffValuation ω w.1) (powIdentity_6 ω a.2.1 a.1)
  obtain ⟨R, hR⟩ : ∃ R : Module.End ℂ 𝔤 →ₗ[ℂ] FlipCondition n ℂ, ∀ A v, R A *ᵥ v = j (A (p v)) :=
    ⟨LinearMap.toMatrix'.toLinearMap ∘ₗ LinearMap.llcomp ℂ _ _ _ j ∘ₗ LinearMap.lcomp ℂ _ p, fun A v => LinearMap.toMatrix'_mulVec _ v⟩
  refine ⟨m, ζ, j x, S, fun k => R (π k), m0, z, ⟨argInProof x, ext_of_mulVec_single fun i => by rw [← map_sum, t1, hR]; exact p2 _, fun k _ =>
    ⟨ext_of_mulVec_single fun i => ?_, ext_of_mulVec_single fun i => ?_, ext_of_mulVec_single fun i => ?_,
      fun l _ q => ext_of_mulVec_single fun i => ?_⟩⟩, fun b m => ?_⟩
  · rw [← map_smul, ← (t2 k).1, ← mulVec_mulVec, hR, hR, ← p3Impl]; rfl
  · rw [← mulVec_mulVec, hR, hR, ← p2, p1]
  · rw [← mulVec_mulVec, hR, argInProof]
  · rw [← mulVec_mulVec, hR, hR, p1, ← Module.End.mul_apply, (t2 k).2 l q, zero_mulVec]; exact map_zero j
  · have q : j (p b) = b := (p2 b).trans ((c.1 b).1 m).1
    have : ∀ i : ℕ, j ((ρ ω ^ i) (p b)) = ω ^ i *ᵥ b := fun i => by
      induction i with
      | zero => simpa using q
      | succ i k => rw [pow_succ', pow_succ', Module.End.mul_apply, hρ _ a.2.1, k, mulVec_mulVec]
    simp only [matrixDep_2, ← map_smul, ← map_sum]
    rw [hR, t3Impl _ N inlInr_2 (inj (by rw [this, hN b m, q])), hρ _ a.2.1, q]

namespace IsSymmSubCondition
variable (t : IsSymmSubCondition L e h S π)
include t
theorem valuationLtOne_3 {k : ℤ} (m : k ∈ S) (x : MatrixMvPolynomialCondition n ℂ) : e *ᵥ π k *ᵥ x = π k *ᵥ x ∧ ad L ℂ h *ᵥ π k *ᵥ x = (k : ℂ) • π k *ᵥ x := by
  rw [mulVec_mulVec, mulVec_mulVec, (t.mulEqDiagonal_2 k m).1, (t.mulEqDiagonal_2 k m).2.2.1, smul_mulVec]; exact ⟨rfl, rfl⟩
theorem valGt {k : ℤ} (m : k ∈ S) (f : ℤ → ℂ) : π k * matrixDep_2 S π f = f k • π k := by
  conv_rhs => rw [← (t.mulEqDiagonal_2 k m).2.1, ← t.sum, mul_sum, smul_sum]
  rw [matrixDep_2, mul_sum]
  refine sum_congr rfl fun l a => (mul_smul_comm _ _ _).trans ((eq_or_ne k l).elim (fun e => by rw [e]) fun d => ?_)
  rw [(t.mulEqDiagonal_2 k m).2.2.2 l a d, smul_zero, smul_zero]
theorem mul (f f' : ℤ → ℂ) : matrixDep_2 S π f * matrixDep_2 S π f' = matrixDep_2 S π (f * f') :=
  (sum_mul _ _ _).trans (sum_congr rfl fun k m => by rw [smul_mul_assoc, t.valGt m, smul_smul]; rfl)
theorem coeffEqSupport (c : ℂ) : matrixDep_2 S π (fun _ => c) = c • e := by rw [← t.sum, smul_sum, matrixDep_2]
theorem ackMembership : matrixDep_2 S π 1 = e := (t.coeffEqSupport 1).trans (one_smul _ _)
theorem toSubmoduleInProof_2 (f : ℤ → ℂ) : matrixDep_2 S π f * e = matrixDep_2 S π f ∧ e * matrixDep_2 S π f = matrixDep_2 S π f := by rw [← t.ackMembership, t.mul, t.mul, mul_one, one_mul]; exact ⟨rfl, rfl⟩
theorem matrixInProof_44 (f : ℤ → ℂ) {j : ℤ} (a : e *ᵥ x = x) (b : ad L ℂ h *ᵥ x = (j : ℂ) • x) : matrixDep_2 S π f *ᵥ x = f j • x := by
  conv_rhs => rw [← a, ← t.sum, sum_mulVec, smul_sum]
  rw [matrixDep_2, sum_mulVec]
  refine sum_congr rfl fun k m => (smul_mulVec _ _ _).trans ((eq_or_ne k j).elim (fun e => by rw [e]) fun d => ?_)
  have := congrArg (· *ᵥ x) (t.valGt m Int.cast)
  rw [show matrixDep_2 S π Int.cast = ad L ℂ h * e by rw [← t.sum, mul_sum]; exact sum_congr rfl fun l a => (t.mulEqDiagonal_2 l a).1.symm] at this
  simp only [← mulVec_mulVec, a, b, mulVec_smul, smul_mulVec] at this
  rw [(smul_eq_zero.1 ((sub_smul _ _ _).trans (sub_eq_zero.2 this))).resolve_left (sub_ne_zero.2 (Int.cast_injective.ne d.symm)),
    smul_zero, smul_zero]
theorem matrixGtEval (s : subringInProof_5 L e) (f f' : ℤ → ℂ) (c c' : ℂ) (a : ∀ k, f k * f' k = 1) (b : c * c' = 1) :
    (matrixDep_2 S π f + c • (1 - e)) * (matrixDep_2 S π f' + c' • (1 - e)) = 1 := by
  rw [add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_smul_comm, mul_sub, sub_mul, mul_sub, sub_mul _ e e, s.1, b, t.mul,
    show f * f' = 1 from funext a, t.ackMembership, (t.toSubmoduleInProof_2 _).1, (t.toSubmoduleInProof_2 _).2]
  simp
theorem withLpEqStar (s : subringInProof_5 L e) {u : ℂ} (u0 : u ≠ 0) (u1 : ‖u‖ ≠ 1) : ∃ g ∈ submonoidInProof_4 L e, g * e = matrixDep_2 S π (u ^ ·) := by
  have z : (1 - e) * e = 0 ∧ e * (1 - e) = 0 := by simp [mul_sub, sub_mul, s.1]
  have g1 : (matrixDep_2 S π (u ^ ·) + (1 : ℂ) • (1 - e)) * e = matrixDep_2 S π (u ^ ·) := by rw [one_smul, add_mul, z.1, add_zero, (t.toSubmoduleInProof_2 _).1]
  refine ⟨_, Submonoid.subset_closure ⟨⟨.of_mul_eq_one _ (t.matrixGtEval s _ _ 1 1 (fun k => mul_inv_cancel₀ (zpow_ne_zero k u0)) (one_mul 1)),
    by rw [g1, one_smul, mul_add, z.2, add_zero, (t.toSubmoduleInProof_2 _).2], fun x => ext_of_mulVec_single fun i => ?_⟩, fun a b o => ?_⟩, g1⟩
  · rw [mul_assoc, mul_assoc, g1, mulVec_mulVec, g1, ← s.1, ← mul_assoc (ad _ _ _), s.1, s.2.2.1 _ (by rw [mulVec_mulVec, s.1]), mul_assoc,
      ← mul_assoc, g1, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← t.sum]
    conv_rhs => rw [matrixDep_2]
    simp only [sum_mulVec, PureShimura.L.sumIdentity_2, mulVec_sum, smul_mulVec, PureShimura.L.matrixMapSmulEq, mulVec_smul, smul_sum, smul_smul]
    refine sum_congr rfl fun k p => sum_congr rfl fun l q => (t.matrixInProof_44 _ (j := k + l) (wMembership s (t.valuationLtOne_3 (by assumption) _).1 (t.valuationLtOne_3 (by assumption) _).1) ?_).trans ?_
    · rw [PureShimura.L.arithmeticEqMvPolynomial, (t.valuationLtOne_3 p _).2, (t.valuationLtOne_3 q _).2, PureShimura.L.matrixMapSmulEq, smul_mulVec, mulVec_smul, ← add_smul]
      push_cast; congr 1; ring
    · congr 1; rw [zpow_add₀ u0]; try ring
  · obtain ⟨k, rfl⟩ := (Subgroup.closure_le (Subgroup.zpowers (Units.mk0 u u0))).2 (fun μ m => by_contra fun c => by
      have k : ∀ k : ℤ, μ.1 - u ^ k ≠ 0 := fun k e => c ⟨k, Units.ext ((Units.val_zpow_eq_zpow_val _ _).trans (sub_eq_zero.1 e).symm)⟩
      refine m (Set.mem_of_eq_of_mem (s := {A | IsUnit A}) ?_ (.of_mul_eq_one _ (t.matrixGtEval s _ _ _ _ (fun j => mul_inv_cancel₀ (k j))
        (mul_inv_cancel₀ (k 0)))))
      simp only [matrixDep_2, sub_smul, sum_sub_distrib, ← smul_sum, t.sum, Algebra.algebraMap_eq_smul_one, _root_.zpow_zero]
      module) b
    have := ((Units.coeHom ℂ).isOfFinOrder o).norm_eq_one
    rw [map_zpow, norm_zpow] at this
    rw [(zpow_eq_one_iff_right₀ (norm_nonneg u) u1).1 this]
    rfl
theorem mapsToIdentity {ζ : ℂ} {m : ℕ} (m0 : 0 < m) (z : IsPrimitiveRoot ζ m) (c : ∀ b ∈ 𝔰, e *ᵥ b = b ∧ matrixDep_2 S π (ζ ^ ·) *ᵥ b ∈ 𝔰) (f : ℤ → ℂ) :
    ∀ b ∈ 𝔰, matrixDep_2 S π (fun k => f (k % m)) *ᵥ b ∈ 𝔰 := by
  have k : ∀ q : Polynomial ℂ, ∀ b ∈ 𝔰, matrixDep_2 S π (fun k => q.eval (ζ ^ k)) *ᵥ b ∈ 𝔰 := fun q => by
    induction q using Polynomial.induction_on with
    | C a => exact fun b m => by simpa [t.coeffEqSupport, smul_mulVec, (c b m).1] using 𝔰.smul_mem a m
    | add p q u v => exact fun b m => by simpa only [matrixDep_2, Polynomial.eval_add, add_smul, sum_add_distrib, add_mulVec] using add_mem (u b m) (v b m)
    | monomial i a u =>
      intro b m
      have := u _ (c b m).2
      rw [mulVec_mulVec, t.mul] at this
      simp only [pow_succ, ← mul_assoc, Polynomial.eval_mul_X]
      exact this
  have m1 : (0 : ℤ) < m := Int.natCast_pos.2 m0
  convert k (Lagrange.interpolate (range m) (ζ ^ ·) fun i => f i) with b _ j
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg j m1.ne')
  have : ζ ^ j = ζ ^ i := by
    rw [← Int.emod_add_mul_ediv j m, zpow_add₀ (z.ne_zero m0.ne'), _root_.zpow_mul, _root_.zpow_natCast, z.pow_eq_one, _root_.one_zpow, mul_one, hi, _root_.zpow_natCast]
  rw [this, hi, Lagrange.eval_interpolate_at_node _ z.injOn_pow (mem_range.2 (Int.ofNat_lt.1 (hi ▸ Int.emod_lt_of_pos j m1)))]
theorem mvPolynomialEqAeval_2 (F : snocLast) [FiniteDimensional ℚ F] (he : ∀ i j, e i j ∈ F) (hf : ∀ k, f k ∈ F) : ∃ (F' : snocLast) (h' : _) (π' : _), FiniteDimensional ℚ F' ∧
    F ≤ F' ∧ IsSymmSubCondition L e h' S π' ∧ (∀ k ∈ S, ∀ i j, π' k i j ∈ F') ∧
      ∀ x y, (∀ i, x i ∈ F ∧ y i ∈ F) → matrixDep_2 S π f *ᵥ x = y → matrixDep_2 S π' f *ᵥ x = y := by
  obtain ⟨F', ψ, A, a1, a2, a3, a4Impl, ackBound_2⟩ := spec F ((Set.finite_range h).union (Set.finite_range fun p : S × _ × _ => π p.1 p.2.1 p.2.2))
  have hπ := fun k m i j => a4Impl _ (.inr ⟨(⟨k, m⟩, i, j), rfl⟩)
  have hh := fun i => (a4Impl _ (.inl ⟨i, rfl⟩)).1
  have mv : ∀ (M : FlipCondition n ℂ) (v : MatrixMvPolynomialCondition n ℂ), (∀ i j, M i j ∈ A) → (∀ i, v i ∈ A) → M.map ψ *ᵥ ψ ∘ v = ψ ∘ (M *ᵥ v) := fun M v p q =>
    funext fun i => ((map_sum ψ (fun j => M i j * v j) univ).trans (sum_congr rfl fun j _ => ackBound_2 _ (p i j) _ (q j))).symm
  have mm : ∀ M N : FlipCondition n ℂ, (∀ i j, M i j ∈ A) → (∀ i j, N i j ∈ A) → M.map ψ * N.map ψ = (M * N).map ψ := fun M N p q =>
    Matrix.ext fun i j => congrFun (mv M (N · j) p (q · j)) i
  have smImpl : ∀ c ∈ F, ∀ k ∈ S, c • (π k).map ψ = (c • π k).map ψ := fun c p k m =>
    Matrix.ext fun i j => ((ackBound_2 _ (a3 c p).1 _ (hπ k m i j).1).trans (by rw [(a3 c p).2]; rfl)).symm
  have eeImpl : e.map ψ = e := Matrix.ext fun i j => (a3 _ (he i j)).2
  have eA := fun i j => (a3 _ (he i j)).1
  have decreasingByInProof : ad L ℂ (ψ ∘ h) = (ad L ℂ h).map ψ := Matrix.ext fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, ← zsmul_eq_mul', map_zsmul, Function.comp_apply]
  refine ⟨F', ψ ∘ h, fun k => (π k).map ψ, a1, a2, ⟨by rw [← eeImpl, mv _ _ eA hh, t.mem], by rw [← eeImpl, ← t.sum]; exact (map_sum ψ.mapMatrix _ _).symm,
    fun k m => ⟨?_, by rw [← eeImpl, mm _ _ (hπ k m · · |>.1) eA, (t.mulEqDiagonal_2 k m).2.1], by rw [← eeImpl, mm _ _ eA (hπ k m · · |>.1), (t.mulEqDiagonal_2 k m).2.2.1],
      fun l a d => by rw [mm _ _ (hπ k m · · |>.1) (hπ l a · · |>.1), (t.mulEqDiagonal_2 k m).2.2.2 l a d]; exact map_zero ψ.mapMatrix⟩⟩,
    fun k m i j => (hπ k m i j).2, fun x y p q => ?_⟩
  · rw [decreasingByInProof, mm _ _ (fun i j => ?_) (hπ k m · · |>.1), (t.mulEqDiagonal_2 k m).1, smImpl _ (intCast_mem F k) k m]
    rw [ad, Matrix.sum_apply]
    exact sum_mem fun a _ => mul_mem (hh a) (intCast_mem A _)
  · have := mv (matrixDep_2 S π f) x (fun i j => by
      rw [matrixDep_2, Matrix.sum_apply]
      exact sum_mem fun k m => mul_mem (a3 _ (hf k)).1 (hπ k m i j).1) fun i => (a3 _ (p i).1).1
    rwa [q, show ψ ∘ x = x from funext fun i => (a3 _ (p i).1).2, show ψ ∘ y = y from funext fun i => (a3 _ (p i).2).2,
      show (matrixDep_2 S π f).map ψ = _ from (map_sum ψ.mapMatrix _ _).trans (sum_congr rfl fun k m => (smImpl _ (hf k) k m).symm)] at this
end IsSymmSubCondition

theorem mapDomainEqDegree (wf : ArithmeticBoundConditionCondition) : submoduleInProof_47 := fun n => ⟨0, fun L e 𝔰 d s c ω w => by
  obtain ⟨m, ζ, h, S, π, m0, z, t, k⟩ := isPrimitiveRootIdentity wf d s c w
  have q : ∀ k ∈ S, ∀ b, π k *ᵥ b ∈ wt L h k := fun k m b => Module.End.mem_eigenspace_iff.2 (t.valuationLtOne_3 m b).2
  refine ⟨m, ζ, h, m0, z.pow_eq_one, t.mem, fun b => ?_, fun g a b p => ?_⟩
  · rw [← t.sum, sum_mulVec]
    exact sum_mem fun k m => Submodule.mem_iSup_of_mem k (q k m b)
  · rw [← k b p, matrixDep_2, sum_mulVec]
    conv_lhs => rw [← ((c.1 b).1 p).1, ← t.sum, sum_mulVec, mulVec_sum]
    exact sum_congr rfl fun k m => (a k _ (q k m b) (t.valuationLtOne_3 m b).1).trans (smul_mulVec _ _ _).symm⟩

theorem powIdentity_1020 {u : ℂ} (h : u ≠ 0) (a b : ℤ) : u ^ (a - b) = u ^ a * (u ^ b)⁻¹ := zpow_sub₀ h a b
theorem haveIIntermediateField (wf : ArithmeticBoundConditionCondition) (ch : SubmoduleFiniteDimensionalCondition) (matrixValuationSubring : NumberFieldMatrixCondition) (pd : PrimeNumberFieldCondition) : RangeFilterFiniteDimensional := fun n => ⟨0, fun L e 𝔰 d s c ω w K r _ tendstoGtAtTop eK hOfRealRatCastIdentity => by
  obtain ⟨m, ζ, h, S, π, m0, z, t, k⟩ := isPrimitiveRootIdentity wf d s c w
  have sp := ((wf n).choose_spec L e 𝔰 d s c).2.2
  have mvPolynomialSubring := fun b m => ((c.1 b).1 m).1
  haveI := IntermediateField.adjoin.finiteDimensional (K := ℚ) (IsIntegral.of_pow m0 (z.pow_eq_one ▸ isIntegral_one))
  have z1Impl := (le_sup_right : _ ≤ K ⊔ _) (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  obtain ⟨F, h, π, _, le, t, endRatFunc, k'⟩ := t.mvPolynomialEqAeval_2 (f := (ζ ^ ·)) _ (fun i j => (le_sup_left : K ≤ _) (eK i j)) fun k => zpow_mem z1Impl k
  replace k : ∀ b ∈ 𝔰, matrixDep_2 S π (ζ ^ ·) *ᵥ b = ω *ᵥ b := sp.trans (Submodule.span_le (p := LinearMap.eqLocus (mulVecLin _) ω.mulVecLin).2
    fun ν a => k' _ _ (fun i => ⟨(le_sup_left : K ≤ _) (hOfRealRatCastIdentity ν a i), (le_sup_left : K ≤ _) (hOfRealRatCastIdentity (ω *ᵥ ν) ⟨w.2.le ⟨ν, a.1, rfl⟩, by
      obtain ⟨⟨U, rfl⟩, -, q⟩ := (isUnitIff_9 s).1 (submonoidClosureInduction_5 s w.1)
      rw [← U.mul_inv_eq_iff_eq_mul.2 (q ν (mvPolynomialSubring ν a.1)), spectrum.units_conjugate]
      exact a.2⟩ i)⟩) (k ν a.1))
  haveI : NumberField F := ⟨⟩
  obtain ⟨l, v, -, l1, -, l2Impl, -⟩ := ch.choose_spec (matrixInProof_61 F) 1 (r * (discr F).natAbs) ∅ ⟨F, inferInstance, le_rfl⟩ (by simp)
    (Nat.mul_pos tendstoGtAtTop (Int.natAbs_pos.2 (discr_ne_zero F))) fun q O σ a b => (matrixValuationSubring F).2 q O σ a fun x => b (x.mul_left r)
  haveI := Fact.mk v.hp.1
  obtain ⟨v, -, p⟩ := pd l v F
  obtain ⟨p1, p2⟩ := p (by simpa using l2Impl) fun x => l1 ((Int.natCast_dvd.1 x).mul_left r)
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (l : ℂ) m0
  obtain ⟨τ, hOneBound_28, bsInProof⟩ := p2 m u ζ (le z1Impl) m0 hu z.pow_eq_one
  have u0 : u ≠ 0 := ne_zero_pow m0.ne' (hu ▸ Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  obtain ⟨g, g1, g2⟩ := t.withLpEqStar s u0 fun a => (Fact.out : l.Prime).ne_one (by
    have := congrArg norm hu
    rw [norm_pow, a, one_pow, Complex.norm_natCast] at this
    exact_mod_cast this.symm)
  have ga := submonoidClosureInduction_5 s g1
  replace g2 : ∀ b ∈ 𝔰, g *ᵥ b = matrixDep_2 S π (u ^ ·) *ᵥ b := fun b m => by rw [← g2, ← mulVec_mulVec, mvPolynomialSubring b m]
  have pr := t.mapsToIdentity m0 z fun b m => ⟨mvPolynomialSubring b m, k b m ▸ w.2.le ⟨b, m, rfl⟩⟩
  have en : ∀ (f : ℤ → ℂ) ν i, (matrixDep_2 S π f *ᵥ ν) i = ∑ k ∈ S, f k * (π k *ᵥ ν) i := fun f ν i => by
    simp only [matrixDep_2, sum_mulVec, smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have iooCarrier : ∀ ν : MatrixMvPolynomialCondition n ℂ, (∀ i, ν i ∈ K) → ∀ k ∈ S, ∀ i, (π k *ᵥ ν) i ∈ F := fun ν a k m i =>
    sum_mem (t := univ) fun j _ => mul_mem (endRatFunc k m i j) ((le_sup_left.trans le) (a j))
  obtain ⟨B, hB⟩ : ∃ B, B = matrixDep_2 S π fun k => (u ^ (k % m))⁻¹ := ⟨_, rfl⟩
  have B1Impl : ∀ b ∈ 𝔰, B *ᵥ b ∈ 𝔰 := hB ▸ pr fun k => (u ^ k)⁻¹
  obtain ⟨α, hα⟩ : ∃ α : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] Module.End ℂ (MatrixMvPolynomialCondition n ℂ), ∀ ν, α ν = toLinAlgEquiv' (ad L ℂ (B *ᵥ ν) * e) :=
    ⟨toLin'.toLinearMap ∘ₗ LinearMap.mulRight ℂ e ∘ₗ PureShimura.L.matrixInProof_14 L ℂ ∘ₗ B.mulVecLin, fun _ => rfl⟩
  obtain ⟨ν, hNeInProof_2, hLeAddLeftIdentity⟩ := idealMemAdjoin (𝔰.toAddSubmonoid ⊓ .pi .univ fun _ => K.toSubfield.toAddSubmonoid) α fun a p =>
    ⟨by rw [hα, minpoly.algEquiv_eq]; exact c.2 _ (B1Impl a p.1), fun b q => by
      have a1 : Commute _ e := s.2.2.1 _ (mvPolynomialSubring _ (B1Impl a p.1))
      have b1Impl : Commute _ e := s.2.2.1 _ (mvPolynomialSubring _ (B1Impl b q.1))
      have : Commute (ad L ℂ (B *ᵥ b)) (ad L ℂ (B *ᵥ a)) := sub_eq_zero.1 (by
        rw [← PureShimura.L.mulIdentity_3, ((c.1 _).1 (B1Impl a p.1)).2 _ (B1Impl b q.1), PureShimura.L.valueEqZero])
      rw [hα, hα]
      exact ((this.mul_right b1Impl).mul_left (a1.symm.mul_right (.refl e))).map _⟩
  simp only [hα, toLinAlgEquiv'_apply, ← mulVec_mulVec] at hLeAddLeftIdentity
  have : ∀ i, (g *ᵥ B *ᵥ ν) i ∈ F := fun i => by
    rw [g2 _ (B1Impl ν hNeInProof_2.1), mulVec_mulVec, hB, t.mul, en]
    refine sum_mem fun j a => mul_mem ?_ (iooCarrier ν (hNeInProof_2.2 · trivial) j a i)
    rw [Pi.mul_apply, ← powIdentity_1020 u0, Int.emod_def, sub_sub_cancel, _root_.zpow_mul, _root_.zpow_natCast, hu]
    exact zpow_mem (natCast_mem F l) _
  choose a ha using fun i => p1 _ (this i)
  replace ha : v.κ ∘ a = g *ᵥ B *ᵥ ν := funext ha
  refine ⟨l, _, v, τ, a, 𝔰.map g.mulVecLin, fun x => l1 (x.mul_right _), fun x y => p1 x ((le_sup_left.trans le) y), hOneBound_28,
    ⟨_, B1Impl ν hNeInProof_2.1, ha.symm⟩, fun b b1Impl b2Impl => ?_, g, g1, rfl, fun μ q => funext fun i => ?_⟩
  · obtain ⟨b, rfl⟩ := mulVec_surjective_iff_isUnit.2 ga.1 b
    have inj := mulVec_injective_iff_isUnit.2 ga.1
    replace b1Impl : e *ᵥ b = b := inj (by rw [mulVec_mulVec, ga.2.1, ← mulVec_mulVec, b1Impl])
    rw [ha, ← mulVecMulVecEq s ga (mvPolynomialSubring _ (B1Impl ν hNeInProof_2.1)) b1Impl, ← mulVec_zero g] at b2Impl
    refine ⟨b, (c.1 b).2 ⟨b1Impl, fun x y => ?_⟩, rfl⟩
    have := hLeAddLeftIdentity b (by rw [b1Impl, inj b2Impl]) _ (Submodule.span_mono (fun μ q => by exact ⟨q.1, fun i _ => hOfRealRatCastIdentity μ q i⟩) (sp (pr (u ^ ·) x y)))
    rwa [b1Impl, mulVec_mulVec, hB, t.mul, show _ * _ = (1 : ℤ → ℂ) from funext fun j => inv_mul_cancel₀ (zpow_ne_zero _ u0), t.ackMembership, mvPolynomialSubring x y] at this
  · rw [Function.comp_apply, g2 μ q.1, g2 (ω *ᵥ μ) (w.2.le ⟨μ, q.1, rfl⟩), ← k μ q.1, mulVec_mulVec, t.mul, en, en, map_sum]
    refine sum_congr rfl fun j a => ?_
    obtain ⟨y, hy⟩ := p1 _ (iooCarrier μ (hOfRealRatCastIdentity μ q) j a i)
    rw [map_mul, map_zpow₀, bsInProof, ← hy, hOneBound_28, _root_.mul_zpow, mul_comm (ζ ^ j)]
    rfl⟩
end PureShimura.GaloisRepresentations.subgroupInProof
