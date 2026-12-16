import P.PureShimuraVarieties.RootsAndWeights.ToEndLieSubmodule
import P.PureShimuraVarieties.RootsAndWeights.ExistsEqOrImpExistsEqLeft

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.R
open LieAlgebra LieModule Module
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {H 𝔥 : LieSubalgebra ℂ 𝔤} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

variable (H ι κ) in
structure SubmoduleMatrixCondition where
  w : (ι → ℤ) →+ 𝔤 →ₗ[ℂ] ℂ
  el : (ι → ℂ) →ₗ[ℂ] 𝔤
  B : Basis κ ℂ 𝔤
  ω : κ → ι → ℤ
  mulMemLinearMap : ∀ x, x ∈ H ↔ ∃ y, el y = x
  uniformPoints_31 : ∀ v y, w v (el y) = ∑ i, v i * y i
  wt : ∀ k, ∀ x ∈ H, ⁅x, B k⁆ = w (ω k) x • B k
  differentiableOnIdentity : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0
  zero : ∀ k, ω k = 0 → B k ∈ H
  inj : ∀ k k', ω k = ω k' → ω k ≠ 0 → k = k'
  evalEqDerivative_2 : ∀ i, ∃ k, ω k = Pi.single i 1
def zeroLocusGt (S : Set 𝔤) : LieSubalgebra ℂ 𝔤 where
  carrier := {z | ∀ s ∈ S, ⁅s, z⁆ = 0}
  add_mem' u v s a := by rw [lie_add, u s a, v s a, add_zero]
  zero_mem' s _ := lie_zero s
  smul_mem' c _ u s a := by rw [lie_smul, u s a, smul_zero]
  lie_mem' u v s a := by rw [leibniz_lie, u s a, v s a, zero_lie, lie_zero, add_zero]
def rangeIdentity_2 (x : 𝔤) : Submodule ℂ 𝔤 := ⨆ k : ℤ, End.eigenspace (ad ℂ 𝔤 x) k
def RangeIdentityLieSubalgebraCondition (H 𝔥 : LieSubalgebra ℂ 𝔤) : Prop :=
  ∃ x ∈ 𝔥 ⊓ H, rangeIdentity_2 x ≠ ⊤ ∧ ∃ 𝔰 : LieSubalgebra ℂ 𝔤, 𝔰 ≠ ⊥ ∧ IsKilling ℂ 𝔰 ∧ 𝔥 ≤ 𝔰.normalizer ∧ 𝔰.toSubmodule ≤ rangeIdentity_2 x
def SubalgebraInsertCondition (𝔥 : LieSubalgebra ℂ 𝔤) (N : Submodule ℂ 𝔤) : Prop := ∀ x ∈ 𝔥, ∀ z ∈ N, ⁅x, z⁆ ∈ N
def ToSubmoduleSubgroupCondition (𝔥 : LieSubalgebra ℂ 𝔤) : Prop := ∀ I ≤ 𝔥.toSubmodule, SubalgebraInsertCondition 𝔥 I → I = ⊥ ∨ 𝔥.toSubmodule ≤ I
theorem subgroupInProof_5 : SubalgebraInsertCondition 𝔥 𝔥.toSubmodule := fun _ a _ b => 𝔥.lie_mem a b
local notation "κ⟮" x ", " y "⟯" => killingForm ℂ _ x y
theorem isNonarchimedeanFactorial (x y z : 𝔤) : κ⟮⁅x, y⁆, z⟯ = κ⟮x, ⁅y, z⁆⟯ := traceForm_apply_lie_apply ..
theorem cardFactorial (x y z : 𝔤) : κ⟮⁅x, y⁆, z⟯ = -κ⟮y, ⁅x, z⁆⟯ := traceForm_apply_lie_apply' ..
theorem toSubringInProof (x y : 𝔤) : κ⟮x, y⟯ = κ⟮y, x⟯ := traceForm_comm ..
theorem residueEqZero [FiniteDimensional ℂ 𝔤] {N : Submodule ℂ 𝔤} (n : ∀ x ∈ N, (∀ y ∈ N, κ⟮x, y⟯ = 0) → x = 0) (φ : 𝔤 →ₗ[ℂ] ℂ) :
    ∃ t ∈ N, ∀ x ∈ N, κ⟮t, x⟯ = φ x := by
  obtain ⟨t, e⟩ := (((killingForm ℂ 𝔤).restrict N).toDual ⟨fun x a => Subtype.ext (n x x.2 fun y m => a ⟨y, m⟩),
    fun x a => Subtype.ext (n x x.2 fun y m => (toSubringInProof _ _).trans (a ⟨y, m⟩))⟩).surjective (φ ∘ₗ N.subtype)
  exact ⟨t, t.2, fun x m => LinearMap.congr_fun e ⟨x, m⟩⟩
theorem matrixInProof_78 [FiniteDimensional ℂ 𝔤] {N I : Submodule ℂ 𝔤} (l : I ≤ N) (n : ∀ x ∈ N, (∀ y ∈ I, κ⟮x, y⟯ = 0) → x = 0) : N ≤ I :=
  fun x m => by
  by_contra c
  obtain ⟨φ, p, q⟩ := I.exists_dual_map_eq_bot_of_notMem c inferInstance
  obtain ⟨t, a, b⟩ := residueEqZero (fun x m a => n x m fun y k => a y (l k)) φ
  exact p (by rw [← b x m, n t a fun y k => (b y (l k)).trans (q.le ⟨y, k, rfl⟩)]; simp)

namespace SubmoduleMatrixCondition
variable (R : SubmoduleMatrixCondition H ι κ) {x z e f e' : 𝔤} {u v y : ι → ℤ} {k : κ}
def ez : (ι → ℤ) →+ 𝔤 := R.el.toAddMonoidHom.comp ((Int.castAddHom ℂ).compLeft ι)
def submoduleInProof_3 (𝔥 : LieSubalgebra ℂ 𝔤) (v : ι → ℤ) (z : 𝔤) : Prop := ∀ x ∈ 𝔥 ⊓ H, ⁅x, z⁆ = R.w v x • z
structure ConstVarSaturationData (𝔥 : LieSubalgebra ℂ 𝔤) (v y : ι → ℤ) (e f : 𝔤) : Prop where
  t : IsSl2Triple (R.ez y) e f
  toSubmoduleInProof_2 : e ∈ 𝔥
  memSupportIffCoeffSum : f ∈ 𝔥
  mvPolynomialAddBound : R.submoduleInProof_3 𝔥 v e
  wf : R.submoduleInProof_3 𝔥 (-v) f
def matrixDep_2 (𝔥 : LieSubalgebra ℂ 𝔤) (v y : ι → ℤ) : Prop := ∃ e f, R.ConstVarSaturationData 𝔥 v y e f
def T (𝔥 : LieSubalgebra ℂ 𝔤) : AddSubgroup (ι → ℤ) := 𝔥.toSubmodule.toAddSubgroup.comap R.ez
theorem hMembership (y : ι → ℤ) : R.ez y ∈ H := (R.mulMemLinearMap _).2 ⟨_, rfl⟩
theorem uniformPointsDotProductEq (v y : ι → ℤ) : R.w v (R.ez y) = (v ⬝ᵥ y : ℤ) := (R.uniformPoints_31 _ _).trans (by simp [dotProduct])
theorem int (m : x ∈ H) (h : ∀ k, ∃ n : ℤ, R.w (R.ω k) x = n) : ∃ y, R.ez y = x := by
  obtain ⟨y, rfl⟩ := (R.mulMemLinearMap x).1 m
  choose k e using R.evalEqDerivative_2
  choose n a using h
  exact ⟨fun i => n (k i), congrArg R.el (funext fun i => by simpa [e, R.uniformPoints_31, Pi.single_apply] using (a (k i)).symm)⟩
theorem evalIffFilter (m : x ∈ H) (h : ∀ k, R.w (R.ω k) x = 0) : x = 0 := by
  obtain ⟨y, rfl⟩ := (R.mulMemLinearMap x).1 m
  rw [show y = 0 from funext fun i => let ⟨k, e⟩ := R.evalEqDerivative_2 i; by simpa [e, R.uniformPoints_31, Pi.single_apply] using h k, map_zero]
theorem co (m : x ∈ H) (z : 𝔤) (k : κ) : R.B.repr ⁅x, z⁆ k = R.w (R.ω k) x * R.B.repr z k :=
  LinearMap.congr_fun (R.B.ext (f₁ := R.B.coord k ∘ₗ ad ℂ 𝔤 x) (f₂ := R.w (R.ω k) x • R.B.coord k) fun j => by
    classical
    rcases eq_or_ne j k with rfl | d
    · simp [R.wt j x m]
    simp [R.wt j x m, Finsupp.single_eq_of_ne d.symm]) z
theorem lamNeZero_2 (m : x ∈ H) (n : z ∈ H) : κ⟮x, z⟯ = ∑ k, R.w (R.ω k) x * R.w (R.ω k) z := by
  classical
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℂ R.B]
  exact Finset.sum_congr rfl fun k _ => by simp [LinearMap.toMatrix_apply, R.co m, R.co n]
theorem matrixInProof_58 (x y : ι → ℤ) : κ⟮R.ez x, R.ez y⟯ = Q R.ω x y := by
  rw [R.lamNeZero_2 (R.hMembership x) (R.hMembership y)]
  simp [uniformPointsDotProductEq, Q]
theorem wbImpl (k : κ) : R.submoduleInProof_3 𝔥 (R.ω k) (R.B k) := fun x m => R.wt k x m.2
variable {R}
theorem submoduleInProof_3.submoduleEqTop (h : R.submoduleInProof_3 𝔥 v z) (d : R.B.repr z k ≠ 0) (x : 𝔤) (m : x ∈ 𝔥 ⊓ H) : R.w (R.ω k) x = R.w v x :=
  mul_right_cancel₀ d ((R.co m.2 z k).symm.trans (by simp [h x m]))
theorem submoduleInProof_3.ex (h : R.submoduleInProof_3 𝔥 v z) (d : z ≠ 0) : ∃ k, ∀ x ∈ 𝔥 ⊓ H, R.w (R.ω k) x = R.w v x := by
  by_contra c
  exact d (R.B.forall_coord_eq_zero_iff.1 fun k => by_contra fun q => c ⟨k, h.submoduleEqTop q⟩)
omit [Fintype κ] in
theorem submoduleInProof_3.subringLinearMap (h : R.submoduleInProof_3 𝔥 v z) (a : ∀ x ∈ 𝔥 ⊓ H, R.w u x = R.w v x) : R.submoduleInProof_3 𝔥 u z := fun x m => a x m ▸ h x m
omit [Fintype κ] in
theorem submoduleInProof_3.lieSub (h : R.submoduleInProof_3 𝔥 v z) (a : R.submoduleInProof_3 𝔥 u e) : R.submoduleInProof_3 𝔥 (u + v) ⁅e, z⁆ := fun x m => by
  rw [leibniz_lie, h x m, a x m, smul_lie, lie_smul, map_add, LinearMap.add_apply, add_smul]
omit [Fintype κ] in
theorem submoduleInProof_3.killingFormEqZero (h : R.submoduleInProof_3 𝔥 v z) (a : R.submoduleInProof_3 𝔥 u e) (d : κ⟮e, z⟯ ≠ 0) : R.submoduleInProof_3 𝔥 (-u) z := h.subringLinearMap fun x m => by
  have := cardFactorial x e z
  simp only [h x m, a x m, map_smul, LinearMap.smul_apply, smul_eq_mul, ← neg_mul] at this
  simp [mul_right_cancel₀ d this]
variable (R) in
theorem mulEqSubring {N p : Submodule ℂ 𝔤} (s : SubalgebraInsertCondition (𝔥 ⊓ H) N) (h : ∀ k, ∀ z ∈ N, z ≠ 0 → R.submoduleInProof_3 𝔥 (R.ω k) z → z ∈ p) : N ≤ p := fun z m => by
  classical
  induction n : (R.B.repr z).support.card using Nat.strong_induction_on generalizing z with | _ n i =>
  rcases eq_or_ne z 0 with rfl | d
  · exact zero_mem _
  obtain ⟨k, a⟩ := not_forall.1 (mt R.B.forall_coord_eq_zero_iff.1 d)
  by_contra c
  refine c (h k z m d fun x b => R.B.ext_elem fun j => by_contra fun q => c ?_)
  rw [R.co b.2, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_eq_mul_right_iff, not_or] at q
  have : ∀ j, R.B.repr z j ≠ 0 → ⁅x, z⁆ - R.w (R.ω j) x • z ∈ p := fun j a => i _ (n ▸ Finset.card_lt_card ⟨fun l b' =>
    Finsupp.mem_support_iff.2 fun z => by simp [R.co b.2, z] at b', fun l => by
      simpa [R.co b.2] using l (Finsupp.mem_support_iff.2 a)⟩) _ (sub_mem (s x b z m) (N.smul_mem _ m)) rfl
  refine (p.smul_mem_iff (sub_ne_zero.2 q.1)).1 ?_
  convert sub_mem (this k a) (this j q.2) using 1
  module
theorem _root_.PureShimura.LT.R.SubalgebraInsertCondition.t {N : Submodule ℂ 𝔤} (s : SubalgebraInsertCondition 𝔥 N) : SubalgebraInsertCondition (𝔥 ⊓ H) N := fun x a => s x a.1
section
variable (t : R.ConstVarSaturationData 𝔥 v y e f)
include t
theorem ConstVarSaturationData.zModIff : R.ez y ∈ 𝔥 ⊓ H := ⟨t.t.lie_e_f ▸ 𝔥.lie_mem t.toSubmoduleInProof_2 t.memSupportIffCoeffSum, R.hMembership y⟩
theorem ConstVarSaturationData.symm : R.ConstVarSaturationData 𝔥 (-v) (-y) f e := ⟨map_neg R.ez y ▸ t.t.symm, t.memSupportIffCoeffSum, t.toSubmoduleInProof_2, t.wf, (neg_neg v).symm ▸ t.mvPolynomialAddBound⟩
theorem ConstVarSaturationData.starIdentity : v ⬝ᵥ y = 2 := by
  have := smul_left_injective ℂ t.t.e_ne_zero ((t.mvPolynomialAddBound _ t.zModIff).symm.trans (t.t.lie_h_e_smul ℂ))
  rw [uniformPointsDotProductEq] at this
  exact_mod_cast this
theorem ConstVarSaturationData.k1Impl (m : x ∈ 𝔥 ⊓ H) : κ⟮R.ez y, x⟯ = R.w v x * κ⟮e, f⟯ := by
  rw [← t.t.lie_e_f, isNonarchimedeanFactorial, ← lie_skew, t.wf x m]; simp
end
theorem ConstVarSaturationData.k2Impl (t : R.ConstVarSaturationData 𝔥 v y e f) : 2 * κ⟮e, f⟯ = Q R.ω y y := by rw [← matrixInProof_58, t.k1Impl t.zModIff, uniformPointsDotProductEq, t.starIdentity]; simp
theorem ConstVarSaturationData.dualNumber_4 (t : R.ConstVarSaturationData 𝔥 v y e f) : AddSubgroupCondition R.ω (R.T 𝔥) v y := ⟨t.zModIff.1, t.starIdentity, fun x m => by
  have := t.k1Impl ⟨m, R.hMembership x⟩
  rw [matrixInProof_58, uniformPointsDotProductEq] at this
  exact_mod_cast (by rw [this, ← t.k2Impl]; ring : (2 * Q R.ω y x : ℂ) = Q R.ω y y * (v ⬝ᵥ x : ℤ))⟩
theorem ConstVarSaturationData.mvPolynomialInProof (t : R.ConstVarSaturationData 𝔥 v y e f) : κ⟮e, f⟯ ≠ 0 := fun z => (t.dualNumber_4.aIdentity R.evalEqDerivative_2).ne' (by simpa [z] using t.k2Impl.symm)
variable [FiniteDimensional ℂ 𝔤]
theorem ConstVarSaturationData.reflImpl (t : R.ConstVarSaturationData 𝔥 v y e f) {N : Submodule ℂ 𝔤} (s : SubalgebraInsertCondition 𝔥 N) (m : z ∈ N) (d : z ≠ 0) (a : R.submoduleInProof_3 𝔥 u z) :
    ∃ z' ∈ N, z' ≠ 0 ∧ R.submoduleInProof_3 𝔥 (u - (u ⬝ᵥ y) • v) z' := by
  obtain ⟨n, p, z', q, r⟩ := sumIdentity_13 t.t (fun j => {z ∈ N | R.submoduleInProof_3 𝔥 (u + j • v) z}) (fun j z b => ⟨s _ t.toSubmoduleInProof_2 _ b.1, by
    convert b.2.lieSub t.mvPolynomialAddBound using 1; module⟩) (fun j z b => ⟨s _ t.memSupportIffCoeffSum _ b.1, by convert b.2.lieSub t.wf using 1; module⟩)
    ⟨m, by simpa using a⟩ d (a _ t.zModIff)
  obtain rfl : u ⬝ᵥ y = n := by rw [uniformPointsDotProductEq] at p; exact_mod_cast p
  exact ⟨z', q.1, r, by convert q.2 using 1; module⟩
theorem use (m : x ∈ 𝔥 ⊓ H) (n : ∀ j : ℤ, R.w (R.ω k) x ≠ j) {𝔯 : LieSubalgebra ℂ 𝔤} (d : argInProof_2 𝔯) (a : e ∈ 𝔯) (b : f ∈ 𝔯)
    (c : ⁅e, f⁆ ≠ 0) (l : SubalgebraInsertCondition 𝔥 𝔯.toSubmodule) (q : 𝔯.toSubmodule ≤ rangeIdentity_2 x) : RangeIdentityLieSubalgebraCondition H 𝔥 := by
  obtain ⟨𝔰, s1, s2, s3Impl, s4Impl⟩ := isKillingDistinct d a b c
  refine ⟨x, m, fun z => ?_, 𝔰, s1, s2, fun y a => s3Impl ((𝔯.mem_normalizer_iff y).2 (l y a)), fun _ a => q (s4Impl a)⟩
  refine absurd ((iSup_le fun j y a => ?_ : rangeIdentity_2 x ≤ LinearMap.ker (R.B.coord k)) (z.ge (Submodule.mem_top (x := R.B k)))) (by simp)
  have := R.co m.2 y k
  rw [show ⁅x, y⁆ = _ from End.mem_eigenspace_iff.1 a] at this
  simpa [(n j).symm] using this
include R in
theorem notForallUse (m : x ∈ 𝔥 ⊓ H) (n : x ≠ 0) {𝔯 : LieSubalgebra ℂ 𝔤} (d : argInProof_2 𝔯) (a : e ∈ 𝔯) (b : f ∈ 𝔯)
    (c : ⁅e, f⁆ ≠ 0) (l : SubalgebraInsertCondition 𝔥 𝔯.toSubmodule) (q : ∀ z ∈ 𝔯, ⁅x, z⁆ = 0) : RangeIdentityLieSubalgebraCondition H 𝔥 := by
  obtain ⟨k, p⟩ := not_forall.1 (mt (R.evalIffFilter m.2) n)
  refine use (R := R) (k := k) (LieSubalgebra.smul_mem _ (2 * R.w (R.ω k) x)⁻¹ m) (fun j z => ?_) d a b c l fun z a =>
    Submodule.mem_iSup_of_mem 0 (End.mem_eigenspace_iff.2 (by simp [q z a]))
  rw [map_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ (mul_ne_zero two_ne_zero p)] at z
  have : (1 : ℤ) = 2 * j := by exact_mod_cast mul_left_cancel₀ p (by linear_combination z : _ * (1 : ℂ) = _ * (2 * j))
  omega
omit [FiniteDimensional ℂ 𝔤] in
theorem gen (s : ToSubmoduleSubgroupCondition 𝔥) (c : ∀ x ∈ 𝔥 ⊓ H, (∀ z ∈ 𝔥, ⁅x, z⁆ = 0) → x = 0) (m : x ∈ 𝔥 ⊓ H) (d : x ≠ 0) {K : LieSubalgebra ℂ 𝔤}
    (h : ∀ k, ∀ z ∈ 𝔥, z ≠ 0 → R.submoduleInProof_3 𝔥 (R.ω k) z → R.w (R.ω k) x ≠ 0 → z ∈ K) : 𝔥 ≤ K := by
  let S := LieSubalgebra.lieSpan ℂ 𝔤 {z ∈ 𝔥 | ∃ v, R.submoduleInProof_3 𝔥 v z ∧ R.w v x ≠ 0}
  have l : S ≤ K := LieSubalgebra.lieSpan_le.2 fun z ⟨a, v, b, c⟩ => by
    rcases eq_or_ne z 0 with rfl | d
    · exact zero_mem _
    obtain ⟨k, q⟩ := b.ex d
    exact h k z a d (b.subringLinearMap q) (q x m ▸ c)
  refine fun _ q => l (((s S.toSubmodule (LieSubalgebra.lieSpan_le.2 fun _ a => a.1)
    fun z a => (S.mem_normalizer_iff z).1 (R.mulEqSubring (p := S.normalizer.toSubmodule) subgroupInProof_5.t (fun k z a _ b => ?_) a)).resolve_left
    fun z => d (c x m (R.mulEqSubring (p := LinearMap.ker (ad ℂ 𝔤 x)) subgroupInProof_5.t fun k e e1 e2 e3Impl => by_contra fun e4 => e2 (z.le
      (LieSubalgebra.subset_lieSpan ⟨e1, _, e3Impl, fun z => e4 ((e3Impl x m).trans (by rw [z, zero_smul]))⟩))))) q)
  rcases eq_or_ne (R.w (R.ω k) x) 0 with q | q
  · refine (S.mem_normalizer_iff z).2 fun y m => ?_
    induction m using LieSubalgebra.lieSpan_induction with
    | zero => rw [lie_zero]; exact zero_mem _
    | add _ _ _ _ u v => rw [lie_add]; exact add_mem u v
    | smul _ _ _ u => rw [lie_smul]; exact S.smul_mem _ u
    | lie _ _ s t u v => rw [leibniz_lie]; exact add_mem (S.lie_mem u t) (S.lie_mem s v)
    | mem y m => exact LieSubalgebra.subset_lieSpan ⟨𝔥.lie_mem a m.1, m.2.elim fun v c => ⟨_, c.1.lieSub b, by simpa [q] using c.2⟩⟩
  exact S.le_normalizer (LieSubalgebra.subset_lieSpan ⟨a, _, b, q⟩)

variable (nd : argInProof_2 𝔥) (sc : ∀ z ∈ 𝔥, (∀ x ∈ 𝔥 ⊓ H, ⁅x, z⁆ = 0) → z ∈ H)
include nd sc
omit [FiniteDimensional ℂ 𝔤] in
include R in
theorem xEqZero_24 (x : 𝔤) (m : x ∈ 𝔥 ⊓ H) (h : ∀ y ∈ 𝔥 ⊓ H, κ⟮x, y⟯ = 0) : x = 0 :=
  nd x m.1 (R.mulEqSubring (p := LinearMap.ker (killingForm ℂ 𝔤 x)) subgroupInProof_5.t fun _ z a _ b => by_contra fun c => c (h z ⟨a, sc z a fun y k => by
    simpa using b.killingFormEqZero (u := 0) (fun y k => by simpa using R.differentiableOnIdentity y k.2 x m.2) c y k⟩))
theorem triImpl (a : e ∈ 𝔥) (d : e ≠ 0) (b : R.submoduleInProof_3 𝔥 v e) (c : R.w v x ≠ 0) (m : x ∈ 𝔥 ⊓ H) : ∃ y f, R.ConstVarSaturationData 𝔥 v y e f := by
  obtain ⟨f, f1, f2, f3Impl⟩ : ∃ f ∈ 𝔥, R.submoduleInProof_3 𝔥 (-v) f ∧ κ⟮e, f⟯ ≠ 0 := by_contra fun q =>
    d (nd e a (R.mulEqSubring (p := LinearMap.ker (killingForm ℂ 𝔤 e)) subgroupInProof_5.t fun _ z a _ w => by_contra fun c => q ⟨z, a, w.killingFormEqZero b c, c⟩))
  have t : ⁅e, f⁆ ∈ 𝔥 ⊓ H := ⟨𝔥.lie_mem a f1, sc _ (𝔥.lie_mem a f1) fun y k => by simpa using f2.lieSub b y k⟩
  have n : R.w v ⁅e, f⁆ ≠ 0 := fun z => by
    obtain ⟨j, q⟩ := aevalEqZero_9 (L := zeroLocusGt {⁅e, f⁆}) (M := 𝔤) (n := ⁅(⟨e, by rintro _ rfl; simp [b _ t, z]⟩ : zeroLocusGt {⁅e, f⁆}),
      (⟨f, by rintro _ rfl; simp [f2 _ t, z]⟩ : zeroLocusGt {⁅e, f⁆})⁆) (LieSubmodule.lie_mem_lie trivial trivial)
      fun y => Subtype.ext (Subtype.prop (p := (· ∈ zeroLocusGt {⁅e, f⁆})) _ _ rfl)
    have := isNonarchimedeanFactorial e f x
    rw [R.evalIffFilter t.2 fun k => eq_zero_of_pow_eq_zero (n := j) ((smul_eq_zero.1 ((End.HasEigenvector.pow_apply ⟨End.mem_eigenspace_iff.2
      (R.wt k _ t.2), R.B.ne_zero k⟩ j).symm.trans (LinearMap.congr_fun q _))).resolve_right (R.B.ne_zero k)), ← lie_skew, f2 x m] at this
    simp [c, f3Impl] at this
  have s : IsSl2Triple ((2 / R.w v ⁅e, f⁆) • ⁅e, f⁆) e ((2 / R.w v ⁅e, f⁆) • f) :=
    ⟨smul_ne_zero (div_ne_zero two_ne_zero n) fun z => n (by rw [z, map_zero]), lie_smul .., by
      rw [smul_lie, b _ t, smul_smul, div_mul_cancel₀ _ n, two_smul, two_smul], by
      rw [smul_lie, lie_smul, f2 _ t, smul_comm (2 / _) (R.w _ _), smul_smul, map_neg, LinearMap.neg_apply, mul_neg,
        div_mul_cancel₀ _ n, neg_smul, two_smul, two_smul]⟩
  obtain ⟨y, q⟩ := R.int (H.smul_mem _ t.2) fun k => (sumIdentity_13 s (fun _ => Set.univ) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    trivial (R.B.ne_zero k) (R.wt k _ (H.smul_mem _ t.2))).imp fun _ a => a.1
  exact ⟨y, _, q ▸ s, a, 𝔥.smul_mem _ f1, b, fun x m => by rw [lie_smul, f2 x m, smul_comm]⟩
theorem ConstVarSaturationData.aevalNeIdeal (t : R.ConstVarSaturationData 𝔥 v y e f) (a : e' ∈ 𝔥) (b : R.submoduleInProof_3 𝔥 v e') : ∃ c : ℂ, e' = c • e := by
  have m := sub_mem a (𝔥.smul_mem (κ⟮e', f⟯ / κ⟮e, f⟯) t.toSubmoduleInProof_2)
  have w : R.submoduleInProof_3 𝔥 v (e' - (κ⟮e', f⟯ / κ⟮e, f⟯) • e) := fun x k => by rw [lie_sub, lie_smul, b x k, t.mvPolynomialAddBound x k]; module
  refine ⟨_, sub_eq_zero.1 (low t.t (k := 2) (by rw [w _ t.zModIff, uniformPointsDotProductEq, t.starIdentity]) (R.xEqZero_24 nd sc _ ⟨𝔥.lie_mem t.memSupportIffCoeffSum m,
    sc _ (𝔥.lie_mem t.memSupportIffCoeffSum m) fun y k => by simpa using w.lieSub t.wf y k⟩ fun x k => ?_) two_pos)⟩
  rw [isNonarchimedeanFactorial, ← lie_skew, w x k]
  simp [toSubringInProof f, t.mvPolynomialInProof]
theorem vanishingIdealEqIdeal (s : ToSubmoduleSubgroupCondition 𝔥) (c : ∀ x ∈ 𝔥 ⊓ H, (∀ z ∈ 𝔥, ⁅x, z⁆ = 0) → x = 0) {U : Submodule ℂ 𝔤} (l : U ≤ (𝔥 ⊓ H).toSubmodule)
    (m : x ∈ U) (d : x ≠ 0) (h : ∀ v y, R.matrixDep_2 𝔥 v y → R.w v x ≠ 0 → R.ez y ∈ U) : (𝔥 ⊓ H).toSubmodule ≤ U := by
  refine matrixInProof_78 l fun t a b => c t a fun z q => gen (R := R) (K := zeroLocusGt {t}) s c (l m) d (fun k z z1Impl z2Impl powMemAddSubmonoid finCasesExacts => ?_) q t rfl
  rintro _ rfl
  obtain ⟨y, f, p⟩ := triImpl nd sc z1Impl z2Impl powMemAddSubmonoid finCasesExacts (l m)
  rw [powMemAddSubmonoid _ a, (mul_eq_zero.1 ((p.k1Impl a).symm.trans ((toSubringInProof _ _).trans (b _ (h _ y ⟨_, _, p⟩ finCasesExacts))))).resolve_right p.mvPolynomialInProof, zero_smul]
theorem constantCoeffEqAdd (s : ToSubmoduleSubgroupCondition 𝔥) (c : ∀ x ∈ 𝔥 ⊓ H, (∀ z ∈ 𝔥, ⁅x, z⁆ = 0) → x = 0) {Y : Set (ι → ℤ)} (l : Y ⊆ R.T 𝔥) (m : y ∈ Y) (d : y ≠ 0)
    (h : ∀ v y, R.matrixDep_2 𝔥 v y → ∀ x ∈ Y, x - (v ⬝ᵥ x) • y ∈ Y) : (𝔥 ⊓ H).toSubmodule ≤ Submodule.span ℂ (R.ez '' Y) := by
  have p := Submodule.subset_span (R := ℂ) (Set.mem_image_of_mem R.ez m)
  refine vanishingIdealEqIdeal (R := R) nd sc s c (Submodule.span_le.2 (by rintro _ ⟨x, a, rfl⟩; exact ⟨l a, R.hMembership x⟩)) p
    (fun z => d (subringInProof_60 R.evalEqDerivative_2 (by simpa [z] using (R.matrixInProof_58 y y).symm : _ = _).le)) fun v y' a n => (Submodule.smul_mem_iff _ n).1 ?_
  convert sub_mem p (Submodule.subset_span (Set.mem_image_of_mem R.ez (h v y' a y m))) using 1
  rw [map_sub, map_zsmul, uniformPointsDotProductEq, sub_sub_cancel, Int.cast_smul_eq_zsmul]
theorem toSubmoduleEqBotIff (g : ¬ RangeIdentityLieSubalgebraCondition H 𝔥) (c : ∀ x ∈ 𝔥 ⊓ H, (∀ z ∈ 𝔥, ⁅x, z⁆ = 0) → x = 0) (R : SubmoduleMatrixCondition H ι κ) : ToSubmoduleSubgroupCondition 𝔥 := fun I l s => by
  have p : ∀ I ≤ 𝔥.toSubmodule, SubalgebraInsertCondition 𝔥 I → I ≠ ⊥ → ∃ t ∈ I, t ∈ H ∧ ∃ e ∈ I, ⁅t, e⁆ ≠ 0 := fun I l s d => by
    by_contra! q
    refine d (eq_bot_iff.2 (R.mulEqSubring s.t fun k z a b w => ?_))
    by_cases n : ∀ x ∈ 𝔥 ⊓ H, R.w (R.ω k) x = 0
    · have m := sc z (l a) fun x m => by rw [w x m, n x m, zero_smul]
      refine c z ⟨l a, m⟩ (R.mulEqSubring (p := LinearMap.ker (ad ℂ 𝔤 z)) subgroupInProof_5.t fun k e e1 e2 e3Impl => ?_)
      have := q z a m _ (s e e1 z a)
      rw [← lie_skew e, e3Impl z ⟨l a, m⟩, lie_neg, lie_smul, neg_eq_zero, smul_eq_zero] at this
      exact this.elim (fun o => (e3Impl z ⟨l a, m⟩).trans (by rw [o, zero_smul])) id
    push Not at n
    obtain ⟨x, m, n⟩ := n
    obtain ⟨y, f, t⟩ := triImpl nd sc (l a) b w n m
    have := q _ (t.symm.t.lie_e_f ▸ s f t.memSupportIffCoeffSum z a) (R.hMembership _) z a
    rw [w _ t.symm.zModIff, uniformPointsDotProductEq, dotProduct_neg, t.starIdentity] at this
    simpa using this
  refine or_iff_not_imp_left.2 fun d => matrixInProof_78 l fun x m o => by_contra fun n => g ?_
  let J := 𝔥.toSubmodule ⊓ (killingForm ℂ 𝔤).orthogonal I
  have j : SubalgebraInsertCondition 𝔥 J := fun x a z b => ⟨𝔥.lie_mem a b.1, fun y k => (isNonarchimedeanFactorial y x z).symm.trans (b.2 _ (lie_skew y x ▸ neg_mem (s x a y k)))⟩
  have cm : ∀ x ∈ J, ∀ y ∈ I, ⁅x, y⁆ = 0 := fun x a y b => nd _ (𝔥.lie_mem a.1 (l b)) fun z k =>
    (isNonarchimedeanFactorial ..).trans ((toSubringInProof _ _).trans (a.2 _ (lie_skew y z ▸ neg_mem (s z k y b))))
  obtain ⟨t, t1, t2, e, -, t3Impl⟩ := p J inf_le_left j fun z => n (z.le ⟨m, fun y k => (toSubringInProof _ _).trans (o y k)⟩)
  obtain ⟨u, u1, -, f, primrecGtUnpair, wittVector⟩ := p I l s d
  refine R.notForallUse ⟨t1.1, t2⟩ (fun z => t3Impl (by rw [z, zero_lie])) (𝔯 := ⟨I, fun a b => s _ (l a) _ b⟩) (fun z a b => by_contra fun n => ?_)
    u1 primrecGtUnpair wittVector s (cm t t1)
  obtain ⟨t, t1, -, e, e1, t3Impl⟩ := p (I ⊓ J) (inf_le_left.trans l) (fun x a z b => ⟨s x a z b.1, j x a z b.2⟩)
    fun q => n (q.le ⟨a, l a, fun y k => (toSubringInProof _ _).trans (b y k)⟩)
  exact t3Impl (cm t t1.2 e e1.1)

end SubmoduleMatrixCondition
end PureShimura.LT.R
