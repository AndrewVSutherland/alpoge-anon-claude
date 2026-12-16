import Mathlib

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.subringInProof_4
open Metric Matrix Filter Topology

structure mvPolynomialInProof_2 (N : ℕ) where
  𝓗 : Subalgebra ℂ ((Fin N → ℂ) → ℂ)
  U : Set (Fin N → ℂ)
  Z : Set (Fin N → ℂ)
  h : (Fin N → ℂ) → ℂ
  X : (Fin N → ℂ) → ℝ
  b : ℕ
  op : IsOpen U
  analyticAtGtPolynomial : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F U
  comapInProof : ∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗
  hh : h ∈ 𝓗 ∧ ∀ v ∈ U, h v ≠ 0
  b2Impl : 2 ≤ b
  fromBlocksIdentity : ∀ p ∈ Z, (b : ℝ) ≤ X p ∧ closedBall p (3 / X p) ⊆ U
variable {N : ℕ} (s : mvPolynomialInProof_2 N)
def submoduleResidueField (m e : ℕ) (F : (Fin N → ℂ) → ℂ) : Prop := m ≤ 3 ∧ (∃ H ∈ s.𝓗, ∀ v ∈ s.U, F v * s.h v ^ 2 ^ e = H v) ∧
  ∀ p ∈ s.Z, ∀ v ∈ closedBall p (m / s.X p), ‖F v‖ ≤ s.X p ^ 2 ^ e
def FiniteDimensionalStarCondition (m e : ℕ) {ι κ : Type} (A : (Fin N → ℂ) → Matrix ι κ ℂ) : Prop := ∀ i j, submoduleResidueField s m e (A · i j)
variable {s} {m m' e e' : ℕ} {F F' : (Fin N → ℂ) → ℂ} {p : Fin N → ℂ} {ι κ μ : Type}
theorem logLeSubmodule (h : p ∈ s.Z) : 2 ≤ s.X p := le_trans (by exact_mod_cast s.b2Impl) (s.fromBlocksIdentity p h).1
theorem intermediateFieldGt (h : p ∈ s.Z) (l : m ≤ m') : closedBall p (m / s.X p) ⊆ closedBall p (m' / s.X p) :=
  closedBall_subset_closedBall (div_le_div_of_nonneg_right (Nat.cast_le.2 l) (by linarith [logLeSubmodule h]))
theorem closedBallInclusion_2 (h : p ∈ s.Z) (l : m ≤ 3) : closedBall p (m / s.X p) ⊆ s.U := (intermediateFieldGt h l).trans (s.fromBlocksIdentity p h).2
theorem powBoundInProof_11 (h : p ∈ s.Z) (l : e ≤ e') : s.X p ^ 2 ^ e ≤ s.X p ^ 2 ^ e' :=
  pow_le_pow_right₀ (by linarith [logLeSubmodule h]) (Nat.pow_le_pow_right two_pos l)
namespace submoduleResidueField
theorem analyticAtGtPolynomial (a : submoduleResidueField s m e F) : AnalyticOnNhd ℂ F s.U := fun v hvImpl => by
  obtain ⟨H, h, k⟩ := a.2.1
  refine ((s.analyticAtGtPolynomial H h v hvImpl).fun_div ((s.analyticAtGtPolynomial _ s.hh.1 v hvImpl).fun_pow (2 ^ e)) (pow_ne_zero _ (s.hh.2 v hvImpl))).congr ?_
  filter_upwards [s.op.mem_nhds hvImpl] with w hw
  rw [← k w hw, mul_div_cancel_right₀ _ (pow_ne_zero _ (s.hh.2 w hw))]
theorem mono (a : submoduleResidueField s m e F) (l : m' ≤ m) (l' : e ≤ e') : submoduleResidueField s m' e' F := by
  obtain ⟨a1, ⟨H, h, k⟩, a3⟩ := a
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_right two_pos l')
  exact ⟨l.trans a1, ⟨H * s.h ^ d, mul_mem h (pow_mem s.hh.1 _), fun v hvImpl => by
    rw [hd, pow_add, ← mul_assoc, k v hvImpl]; rfl⟩, fun p z v hvImpl => (a3 p z v (intermediateFieldGt z l hvImpl)).trans (powBoundInProof_11 z l')⟩
theorem congr (a : submoduleResidueField s m e F) (h : ∀ v ∈ s.U, F' v = F v) : submoduleResidueField s m e F' :=
  ⟨a.1, let ⟨H, k, l⟩ := a.2.1; ⟨H, k, fun v hvImpl => h v hvImpl ▸ l v hvImpl⟩, fun p z v hvImpl => h v (closedBallInclusion_2 z a.1 hvImpl) ▸ a.2.2 p z v hvImpl⟩
theorem subringLinearMap (h : F ∈ s.𝓗) (k : ∀ p ∈ s.Z, ∀ v ∈ closedBall p (3 / s.X p), ‖F v‖ ≤ s.X p ^ 2 ^ e) : submoduleResidueField s 3 e F :=
  ⟨le_rfl, ⟨F * s.h ^ 2 ^ e, mul_mem h (pow_mem s.hh.1 _), fun _ _ => rfl⟩, k⟩
theorem const {a : ℂ} (l : m ≤ 3) (h : ‖a‖ ≤ s.b ^ 2 ^ e) : submoduleResidueField s m e fun _ => a :=
  (subringLinearMap (s.𝓗.algebraMap_mem a) fun p z _ _ => h.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (s.fromBlocksIdentity p z).1 _)).mono l le_rfl
theorem subalgebraGtMul (a : submoduleResidueField s m e F) (a' : submoduleResidueField s m e F') : submoduleResidueField s m (e + 1) fun v => F v * F' v := by
  obtain ⟨a1, ⟨H, h, k⟩, a3⟩ := a
  obtain ⟨-, ⟨H', h', k'⟩, hInlEqA3⟩ := a'
  refine ⟨a1, ⟨H * H', mul_mem h h', fun v hvImpl => by rw [Pi.mul_apply, ← k v hvImpl, ← k' v hvImpl]; ring⟩, fun p z v hvImpl => ?_⟩
  rw [norm_mul, pow_succ, pow_mul, sq]
  exact mul_le_mul (a3 p z v hvImpl) (hInlEqA3 p z v hvImpl) (norm_nonneg _) ((norm_nonneg _).trans (a3 p z v hvImpl))
theorem mul (a : submoduleResidueField s m e F) (a' : submoduleResidueField s m e' F') : submoduleResidueField s m (e + e' + 1) fun v => F v * F' v :=
  (a.mono le_rfl (Nat.le_add_right _ _)).subalgebraGtMul (a'.mono le_rfl (Nat.le_add_left _ _))
theorem mprInProof {F : ι → (Fin N → ℂ) → ℂ} (t : Finset ι) (l : m ≤ 3) (c : t.card ≤ s.b ^ 2 ^ e) (a : ∀ i, submoduleResidueField s m e (F i)) :
    submoduleResidueField s m (e + 1) fun v => ∑ i ∈ t, F i v := by
  choose H h k using fun i => ((a i).mono le_rfl e.le_succ).2.1
  refine ⟨l, ⟨∑ i ∈ t, H i, sum_mem fun i _ => h i, fun v hvImpl => by
    rw [Finset.sum_mul, Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ => k i v hvImpl⟩, fun p z v hvImpl => ?_⟩
  refine ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => (a i).2.2 p z v hvImpl)).trans ?_
  rw [nsmul_eq_mul, pow_succ, pow_mul, sq]
  refine mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast c) (pow_le_pow_left₀ (Nat.cast_nonneg _) (s.fromBlocksIdentity p z).1 _)) ?_
  have := logLeSubmodule z; positivity
theorem toLinearMapToAddMonoidHom (e : ℕ) : s.b ≤ s.b ^ 2 ^ e := Nat.le_self_pow (by positivity) _
theorem add (a : submoduleResidueField s m e F) (a' : submoduleResidueField s m e' F') : submoduleResidueField s m (e + e' + 1) fun v => F v + F' v :=
  (mprInProof (F := ![F, F']) Finset.univ a.1 (s.b2Impl.trans (toLinearMapToAddMonoidHom _)) (Fin.forall_fin_two.2
    ⟨a.mono le_rfl (Nat.le_add_right _ _), a'.mono le_rfl (Nat.le_add_left _ _)⟩)).congr fun v _ => by simp
theorem smImpl (a : submoduleResidueField s m e F) {c : ℂ} (h : ‖c‖ ≤ 2) : submoduleResidueField s m (e + 1) fun v => c * F v :=
  (const a.1 (h.trans (by exact_mod_cast s.b2Impl.trans (toLinearMapToAddMonoidHom e)))).subalgebraGtMul a
theorem inlMemInr {F : ι → (Fin N → ℂ) → ℂ} (t : Finset ι) (l : m ≤ 3) (a : ∀ i, submoduleResidueField s m e (F i)) :
    submoduleResidueField s m (e + t.card) fun v => ∏ i ∈ t, F i v := by
  classical
  induction t using Finset.induction_on with
  | empty => exact const (a := 1) l (by rw [norm_one]; exact_mod_cast one_le_two.trans (s.b2Impl.trans (toLinearMapToAddMonoidHom _)))
  | insert i t n ih =>
    rw [Finset.card_insert_of_notMem n]
    exact (((a i).mono le_rfl (Nat.le_add_right _ _)).subalgebraGtMul ih).congr fun v _ => Finset.prod_insert n
theorem aevalEqPolynomial (a : submoduleResidueField s (m + 1) e F) (j : Fin N) : submoduleResidueField s m (e + 1) fun v => fderiv ℂ F v (Pi.single j 1) := by
  have analyticAtGtPolynomial := a.analyticAtGtPolynomial
  obtain ⟨a1, ⟨H, h, k⟩, a3⟩ := a
  obtain ⟨q, hq⟩ : ∃ q, 2 ^ e = q + 1 := ⟨2 ^ e - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  refine ⟨by omega, ⟨_, sub_mem (mul_mem (s.comapInProof H h (Pi.single j 1)) (pow_mem s.hh.1 (q + 1))) (mul_mem (mul_mem (mul_mem
    (natCast_mem s.𝓗 (q + 1)) h) (pow_mem s.hh.1 q)) (s.comapInProof _ s.hh.1 (Pi.single j 1))), fun v hvImpl => ?_⟩, fun p z v hvImpl => ?_⟩
  · have e1 : H =ᶠ[𝓝 v] fun w => F w * s.h w ^ (q + 1) := by
      filter_upwards [s.op.mem_nhds hvImpl] with w hw
      rw [← k w hw, hq]
    have d := ((analyticAtGtPolynomial v hvImpl).differentiableAt.hasFDerivAt.fun_mul
      ((s.analyticAtGtPolynomial _ s.hh.1 v hvImpl).differentiableAt.hasFDerivAt.pow (q + 1))).fderiv
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply]
    rw [e1.fderiv_eq, d, ← k v hvImpl, pow_succ 2, hq]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    ring
  · have x := logLeSubmodule z
    have n : ∀ u : ℂ, ‖u‖ ≤ 1 / s.X p → v + u • Pi.single j 1 ∈ closedBall p ((m + 1 : ℕ) / s.X p) := fun u hu => by
      rw [mem_closedBall, Nat.cast_succ, add_div, add_comm _ (1 / _)]
      refine (dist_triangle _ v _).trans (add_le_add ?_ hvImpl)
      rwa [dist_self_add_left, norm_smul, Pi.norm_single, norm_one, mul_one]
    have l : ∀ u : ℂ, HasDerivAt (fun u : ℂ => v + u • (Pi.single j 1 : Fin N → ℂ)) (Pi.single j 1) u := fun u => by
      simpa using ((hasDerivAt_id u).smul_const (Pi.single j 1 : Fin N → ℂ)).const_add v
    have d := fun u hu => (analyticAtGtPolynomial _ (closedBallInclusion_2 z a1 (n u hu))).differentiableAt.hasFDerivAt.comp_hasDerivAt u (l u)
    have r : 0 < 1 / s.X p := by positivity
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) r (DifferentiableOn.diffContOnCl fun u hu =>
      (d u (by simpa using closure_ball_subset_closedBall hu)).differentiableAt.differentiableWithinAt)
      fun u hu => a3 p z _ (n u (mem_sphere_zero_iff_norm.1 hu).le)
    rw [(d 0 (by simpa using r.le)).deriv, zero_smul, add_zero, div_div_eq_mul_div, div_one, ← pow_succ] at this
    exact this.trans (pow_le_pow_right₀ (by linarith) (by rw [pow_succ]; omega))
theorem low (a : submoduleResidueField s 1 e F) (z : p ∈ s.Z) (h : 1 ≤ s.X p ^ 2 ^ e * ‖F p‖) {v : Fin N → ℂ}
    (hvImpl : v ∈ closedBall p (3 / s.X p ^ 2 ^ (e + 3))) : 1 ≤ s.X p ^ 2 ^ (e + 3) * ‖F v‖ := by
  have x := logLeSubmodule z
  obtain ⟨Y, hY⟩ : ∃ Y, Y = s.X p ^ 2 ^ e := ⟨_, rfl⟩
  have y : s.X p ≤ Y := hY ▸ le_self_pow₀ (by linarith) (by positivity)
  have hPowEqPowMul_4 : s.X p ^ 2 ^ (e + 3) = Y ^ 8 := by rw [hY, ← pow_mul, pow_add]; rfl
  have b : ball p (1 / s.X p) ⊆ closedBall p ((1 : ℕ) / s.X p) := by rw [Nat.cast_one]; exact ball_subset_closedBall
  have ofRealInv : (32 : ℝ) ≤ Y ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ two_pos.le (x.trans y) 5)
  have y0Impl : 0 < Y := by linarith
  have y1Impl : 1 ≤ Y ^ 2 := one_le_pow₀ (by linarith)
  rw [hPowEqPowMul_4] at hvImpl ⊢
  rw [← hY] at h
  have d : dist v p * (Y ^ 3 * 10) ≤ 1 := by
    have := (le_div_iff₀ (by positivity)).1 (mem_closedBall.1 hvImpl)
    have : dist v p * (Y ^ 3 * 32) ≤ dist v p * (Y ^ 3 * Y ^ 5) := by gcongr
    nlinarith [mul_nonneg (dist_nonneg (x := v) (y := p)) (pow_pos y0Impl 3).le]
  have d0 : 0 ≤ dist v p := dist_nonneg
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * Y) (z := v)
    ((a.analyticAtGtPolynomial.mono (b.trans (closedBallInclusion_2 z a.1))).differentiableOn) (fun w hw => by
      rw [mem_closedBall, dist_eq_norm, two_mul, hY]
      exact (norm_sub_le _ _).trans (add_le_add (a.2.2 p z w (b hw)) (a.2.2 p z p (mem_closedBall_self (by positivity)))))
    (by rw [mem_ball, lt_div_iff₀ (by linarith)]; nlinarith [mul_nonneg d0 y0Impl.le, mul_le_mul_of_nonneg_left y d0])
  rw [div_div_eq_mul_div, div_one, dist_eq_norm] at this
  have t : ‖F p‖ ≤ ‖F v‖ + ‖F v - F p‖ := by simpa using norm_sub_le (F v) (F v - F p)
  have t2 : Y * ‖F v - F p‖ ≤ Y * (2 * Y * Y * dist v p) := by gcongr; exact this.trans (by gcongr)
  have t3Impl : 1 / 2 ≤ Y * ‖F v‖ := by nlinarith [mul_le_mul_of_nonneg_left t y0Impl.le]
  calc (1 : ℝ) ≤ 32 * 1 * (1 / 2) := by norm_num
    _ ≤ Y ^ 5 * Y ^ 2 * (Y * ‖F v‖) := by gcongr
    _ = _ := by ring
end submoduleResidueField
section
variable (hF : F ∈ s.𝓗) (a : submoduleResidueField s 1 e F) (lo : ∀ p ∈ s.Z, 1 ≤ s.X p ^ 2 ^ e * ‖F p‖)
theorem valuationLeFinrank (z : p ∈ s.Z) : closedBall p (3 / s.X p ^ 2 ^ (e + 3)) ⊆ closedBall p ((1 : ℕ) / s.X p) := by
  have x := logLeSubmodule z
  have : s.X p ^ 3 ≤ s.X p ^ 2 ^ (e + 3) := pow_le_pow_right₀ (by linarith) (by have := Nat.lt_two_pow_self (n := e + 3); omega)
  refine closedBall_subset_closedBall ((div_le_div_iff₀ (by positivity) (by linarith)).2 ?_)
  rw [Nat.cast_one]; nlinarith [mul_le_mul x x two_pos.le (by linarith)]
def detLog : mvPolynomialInProof_2 N := { s with
  U := {v ∈ s.U | F v ≠ 0}
  h := F
  X := fun p => s.X p ^ 2 ^ (e + 3)
  op := a.analyticAtGtPolynomial.continuousOn.isOpen_inter_preimage s.op isOpen_ne
  analyticAtGtPolynomial := fun G h => (s.analyticAtGtPolynomial G h).mono fun _ => And.left
  hh := ⟨hF, fun _ => And.right⟩
  fromBlocksIdentity := fun p z => ⟨(s.fromBlocksIdentity p z).1.trans (le_self_pow₀ (by linarith [logLeSubmodule z]) (by positivity)), fun v hvImpl =>
    ⟨closedBallInclusion_2 z a.1 (valuationLeFinrank z hvImpl), fun n => by have := a.low z (lo p z) hvImpl; rw [n] at this; norm_num at this⟩⟩ }
theorem locInProof_21 (h : F' ∈ s.𝓗) (a' : submoduleResidueField s 1 e F') : submoduleResidueField (detLog hF a lo) 3 0 F' := submoduleResidueField.subringLinearMap (s := detLog hF a lo) h fun p z v hvImpl => by
  rw [pow_zero, pow_one]
  exact (a'.2.2 p z v (valuationLeFinrank (s := s) z hvImpl)).trans (powBoundInProof_11 (s := s) z (Nat.le_add_right e 3))
theorem submoduleEqZ_2 : submoduleResidueField (detLog hF a lo) 3 0 fun v => (F v)⁻¹ := ⟨le_rfl, ⟨1, one_mem _, fun v hvImpl => by
  rw [pow_zero, pow_one]; exact inv_mul_cancel₀ hvImpl.2⟩, fun p z v hvImpl => by
    rw [norm_inv, pow_zero, pow_one, inv_le_iff_one_le_mul₀ (norm_pos_iff.2 (((detLog hF a lo).fromBlocksIdentity p z).2 hvImpl).2)]
    exact a.low z (lo p z) hvImpl⟩
end
namespace FiniteDimensionalStarCondition
variable {A A' : (Fin N → ℂ) → Matrix ι κ ℂ}
theorem mono (a : FiniteDimensionalStarCondition s m e A) (l : m' ≤ m) (l' : e ≤ e') : FiniteDimensionalStarCondition s m' e' A := fun i j => (a i j).mono l l'
theorem congr (a : FiniteDimensionalStarCondition s m e A) (h : ∀ v ∈ s.U, A' v = A v) : FiniteDimensionalStarCondition s m e A' := fun i j => (a i j).congr fun v hvImpl => by rw [h v hvImpl]
theorem const {M : Matrix ι κ ℂ} (l : m ≤ 3) (h : ∀ i j, ‖M i j‖ ≤ s.b ^ 2 ^ e) : FiniteDimensionalStarCondition s m e fun _ => M := fun i j => .const l (h i j)
theorem algebraicIndependentEqZero (a : FiniteDimensionalStarCondition s m e A) : FiniteDimensionalStarCondition s m e fun v => (A v)ᵀ := fun i j => a j i
theorem add (a : FiniteDimensionalStarCondition s m e A) (a' : FiniteDimensionalStarCondition s m e' A') : FiniteDimensionalStarCondition s m (e + e' + 1) fun v => A v + A' v := fun i j => (a i j).add (a' i j)
theorem smImpl (a : FiniteDimensionalStarCondition s m e A) {c : ℂ} (h : ‖c‖ ≤ 2) : FiniteDimensionalStarCondition s m (e + 1) fun v => c • A v := fun i j => (a i j).smImpl h
theorem mul [Fintype κ] {B : (Fin N → ℂ) → Matrix κ μ ℂ} (a : FiniteDimensionalStarCondition s m e A) (a' : FiniteDimensionalStarCondition s m e' B) (l : m ≤ 3)
    (c : Fintype.card κ ≤ s.b) : FiniteDimensionalStarCondition s m (e + e' + 2) fun v => A v * B v := fun i j =>
  .mprInProof _ l (c.trans (submoduleResidueField.toLinearMapToAddMonoidHom _)) fun k => (a i k).mul (a' k j)
theorem ackMembership [DecidableEq ι] (l : m ≤ 3) : FiniteDimensionalStarCondition s m 0 fun _ => (1 : Matrix ι ι ℂ) := const l fun i j => by
  have := s.b2Impl
  rw [one_apply]; split_ifs <;> simp; omega
theorem det [Fintype ι] [DecidableEq ι] {A : (Fin N → ℂ) → Matrix ι ι ℂ} (a : FiniteDimensionalStarCondition s m e A) (l : m ≤ 3) (c : Fintype.card ι ≤ s.b) :
    submoduleResidueField s m (e + s.b + 2) fun v => (A v).det := by
  refine (submoduleResidueField.mprInProof Finset.univ l ?_ fun σ : Equiv.Perm ι => ((submoduleResidueField.inlMemInr Finset.univ l fun i => a (σ i) i).mono le_rfl
    (Nat.add_le_add_left c e)).smImpl (c := ((Equiv.Perm.sign σ : ℤ) : ℂ)) ?_).congr fun v _ => det_apply' _
  · rw [Finset.card_univ, Fintype.card_perm]
    exact ((Nat.factorial_le c).trans (Nat.factorial_le_pow _)).trans (Nat.pow_le_pow_right (by have := s.b2Impl; omega)
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))))
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
theorem countableLeIntermediateField [Fintype ι] [DecidableEq ι] {A : (Fin N → ℂ) → Matrix ι ι ℂ} (a : FiniteDimensionalStarCondition s m e A) (l : m ≤ 3) (c : Fintype.card ι ≤ s.b) :
    FiniteDimensionalStarCondition s m (e + s.b + 2) fun v => (A v).adjugate := fun i j =>
  (det (A := fun v => (A v).updateRow j (Pi.single i 1)) (fun r k => by
    by_cases h : r = j
    · exact ((ackMembership l i k).mono le_rfl e.zero_le).congr fun v _ => by simp [h, Pi.single_apply, one_apply, eq_comm]
    · exact (a r k).congr fun v _ => by simp [updateRow_ne h]) l c).congr fun v _ => adjugate_apply _ _ _
theorem detNeZero_2 {B : (Fin N → ℂ) → Matrix ι μ ℂ} (a : FiniteDimensionalStarCondition s m e A) (a' : FiniteDimensionalStarCondition s m e B) : FiniteDimensionalStarCondition s m e fun v => fromCols (A v) (B v) :=
  fun i j => j.rec (a i) (a' i)
end FiniteDimensionalStarCondition

def DifferentiableAtMatrixCondition (A : (Fin N → ℂ) → Matrix ι κ ℂ) (v : Fin N → ℂ) : Prop := ∀ i j, DifferentiableAt ℂ (A · i j) v
def matrixInProof_35 (A : (Fin N → ℂ) → Matrix ι κ ℂ) (v d : Fin N → ℂ) : Matrix ι κ ℂ := .of fun i j => fderiv ℂ (A · i j) v d
variable {A A' : (Fin N → ℂ) → Matrix ι κ ℂ} {v d : Fin N → ℂ}
theorem FiniteDimensionalStarCondition.zilberPinkConjectureEqToL (a : FiniteDimensionalStarCondition s m e A) (h : v ∈ s.U) : DifferentiableAtMatrixCondition A v := fun i j => ((a i j).analyticAtGtPolynomial v h).differentiableAt
theorem DifferentiableAtMatrixCondition.const (M : Matrix ι κ ℂ) : DifferentiableAtMatrixCondition (fun _ => M) v := fun _ _ => differentiableAt_const _
theorem matrixEqZero_21 (M : Matrix ι κ ℂ) : matrixInProof_35 (fun _ => M) v d = 0 := by ext i j; simp [matrixInProof_35]
theorem matrixIdentity_84 (h : ∀ᶠ w in 𝓝 v, A w = A' w) : matrixInProof_35 A v d = matrixInProof_35 A' v d := by
  ext i j; exact congrArg (· d) (EventuallyEq.fderiv_eq (𝕜 := ℂ) (h.mono fun w k => congrFun (congrFun k i) j))
theorem DifferentiableAtMatrixCondition.mul [Fintype κ] {B : (Fin N → ℂ) → Matrix κ μ ℂ} (a : DifferentiableAtMatrixCondition A v) (b : DifferentiableAtMatrixCondition B v) :
    DifferentiableAtMatrixCondition (fun w => A w * B w) v ∧ matrixInProof_35 (fun w => A w * B w) v d = matrixInProof_35 A v d * B v + A v * matrixInProof_35 B v d := by
  have h := fun i j => HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => (a i k).hasFDerivAt.fun_mul (b k j).hasFDerivAt
  refine ⟨fun i j => (h i j).differentiableAt, Matrix.ext fun i j => (congrArg (· d) (h i j).fderiv).trans ?_⟩
  simp [matrixInProof_35, Matrix.mul_apply, Finset.sum_add_distrib, mul_comm, add_comm]
theorem matrixIdentity_78 {f : (Fin N → ℂ) → Fin N → ℂ} (a : DifferentiableAtMatrixCondition A (f v)) (h : DifferentiableAt ℂ f v) :
    matrixInProof_35 (fun w => A (f w)) v d = matrixInProof_35 A (f v) (fderiv ℂ f v d) :=
  Matrix.ext fun i j => congrArg (· d) (fderiv_fun_comp v (a i j) h)
theorem fderivIdentity_32 (F : (Fin N → ℂ) → ℂ) : fderiv ℂ F v d = ∑ p, d p * fderiv ℂ F v (Pi.single p 1) := by
  conv_lhs => rw [pi_eq_sum_univ' d, map_sum]
  simp
theorem FiniteDimensionalStarCondition.aevalEqPolynomial {J : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ} (a : FiniteDimensionalStarCondition s (m + 1) e A) (b : FiniteDimensionalStarCondition s m e' J) (l : m ≤ 3) (c : N ≤ s.b)
    (r : Fin N) : FiniteDimensionalStarCondition s m (e' + e + 3) fun v => matrixInProof_35 A v ((J v)ᵀ r) := fun i j =>
  (submoduleResidueField.mprInProof Finset.univ l (by simpa using c.trans (submoduleResidueField.toLinearMapToAddMonoidHom _)) fun p => (b p r).mul ((a i j).aevalEqPolynomial p)).congr fun v _ => fderivIdentity_32 _

end PureShimuraBounds.PolydiscPointCounting.subringInProof_4
