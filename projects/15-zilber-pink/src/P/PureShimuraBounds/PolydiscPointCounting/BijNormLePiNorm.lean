import P.PureShimuraBounds.PolydiscPointCounting.MatrixSubmoduleGtMul
import P.PureShimuraBounds.PolydiscPointCounting.MapsToCondition
import P.PureShimuraVarieties.DerivativeEstimates.LamNeZero

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.subringInProof_4
open PureShimura PureShimura.L Matrix Complex Filter Topology Metric
open PureShimura.MonodromyFramework (arithmeticEqMvPolynomial)
open PureShimura.MonodromyFramework.ExistsGtDetOneAddMulCommTheory (powGtMem)
variable {D : Dt} (K : GaloisActionOnPoints.HasDerivAtCondition D) {M b r : ℕ} (k : ℕ) (θ : MatrixMvPolynomialCondition D.n ℝ → V r) (J : Fin (K.N + 1) → Fin r)

def Wf : MatrixMvPolynomialCondition D.n ℝ → ℂ := AdelicGaloisAction.pderivDivisibility K.toMatrixIsOpenConvexIsConnectedData fun i x => θ x (J i)
def psImpl (y : MatrixMvPolynomialCondition D.n ℝ) : V (r + 1) := Fin.cons (θ y (J 0) ^ (k * (K.N + 1) + 1) / Wf K θ J y ^ k) fun i => θ y i / θ y (J 0)
def relIndexIdentity (y : MatrixMvPolynomialCondition D.n ℝ) : ℂ := θ y (J 0) * Wf K θ J y ^ k
def sumIffAeval (i : Fin K.N) (v : Fin K.N → ℂ) : ℂ := θ (K.pt v) (J i.succ) / θ (K.pt v) (J 0)
def matrixLog (b : ℕ) (y : MatrixMvPolynomialCondition D.n ℝ) : ℝ := b * (1 + (‖y‖ + ‖psImpl K k θ J y‖))
theorem submoduleResidueField.pow {N m e : ℕ} {s : mvPolynomialInProof_2 N} {F : (Fin N → ℂ) → ℂ} (a : submoduleResidueField s m e F) (j : ℕ) : submoduleResidueField s m (e + j) fun v => F v ^ j := by
  simpa using submoduleResidueField.inlMemInr (Finset.range j) a.1 fun _ => a
theorem instValuationSubringMax {k N b : ℕ} (h : 1 ≤ b) (cardFactorial : k ≤ b) (n : N ≤ b) : k * (N + 1) + 3 ≤ 2 ^ (3 * b) ∧ N + N + N * N + b ≤ 2 ^ (3 * b) ∧
    (b + 2) * b ≤ 2 ^ (3 * b) := by
  have a : (b + 1) ^ 3 ≤ 2 ^ (3 * b) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self 3
  have c := Nat.mul_le_mul cardFactorial (Nat.add_le_add_right n 1)
  have d := Nat.mul_le_mul n n
  have e : (b + 1) ^ 3 = b * b * b + 3 * (b * b) + 3 * b + 1 := by ring
  rw [mul_add b] at c
  rw [add_mul]
  omega
theorem expBound_3 : K.N ≤ D.n := by
  have := rank_mul_le_left K.A K.B
  rw [K.differentiableOnIdentity.1, rank_one, Fintype.card_fin] at this
  exact this.trans (rank_le_width _)
variable {k θ}
theorem isDedekindDomainNeIsIntegral (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (hb : 16 ≤ b) (n : D.n ≤ b) (matrixValuationSubring : matrixInProof_61 D K b) (cardFactorial : k + 1 ≤ b) (isHomogeneousIdentity : ∀ i, (θ · i) ∈ D.castGtDet)
    (weightInProof : Wf K θ J ∈ D.castGtDet) (nu : ∀ y ∈ D.X, ‖θ y‖ ≤ finrankEqSubmodule b ‖y‖ ∧ 1 ≤ finrankEqSubmodule b ‖y‖ * ‖θ y‖) : ∃ s : mvPolynomialInProof_2 K.N, s.b = b + 1 ∧
      (∀ F, F ∈ s.𝓗 ↔ (fun y => F (K.cd y)) ∈ D.castGtDet) ∧ s.U = {v ∈ K.Ω | relIndexIdentity K (k + 1) θ J (K.pt v) ≠ 0} ∧ s.Z = s.U ∧
      (∀ v, s.h v = relIndexIdentity K (k + 1) θ J (K.pt v) ∧ s.X v = (matrixLog K (k + 1) θ J b (K.pt v) ^ (b + 1)) ^ 2 ^ (3 * b + 3)) ∧
      (∀ p, submoduleResidueField s 3 0 (· p)) ∧ (∀ i, submoduleResidueField s 3 2 (sumIffAeval K θ J i)) ∧ (∀ v ∈ s.U, (arithmeticEqMvPolynomial (sumIffAeval K θ J) v).det ≠ 0) ∧
        submoduleResidueField s 3 (4 * s.b) fun v => (arithmeticEqMvPolynomial (sumIffAeval K θ J) v).det⁻¹ := by
  obtain ⟨𝓗, h1, h2, h3, h4⟩ := minpolyIdentity D K.toMatrixIsOpenConvexIsConnectedData
  have N := (expBound_3 K).trans n
  have mem : ∀ f ∈ D.castGtDet, (fun v => f (K.pt v)) ∈ 𝓗 := fun f m => (h1 _).2 (powGtMem m fun y hy => by rw [(K.bij.2 y hy).2.1])
  have analyticAtGtPolynomial : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F K.Ω := fun F m => ((h4 _).1 ((h1 F).1 m).1).congr K.op.1 fun v hvImpl => by
    show F _ = F _; rw [(K.bij.1 v hvImpl).2]
  have hLe_110 : (16 : ℝ) ≤ b := by exact_mod_cast hb
  have x1 : ∀ y, (b : ℝ) ≤ matrixLog K (k + 1) θ J b y ∧ b * (1 + ‖y‖) ≤ matrixLog K (k + 1) θ J b y ∧ ‖psImpl K (k + 1) θ J y‖ ≤ matrixLog K (k + 1) θ J b y :=
    fun y => by
      have := norm_nonneg y; have := norm_nonneg (psImpl K (k + 1) θ J y)
      exact ⟨by rw [matrixLog]; nlinarith, by rw [matrixLog]; nlinarith, by rw [matrixLog]; nlinarith⟩
  have x2Impl : ∀ y, finrankEqSubmodule b ‖y‖ * matrixLog K (k + 1) θ J b y ≤ matrixLog K (k + 1) θ J b y ^ (b + 1) ∧ (b : ℝ) ≤ finrankEqSubmodule b ‖y‖ := fun y => by
    have := norm_nonneg y
    exact ⟨by rw [pow_succ]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (x1 y).2.1 _) (by linarith [(x1 y).1]),
      le_trans (by nlinarith) (le_self_pow₀ (by nlinarith) (by omega))⟩
  have powBoundInProof_2 : ∀ y, 3 * finrankEqSubmodule b ‖y‖ ≤ matrixLog K (k + 1) θ J b y ^ (b + 1) := fun y => by nlinarith [(x1 y).1, (x2Impl y).1, (x2Impl y).2]
  have fromBlocksIdentity : ∀ p ∈ K.Ω, ∀ v ∈ closedBall p (3 / matrixLog K (k + 1) θ J b (K.pt p) ^ (b + 1)),
      v ∈ K.Ω ∧ ‖K.pt v - K.pt p‖ ≤ 1 ∧ ‖v‖ ≤ b + 1 := fun p z v hvImpl => by
    obtain ⟨g1, g2⟩ := matrixValuationSubring.fromBlocksIdentity _ (K.bij.1 p z).1
    rw [(K.bij.1 p z).2] at g1 g2
    have := (x2Impl (K.pt p)).2
    have d : dist v p ≤ (finrankEqSubmodule b ‖K.pt p‖)⁻¹ := le_trans hvImpl (by
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith [powBoundInProof_2 (K.pt p)]) (by linarith), one_mul]; exact powBoundInProof_2 _)
    exact ⟨(g2 v d).1, (g2 v d).2, norm_le_of_mem_closedBall (d.trans (inv_le_one_of_one_le₀ (by linarith))) |>.trans (by linarith)⟩
  let s : mvPolynomialInProof_2 K.N := ⟨𝓗, K.Ω, {v ∈ K.Ω | relIndexIdentity K (k + 1) θ J (K.pt v) ≠ 0}, 1, fun v => matrixLog K (k + 1) θ J b (K.pt v) ^ (b + 1), b + 1,
    K.op.1, analyticAtGtPolynomial, h2, ⟨one_mem _, fun _ _ => one_ne_zero⟩, by omega, fun p z => ⟨by
      push_cast; linarith [powBoundInProof_2 (K.pt p), (x2Impl (K.pt p)).2], fun v hvImpl => (fromBlocksIdentity p z.1 v hvImpl).1⟩⟩
  have T : ∀ i, submoduleResidueField s 3 1 fun v => θ (K.pt v) i := fun i => .subringLinearMap (mem _ (isHomogeneousIdentity i)) fun p z v hvImpl => by
    obtain ⟨a1, a2, -⟩ := fromBlocksIdentity p z.1 v hvImpl
    obtain ⟨c1, c2, -⟩ := x1 (K.pt p)
    have := norm_le_insert' (K.pt v) (K.pt p)
    refine (norm_le_pi_norm _ i).trans ((nu _ (K.bij.1 v a1).1).1.trans ((pow_le_pow_left₀ (by positivity)
      (show _ ≤ matrixLog K (k + 1) θ J b (K.pt p) ^ 2 by nlinarith) b).trans ?_))
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by linarith) (by omega)).trans_eq (pow_mul _ (b + 1) 2)
  have co : ∀ q, submoduleResidueField s 3 0 (· q) := fun q => .subringLinearMap (h3 q) fun p z v hvImpl => by
    rw [pow_zero, pow_one]
    exact (norm_le_pi_norm _ q).trans ((fromBlocksIdentity p z.1 v hvImpl).2.2.trans (by exact_mod_cast (s.fromBlocksIdentity p z).1))
  have mvPolynomialAddBound : ∀ v ∈ K.Ω, Wf K θ J (K.pt v) = (of fun i => Fin.cons (θ (K.pt v) (J i)) fun p =>
      fderiv ℂ (fun w => θ (K.pt w) (J i)) v (Pi.single p 1) : Matrix (Fin (K.N + 1)) (Fin (K.N + 1)) ℂ).det := fun v hvImpl => by
    rw [Wf, AdelicGaloisAction.pderivDivisibility, (K.bij.1 v hvImpl).2]
  have W : submoduleResidueField s 1 (b + 5) fun v => Wf K θ J (K.pt v) := ((FiniteDimensionalStarCondition.det (m := 2) (e := 2) (fun i => Fin.cases ((T (J i)).mono (by omega)
    one_le_two) fun p => (T (J i)).aevalEqPolynomial p) (by omega) ((Fintype.card_fin _).trans_le (Nat.succ_le_succ N))).congr mvPolynomialAddBound).mono one_le_two
      (by show 2 + (b + 1) + 2 ≤ _; omega)
  have T1 := fun i => (T i).mono (m' := 1) (e' := 3 * b) (by omega) (by omega)
  have a : submoduleResidueField s 1 (3 * b) fun v => relIndexIdentity K (k + 1) θ J (K.pt v) :=
    (((T (J 0)).mono (by omega) le_rfl).mul (W.pow (k + 1))).mono le_rfl (by omega)
  have hF : (fun v => relIndexIdentity K (k + 1) θ J (K.pt v)) ∈ 𝓗 := mul_mem (mem _ (isHomogeneousIdentity (J 0))) (pow_mem (mem _ weightInProof) (k + 1))
  have lo : ∀ p ∈ s.Z, 1 ≤ s.X p ^ 2 ^ (3 * b) * ‖relIndexIdentity K (k + 1) θ J (K.pt p)‖ := fun p z => by
    have X := logLeSubmodule z
    have n0 := left_ne_zero_of_mul z.2
    have n1 := right_ne_zero_of_mul z.2
    obtain ⟨c1, -, c3Impl⟩ := x1 (K.pt p)
    obtain ⟨d1, d2⟩ := x2Impl (K.pt p)
    have t : ‖θ (K.pt p)‖ ≤ matrixLog K (k + 1) θ J b (K.pt p) * ‖θ (K.pt p) (J 0)‖ := (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith)
      (norm_nonneg _))).2 fun i => by
        rw [← div_le_iff₀ (norm_pos_iff.2 n0), ← norm_div]; exact (norm_le_pi_norm (psImpl K (k + 1) θ J (K.pt p)) i.succ).trans c3Impl
    have t1 : 1 ≤ s.X p * ‖θ (K.pt p) (J 0)‖ := (nu _ (K.bij.1 p z.1).1).2.trans ((mul_le_mul_of_nonneg_left t (by linarith)).trans
      ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right d1 (norm_nonneg _))))
    have w : ‖psImpl K (k + 1) θ J (K.pt p) 0‖ ≤ s.X p := (norm_le_pi_norm _ 0).trans (c3Impl.trans (le_trans (by nlinarith) d1))
    have e : θ (K.pt p) (J 0) ^ ((k + 1) * (K.N + 1) + 1 + 1) = psImpl K (k + 1) θ J (K.pt p) 0 * relIndexIdentity K (k + 1) θ J (K.pt p) := by
      rw [psImpl, Fin.cons_zero, relIndexIdentity, mul_left_comm, div_mul_cancel₀ _ n1, pow_succ']
    have u := one_le_pow₀ (n := (k + 1) * (K.N + 1) + 1 + 1) t1
    rw [mul_pow, ← norm_pow, e, norm_mul, ← mul_assoc] at u
    refine u.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left w (by positivity)).trans ?_) (norm_nonneg _))
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by linarith) (instValuationSubringMax (by omega) cardFactorial N).1
  have T2Impl := fun i => locInProof_21 hF a lo (mem _ (isHomogeneousIdentity i)) (T1 i)
  have IsOpenConvexCondition := locInProof_21 hF a lo (mem _ weightInProof) (W.mono le_rfl (by omega))
  have InlIdentityReprCondition := locInProof_21 hF a lo (pow_mem (mem _ weightInProof) (k + 1)) ((W.pow (k + 1)).mono le_rfl (by omega))
  have hi := submoduleEqZ_2 hF a lo
  have disjointCen : ∀ v ∈ (detLog hF a lo).U, Wf K θ J (K.pt v) = θ (K.pt v) (J 0) ^ (K.N + 1) * (arithmeticEqMvPolynomial (sumIffAeval K θ J) v).det := fun v hvImpl =>
    (mvPolynomialAddBound v hvImpl.1).trans (MonodromyFramework.fderivIdentity_15 (analyticAtGtPolynomial _ (mem _ (isHomogeneousIdentity (J 0))) v hvImpl.1) (fun i => analyticAtGtPolynomial _ (mem _ (isHomogeneousIdentity (J i.succ))) v hvImpl.1)
      (left_ne_zero_of_mul hvImpl.2) rfl fun _ => rfl)
  have nz : ∀ v ∈ (detLog hF a lo).U, θ (K.pt v) (J 0) ≠ 0 ∧ Wf K θ J (K.pt v) ≠ 0 := fun v hvImpl =>
    ⟨left_ne_zero_of_mul hvImpl.2, ne_zero_pow k.succ_ne_zero (right_ne_zero_of_mul hvImpl.2)⟩
  refine ⟨detLog hF a lo, rfl, h1, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun q => locInProof_21 hF a lo (h3 q) ((co q).mono (by omega) (by omega)),
    fun i => (((T2Impl (J i.succ)).mul InlIdentityReprCondition).mul hi).congr fun v hvImpl => ?_, fun v hvImpl => right_ne_zero_of_mul (disjointCen v hvImpl ▸ (nz v hvImpl).2),
    (((((T2Impl (J 0)).pow (K.N + 2)).mul (IsOpenConvexCondition.pow k)).mul hi).mono le_rfl (by show _ ≤ 4 * (b + 1); omega)).congr fun v hvImpl => ?_⟩
  · obtain ⟨n0, n1⟩ := nz v hvImpl
    simp only [sumIffAeval, relIndexIdentity, Pi.pow_apply]; field_simp
  · obtain ⟨n0, n1⟩ := nz v hvImpl
    have := disjointCen v hvImpl
    refine inv_eq_of_mul_eq_one_right ?_
    simp only [relIndexIdentity]; field_simp
    rw [pow_succ (Wf K θ J _), this]; ring

end PureShimuraBounds.PolydiscPointCounting.subringInProof_4
