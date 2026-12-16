import P.PadicFrobeniusMethod.FrobeniusEigenvalues.LowerTriple
import P.MixedShimuraVarieties.ThetaFormComparison.CommuteRefl
import P.PureShimuraBounds.PolydiscPointCounting.ContainsSpecialLinear
import P.PureShimuraBounds.PolydiscPointCounting.RowCoordinates2
import P.PureShimuraBounds.ZariskiClosureBounds.IsIntegralLeadingCoeffSmulCoeNnnorm

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.OfNatLePowThreeTheory
open PureShimura PureShimura.L Matrix
variable {K : Type} [Field K] [CharZero K]
section
variable {n : ℕ} {A E F H H' : FlipCondition n K} {u v : MatrixMvPolynomialCondition n K} {l : ℤ}

def ModelSpecCondition_2 (H : FlipCondition n K) (v : MatrixMvPolynomialCondition n K) : Prop := H *ᵥ H *ᵥ H *ᵥ H *ᵥ H *ᵥ v = (5 : K) • H *ᵥ H *ᵥ H *ᵥ v - (4 : K) • H *ᵥ v
def mvPowerSeriesDvdDiagonal (H : FlipCondition n K) (c : ℤ) (v w : MatrixMvPolynomialCondition n K) : MatrixMvPolynomialCondition n K := H *ᵥ w + (c : K) • v
def inlGtInr (H : FlipCondition n K) (l : ℤ) (v : MatrixMvPolynomialCondition n K) : MatrixMvPolynomialCondition n K :=
  (24 : K)⁻¹ • mvPowerSeriesDvdDiagonal H (l ^ 4 - 5 * l ^ 2 + 4) v (mvPowerSeriesDvdDiagonal H (l ^ 3 - 5 * l) v (mvPowerSeriesDvdDiagonal H (l ^ 2 - 5) v (mvPowerSeriesDvdDiagonal H l v v)))
theorem mulEqW (p : ModelSpecCondition_2 H v) (b : |l| ≤ 2) : H *ᵥ inlGtInr H l v = (l : K) • inlGtInr H l v := by
  simp only [inlGtInr, mvPowerSeriesDvdDiagonal, mulVec_add, mulVec_smul]
  rw [p]
  obtain ⟨b, c⟩ := abs_le.1 b
  interval_cases l <;> (push_cast; module)
theorem vMemW_6 (H : FlipCondition n K) {W : Submodule K (MatrixMvPolynomialCondition n K)} (h : ∀ l : ℤ, |l| ≤ 2 → inlGtInr H l v ∈ W) : v ∈ W := by
  have : v = inlGtInr H (-2) v + (-4 : K) • inlGtInr H (-1) v + (6 : K) • inlGtInr H 0 v + (-4 : K) • inlGtInr H 1 v + inlGtInr H 2 v := by
    simp only [inlGtInr, mvPowerSeriesDvdDiagonal, mulVec_add, mulVec_smul]; push_cast; module
  rw [this]
  exact W.add_mem (W.add_mem (W.add_mem (W.add_mem (h _ (by decide)) (W.smul_mem _ (h _ (by decide))))
    (W.smul_mem _ (h _ (by decide)))) (W.smul_mem _ (h _ (by decide)))) (h _ (by decide))
theorem mulVecAddMulVecSmulEq_2 {μ : K} (c : ∀ v, A *ᵥ H *ᵥ v = H *ᵥ A *ᵥ v) (w : A *ᵥ v = μ • v) : A *ᵥ inlGtInr H l v = μ • inlGtInr H l v := by
  simp only [inlGtInr, mvPowerSeriesDvdDiagonal, mulVec_add, mulVec_smul, c, w]; module
theorem uIdentity_24 {μ : K} (c : ∀ v, A *ᵥ H *ᵥ v = H *ᵥ A *ᵥ v - μ • A *ᵥ v) (w : A *ᵥ v = u) (q : H *ᵥ u = (μ - 2) • u) :
    A *ᵥ inlGtInr H (-2) v = u := by
  simp only [inlGtInr, mvPowerSeriesDvdDiagonal, mulVec_add, mulVec_sub, mulVec_smul, c, w, q]; push_cast; module
theorem matrixAckMembership (p : ModelSpecCondition_2 H v) (w : H *ᵥ v = (l : K) • v) (b : 2 < |l|) : v = 0 := by
  have z : (((l + 2) * (l + 1) * l * (l - 1) * (l - 2) : ℤ) : K) ≠ 0 := Int.cast_ne_zero.2 (by
    simp only [ne_eq, mul_eq_zero, not_or]; rcases lt_abs.1 b with b | b <;> omega)
  simp only [ModelSpecCondition_2, w, mulVec_smul] at p
  refine (smul_eq_zero.1 ?_).resolve_left z
  push_cast
  linear_combination (norm := module) p

variable (e3Impl : ∀ v, E *ᵥ E *ᵥ E *ᵥ v = 0) (efImpl : ∀ v, E *ᵥ F *ᵥ v = F *ᵥ E *ᵥ v + H *ᵥ v)
  (he : ∀ v, H *ᵥ E *ᵥ v = E *ᵥ H *ᵥ v + (2 : K) • E *ᵥ v)
include e3Impl efImpl he
theorem arrIdentity (v) : E *ᵥ E *ᵥ H *ᵥ v = (-2 : K) • E *ᵥ E *ᵥ v := by
  have := e3Impl (F *ᵥ v)
  simp only [efImpl, he, mulVec_add, mulVec_smul] at this
  rw [e3Impl, mulVec_zero] at this
  linear_combination (norm := module) (3 : K)⁻¹ • this
theorem subIdentity_217 (z : E *ᵥ E *ᵥ v = 0) : H *ᵥ H *ᵥ E *ᵥ v = (3 : K) • H *ᵥ E *ᵥ v - (2 : K) • E *ᵥ v := by
  have : H *ᵥ E *ᵥ E *ᵥ F *ᵥ v = (2 : K) • E *ᵥ E *ᵥ F *ᵥ v := by
    generalize F *ᵥ v = w
    simp only [he, mulVec_add, mulVec_smul, arrIdentity e3Impl efImpl he]; module
  simp only [efImpl, he, mulVec_add, mulVec_smul, z, mulVec_zero] at this ⊢
  linear_combination (norm := module) (2 : K)⁻¹ • this
theorem valueEqZero_319 (z : E *ᵥ v = 0) : H *ᵥ H *ᵥ H *ᵥ v = (3 : K) • H *ᵥ H *ᵥ v - (2 : K) • H *ᵥ v := by
  have e : E *ᵥ F *ᵥ v = H *ᵥ v := by rw [efImpl, z, mulVec_zero, zero_add]
  refine e ▸ subIdentity_217 e3Impl efImpl he ?_
  simpa only [e, z, mulVec_zero, smul_zero, add_zero] using (he v).symm
theorem mulVecAddMulVecSub (z : E *ᵥ (H *ᵥ v + (2 : K) • v) = 0) : ModelSpecCondition_2 H v := by
  have k := valueEqZero_319 e3Impl efImpl he z
  have k' := congrArg (H *ᵥ ·) k
  simp only [ModelSpecCondition_2, mulVec_add, mulVec_sub, mulVec_smul] at k k' ⊢
  linear_combination (norm := module) k + k'
theorem hasDerivAtGtAeval (v) : E *ᵥ (H *ᵥ H *ᵥ H *ᵥ v + (3 : K) • H *ᵥ H *ᵥ v + (2 : K) • H *ᵥ v) = 0 := by
  have := subIdentity_217 e3Impl efImpl he (v := H *ᵥ v + (2 : K) • v) (by simp only [mulVec_add, mulVec_smul, arrIdentity e3Impl efImpl he]; module)
  simp only [he, mulVec_add, mulVec_smul] at this ⊢
  linear_combination (norm := module) this
theorem mulVecAddMulVecSmul (v) : ModelSpecCondition_2 H (H *ᵥ v) := by
  have k := valueEqZero_319 e3Impl efImpl he (hasDerivAtGtAeval e3Impl efImpl he v)
  simp only [ModelSpecCondition_2, mulVec_add, mulVec_smul] at k ⊢
  linear_combination (norm := module) k
variable (hf : ∀ v, H *ᵥ F *ᵥ v = F *ᵥ H *ᵥ v - (2 : K) • F *ᵥ v)
include hf
theorem sq0Impl (z : H *ᵥ H *ᵥ v = 0) : H *ᵥ v = 0 := by
  have h1 : E *ᵥ H *ᵥ v = 0 := by
    have := hasDerivAtGtAeval e3Impl efImpl he v
    simp only [z, mulVec_add, mulVec_smul, mulVec_zero] at this
    linear_combination (norm := module) (2 : K)⁻¹ • this
  have h2 : E *ᵥ E *ᵥ v = 0 := by
    have := arrIdentity e3Impl efImpl he v
    rw [h1, mulVec_zero] at this
    linear_combination (norm := module) (2 : K)⁻¹ • this
  have h3 : F *ᵥ H *ᵥ v = 0 := by
    have := mulVecAddMulVecSmul e3Impl efImpl he (F *ᵥ v)
    simp only [ModelSpecCondition_2, hf, z, mulVec_sub, mulVec_smul, mulVec_zero] at this
    linear_combination (norm := module) (-48 : K)⁻¹ • this
  have h4 : F *ᵥ F *ᵥ v = 0 := by
    have := mulVecAddMulVecSmul e3Impl efImpl he (F *ᵥ F *ᵥ v)
    simp only [ModelSpecCondition_2, hf, h3, mulVec_sub, mulVec_smul, mulVec_zero] at this
    linear_combination (norm := module) (2880 : K)⁻¹ • this
  have h5 : E *ᵥ E *ᵥ F *ᵥ F *ᵥ v = 0 := by rw [h4, mulVec_zero, mulVec_zero]
  simp only [efImpl, he, hf, h1, h2, h3, mulVec_add, mulVec_sub, mulVec_smul, mulVec_zero] at h5
  linear_combination (norm := module) (-2 : K)⁻¹ • h5
theorem primrecGt (v) : ModelSpecCondition_2 H v := by
  have k := mulVecAddMulVecSmul e3Impl efImpl he v
  have := sq0Impl e3Impl efImpl he hf (v := H *ᵥ H *ᵥ H *ᵥ H *ᵥ v - (5 : K) • H *ᵥ H *ᵥ v + (4 : K) • v) (by
    simp only [ModelSpecCondition_2, mulVec_add, mulVec_sub, mulVec_smul] at k ⊢; linear_combination (norm := module) k)
  simp only [ModelSpecCondition_2, mulVec_add, mulVec_sub, mulVec_smul] at this ⊢
  linear_combination (norm := module) this
end

variable {D : Dt}
section
variable {e h f x v : MatrixMvPolynomialCondition D.n K} {μ ν : K}
def SpanBoundArithmeticActionCondition (e h f : MatrixMvPolynomialCondition D.n K) : Prop := ad D.L K e ^ 3 = 0 ∧ ad D.L K e *ᵥ f = h ∧
  ad D.L K h *ᵥ e = (2 : K) • e ∧ ad D.L K h *ᵥ f = -((2 : K) • f)
omit [CharZero K] in
theorem c3Impl (t : ad D.L K e ^ 3 = 0) (v) : ad D.L K e *ᵥ ad D.L K e *ᵥ ad D.L K e *ᵥ v = 0 := by
  rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', t, zero_mulVec]
omit [CharZero K] in
theorem cbImpl (t : ad D.L K e *ᵥ f = h) (v) : ad D.L K e *ᵥ ad D.L K f *ᵥ v = ad D.L K f *ᵥ ad D.L K e *ᵥ v + ad D.L K h *ᵥ v := by
  rw [arithmeticEqMvPolynomial, t, add_comm]
omit [CharZero K] in
theorem padicIntDistinct (t : ad D.L K h *ᵥ e = μ • e) (v) : ad D.L K h *ᵥ ad D.L K e *ᵥ v = ad D.L K e *ᵥ ad D.L K h *ᵥ v + μ • ad D.L K e *ᵥ v := by
  rw [cbImpl t, matrixMapSmulEq, smul_mulVec]
omit [CharZero K] in
theorem addIdentity_767 (t : ad D.L K h *ᵥ e = μ • e) (s : ad D.L K h *ᵥ v = ν • v) :
    ad D.L K h *ᵥ ad D.L K e *ᵥ v = (ν + μ) • ad D.L K e *ᵥ v := by rw [padicIntDistinct t, s, mulVec_smul, add_smul]
omit [CharZero K] in
theorem comapIffValuation_2 (t : ad D.L K h *ᵥ e = 0) (v) : ad D.L K h *ᵥ ad D.L K e *ᵥ v = ad D.L K e *ᵥ ad D.L K h *ᵥ v := by
  rw [cbImpl t, valueEqZero, zero_mulVec, add_zero]
theorem primrecGtNegMulVec (t : SpanBoundArithmeticActionCondition e h f) (v) : ModelSpecCondition_2 (ad D.L K h) v := primrecGt (c3Impl t.1) (cbImpl t.2.1) (padicIntDistinct t.2.2.1) (fun v => by
  rw [cbImpl t.2.2.2, matrixMapNegEq, matrixMapSmulEq, neg_mulVec, smul_mulVec, sub_eq_add_neg]) v
theorem mulVecMulVecNegSmul (t : ad D.L K e ^ 3 = 0) (s : (ad D.L K e * ad D.L K e) *ᵥ f = (-2 : K) • e) :
    SpanBoundArithmeticActionCondition e (ad D.L K e *ᵥ f) (inlGtInr (ad D.L K (ad D.L K e *ᵥ f)) (-2) f) := by
  have w : ad D.L K (ad D.L K e *ᵥ f) *ᵥ e = (2 : K) • e := by rw [mulVecDotProductEq, mulVec_mulVec, s, neg_smul, neg_neg]
  refine ⟨t, uIdentity_24 (fun v => eq_sub_of_add_eq (padicIntDistinct w v).symm) rfl (by rw [valueEqZero_5, sub_self, zero_smul]), w, ?_⟩
  rw [mulEqW (mulVecAddMulVecSub (c3Impl t) (cbImpl rfl) (padicIntDistinct w) (by rw [mulVec_add, mulVec_smul, ← padicIntDistinct w, valueEqZero_5])) (by decide)]
  push_cast; module
theorem submoduleLog (t : SpanBoundArithmeticActionCondition e h f) (o : ∀ l : ℤ, -1 ≤ l → ∀ w, ad D.L K h *ᵥ w = (l : K) • w → w ⬝ᵥ isKillingDistinct D.L K *ᵥ x = 0) :
    ad D.L K h *ᵥ x = (2 : K) • x := by
  refine sub_eq_zero.1 (ChevalleyGroups.Jm.mulEqZero (detNeZero D.mem) fun v => ?_)
  refine vMemW_6 (ad D.L K h) (W := LinearMap.ker ((dotProductBilin K K).flip _)) fun l b => ?_
  have g := mulEqW (primrecGtNegMulVec t v) b
  show inlGtInr _ l v ⬝ᵥ _ = 0
  generalize inlGtInr _ l v = w at g
  have k := vecMulTransposeDotProductMulVecEq (L := D.L) h w x
  rw [g, smul_dotProduct] at k
  rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, ← neg_eq_iff_eq_neg.2 k]
  rcases (abs_le.1 b).1.eq_or_lt with rfl | c
  · push_cast; module
  · rw [o l c w g]; module
theorem mvPolynomialEqAdjoin {h₁ h₂ : MatrixMvPolynomialCondition D.n K} {l₁ l₂ : ℤ} (t : ad D.L K e *ᵥ f = h) (p₁ : ∀ v, ModelSpecCondition_2 (ad D.L K h₁) v) (p₂ : ∀ v, ModelSpecCondition_2 (ad D.L K h₂) v)
    (w₁ : ad D.L K h₁ *ᵥ e = (2 : K) • e) (w₂ : ad D.L K h₂ *ᵥ f = (-2 : K) • f) (v₁ : ad D.L K h₁ *ᵥ v = (l₁ : K) • v)
    (v₂ : ad D.L K h₂ *ᵥ v = (l₂ : K) • v) (b₁ : 0 < l₁) (b₂ : l₂ < 0) : ad D.L K h *ᵥ v = 0 := by
  have := cbImpl t v
  rw [matrixAckMembership (l := l₁ + 2) (p₁ (ad D.L K e *ᵥ v)) (by push_cast; exact addIdentity_767 w₁ v₁) (lt_abs.2 (.inl (by omega))),
    matrixAckMembership (l := l₂ + -2) (p₂ (ad D.L K f *ᵥ v)) (by push_cast; exact addIdentity_767 w₂ v₂) (lt_abs.2 (.inr (by omega))), mulVec_zero, mulVec_zero, zero_add] at this
  exact this.symm
end

open PureShimuraBounds.B PureShimuraBounds.B.TopHidingTheory Finset
open SiegelOptimalBounds (E)
variable {R Q j k a : ℕ} {e x v w : MatrixMvPolynomialCondition D.n ℚ} {q : ℚ}
theorem matrixInProof_186 (h : IsAlgebraicSubringCondition R q) : matrixInProof_38 R q := by
  obtain ⟨P, p0, d, c, e⟩ := h
  refine ⟨?_, K.OptMemAlgebraicClosureIffTheory.den p0 c e⟩
  obtain ⟨P', p1, -, c', e'⟩ := K.OptMemAlgebraicClosureIffTheory.fderivIdentity p0 c d e
  obtain rfl | z := eq_or_ne q 0
  exacts [Nat.zero_le _, Rat.den_inv_of_ne_zero z ▸ K.OptMemAlgebraicClosureIffTheory.den p1 c' e']
open Polynomial in
theorem halImpl (h : matrixInProof_38 R q) : IsAlgebraicSubringCondition R q := by
  have a0 : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.2 q.den_nz
  refine ⟨C (q.den : ℤ) * X + C (-q.num), fun z => a0 ((leadingCoeff_linear a0).symm.trans (leadingCoeff_eq_zero.2 z)),
    natDegree_linear_le.trans (q.den_pos.trans_le h.2), fun i => ?_, by simp⟩
  have := h.1
  have := h.2
  rw [coeff_add, coeff_C_mul, coeff_X, coeff_C, Int.abs_eq_natAbs]
  split_ifs <;> omega
theorem submoduleSubfield_2 (g : ContainsSpecialLinearImpl R) (l : k ≤ 9 * (R * R)) : E k R ≤ A 1 R := by
  have t : ∀ x j, SiegelOptimalBounds.iteratedTower j x ≤ ack 4 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 4 x).le
    | succ j i =>
      have := Nat.pow_le_pow_right two_pos i
      have := Nat.two_pow_pos (ack 4 (x + j))
      rw [SiegelOptimalBounds.addEqPow, ← add_assoc, show ack 4 (x + j + 1) = ack 3 (ack 4 (x + j)) from ack_succ_succ 3 _, ack_three, pow_add]
      omega
  have u : ∀ k, E k R ≤ ack 5 (R + 2 * k) := fun k => by
    induction k with
    | zero => exact (lt_ack_right 5 R).le
    | succ k i =>
      rw [SiegelOptimalBounds.addIdentity_47, show R + 2 * (k + 1) = R + 2 * k + 1 + 1 from rfl, ack_succ_succ 4, ack_succ_succ 4]
      exact (t _ _).trans (ack_mono_right 4 ((show _ ≤ ack 2 (ack 5 (R + 2 * k)) by rw [ack_two]; omega).trans
        (ack_mono_left _ (show 2 ≤ 4 by omega))))
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 1 := ⟨R - 1, by unfold ContainsSpecialLinearImpl at g; omega⟩
  refine (u k).trans (le_of_le_of_eq (ack_mono_right 5 (le_trans ?_ ((N.polynomialIdentity_2 r).trans (N.factorialBound r)))) (ack_succ_succ 5 r).symm)
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (show 3 ≤ r + 3 by omega))
  have : 20 * (r + 3) ^ 2 ≤ (r + 3) * (r + 3) ^ 2 := Nat.mul_le_mul_right _ (by unfold ContainsSpecialLinearImpl at g; omega)
  nlinarith
theorem linearIndependentMemSubmodule {n : ℕ} {T : Set (MatrixMvPolynomialCondition n ℤ)} (h : ⊤ ≤ Submodule.span ℚ (zeroLocusGt '' T)) : ∃ P : FlipCondition n ℤ, P.det ≠ 0 ∧ ∀ i, Pᵀ i ∈ T := by
  obtain ⟨κ, f, -, s, l⟩ := exists_linearIndependent' ℚ fun w : T => zeroLocusGt w.1
  rw [Set.image_eq_range, ← s] at h
  let σ := (Pi.basisFun ℚ (Fin n)).indexEquiv (Module.Basis.mk l h)
  refine ⟨(of fun i => (f (σ i)).1)ᵀ, fun z => ?_, fun i => (f (σ i)).2⟩
  have : IsUnit (of fun i => zeroLocusGt (f (σ i)).1) := linearIndependent_rows_iff_isUnit.1 (l.comp σ σ.injective)
  rw [det_transpose] at z
  exact ((isUnit_iff_isUnit_det _).1 this).ne_zero ((Int.cast_det (R := ℚ) _).symm.trans ((congrArg _ z).trans Int.cast_zero))

def submoduleInProof_32 (R j : ℕ) (v : MatrixMvPolynomialCondition D.n ℚ) : Prop := ∀ i, matrixInProof_38 (E j R) (v i)
theorem submoduleInProof_32.mono (h : submoduleInProof_32 R j v) (l : j ≤ k) : submoduleInProof_32 R k v := fun i => logHeightBound_2 (h i) (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe l R)
theorem submoduleInProof_32.FinrankIdentityCondition_2 (h : submoduleInProof_32 R j v) (k i) : subgroupInProof_24 k (E j R) (v i) := .subInProof_2 (h i) le_rfl
theorem aevalIdentity_26 {c : ℤ} (b : |c| ≤ 99) : subgroupInProof_24 j Q c := ⟨99, mulHeightLeFinrank b (by decide), .ackBound⟩
theorem hvImpl (g : ContainsSpecialLinearImpl Q) (l : D.n ≤ Q) {M : FlipCondition D.n ℚ} (m : ProjectiveVarietiesCondition_4 j Q M) (b : ∀ i, subgroupInProof_24 j Q (v i)) (i) : subgroupInProof_24 (j + 4) Q ((M *ᵥ v) i) :=
  subgroupInProof_24.mprInProof g (.subInProof_2 ((Fintype.card_fin _).trans_le l)) fun i' => (m i i').mul (b i')
theorem prodMemF (g : ContainsSpecialLinearImpl Q) (l : D.n ≤ Q) {M : FlipCondition D.n ℚ} (m : ProjectiveVarietiesCondition_4 4 Q M) (b : ∀ i, subgroupInProof_24 0 Q (v i)) {c : ℤ} (d : |c| ≤ 99)
    (p : ∀ i, subgroupInProof_24 j Q (w i)) (i) : subgroupInProof_24 (j + 10) Q (mvPowerSeriesDvdDiagonal M c v w i) :=
  (hvImpl (j := j + 4) g l m.mono (fun i => (p i).mono) i).add ((aevalIdentity_26 d).mul (b i)).mono
variable (g : ContainsSpecialLinearImpl R) (s : MatrixDerivationCondition D.L R)
include g
theorem dNeAdd (h : submoduleInProof_32 R j v) : ∃ (d : ℚ) (w : MatrixMvPolynomialCondition D.n ℤ), d ≠ 0 ∧ zeroLocusGt w = d • v ∧ ∀ i, |w i| ≤ E (j + 1) R := by
  have p := (E j R).factorial_pos
  refine ⟨(E j R).factorial, fun i => (((E j R).factorial : ℚ) * v i).num, Nat.cast_ne_zero.2 p.ne', funext fun i => ?_, fun i => ?_⟩
  · obtain ⟨c, e⟩ := Nat.dvd_factorial (v i).den_pos (h i).2
    refine Rat.coe_int_num_of_den_eq_one ?_
    rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  · rw [Int.abs_eq_natAbs]
    exact Int.ofNat_le.2 ((subgroupInProof_24.mul ⟨_, ⟨by simp, p⟩, (SiegelOptimalBounds.Le.subInProof_2 (j := 0) le_rfl).primrecGtFactorial⟩ (h.FinrankIdentityCondition_2 2 i)).polynomialIdentity_2 g).1
include s
theorem subringInProof_156 (h : submoduleInProof_32 R j x) : ProjectiveVarietiesCondition_4 4 (E j R) (ad D.L ℚ x) := cardFinTransLe s (SiegelOptimalBounds.ContainsSpecialLinearImpl.E g j) (SiegelOptimalBounds.rBound j R) (h.FinrankIdentityCondition_2 0)
theorem submoduleInProof_258 (h : submoduleInProof_32 R j x) (b : submoduleInProof_32 R j v) : submoduleInProof_32 R (j + 1) (ad D.L ℚ x *ᵥ v) := fun i =>
  (hvImpl (SiegelOptimalBounds.ContainsSpecialLinearImpl.E g j) (SiegelOptimalBounds.cardLeMinpoly j s.1) (subringInProof_156 g s h) (b.FinrankIdentityCondition_2 4) i).polynomialIdentity_2 g
theorem submoduleInProof_599 (h : submoduleInProof_32 R j x) (b : submoduleInProof_32 R j v) {l : ℤ} (c : |l| ≤ 2) : submoduleInProof_32 R (j + 1) (inlGtInr (ad D.L ℚ x) l v) := fun i => by
  have t := fun j' w => @prodMemF D _ j' v w (SiegelOptimalBounds.ContainsSpecialLinearImpl.E g j) (SiegelOptimalBounds.cardLeMinpoly j s.1) _ (subringInProof_156 g s h) (b.FinrankIdentityCondition_2 0)
  obtain ⟨c, d⟩ := abs_le.1 c
  refine (subgroupInProof_24.mul ((aevalIdentity_26 (c := 24) (by decide)).imp fun _ a => ⟨unfoldLogHeightEq a.1, a.2⟩)
    (t _ _ ?_ (t _ _ ?_ (t _ _ ?_ (t _ _ ?_ (b.FinrankIdentityCondition_2 0)))) i)).polynomialIdentity_2 g <;> interval_cases l <;> decide
theorem submoduleIdentity_272 (h : submoduleInProof_32 R j e) (c : ad D.L ℚ e ^ 3 = 0) : ∃ z, submoduleInProof_32 R (j + 3) z ∧ (ad D.L ℚ e * ad D.L ℚ e) *ᵥ z = (-2 : ℚ) • e := by
  obtain ⟨z, hz'⟩ := ChevalleyGroups.Jm.mulEqE_2 (detNeZero D.mem) ⟨3, c⟩
  have n := fun j => (Fintype.card_fin _).trans_le (SiegelOptimalBounds.cardLeMinpoly j s.1)
  obtain ⟨G, p, b⟩ := natDegreeNeEval _ _ _ _ (SiegelOptimalBounds.ContainsSpecialLinearImpl.E g (j + 1)) (n _) (n _) fun x y =>
    (ProjectiveVarietiesCondition_4.mul (SiegelOptimalBounds.ContainsSpecialLinearImpl.E g j) (n j) (subringInProof_156 g s h) (subringInProof_156 g s h) x y).polynomialIdentity_2 g
  refine ⟨G *ᵥ ((-2 : ℚ) • e), fun i => (hvImpl (j := 1) (SiegelOptimalBounds.ContainsSpecialLinearImpl.E g (j + 2)) (SiegelOptimalBounds.cardLeMinpoly _ s.1) (fun x y => .subInProof_2 (b x y) le_rfl)
    (fun i => (aevalIdentity_26 (c := -2) (by decide)).mul ((h.mono (by omega)).FinrankIdentityCondition_2 0 i)) i).polynomialIdentity_2 g, ?_⟩
  generalize ad D.L ℚ e * ad D.L ℚ e = M at *
  rw [← hz', mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec, p]
theorem matrixMembership {h : Fin a → MatrixMvPolynomialCondition D.n ℚ} (b : submoduleInProof_32 R j e) (c : ad D.L ℚ e ^ 3 = 0) (t : Finset (Fin a))
    (H : ∀ l ∈ t, submoduleInProof_32 R j (h l) ∧ (∀ v, ModelSpecCondition_2 (ad D.L ℚ (h l)) v) ∧ ad D.L ℚ (h l) *ᵥ e = (2 : ℚ) • e ∧ ∀ k ∈ t, ad D.L ℚ (h k) *ᵥ h l = 0) :
    ∃ z, submoduleInProof_32 R (j + 3 + #t) z ∧ (ad D.L ℚ e * ad D.L ℚ e) *ᵥ z = (-2 : ℚ) • e ∧ ∀ l ∈ t, ad D.L ℚ (h l) *ᵥ z = (-2 : ℚ) • z := by
  induction t using Finset.cons_induction with
  | empty => exact (submoduleIdentity_272 g s b c).imp fun z a => ⟨a.1, a.2, by simp⟩
  | cons k t m ih =>
    obtain ⟨z, z1Impl, z2Impl, powMemAddSubmonoid⟩ := ih fun l p => let ⟨a, b, c, d⟩ := H l (mem_cons_of_mem p); ⟨a, b, c, fun k q => d k (mem_cons_of_mem q)⟩
    obtain ⟨k1Impl, k2Impl, k3, k4⟩ := H k (mem_cons_self _ _)
    refine ⟨inlGtInr (ad D.L ℚ (h k)) (-2) z, card_cons m ▸ submoduleInProof_599 g s (k1Impl.mono (by omega)) z1Impl (by decide), uIdentity_24 (μ := 4) (fun v => ?_) z2Impl ?_,
      (forall_mem_cons _ _).2 ⟨mulEqW (k2Impl z) (by decide), fun l p => mulVecAddMulVecSmulEq_2 (comapIffValuation_2 (k4 l (mem_cons_of_mem p))) (powMemAddSubmonoid l p)⟩⟩
    · simp only [← mulVec_mulVec, padicIntDistinct k3, mulVec_add, mulVec_smul]; module
    · rw [mulVec_smul, k3]; module
theorem cenMulVecMulVec {e : Fin a → MatrixMvPolynomialCondition D.n ℚ} (b : ∀ k, submoduleInProof_32 R 1 (e k)) (c : ∀ k, ad D.L ℚ (e k) ^ 3 = 0)
    (key : ∀ k h f, SpanBoundArithmeticActionCondition (e k) h f → ∀ j ≤ k, ad D.L ℚ h *ᵥ e j = (2 : ℚ) • e j) (t : Finset (Fin a)) :
    ∃ p : Fin a → MatrixMvPolynomialCondition D.n ℚ × MatrixMvPolynomialCondition D.n ℚ, ∀ k ∈ t, submoduleInProof_32 R (#t * (a + 5) + 1) (p k).1 ∧ submoduleInProof_32 R (#t * (a + 5) + 1) (p k).2 ∧
      SpanBoundArithmeticActionCondition (e k) (p k).1 (p k).2 ∧ ∀ l ∈ t, (k ≤ l → ad D.L ℚ (p l).1 *ᵥ (p k).2 = (-2 : ℚ) • (p k).2) ∧ ad D.L ℚ (p l).1 *ᵥ (p k).1 = 0 := by
  induction t using Finset.induction_on_min with
  | empty => exact ⟨0, by simp⟩
  | insert k t m ih =>
    obtain ⟨p, H⟩ := ih
    have w := fun l o => key l _ _ (H l o).2.2.1 k (m l o).le
    obtain ⟨z, z1Impl, z2Impl, powMemAddSubmonoid⟩ := matrixMembership g s ((b k).mono le_add_self) (c k) t fun l o =>
      ⟨(H l o).1, primrecGtNegMulVec (H l o).2.2.1, w l o, fun i r => ((H l o).2.2.2 i r).2⟩
    have T := mulVecMulVecNegSmul (c k) z2Impl
    have h0 : ∀ l ∈ t, ad D.L ℚ (p l).1 *ᵥ ad D.L ℚ (e k) *ᵥ z = 0 := fun l o => by rw [addIdentity_767 (w l o) (powMemAddSubmonoid l o)]; module
    have h1 := submoduleInProof_258 g s ((b k).mono (by omega)) z1Impl
    have h2 := submoduleInProof_599 g s h1 (z1Impl.mono (by omega)) (l := -2) (by decide)
    have caImpl : #t ≤ a := (card_le_univ t).trans_eq (Fintype.card_fin a)
    have u : ∀ x, ∀ l ∈ t, Function.update p k x l = p l := fun x l o => Function.update_of_ne (m l o).ne' _ _
    rw [card_insert_of_notMem fun o => (m k o).false, add_one_mul]
    generalize ad D.L ℚ (e k) *ᵥ z = y at *
    use Function.update p k (y, inlGtInr (ad D.L ℚ y) (-2) z)
    refine (forall_mem_insert _ _ _).2 ⟨?_, fun l o => ?_⟩
    · rw [Function.update_self]
      refine ⟨h1.mono (by omega), h2.mono (by omega), T, (forall_mem_insert _ _ _).2 ⟨?_, fun l o => ?_⟩⟩
      · rw [Function.update_self]; exact ⟨fun _ => T.2.2.2.trans (neg_smul _ _).symm, valueEqZero_5 _⟩
      · rw [u _ l o]; exact ⟨fun _ => mulVecAddMulVecSmulEq_2 (comapIffValuation_2 (h0 l o)) (powMemAddSubmonoid l o), h0 l o⟩
    obtain ⟨l1, l2Impl, expLeNorm, logLeMul⟩ := H l o
    rw [u _ l o]
    refine ⟨l1.mono (by omega), l2Impl.mono (by omega), expLeNorm, (forall_mem_insert _ _ _).2 ⟨?_, fun i r => ?_⟩⟩
    · rw [Function.update_self]; exact ⟨fun x => absurd (m l o) x.not_gt, by rw [mulVecDotProductEq, h0 l o, neg_zero]⟩
    · rw [u _ i r]; exact logLeMul i r
theorem mulEqDiagonal_2 {h : Fin a → MatrixMvPolynomialCondition D.n ℚ} (b : ∀ k, submoduleInProof_32 R j (h k)) (p : ∀ k v, ModelSpecCondition_2 (ad D.L ℚ (h k)) v) (c : ∀ k l, ad D.L ℚ (h k) *ᵥ h l = 0)
    (t : Finset (Fin a)) : ⊤ ≤ Submodule.span ℚ {v | submoduleInProof_32 R (j + 1 + #t) v ∧ ∀ k ∈ t, ∃ l : ℤ, ad D.L ℚ (h k) *ᵥ v = (l : ℚ) • v} := by
  induction t using Finset.cons_induction with
  | empty =>
    refine (Pi.basisFun ℚ _).span_eq.ge.trans (Submodule.span_mono (Set.range_subset_iff.2 fun i => ⟨fun x => ?_, by simp⟩))
    rw [Pi.basisFun_apply, Pi.single_apply]
    exact (subgroupInProof_24.computableGt_2 _ (subgroupInProof_24.ackMembership (j := 0))).polynomialIdentity_2 g
  | cons k t m ih =>
    exact ih.trans (Submodule.span_le.2 fun v ⟨v1, v2⟩ => vMemW_6 (ad D.L ℚ (h k)) fun l d => Submodule.subset_span
      ⟨card_cons m ▸ submoduleInProof_599 g s ((b k).mono (by omega)) v1 d, (forall_mem_cons _ _).2 ⟨⟨l, mulEqW (p k v) d⟩,
        fun i r => (v2 i r).imp fun _ => mulVecAddMulVecSmulEq_2 (comapIffValuation_2 (c i k))⟩⟩)
theorem vanishingIdealIff (la : a ≤ R) {e : Fin a → MatrixMvPolynomialCondition D.n ℚ} (b : ∀ k, submoduleInProof_32 R 1 (e k)) (c : ∀ k, ad D.L ℚ (e k) ^ 3 = 0)
    (key : ∀ k h f, SpanBoundArithmeticActionCondition (e k) h f → ∀ j ≤ k, ad D.L ℚ h *ᵥ e j = (2 : ℚ) • e j) :
    ∃ (h f : Fin a → MatrixMvPolynomialCondition D.n ℚ) (P : FlipCondition D.n ℤ) (l : Fin a → Fin D.n → ℤ), (∀ k i, IsAlgebraicSubringCondition (A 1 R) (h k i)) ∧ (∀ k i, IsAlgebraicSubringCondition (A 1 R) (f k i)) ∧
      P.det ≠ 0 ∧ (∀ i j, |P i j| ≤ A 1 R) ∧ ∀ k, SpanBoundArithmeticActionCondition (e k) (h k) (f k) ∧ (∀ j, ad D.L ℚ (h k) *ᵥ h j = 0) ∧
        ∀ i, ad D.L ℚ (h k) *ᵥ zeroLocusGt (Pᵀ i) = (l k i : ℚ) • zeroLocusGt (Pᵀ i) ∧ ∀ j, 0 < l k i → 0 ≤ l j i := by
  obtain ⟨p, H⟩ := cenMulVecMulVec g s b c key univ
  simp only [mem_univ, forall_true_left, card_fin] at H
  choose H1 H2 H3Impl CharZeroIsAlgClosedCondition_2 PolynomialIsAlgebraicCondition using H
  have e1 := mulEqDiagonal_2 g s H1 (fun k => primrecGtNegMulVec (H3Impl k)) (fun k l => PolynomialIsAlgebraicCondition l k) univ
  simp only [mem_univ, forall_true_left, card_fin] at e1
  have y : E (a * (a + 5) + 1 + 1 + a + 1) R ≤ A 1 R := submoduleSubfield_2 g (by unfold ContainsSpecialLinearImpl at g; nlinarith)
  obtain ⟨P, d, o⟩ := linearIndependentMemSubmodule (T := {w | (∀ i, |w i| ≤ A 1 R) ∧ ∀ k, ∃ l : ℤ, ad D.L ℚ (p k).1 *ᵥ zeroLocusGt w = (l : ℚ) • zeroLocusGt w})
    (e1.trans (Submodule.span_le.2 fun v ⟨v1, v2⟩ => by
      obtain ⟨d, w, d0, d1, d2⟩ := dNeAdd g v1
      exact (Submodule.smul_mem_iff _ d0).1 (Submodule.subset_span ⟨w, ⟨fun i => (d2 i).trans (Int.ofNat_le.2 y), fun k =>
        (v2 k).imp fun l z => by rw [d1, mulVec_smul, z, smul_comm]⟩, d1⟩)))
  choose oneMemPow l powBoundInProof using o
  refine ⟨_, _, P, fun k i => l i k, fun k i => halImpl (logHeightBound_2 ((H1 k).mono (by omega) i) y), fun k i =>
    halImpl (logHeightBound_2 ((H2 k).mono (by omega) i) y), d, fun i j => oneMemPow j i, fun k => ⟨H3Impl k, fun j => PolynomialIsAlgebraicCondition j k, fun i => ⟨powBoundInProof i k, fun j (z : 0 < l i k) => ?_⟩⟩⟩
  by_contra! z'
  have := mvPolynomialEqAdjoin (H3Impl (min j k)).2.1 (primrecGtNegMulVec (H3Impl k)) (primrecGtNegMulVec (H3Impl j)) (key k _ _ (H3Impl k) _ (min_le_right _ _)) (CharZeroIsAlgClosedCondition_2 _ j (min_le_left _ _))
    (powBoundInProof i k) (powBoundInProof i j) z z'
  rw [powBoundInProof, smul_eq_zero, Int.cast_eq_zero] at this
  rcases this with t | t
  · rcases min_choice j k with r | r <;> rw [r] at t <;> omega
  · exact d (det_eq_zero_of_column_eq_zero i fun x => Int.cast_eq_zero.1 (congrFun t x))

end PureShimuraBounds.PolydiscPointCounting.OfNatLePowThreeTheory
