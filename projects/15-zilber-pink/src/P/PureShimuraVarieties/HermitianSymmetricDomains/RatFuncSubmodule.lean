import P.PureShimuraVarieties.ShimuraDatumOperations.SubAddSubCancelInt

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
open Matrix Metric Polynomial PureShimura.L
open PureShimura.SubgroupZModCondition (isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
open PureShimura.InvariantKernel (matrixInProof_8)
variable {D : Dt} {V : CoeffConstantZeroCondition D.n} {y : MatrixMvPolynomialCondition D.n ℝ}

def comapIffValuation {n : ℕ} (G : FlipCondition n ℤ[X]) (q : ℤ[X]) (s : ℂ) : FlipCondition n ℂ := (aeval s q)⁻¹ • G.map (aeval s)
variable (V y) in
def ratFuncSubmodule (N : ℝ) (M : FlipCondition D.n ℂ) : Prop := ∃ (α : FlipCondition D.n ℚ) (N' : ℕ), (N' : ℝ) ≤ N ∧ IsAlgebraicCondition_2 D N' α ∧ matrixInProof_8 α = M ∧ ∀ x, x - y ∈ submoduleInProof_2 V → matrixInProof_4 α *ᵥ x - y ∈ submoduleInProof_2 V
section
variable {a : MatrixMvPolynomialCondition D.n ℤ} {Y μ : ℕ} {G : FlipCondition D.n ℤ[X]} {q : ℤ[X]} {T : ℝ} (h : AlgebraMapCondition_12 D a Y G q μ) (hT : ((Y : ℝ) + 1) ^ 2 ≤ T)
include h hT
theorem adjoinMembershipEqCoeffMembership {m : ℕ} (l : Fin m) : FamImpl (4 * T)⁻¹ (2 * T) (fun z : Fin m → ℂ => comapIffValuation G q (z l)) 1
    fun w => (w l * μ) • ad D.L ℂ fun i => (a i : ℂ) := by
  have hq := h.sz.2.2 q (Set.mem_insert _ _)
  have hG := fun i j => h.sz.2.2 (G i j) (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)
  have lo := fun (z : Fin m → ℂ) (hz : z ∈ ball (0 : Fin m → ℂ) (4 * T)⁻¹) =>
    normLeAeval hq hT h.sz.2.1 ((norm_le_pi_norm z l).trans_lt (mem_ball_zero_iff.1 hz))
  have e : ∀ s i j, comapIffValuation G q s i j = (aeval s q)⁻¹ * aeval s (G i j) := fun _ _ _ => rfl
  have q0 : (q.coeff 0 : ℂ) ≠ 0 := Int.cast_ne_zero.2 ((coeff_zero_eq_eval_zero q).trans_ne h.sz.2.1)
  have o : ∀ i j, (((1 : FlipCondition D.n ℤ) i j : ℤ) : ℂ) = (1 : FlipCondition D.n ℂ) i j := fun i j => by simp [one_apply]
  have j0Impl : ∀ i j, ((G i j).coeff 0 : ℂ) = q.coeff 0 * (1 : FlipCondition D.n ℂ) i j := fun i j => by
    rw [← o, ← Int.cast_mul]; exact congrArg _ (congrFun₂ h.supportMemIdeal.1 i j)
  have j1Impl : ∀ i j, ((G i j).coeff 1 : ℂ) = q.coeff 1 * (1 : FlipCondition D.n ℂ) i j + μ * q.coeff 0 * (ad D.L ℤ a i j : ℂ) := fun i j => by
    rw [← o]; exact_mod_cast (congrFun₂ h.supportMemIdeal.2 i j : (G i j).coeff 1 = q.coeff 1 * (1 : FlipCondition D.n ℤ) i j + μ * q.coeff 0 * ad D.L ℤ a i j)
  have powerSeries : 0 ≤ T := (sq_nonneg _).trans hT
  refine ⟨fun i j z hz => ?_, ⟨by positivity, fun z hz i j => ?_⟩, Matrix.ext fun i j => ?_, fun w i j => ?_⟩
  · have d : DifferentiableAt ℂ (fun s : ℂ => (aeval s q)⁻¹ * aeval s (G i j)) (z l) :=
      (((q.hasDerivAt_aeval (z l)).fun_inv (norm_pos_iff.1 (one_half_pos.trans_le (lo z hz).2))).fun_mul
        ((G i j).hasDerivAt_aeval (z l))).differentiableAt
    exact (DifferentiableAt.comp (f := fun z : Fin m → ℂ => z l) z d (differentiableAt_pi.1 differentiableAt_id l)).differentiableWithinAt
  · rw [e, norm_mul, norm_inv]
    exact mul_le_mul ((inv_anti₀ one_half_pos (lo z hz).2).trans_eq (by norm_num)) (aevalLeT (hG i j) hT (lo z hz).1) (norm_nonneg _) zero_le_two
  · rw [e, Pi.zero_apply, aevalEqCoeff, aevalEqCoeff, j0Impl, inv_mul_cancel_left₀ q0]
  have d : HasDerivAt (fun s : ℂ => (aeval s q)⁻¹ * aeval s (G i j)) (μ * (ad D.L ℤ a i j : ℂ)) 0 :=
    (((hasDerivAtGtAeval q).fun_inv ((aevalEqCoeff q).trans_ne q0)).fun_mul (hasDerivAtGtAeval (G i j))).congr_deriv (by
      simp only [aevalEqCoeff, j0Impl, j1Impl]
      field_simp
      ring)
  refine (d.comp_of_eq 0 (hasDerivAt_mul_const (w l)) (zero_mul _).symm).congr_deriv ?_
  rw [AutomorphicForms.Y.castRingHomIdentity_2]
  show _ = w l * μ * (ad D.L ℤ a i j : ℂ)
  ring
theorem memInsertAevalIdentity (o : D.SubSubmoduleCondition V y) (ha : zeroLocusGt a ∈ V) (ν : ℕ) {Q : ℕ} (LatticeSubmoduleCondition : 0 < Q) (hz : ‖(ν : ℂ) / Q‖ < (4 * T)⁻¹) :
    ratFuncSubmodule V y ((Q ^ Y * T) ^ 2) (comapIffValuation G q (ν / Q)) := by
  have hq := h.sz.2.2 q (Set.mem_insert _ _)
  obtain ⟨z1Impl, lo⟩ := normLeAeval hq hT h.sz.2.1 hz
  have up := aevalLeT hq hT z1Impl
  have c : (ν : ℂ) / Q = (((ν : ℚ) / Q : ℚ) : ℂ) := by simp
  rw [c, ← aevalIdentity_211] at lo up
  have n0 : aeval ((ν : ℚ) / Q) q ≠ 0 := fun z => by rw [z, Rat.cast_zero, norm_zero] at lo; exact lo.not_gt one_half_pos
  obtain ⟨iso, ad, fx⟩ := h.aut _ n0
  obtain ⟨k, hk⟩ := powEqAeval_4 hq.1 ν LatticeSubmoduleCondition
  choose A hA using fun i j => powEqAeval_4 (h.sz.2.2 (G i j) (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)).1 ν LatticeSubmoduleCondition
  have mvPolynomialInProof : k ≠ 0 := Int.cast_ne_zero.1 (hk.trans_ne (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 LatticeSubmoduleCondition.ne')) n0))
  refine ⟨_, k.natAbs ^ 2, ?_, ⟨iso.2.2, ?_, pow_pos (Int.natAbs_pos.2 mvPolynomialInProof) 2, of fun i j => k * A i j, Matrix.ext fun i j => ?_⟩,
    Matrix.ext fun i j => ?_, fun x hx => mvPolynomialIffMatrix o ha ad fx hx⟩
  · rw [Nat.cast_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2
    rw [Nat.cast_natAbs, Int.cast_abs, ← Complex.norm_intCast, ← Rat.cast_intCast, hk, Rat.cast_mul, norm_mul, Rat.cast_pow, norm_pow,
      Rat.cast_natCast, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left up (by positivity)
  · refine ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 (linearIndependent_iff_card_eq_finrank_span.2 ?_))).ne_zero
    exact (Fintype.card_fin _).trans (iso.1.symm.trans (rank_eq_finrank_span_cols _))
  · show ((k * A i j : ℤ) : ℚ) = ((k.natAbs ^ 2 : ℕ) : ℚ) * ((aeval ((ν : ℚ) / Q) q)⁻¹ * aeval ((ν : ℚ) / Q) (G i j))
    rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, Int.cast_mul, hA, hk]
    field_simp
  · show (((aeval ((ν : ℚ) / Q) q)⁻¹ * aeval ((ν : ℚ) / Q) (G i j) : ℚ) : ℂ) = _
    rw [Rat.cast_mul, Rat.cast_inv, aevalIdentity_211, aevalIdentity_211, ← c]
    rfl
end
theorem existsFamCard {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {δ K : ℝ} {F A : ι → E → FlipCondition D.n ℂ} (h : ∀ l, FamImpl δ K (F l) 1 (A l))
    (s : Finset ι) : ∃ H, FamImpl δ ((D.n * K) ^ s.card) H 1 (fun w => ∑ l ∈ s, A l w) ∧
      ∀ z N, (∀ l, ratFuncSubmodule V y N (F l z)) → ratFuncSubmodule V y (N ^ s.card) (H z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, .const (by simp) fun i j => by rw [one_apply]; split_ifs <;> simp, fun _ _ _ => ⟨1, 1, by simp,
      ⟨⟨fun x => by rw [one_mul, one_mulVec, mul_one], fun y hy => ?_⟩, det_one.trans_ne one_ne_zero, one_pos, 1, ?_⟩,
        Matrix.map_one _ Rat.cast_zero Rat.cast_one, fun x hx => by rwa [matrixEqOne, one_mulVec]⟩⟩
    · show matrixInProof_4 1 *ᵥ y ∈ D.X
      rwa [matrixEqOne, one_mulVec]
    · rw [Nat.cast_one, one_smul]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  | insert l s n ih =>
    obtain ⟨H, a, b⟩ := ih
    refine ⟨fun z => F l z * H z, ?_, fun z N r => ?_⟩
    · simpa only [mul_one, one_mul, Finset.sum_insert n, Finset.card_insert_of_notMem n, pow_succ'] using (h l).mul a
    obtain ⟨α, N₁, a1, a2, a3, a4Impl⟩ := r l
    obtain ⟨β, N₂, b1Impl, b2Impl, b3Impl, b4Impl⟩ := b z N r
    refine ⟨α * β, N₁ * N₂, ?_, a2.mul b2Impl, by rw [ofRealIdentity_7, a3, b3Impl], fun x hx => by rw [mulIdentity_4, ← mulVec_mulVec]; exact a4Impl _ (b4Impl x hx)⟩
    rw [Finset.card_insert_of_notMem n, pow_succ', Nat.cast_mul]
    exact mul_le_mul a1 b1Impl (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans a1)

end PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
