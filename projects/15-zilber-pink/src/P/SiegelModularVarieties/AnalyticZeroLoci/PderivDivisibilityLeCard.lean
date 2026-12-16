import P.SiegelModularVarieties.AnalyticZeroLoci.ProdWdToMvPolynomial
import P.SiegelModularVarieties.AnalyticZeroLoci.MemBallSelfAnalyticAtPiIff

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.Z.arithmeticInProof_3
open Matrix MvPolynomial Filter Topology Metric
variable {s N i : ℕ} {A : CsImpl s → Fin s → CsImpl s} {p : CsImpl s} {f g : CsImpl s → ℂ}

theorem evalBoundInProof_3 (d : ℕ) : ∀ q : Polynomial ℂ, q.natDegree ≤ d → (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → q.eval ζ ≠ 0) → ‖q.eval 1‖ ≤ 2 ^ d * ‖q.eval 0‖ := by
  have k : ∀ (d) (q : Polynomial ℂ), q.natDegree = 0 → ‖q.eval 1‖ ≤ 2 ^ d * ‖q.eval 0‖ := fun d q e => by
    rw [Polynomial.eq_C_of_natDegree_eq_zero e, Polynomial.eval_C, Polynomial.eval_C]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ one_le_two)
  induction d with
  | zero => exact fun q e _ => k 0 q (Nat.le_zero.1 e)
  | succ d ih =>
    intro q e h
    rcases q.natDegree.eq_zero_or_pos with z | z
    · exact k _ q z
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q (Polynomial.natDegree_pos_iff_degree_pos.1 z).ne'
    have r1 := not_le.1 fun l => h r l hr
    obtain ⟨u, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hr
    rw [(Polynomial.monic_X_sub_C r).natDegree_mul' (by rintro rfl; simp at z), Polynomial.natDegree_X_sub_C] at e
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, norm_mul, zero_sub, norm_neg] at h ⊢
    rw [pow_succ', mul_mul_mul_comm]
    exact mul_le_mul ((norm_sub_le _ _).trans (by rw [norm_one]; linarith))
      (ih u (by omega) fun ζ l => right_ne_zero_of_mul (h ζ l)) (norm_nonneg _) (by positivity)
theorem vEqAlgebraicIndependent {P : AddSubmonoidSubmoduleCarrier N} {d : ℕ} {v₁ v : CsImpl N} {r : ℝ} (e : P.totalDegree ≤ d) (h : ∀ u ∈ ball v₁ r, eval u P ≠ 0)
    (m : v ∈ ball v₁ r) : ‖eval v P‖ ≤ 2 ^ d * ‖eval v₁ P‖ := by
  have k : ∀ ζ : ℂ, (aeval (fun j => Polynomial.C ((v - v₁) j) * Polynomial.X + Polynomial.C (v₁ j)) P).eval ζ =
      eval (ζ • (v - v₁) + v₁) P := fun ζ => (congrFun (Polynomial.coe_aeval_eq_eval ζ) _).symm.trans
    ((comp_aeval_apply _ (Polynomial.aeval ζ) P).trans (congrArg (aeval · P) (funext fun j => by simp [mul_comm])))
  have := evalBoundInProof_3 _ _ (aeval_natDegree_le P e _ (n := 1) fun j => Polynomial.natDegree_linear_le) fun ζ l => (k ζ).trans_ne (h _ (by
    rw [mem_ball_iff_norm, add_sub_cancel_right, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) l).trans_lt (mem_ball_iff_norm.1 m)))
  rwa [k, k, one_smul, zero_smul, sub_add_cancel, zero_add, mul_one] at this
theorem pderivDivisibilityLeCard {h : CsImpl s → ℂ} {f g : ColDetAbsoluteValueColData s i → CsImpl s → ℂ} {M : Matrix (ColDetAbsoluteValueColData s i) (ColDetAbsoluteValueColData s i) ℂ} {x : ℝ} (hA : AnalyticAt ℂ A p)
    (hh : AnalyticAt ℂ h p) (h1 : h p = 1) (hf : ∀ μ, AnalyticAt ℂ (f μ) p) (hg : ∀ μ, AnalyticAt ℂ (g μ) p)
    (e : ∀ᶠ w in 𝓝 p, ∀ μ, h w * f μ w = ∑ l, M l μ * g l w) (b : ∀ μ, FrameValuationCondition A i (g μ) p x) :
    ‖pderivDivisibility A f p‖ ≤ (Fintype.card (ColDetAbsoluteValueColData s i)).factorial * x ^ Fintype.card (ColDetAbsoluteValueColData s i) * ‖M.det‖ := by
  obtain ⟨m, hm⟩ := impSym s i
  have a := hm A (fun _ => 1) f p hA analyticAt_const hf
  simp only [one_mul] at a
  rw [a, ← h1, ← hm A h f p hA hh hf, pderivDivisibility, show of _ = (of fun ν μ => mulIdentity_9 A (matrixNeNatAbs ν) (g μ) p) * M from Matrix.ext fun ν μ =>
    ((idealIdentity_2 (e.mono fun _ e => e μ) _).trans (natDegreeNeEval _ _ hA (fun l _ => hg l) _)).self_of_nhds.trans
      (Finset.sum_congr rfl fun _ _ => mul_comm _ _), det_mul, norm_mul, ← nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (det_le (abv := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)) fun ν μ =>
    b μ _ ((degreeIdentity_4 (finiteDimensionalAdjoin ν)).trans_le (degreeLeI ν))) (norm_nonneg _)

end PureShimura.Z.arithmeticInProof_3
