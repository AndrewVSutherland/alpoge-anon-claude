import P.PureShimuraBounds.ZariskiClosureBounds.ExplicitInequalities
import P.PureShimuraVarieties.RootsAndWeights.OutParamNoIndex
import P.PureShimuraVarieties.ProjectiveEmbeddings.CutOutInWeight
import P.MumfordTateHeights.ThetaFunctions.CardMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition
open Matrix PureShimura.L PureShimura.Dt
open ThetaFunctions (isAlgebraicIff)
open PureShimuraBounds (A ContainsSpecialLinearImpl)
variable {n R c : ℕ}

theorem ackLtAckRightLe (x : ℕ) : SiegelOptimalBounds.E 1 x ≤ A 1 x := by
  have t : ∀ k, SiegelOptimalBounds.iteratedTower k x ≤ ack 4 (x + k) := fun k => by
    induction k with
    | zero => exact (lt_ack_right 4 x).le
    | succ k ih =>
      have : 2 ^ SiegelOptimalBounds.iteratedTower k x ≤ 2 ^ ack 4 (x + k) := Nat.pow_le_pow_right two_pos ih
      have := Nat.two_pow_pos (ack 4 (x + k))
      rw [← add_assoc, ack_succ_succ, ack_three, pow_add]
      change 2 ^ SiegelOptimalBounds.iteratedTower k x ≤ 2 ^ ack 4 (x + k) * 8 - 3
      omega
  exact (t x).trans ((ack_mono_right 4 (by rw [ack_two]; omega)).trans (ack_ack_lt_ack_max_add_two 4 2 x).le)
theorem containsSpecialLinear_4 (b : ContainsSpecialLinearImpl R) : ContainsSpecialLinearImpl (A 1 R) := le_trans b (lt_ack_right 6 R).le
theorem ackLtAckRightLe_2 (b : ContainsSpecialLinearImpl R) : (PureShimuraBounds.K.starIdentity_4 0 (containsSpecialLinear_4 b)).mvPolynomialInProof_3 99 ≤ A 9 R := by
  have t : ∀ x j, (ack 4)^[j] x ≤ ack 5 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 5 x).le
    | succ j ih => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right 4 ih
  have u : ∀ x, ContainsSpecialLinearImpl x → ack 5 (x + 99) ≤ ack 6 (ack 6 x) := fun x h => ack_le_ack (by omega)
    (le_trans (by rw [ack_two]; unfold ContainsSpecialLinearImpl at h; omega) (ack_le_ack (by omega : 2 ≤ 6) (le_refl x)))
  exact ((t _ 99).trans (u _ (containsSpecialLinear_4 b))).trans
    (Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) (by omega : 3 ≤ 9) R)
theorem evalBoundInProof_11 (p : Polynomial ℕ) (x : ℕ) : p.eval x + 1 ≤ (x + 2) ^ p.eval 2 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, Polynomial.eval_add, pow_add]
    exact le_trans (by nlinarith [Nat.zero_le (p.eval x * q.eval x)]) (Nat.mul_le_mul hp hq)
  | monomial k a =>
    have h : 1 + x ^ k ≤ (x + 2) ^ 2 ^ k := by
      have := Nat.pow_le_pow_left (Nat.le_add_right x 2) k
      have := Nat.pow_pos (n := k) (by omega : 0 < x + 2)
      refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.lt_two_pow_self (n := k)))
      rw [pow_succ, mul_add]
      omega
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial, pow_mul', add_comm]
    exact le_trans (by exact_mod_cast one_add_mul_le_pow (a := ((x ^ k : ℕ) : ℤ)) (by omega) a) (Nat.pow_le_pow_left h a)
def CutOutInWeightContainsSpecial (n c : ℕ) : Prop := ∀ (W : CoeffConstantZeroCondition n) X, CutOutInWeightImpl W X → SubmoduleSpanCondition W ((X + 2) ^ c)
theorem existsCardFinTransLe (g : ContainsSpecialLinearImpl R) (l : n ≤ R) : ∃ c ≤ A 1 R, CutOutInWeightContainsSpecial n c := by
  obtain ⟨c, lc, H⟩ := ThetaFunctions.Z.submoduleExistsFunFinFinrankSpanEq (Fin n) R g ((Fintype.card_fin n).trans_le l)
  refine ⟨c, lc.trans (ackLtAckRightLe R), fun W X ⟨S, b, e⟩ x hx => ?_⟩
  have t : ∀ (A : FlipCondition n ℚ) s, (A * diagonal s).trace = A.diag ⬝ᵥ s := fun A s => by simp [trace, dotProduct]
  have := (H (Submodule.span ℚ ((fun s => diagonal (zeroLocusGt s)) '' S)) X X.cast_nonneg (Submodule.span_mono (by
    rintro _ ⟨s, m, rfl⟩
    refine ⟨Submodule.subset_span ⟨s, m, rfl⟩, diagonal s, (diagonal_map Int.cast_zero).symm, fun i j => ?_⟩
    rw [diagonal_apply]
    split_ifs
    · exact_mod_cast b s m i
    · simp))).1 (show diagonal x ∈ ThetaFunctions.matrixInProof_78 _ from fun _ => ThetaFunctions.Z.traceEqZero_3 (by
      rintro _ ⟨s, m, rfl⟩
      rw [t, diag_diagonal]
      exact (e x).1 hx s m))
  rw [← diag_diagonal x]
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (diagLinearMap _ ℚ ℚ) _)).2 ?_ this)
  rintro _ ⟨m, z, rfl, b'⟩
  exact Submodule.subset_span ⟨(e _).2 fun s k => (t (isAlgebraicIff z) (zeroLocusGt s)).symm.trans (m _ (Submodule.subset_span ⟨s, k, rfl⟩)), z.diag, rfl,
    fun i => by exact_mod_cast b' i i⟩
theorem CutOutInWeightContainsSpecial.aevalEqRange (H : CutOutInWeightContainsSpecial n c) (V : CoeffConstantZeroCondition n) (X : ℕ) (h : SubmoduleSpanCondition V X) : CutOutInWeightImpl V ((X + 2) ^ c) := by
  have m : ∀ w, w ∈ ⨅ x ∈ V, inlIdentity_2 x ↔ ∀ x ∈ V, x ⬝ᵥ w = 0 := fun w => by simp only [Submodule.mem_iInf]; rfl
  have := H _ X ⟨{a | zeroLocusGt a ∈ V ∧ ∀ i, |a i| ≤ X}, fun _ => And.right, fun w => (m w).trans
    ⟨fun k s q => (dotProduct_comm _ _).trans (k _ q.1), fun k x q => (dotProduct_comm _ _).trans
      (adjoinEqTop (W := inlIdentity_2 w) h (fun a p b => k a ⟨p, b⟩) q)⟩⟩
  refine ⟨{a | (zeroLocusGt a ∈ ⨅ x ∈ V, inlIdentity_2 x) ∧ ∀ i, |a i| ≤ ((X + 2) ^ c : ℕ)}, fun _ => And.right,
    fun x => ⟨fun q s k => (m _).1 k.1 x q, fun k => by_contra fun q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem q inferInstance
  have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
  exact f1 ((e x).symm.trans (adjoinEqTop (W := inlIdentity_2 x) this (fun a p b => k a ⟨p, b⟩)
    ((m _).2 fun y q => (e y).trans (f2.le (Submodule.mem_map_of_mem q)))))

variable {D : Dt} (s : PureShimuraBounds.MatrixDerivationCondition D.L R)
include s
theorem mulBoundInProof_258 (a : MatrixMvPolynomialCondition D.n ℤ) (X : ℕ) (b : ∀ i, |a i| ≤ X) (i j) : |ad D.L ℤ a i j| ≤ (D.n * (X * R) : ℕ) := by
  rw [ad, Matrix.sum_apply]
  exact valuationLePow b fun l => s.2 l i j
theorem mulBoundInProof_228 (i j) : |isKillingDistinct D.L ℤ i j| ≤ (D.n * (D.n * (R * R) * 1) : ℕ) := by
  have := valuationLePow (f := fun k => ∑ l, D.L.c i k l * D.L.c j l k) (g := fun _ => 1) (b := 1) (fun k => valuationLePow (s.2 i k) fun l => s.2 j l k) fun _ => le_rfl
  simp only [mul_one] at this ⊢
  exact this

end PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition
