import P.PureShimuraBounds.ZariskiClosureBounds.Vright
import P.PureShimuraBounds.ZariskiClosureBounds.Range
import P.PureShimuraBounds.ZariskiClosureBounds.Hflat

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.K.dualNumber
open Matrix MvPolynomial AckLeAckLtAckRightTheory

variable {N : ℕ} {a ι : Type} [Fintype ι] {V : ValuationSubring ℂ}
theorem submoduleDet [DecidableEq ι] (t : 2 ≤ N) (c : Fintype.card ι ≤ N) {M : Matrix ι ι ℂ} (h : ∀ i j, IsAlgebraicSubringCondition N (M i j)) : IsAlgebraicSubringCondition (finrankEqSubmodule^[12] N) M.det := by
  rw [det_apply', Function.iterate_add_apply finrankEqSubmodule 4 8]
  refine sumMembership_3 ?_ fun σ _ => ?_
  · rw [Finset.card_univ, Fintype.card_perm]
    exact (Nat.factorial_le (c.trans (Nat.le_add_right N 2))).trans ((Nat.factorial_le_pow _).trans (powBoundInProof_27 (by norm_num : 1 ≤ 8) N))
  · have := t.trans (xLePow_2 4 N)
    rw [Function.iterate_add_apply finrankEqSubmodule 4 4]
    exact subringCard_2 (subringInProof_14 (by rw [Int.abs_eq_natAbs, Int.units_natAbs]; omega) (by omega)) (prodIffFilter c fun i _ => h _ i) this
theorem small (denIsIntegral : IsIntegralFactorialCondition) (t : 2 ≤ N) (c : Fintype.card ι ≤ N) {T : Matrix a ι ℂ} (h : ∀ i j, IsAlgebraicSubringCondition N (T i j))
    (hV : ∀ z, IsAlgebraicSubringCondition (finrankEqSubmodule^[20] N) z → z ∈ V) (v : ι → ℂ) (l : ∀ i, V.valuation ((T *ᵥ v) i) < 1) :
    ∃ w, T *ᵥ w = T *ᵥ v ∧ ∀ j, V.valuation (w j) < 1 := by
  obtain ⟨κ, _, _, f, k, e⟩ := cardEqT T
  have s : ∀ i j, IsAlgebraicSubringCondition N ((T.submatrix f id)ᴴ i j) := fun i j => (denIsIntegral N _ (h (f j) i)).2.2.2.1 starRingAut
  have g : ∀ i j, IsAlgebraicSubringCondition (finrankEqSubmodule^[8] N) ((T.submatrix f id * (T.submatrix f id)ᴴ) i j) := fun i j => by
    rw [Function.iterate_add_apply finrankEqSubmodule 4 4]
    exact sumMembership_3 (c.trans (xLePow_2 4 N)) fun x _ => subringCard_2 (h (f i) x) (s x j) t
  refine ⟨_, (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) e), ?_⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine valuationLtOne_100 (fun i j => hV _ (subringMono (s i j) (xLePow_2 20 N))) (valuationLtOne_100 (fun i j => ?_) fun i => l (f i))
  generalize T.submatrix f id * (T.submatrix f id)ᴴ = G at g
  have t' := t.trans (xLePow_2 8 N)
  have d := fun {M : Matrix κ κ ℂ} => submoduleDet t' (k.trans (c.trans (xLePow_2 8 N))) (M := M)
  rw [Function.iterate_add_apply finrankEqSubmodule 12 8] at hV
  rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]
  refine mul_mem (hV _ (subringFderivIdentity (d g))) (hV _ (d fun x y => ?_))
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using subringInProof_14 (K := ℂ) (c := 1) (by rw [abs_one]; omega) (one_le_two.trans t'), subringCard (one_le_two.trans t'), g x y]
theorem flat (he : MatrixMvPolynomialCondition_9) (denIsIntegral : IsIntegralFactorialCondition) : MatrixMvPolynomialCondition_10 := fun σ μ ν _ _ R M g c c' h p pp l V hvImpl => by
  have g' : 65536 ≤ R := g
  have d1 : R + 1 < A 1 (R + 1) := lt_ack_right 6 _
  have d2 : finrankEqSubmodule^[20] (finrankEqSubmodule (A 1 (R + 1))) ≤ A 3 R := (powBoundUnfold (k := 21) (R := A 1 (R + 1)) (le_trans (by omega) d1.le)).trans
    (ack_mono_right 6 (ack_mono_right 6 (lt_ack_right 6 R)))
  have hV : ∀ z, IsAlgebraicSubringCondition (finrankEqSubmodule^[20] (finrankEqSubmodule (A 1 (R + 1)))) z → z ∈ V := fun z a => (denIsIntegral _ z a).2.2.2.2.2.1 p pp (d2.trans_lt l) V hvImpl
  replace he := fun N d => (he (IsLocalRing.ResidueField V) (Option σ) μ ν (R + 1) N (g'.trans R.le_succ)
    (by rw [Fintype.card_option]; omega) (by omega) d).1
  generalize A 1 (R + 1) = D at d1 hV he
  have r : R ≤ finrankEqSubmodule D := le_trans (by omega) (xLePow_2 1 D)
  refine primrecSuccEqZero_3 (P := IsAlgebraicSubringCondition R) (subringCard (by omega)) h fun N hN => lift (fun i j => ⟨(hN i j).1, fun m =>
    hV _ (subringMono ((hN i j).2 m) (r.trans (xLePow_2 20 _)))⟩) (fun N d => he N fun i j => (d i j).trans R.le_succ) fun v v1 v2 => ?_
  obtain ⟨s, s1, s2⟩ := box (K := ℂ) (Option σ) D
  obtain ⟨v, rfl⟩ := idealSpanEqX fun j => s2 _ (v1 j)
  obtain ⟨w, w1Impl, w2Impl⟩ := small denIsIntegral (T := matrixGtEval N s) (by omega) (by
    rw [Fintype.card_prod, Fintype.card_coe, finrankEqSubmodule, pow_succ' _ (D + 1)]
    rw [Fintype.card_option] at s1
    exact Nat.mul_le_mul (by omega) (s1.trans ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))))
    (fun i j => subringMono (by
      classical
      rw [matrixGtEval, of_apply, coeff_mul_monomial', mul_one]
      split_ifs
      exacts [(hN _ _).2 _, subringCard (by omega)]) r) hV v fun i => idealSpanIdentity_19 v i ▸ v2 _ _
  exact ⟨_, idealSpanIff_4.1 w1Impl, (idealSpanIff_7 (P := (V.valuation · < 1)) (by simp)).2 w2Impl⟩

end PureShimuraBounds.K.dualNumber
