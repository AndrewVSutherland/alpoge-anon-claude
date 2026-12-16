import P.PureShimuraBounds.PolydiscPointCounting.DiagonalTransposePosSemidef
import P.PureShimuraBounds.ZariskiClosureBounds.DenIsIntegral

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.AntitoneLtAckRightTheory
open PureShimura PureShimura.Dt PureShimura.L Matrix Finset
open Complex (I ofReal)
variable {n a X k k' : ℕ}
variable {D : Dt} {x : MatrixMvPolynomialCondition D.n ℝ} {N : Fin a → MatrixMvPolynomialCondition D.n ℝ} {p : FlipCondition D.n ℝ}

theorem euImpl (N : Fin a → MatrixMvPolynomialCondition D.n ℚ) (k) : isAdicCompleteIdeal (∑ j ∈ Iic k, N j) = U (isAdicCompleteIdeal ∘ N) (subMemSubmodule k) := funext fun i => by
  rw [← filter_ge_eq_Iic, sum_filter]
  simp [isAdicCompleteIdeal, U, subMemSubmodule, apply_ite, ite_apply]
theorem isUnitIffEval (l : a ≤ X) (v : ∀ j, ‖N j‖ ≤ X) (k) : ‖U N (subMemSubmodule k)‖ ≤ (X : ℝ) ^ 2 :=
  (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (X : ℝ) fun j _ => by rw [subMemSubmodule]; split_ifs <;> simp [v j]).trans
    (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul, sq]; gcongr))
theorem mulSumProdUnivTwo (b : ContainsSpecialLinearImpl X) (s : MatrixDerivationCondition D.L X) (v : Bd X 1 p) (u : ‖x‖ ≤ X) : Bd X 18 (q p x) :=
  have n := s.1
  have c := (supportLeLog s (toSubmoduleAlg u)).mul n (supportLeLog s (toSubmoduleAlg u))
  (v.algebraicIndependentEqZero.mul n (k' := 14) (M' := D.summableGtExp x) fun i j => (abs_neg _).trans_le ((matrixTrace s).mul n (Bd.add (k := 8) b (fun i j => by
    have := degreeOfEqMinpoly b (Nat.zero_le 8)
    rw [one_apply]; split_ifs
    exacts [by simpa using this, by simp]) (by rw [two_smul, sq]; exact c.add b c)) i j)).mul n v
theorem vandermondeGtDet (Q : FlipCondition n ℤ) : (SiegelModularVarieties.matrixInProof_33 Q).det = Q.det := ((Int.castRingHom ℝ).map_det Q).symm
theorem fderivIdentityMem (b : ContainsSpecialLinearImpl X) (s : MatrixDerivationCondition D.L X) : Bd X (D.n + 4 * D.n) (isKillingDistinct D.L ℝ)⁻¹ :=
  Bd.fderivIdentity (P := isKillingDistinct D.L ℤ) b s.1 (fun e => detNeZero (R := ℝ) D.mem ((vandermondeGtDet (isKillingDistinct D.L ℤ)).trans (by rw [e, Int.cast_zero]))) (matrixTrace s)
theorem instValuationSubringMax {v : MatrixMvPolynomialCondition n ℚ} (s : ∀ i, IsAlgebraicSubringCondition X (v i)) : ‖isAdicCompleteIdeal v‖ ≤ X + 1 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
  show |(v i : ℝ)| ≤ _
  simpa using (K.OptMemAlgebraicClosureIffTheory.denIsIntegral X _ (K.OptMemAlgebraicClosureIffTheory.algebraMapIff_2 (Rat.castHom ℂ) (s i))).1
theorem lIdentity {e : MatrixMvPolynomialCondition D.n ℚ} (t : ad D.L ℚ e ^ 3 = 0) : ad D.L ℝ (isAdicCompleteIdeal e) ^ 3 = 0 := by
  rw [matrixIdentity_12]
  exact (map_pow (Rat.castHom ℝ).mapMatrix _ 3).symm.trans (by rw [t, map_zero])
theorem normLeSingle {t : Fin a → ℝ} (analyticAtGtPolynomial : Antitone t) (t0 : ∀ j, 0 ≤ t j) : Antitone fun k => if c : k < a then t ⟨k, c⟩ else 0 := fun i j e => by
  dsimp only; split_ifs
  exacts [analyticAtGtPolynomial e, by omega, t0 _, le_rfl]

end PureShimuraBounds.PolydiscPointCounting.AntitoneLtAckRightTheory
