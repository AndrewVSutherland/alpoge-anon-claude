import P.MixedShimuraVarieties.MixedShimuraBounds.SubmoduleCompletionCondition
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.PureShimuraVarieties.SiegelSets.UpMax
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight
import P.PureShimuraVarieties.HermitianSymmetricDomains.LinearIndependentIff

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.MatrixNatCastNatAbsTheory.ExistsConsOfLengthEqAddOneLeSuccTheory
open PureShimura Matrix Filter PureShimuraBounds.K PureShimura.AdelicGaloisAction.hMulEqZero_9
def subringInProof_13 (D : Dt) (u : ℝ) : Prop := (∀ i, |D.y₀ i| ≤ u) ∧ ∀ x ∈ D.X, ∀ e : MatrixMvPolynomialCondition D.n ℝ, (∀ i, |e i| ≤ 1) →
  0 ≤ -((u • D.y₀ + e) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x) ∧ ∀ i, |x i| ≤ -((u • D.y₀ + e) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x)
theorem signIdentity (D : Dt) : ∀ᶠ u in atTop, subringInProof_13 D u := by
  obtain ⟨C, C0, h⟩ := normPos_6 D.mem
  obtain ⟨K, K0, k⟩ := normPos_4 (isKillingDistinct D.L ℝ)
  filter_upwards [eventually_ge_atTop ‖D.y₀‖, eventually_ge_atTop ((D.n * K + 1) * C)] with u a b
  refine ⟨fun i => (norm_le_pi_norm D.y₀ i).trans a, fun x m e l => ?_⟩
  have c : e ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x ≤ D.n * (K * ‖x‖) :=
    (Finset.sum_le_card_nsmul Finset.univ (fun i => e i * (isKillingDistinct D.L ℝ *ᵥ x) i) (K * ‖x‖) fun i _ => (le_abs_self _).trans (by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (l i)).trans ((norm_le_pi_norm (isKillingDistinct D.L ℝ *ᵥ x) i).trans (k x)))).trans_eq
      (by rw [Finset.card_fin, nsmul_eq_mul])
  have h1 := mul_le_mul_of_nonneg_left (h x m) (show 0 ≤ D.n * K + 1 by positivity)
  have h2 := mul_le_mul_of_nonneg_right b (nonneg_of_mul_nonneg_right ((norm_nonneg x).trans (h x m)) C0)
  have : ‖x‖ ≤ -((u • D.y₀ + e) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x) := by
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith
  exact ⟨(norm_nonneg x).trans this, fun i => (norm_le_pi_norm x i).trans this⟩
theorem elimCardSubring {D : Dt} {R : ℕ} (h : mvPowerSeries_3 D R) : elimCard (A 150 R) (subringInProof_13 D) := by
  have := ForAllDataInProof.intermediateFieldSubalgebraGt.sAImpl h.1
  have : Dd (sAImpl h.1) D 0 := ⟨h⟩
  unfold subringInProof_13
  exact mvPolynomialValuationSubring (sAImpl h.1) 150
theorem forAllDataFactorialBound {D : Dt} {R b : ℕ} (h : mvPowerSeries_3 D R) (l : A 153 R ≤ b) : ReplaceNormAddLeOfLeTheory.SubgroupZModMemPtsCondition D b := by
  obtain ⟨a, c⟩ := (ForAllDataInProof.mvPolynomialEqLam _ (ValInvImpTheory.factorialBound h.1)).1 _ (elimCardSubring h) (signIdentity D).frequently _ le_rfl
  have u : A 1 (A 150 R) * A 1 (A 150 R) + 1 ≤ b :=
    (ValInvImpTheory.ad h.1 (ValInvImpTheory.evalGtIdentity h.1 ValInvImpTheory.addIdentity_4.le ValInvImpTheory.addIdentity_4.le) (ValInvImpTheory.coeffEqSupport h.1 (by decide))).trans l
  generalize A 1 (A 150 R) = N at a c u
  have e : ∀ i, |(round (N * D.y₀ i) : ℝ) - N * D.y₀ i| ≤ 1 := fun i => (abs_sub_comm _ _).trans_le ((abs_sub_round _).trans (by norm_num))
  refine ⟨fun i => round (N * D.y₀ i), fun i => ?_, fun x m => ?_⟩
  · have v := abs_add_le (N * D.y₀ i) ((round (N * D.y₀ i) : ℝ) - N * D.y₀ i)
    rw [add_sub_cancel, abs_mul, Nat.abs_cast] at v
    have w : |(round (N * D.y₀ i) : ℝ)| ≤ b :=
      (v.trans (add_le_add (mul_le_mul_of_nonneg_left (a i) N.cast_nonneg) (e i))).trans (by exact_mod_cast u)
    exact_mod_cast w
  · have v := c x m _ e
    rw [show ((N : ℝ) • D.y₀ + fun i => (round (N * D.y₀ i) : ℝ) - N * D.y₀ i) = isAdicCompleteIdeal (zeroLocusGt fun i => round (N * D.y₀ i)) from
      funext fun i => by simp [isAdicCompleteIdeal, zeroLocusGt]] at v
    exact (pi_norm_le_iff_of_nonneg v.1).2 v.2
theorem powBoundInProof_353 : SubmoduleCompletionContainsSpecial := fun _ g _ _ R _ h l => forAllDataFactorialBound h ((powBoundInProof_5 g (n := 99) (by omega) R).trans l)
end PureShimuraBounds.MatrixNatCastNatAbsTheory.ExistsConsOfLengthEqAddOneLeSuccTheory
