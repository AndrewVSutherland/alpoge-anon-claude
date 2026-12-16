import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently
import P.PureShimuraVarieties.SiegelSets.UpMax
import P.InvariantKernelsAndNorms.RootOfUnityAverages.CountableMvPolynomial
import P.FaltingsHeightBounds.SiegelReductionConstants.PolynomialIdentity
import P.SiegelThetaBounds.IntegralClosureBounds.ValuationConditionAlgebraMap
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.Zmultiples
import P.PureShimuraBounds.PolydiscPointCounting.RowCoordinates2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds
open Matrix

theorem ackBound_58 {R : ℕ} (h : 1 ≤ R) : ack 5 (R + 10) ≤ A 1 R := by
  obtain ⟨m, rfl⟩ : ∃ m, R = m + 1 := ⟨R - 1, by omega⟩
  show ack 5 (m + 1 + 10) ≤ ack 6 (m + 1)
  rw [show ack 6 (m + 1) = ack 5 (ack 6 m) from ack_succ_succ 5 m]
  refine ack_mono_right 5 ?_
  have h1 : 2 ^ (m + 5) = 2 ^ m * 32 := by rw [pow_add]; norm_num
  have h2 := Nat.lt_two_pow_self (n := m)
  have h3 := Nat.lt_two_pow_self (n := 2 ^ (m + 5))
  have h4 := PureShimuraBounds.N.factorialBound m
  omega
theorem ackBoundLtAckRightLe {k R : ℕ} (h : 1 ≤ R) (l : k ≤ 5) : SiegelOptimalBounds.E k R ≤ A 1 R :=
  (SiegelOptimalBounds.G.ackBound_16 (lt_ack_right 5 R).le k).trans ((ack_mono_right 5 (by omega)).trans (ackBound_58 h))
theorem polynomialIdentityBound_4 {n R : ℕ} (hR : ContainsSpecialLinearImpl R) (hn : n ≤ R) : SiegelModularVarieties.N.polynomialIdentity n ≤ A 1 R := by
  have := SiegelOptimalBounds.G.mulBoundInProof_14 (R := R) (g := n) hR hn
  have := ackBoundLtAckRightLe (k := 1) (R := R) (by unfold ContainsSpecialLinearImpl at hR; omega) (by norm_num)
  omega
theorem submoduleInProof_521 {κ : Type} [Fintype κ] {c c' : ℝ} {Q : Matrix κ κ ℝ} {χ : κ → ℝ} (h : SiegelModularVarieties.submoduleInProof_3 c Q χ) (h0 : 0 ≤ c') (l : c' ≤ c) :
    SiegelModularVarieties.submoduleInProof_3 c' Q χ := by
  obtain ⟨s, p, b, m⟩ := h
  refine ⟨s, p, fun i j => (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (b i j), fun v => le_trans ?_ (m v)⟩
  exact mul_le_mul_of_nonneg_right l (Finset.sum_nonneg fun i _ => mul_nonneg (p i).le (sq_nonneg _))
theorem polynomialIdentitySubmodule : ContainsSpecialLinearPosDefCondition := fun n R hR hn Q hQ => by
  obtain ⟨-, H⟩ := PureShimuraBounds.W.castRingHomIdentity SiegelModularVarieties.N.polynomialIdentity_11 SiegelModularVarieties.zmultiplesInProof n
  obtain ⟨P, χ, w⟩ := H Q hQ
  have tendstoGtAtTop : (0 : ℝ) < SiegelModularVarieties.N.polynomialIdentity n := by exact_mod_cast SiegelModularVarieties.N.polynomialIdentityPos n
  have r1 : (SiegelModularVarieties.N.polynomialIdentity n : ℝ) ≤ A 1 R := by exact_mod_cast polynomialIdentityBound_4 hR hn
  exact ⟨P, χ, submoduleInProof_521 w (by positivity) (one_div_le_one_div_of_le tendstoGtAtTop r1)⟩

end PureShimuraBounds.SiegelSetBounds
