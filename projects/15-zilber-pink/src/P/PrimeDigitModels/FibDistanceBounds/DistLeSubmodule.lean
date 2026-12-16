module
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 BinaryForms

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem distLeSubmodule (N : Finset (OnePoint K)) (z z' : OnePoint K → OneCoordFiltration M) {ξ : MonotoneCharZeroCondition p M} (hξ : ξ.MatrixSubmonoidEndCondition)
    (s : OnePoint K) (x : OneCoordFiltration M) {D δ ε ε' : ℝ} (hD : D ≤ submonoidEnd.TotalDegreeTopCondition N z' ξ) (hn : radius ξ ^ 2 ≤ D + ε)
    (hz : ∀ v ∈ N, dist (z v) (z' v) ≤ δ) (hx : dist (ξ.ringHomBound s) x ≤ ε') :
    dist (frobeniusLimit p N z s) x ^ 2 ≤
      2 * (radius (submoduleInProof_34 p N z) ^ 2 - D) + 2 * ε + 4 * N.card * δ * radius ξ + 2 * ε' ^ 2 := by
  have hs := (submoduleInProof_52 p N z).powLeDist hξ
  have hLtOfLtOfLeIdentity_8 : 0 ≤ radius ξ := valueNonneg ξ
  have hdegImpl : submonoidEnd.TotalDegreeTopCondition N z' ξ - N.card * δ * radius ξ ≤ submonoidEnd.TotalDegreeTopCondition N z ξ := by
    unfold submonoidEnd.TotalDegreeTopCondition
    have hsum : ∑ v ∈ N, submonoidEnd.isIntegralToSubring v (z' v) ξ - ∑ v ∈ N, submonoidEnd.isIntegralToSubring v (z v) ξ ≤ ∑ _v ∈ N, δ * radius ξ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun v hvImpl => ?_
      have h1 := submonoidEnd.subLeDist (ξ := ξ) (s := v) (z := z' v) (z' := z v)
      have h2 : dist (z' v) (z v) ≤ δ := by rw [dist_comm]; exact hz v hvImpl
      nlinarith [dist_nonneg (x := z' v) (y := z v)]
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    nlinarith
  have hSLeUniv : dist (frobeniusLimit p N z s) x ≤ dist (submoduleInProof_34 p N z) ξ + ε' := by
    rw [← submoduleIdentity_2 p N z s]
    calc dist ((submoduleInProof_34 p N z).ringHomBound s) x ≤ dist ((submoduleInProof_34 p N z).ringHomBound s) (ξ.ringHomBound s) + dist (ξ.ringHomBound s) x := dist_triangle _ _ _
      _ ≤ dist (submoduleInProof_34 p N z) ξ + ε' := add_le_add (submonoidEnd.distBound_21 _ _ _) hx
  have hd0Impl : 0 ≤ dist (frobeniusLimit p N z s) x := dist_nonneg
  have hsq : dist (frobeniusLimit p N z s) x ^ 2 ≤ (dist (submoduleInProof_34 p N z) ξ + ε') ^ 2 := pow_le_pow_left₀ hd0Impl hSLeUniv 2
  have hcomm : dist ξ (submoduleInProof_34 p N z) = dist (submoduleInProof_34 p N z) ξ := dist_comm _ _
  rw [hcomm] at hs
  nlinarith [sq_nonneg (dist (submoduleInProof_34 p N z) ξ - ε')]

end ZeroFreeHalfPlane
