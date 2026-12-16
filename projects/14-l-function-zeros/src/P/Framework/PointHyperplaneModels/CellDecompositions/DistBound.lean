module

public import P.Framework.PointHyperplaneModels.CellDecompositions.SubCardStep
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]

theorem distIdentity_151 {L L' : Type*} [CompleteRankLattice L] [CompleteRankLattice L'] {x : L2Filtration L} {y : L2Filtration L'}
    (h : x.rankMeasure = y.rankMeasure) (A : ℝ≥0) :
    dist x (x.truncate A) = dist y (y.truncate A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, L2Filtration.distEqMax, L2Filtration.distEqMax, h]

theorem stepBoundInProof_56 (T : Finset (OnePoint K)) (z : OnePoint K → M.F) (R : ℕ)
    (u : M.toSubmoduleSystem.subalgebraEnd) (hu : ∀ v ∈ T, ∀ a, ((z v).step a).subInProof_3 u ≤ (z v).step a) (a : ℝ)
    (q : ℕ) : (((dataOfPoints T z R).saturatedFiltration.step a).b q).subInProof_3 u ≤ ((dataOfPoints T z R).saturatedFiltration.step a).b q := by
  refine (stepDistinct _ u fun v b => ?_).2.1 _ q
  simp only [dataOfPoints, roundedTruncation, L2Filtration.inlBoundEqStep, L2Filtration.stepIdentity]
  split_ifs
  exacts [le_top, hu _ (T.equivFin.symm v).2 _, (SubmoduleSystem.Sub.galoisConnectionSub u).l_bot.le]

theorem valuationBoundBound_4 (T : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ)
    (u : M.toSubmoduleSystem.subalgebraEnd) (hu : ∀ v ∈ T, ∀ a, ((z v).step a).subInProof_3 u ≤ (z v).step a) (a : ℝ)
    (q : ℕ) : (((frobeniusData (Frobenius.ofPerfectRing K p) T z f).saturatedFiltration.step a).b q).subInProof_3 u ≤
      ((frobeniusData (Frobenius.ofPerfectRing K p) T z f).saturatedFiltration.step a).b q := by
  classical
  refine stepBoundInProof_56 _ _ _ u (fun v hvImpl b => ?_) a q
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hvImpl
  rw [L2Filtration.stepBoundInProof (Frobenius.starPos _ f).ne', Frobenius.sIdentity_5]
  exact hu s hs _

theorem distBound_151 (hM : M.mass = 1) {α α' : M.F} (h : L2Filtration.IsOpposite α α') (ϱ f : ℕ) (b : SaturatedFiltration M)
    {t : ℝ≥0} (ht : t ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (e c : BinaryForms.TopIntSmulSubData M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.toSubmoduleSystem.subalgebraEnd, (∀ S, L2Filtration.PairingsCancelAt e.z e.z' S → S.subInProof_3 u ≤ S) →
        ∀ a q, ((b.step a).b q).subInProof_3 u ≤ (b.step a).b q) →
      L2Filtration.PairingsCancelOnSteps e.z e.z' α → L2Filtration.PairingsCancelOnSteps e.z e.z' α' →
      SupportMonomialComapBoundStepStep e c (fun m => supportMonomial_3 p h j (τ m) ϱ) → ∀ᶠ j' in atTop,
        dist (submonoidEnd.subInProof_12 (t • b.submonoidEnd_3 (Frobenius.ofPerfectRing K p) f) j' (0 : K) (supportMonomial_3 p h j' 0 ϱ))
          ((supportMonomial_3 p h j' 0 ϱ).valueNonnegPolynomialLe.mapFiltration
            (submonoidEnd.subInProof_12 (t • b.submonoidEnd_3 (Frobenius.ofPerfectRing K p) f) j (0 : K) c)) ≤ ε := by
  set ξ := t • b.submonoidEnd_3 (Frobenius.ofPerfectRing K p) f
  obtain ⟨A, hA⟩ := ((L2Filtration.tendstoGeAtTop ξ).eventually
    (Metric.closedBall_mem_nhds ξ (show 0 < ε / 4 by positivity))).exists
  have hη : 0 < (ε / (4 * (A + 1))) ^ 2 := by positivity
  have := b.fin.to_subtype
  filter_upwards [Filter.eventually_all.2 fun B : Set.range b.step =>
    submonoidEndBound_2 h ϱ f (X := B) (by obtain ⟨_, a, rfl⟩ := B; exact b.deg a) hη]
    with j hj e c τ hτ hu h₁ h₂ hc
  filter_upwards [Filter.eventually_all.2 fun B : Set.range b.step => hj B e c τ hτ
    (fun u hu' q => by obtain ⟨_, a, rfl⟩ := B; exact hu u hu' a q) h₁ h₂ hc] with j' hj'
  refine (distBound_138 hM (η := (ε / (4 * (A + 1))) ^ 2) (fun s => ?_) A).trans ?_
  · rw [submonoidEnd.submonoidEndComapBoundEq, submonoidEnd.submonoidEndComapBoundEq, FiniteMassSubmoduleSystem.LaxHom.continuousContinuousEq_2, L2Filtration.stepBoundInProof ht, L2Filtration.stepBoundInProof ht]
    exact hj' ⟨_, s / t, rfl⟩
  rw [distIdentity_151 (submonoidEnd.matrixIdentityMatrixEq_2 _ _ _ _) A, distIdentity_151 ((FiniteMassSubmoduleSystem.LaxHom.matrixEq_2 _ _).trans
    (submonoidEnd.matrixIdentityMatrixEq_2 _ _ _ _)) A, Real.sqrt_sq (by positivity), dist_comm]
  have : 2 * (A : ℝ) * (ε / (4 * (A + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith [A.2]
  linarith [Metric.mem_closedBall.1 hA]

end ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
