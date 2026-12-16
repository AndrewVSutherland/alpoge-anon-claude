module

public import P.Framework.PointHyperplaneModels.CellDecompositions.IcoGe
import P.Framework.PointHyperplaneModels.CellDecompositions.DistBound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
open BinaryForms
variable {K : Type} [Field K] [Infinite K] {M N : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]

theorem distGe_4 (hM : M.mass = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F)
    {α α' : M.F} (h : L2Filtration.IsOpposite α α') (ϱ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀, ∀ j ≥ j₀, ∀ (e c : BinaryForms.TopIntSmulSubData M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ v ∈ T, L2Filtration.PairingsCancelOnSteps e.z e.z' (z v)) → L2Filtration.PairingsCancelOnSteps e.z e.z' α → L2Filtration.PairingsCancelOnSteps e.z e.z' α' →
      SupportMonomialComapBoundStepStep e c (fun m => supportMonomial_3 p h j (τ m) ϱ) → ∃ j₁, ∀ j' ≥ j₁,
        dist ((submoduleInProof_34 p T z).subInProof_12 j' (0 : K) (supportMonomial_3 p h j' 0 ϱ))
          ((supportMonomial_3 p h j' 0 ϱ).valueNonnegPolynomialLe.mapFiltration ((submoduleInProof_34 p T z).subInProof_12 j (0 : K) c)) ≤ ε := by
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨f, hf⟩ := ((tendstoGtValuationBound p T z).eventually (Metric.ball_mem_nhds _ h3)).exists
  obtain ⟨j₀, hMulLeAdd⟩ := eventually_atTop.1 (OpensIsAffineOpenCondition.distBound_151 hM h ϱ f
    (frobeniusData (Frobenius.ofPerfectRing K p) T z f).saturatedFiltration (inv_ne_zero ((Frobenius.ofPerfectRing K p).starPos f).ne') h3)
  set ξ := ((Frobenius.ofPerfectRing K p).Q f)⁻¹ • (frobeniusData (Frobenius.ofPerfectRing K p) T z f).saturatedFiltration.submonoidEnd_3 (Frobenius.ofPerfectRing K p) f
  refine ⟨j₀, fun j hj e c τ hτ hz h₁ h₂ hc => ?_⟩
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 (hMulLeAdd j hj e c τ hτ
    (fun u hu => OpensIsAffineOpenCondition.valuationBoundBound_4 T z f u fun v hvImpl a => hu _ (hz v hvImpl a)) h₁ h₂ hc)
  refine ⟨j₁, fun j' hj' => ?_⟩
  have b := (lipschitzWithInProof_3 (supportMonomial_3 p h j' 0 ϱ).valueNonnegPolynomialLe).dist_le_mul (ξ.subInProof_12 j (0 : K) c)
    ((submoduleInProof_34 p T z).subInProof_12 j (0 : K) c)
  simp at b
  refine (dist_triangle4 _ (ξ.subInProof_12 j' (0 : K) (supportMonomial_3 p h j' 0 ϱ))
    ((supportMonomial_3 p h j' 0 ϱ).valueNonnegPolynomialLe.mapFiltration (ξ.subInProof_12 j (0 : K) c)) _).trans ?_
  linarith [submonoidEnd.distBound_68 (submoduleInProof_34 p T z) ξ j' (0 : K) (supportMonomial_3 p h j' 0 ϱ), hj₁ j' hj',
    submonoidEnd.distBound_68 ξ (submoduleInProof_34 p T z) j (0 : K) c, dist_comm ξ (submoduleInProof_34 p T z), hf.le]

theorem icoGe_2 (hM : M.mass = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F)
    {α α' β β' : M.F} (H : ComapBoundStepData α α' β β') (hβ : L2Filtration.IsOpposite β' β)
    (hz : ∀ v ∈ T, L2Filtration.PairingsCancelOnSteps (α ⊞₂ β) (α' ⊞₂ β') (z v)) {ε : ℝ}
    (hε : 0 < ε) (j₀ realInProof_75 : ℕ) : ∃ ϱ ≥ realInProof_75, ∃ j ≥ j₀, ∃ j' ≥ j₀, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      dist ((submoduleInProof_34 p T z).subInProof_12 j' (0 : K) (supportMonomial_3 p H.hValueEqZero_2 j' 0 ϱ))
        ((supportMonomial_3 p H.hValueEqZero_2 j' 0 ϱ).valueNonnegPolynomialLe.mapFiltration ((submoduleInProof_34 p T z).subInProof_12 j (0 : K) (supportMonomial_3 p hβ j θ' ϱ))) ≤ ε := by
  have e₁ := (L2Filtration.IsOpposite.sEqStep H.hValueEqZero_2 β).1 H.comapBound.1
  have e₂ := (L2Filtration.IsOpposite.sEqStep H.hValueEqZero_2 β').1 H.comapBound.2
  obtain ⟨hV, par⟩ := matrixIdentityHnEq H.hValueEqZero_2 H.stepInProof_3 e₁ e₂
  rw [boxMidIdentityEq β, boxMidIdentityEq β'] at hV par
  have l₁ := L2Filtration.IsOpposite.matrixNonpos H.stepInProof_3 α
  have l₂ := L2Filtration.IsOpposite.matrixNonpos H.stepInProof_3 α'
  rw [matrixIdentity β, matrixIdentity β α'] at e₁
  rw [matrixIdentity β', matrixIdentity β' α'] at e₂
  have hα := (L2Filtration.IsOpposite.sEqStep hV α).2 (par α (matrixIdentitySmul H.hValueEqZero_2) (by unfold IdealIndRenameBindData; linarith))
  have hα' := (L2Filtration.IsOpposite.sEqStep hV α').2
    (par α' (matrixIdentitySmul (L2Filtration.IsOpposite.symm H.hValueEqZero_2)).symm (by unfold IdealIndRenameBindData; linarith))
  obtain ⟨hFibre, J, hJImpl, isOpenMemTarget⟩ := zIdentityLeMul (p := p) hM H hβ (submoduleInProof_34 p T z)
    (fun t => submoduleIdentity_2 p T z t ▸ onePointLab p T z t hV hz) (0 : K) (half_pos hε)
  obtain ⟨j₂, refine⟩ := distGe_4 hM T z H.hValueEqZero_2 (max realInProof_75 hFibre) (half_pos hε)
  obtain ⟨e, c, he, -, hc, hsum⟩ := isOpenMemTarget _ (le_max_right realInProof_75 hFibre) (max j₀ j₂)
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le ⟨⟨0, hJImpl⟩, Finset.mem_univ _⟩
    (hsum.trans_eq (by simp) : _ ≤ ∑ _i : Fin J, ε / 2)
  obtain ⟨j₁, hj₁⟩ := refine _ (le_max_right j₀ j₂) e (c i) _
    (fun m => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) (fun v hvImpl a => he _ (hz v hvImpl a))
    (fun a => he _ (hα a)) (fun a => he _ (hα' a)) (hc i)
  refine ⟨_, le_max_left _ _, _, le_max_left _ _, max j₀ j₁, le_max_left _ _, (i : ℕ) / J,
    ⟨by positivity, (div_lt_one (by exact_mod_cast hJImpl)).2 (by exact_mod_cast i.2)⟩,
    ((dist_triangle _ _ _).trans (add_le_add (hj₁ _ (le_max_right _ _))
      (((lipschitzWithInProof_3 _).dist_le_mul _ _).trans (by simpa using hi)))).trans_eq
      (add_halves ε)⟩

end ArithmeticProofFramework.ResidueGeometry
