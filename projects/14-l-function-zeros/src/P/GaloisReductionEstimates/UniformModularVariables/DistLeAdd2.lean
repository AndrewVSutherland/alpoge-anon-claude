module

public import P.GaloisReductionEstimates.UniformModularVariables.ToExtLeMatrix
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.GaloisReductionEstimates.UniformModularVariables.ConeIdentity
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}

theorem distLeAdd_35 (S : PrimePowerFiltrationSystem D) {n : ℕ} {σ Γ Γ' : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ]
    [Fintype Γ'] {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (A α)) {ϱ : ℝ≥0}
    (hLamBound_3 : ∀ α, ∀ μ ∈ windowRange p, A α 0 μ ≤ ϱ) {B : FamElimInrDepNilData} {G : MixedSampleSpace → Γ} (hG : B.Is G) {G' : MixedSampleSpace → Γ'} {η₁ η₂ η₃ : ℝ}
    (h₁ : dist (entropyFiltration W G) (entropyFiltration W G') ≤ η₁) {F : MixedSampleSpace → σ → ZMod (p ^ n)} (hU : IsUniformLocal (pairVariables F G')) {y : W.M.F}
    (hy : ∃ y₁ : W.M.F, IsFixedByStabilizer G' y₁ ∧ dist y y₁ ≤ η₃) (hyBImpl : ∃ y₀ : W.M.F, B.subringInProof_3 y₀ ∧ dist y y₀ ≤ η₂)
    (distCone : ∃ z₀ : W.M.F, B.subalgebraMvPolynomial W z₀ ∧ dist (ZeroFreeHalfPlane.Cone.lNeCard S n A F) z₀ ≤ η₂) (u : σ → (ZMod (p ^ n))ˣ)
    (φ : σ → Γ' → ZMod (p ^ n)) :
    dist (toExtLeMatrix W B ϱ (y ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n A fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (G' ω)))
      (y ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n A F) ≤ 2 * ϱ * η₁ + 2 * η₃ + 4 * η₂ := by
  obtain ⟨y₁, hy₁, hHswap⟩ := hy
  obtain ⟨y₀, hy₀, hHswap_4⟩ := hyBImpl
  obtain ⟨z₀, hz₀, hHswap_2⟩ := distCone
  have hAevalIdentity_8 := coneIdentity_50 S hA hLamBound_3 hU hy₁ u φ
  generalize ZeroFreeHalfPlane.Cone.lNeCard S n A (fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (G' ω)) = v at hAevalIdentity_8 ⊢
  generalize ZeroFreeHalfPlane.Cone.lNeCard S n A F = m at hAevalIdentity_8 hHswap_2 ⊢
  have ho := (FamElimInrDepNilData.topInProof (W := W) B).smul ϱ
  have hcancelImpl : toExtLeMatrix W B ϱ (y₀ ⊞₂ z₀) = y₀ ⊞₂ z₀ :=
    ho.xIdentity_4 (ho.stepInProof ((FamElimInrDepNilData.topInProof B).smulStepCondition (FamElimInrDepNilData.topInProof_3 hy₀) ϱ)
      ((FamElimInrDepNilData.topInProof B).smulStepCondition (FamElimInrDepNilData.lamInProof_4 hz₀) ϱ))
  have hDistGtToNNReal : ∀ a b : W.M.F, dist (toExtLeMatrix W B ϱ a) (toExtLeMatrix W B ϱ b) ≤ dist a b := fun a b => by
    unfold toExtLeMatrix
    refine (RadialMetricAction.distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (RadialMetricAction.distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
  have htop : B.top W = entropyFiltration W G := hG.top
  have hswap : dist (ϱ • entropyFiltration W G) (ϱ • entropyFiltration W G') ≤ ϱ * η₁ := by
    rw [RadialMetricAction.distIdentity]
    exact mul_le_mul_of_nonneg_left h₁ ϱ.coe_nonneg
  have d1 : dist (toExtLeMatrix W B ϱ (y ⊞₂ v)) ((y₁ ⊞₂ m ⊞₂ ϱ • entropyFiltration W G') ⊞₂ ϱ • B.existsCharZeroIsAlgClosed W) ≤ η₃ + ϱ * η₁ := by
    rw [← hAevalIdentity_8]
    unfold toExtLeMatrix
    rw [htop]
    refine (RadialMetricAction.distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (RadialMetricAction.distBound _ _ _ _).trans (add_le_add ?_ hswap)
    refine (RadialMetricAction.distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact hHswap
  have d2 : dist ((y₁ ⊞₂ m ⊞₂ ϱ • entropyFiltration W G') ⊞₂ ϱ • B.existsCharZeroIsAlgClosed W) (toExtLeMatrix W B ϱ (y ⊞₂ m)) ≤ η₃ + ϱ * η₁ := by
    unfold toExtLeMatrix
    rw [htop]
    refine (RadialMetricAction.distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (RadialMetricAction.distBound _ _ _ _).trans (add_le_add ?_ (by rw [dist_comm]; exact hswap))
    refine (RadialMetricAction.distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm]
    exact hHswap
  have d3 : dist (toExtLeMatrix W B ϱ (y ⊞₂ m)) (y ⊞₂ m) ≤ 4 * η₂ := by
    have h1 : dist (y ⊞₂ m) (y₀ ⊞₂ z₀) ≤ 2 * η₂ := (RadialMetricAction.distBound _ _ _ _).trans (by linarith)
    calc dist (toExtLeMatrix W B ϱ (y ⊞₂ m)) (y ⊞₂ m)
        ≤ dist (toExtLeMatrix W B ϱ (y ⊞₂ m)) (toExtLeMatrix W B ϱ (y₀ ⊞₂ z₀)) + dist (y₀ ⊞₂ z₀) (y ⊞₂ m) := by
          rw [hcancelImpl]
          exact dist_triangle _ _ _
      _ ≤ 2 * η₂ + 2 * η₂ := add_le_add ((hDistGtToNNReal _ _).trans h1) (by rw [dist_comm]; exact h1)
      _ = 4 * η₂ := by ring
  have h4 := dist_triangle4 (toExtLeMatrix W B ϱ (y ⊞₂ v)) ((y₁ ⊞₂ m ⊞₂ ϱ • entropyFiltration W G') ⊞₂ ϱ • B.existsCharZeroIsAlgClosed W)
    (toExtLeMatrix W B ϱ (y ⊞₂ m)) (y ⊞₂ m)
  linarith

end ArtinLSeries.GaloisConjugateShifts
