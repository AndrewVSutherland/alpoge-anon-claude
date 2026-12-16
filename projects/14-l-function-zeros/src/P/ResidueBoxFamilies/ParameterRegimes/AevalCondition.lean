module
public import P.ResidueBoxFamilies.ParameterRegimes.IntermediateFieldMvPolynomial
public import P.ResidueBoxFamilies.OrderReduction.NeZeroMatrixCondition
public import P.ResidueBoxFamilies.OrderReduction.RBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FilterExpCondition.LtCeilCoeNonnegTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

theorem logIdentity_30 (x : ℕ) : Real.log ((2 ^ x : ℕ) : ℝ) = x * Real.log 2 := by
  push_cast
  exact Real.log_pow _ _

theorem existsMvPolynomial_10 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → MatrixInProof}
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {D R o ε : ℝ} (hq : q = q')
    (s : mvPolynomialInProof_2 w sc h η P q D R o ε) (p : σ → ℕ → ℝ → ℝ≥0) :
    ∃ s' : mvPolynomialInProof_2 w sc h η P q' D R o ε, ∀ lo U δ : ℝ, ResidueFamilyEstimates.AlgebraMapCondition_2 sc p s.y lo U δ → ResidueFamilyEstimates.AlgebraMapCondition_2 sc p s'.y lo U δ := by
  subst hq
  exact ⟨s, fun _ _ _ hA => hA⟩

theorem valueNonneg_26 (P : MatrixInProof) {η : ℝ} (hη : 0 < η) (m : ℕ) (k₀ k₁ : ℤ) : 0 ≤ P.wt η m k₀ k₁ := by
  unfold MatrixInProof.wt
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _) ?_
  rw [sub_nonneg, Real.exp_le_exp]
  nlinarith

theorem ltSuccIffIsLt_2 {η : ℝ} (hη : 0 < η) {m : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} {A : ℝ≥0} (hA : A ≤ 1)
    (hIcoInclusion : AddMonoidAlgebraCondition η f) (hf : ∀ ℓ k, f ℓ k ≤ m) (α : Λ × Fin (m + 1)) :
    (matrixInProof_119 A (matrixInProof_106 m f) α).SubringLamCondition m 0 (logInProof_3 η) := by
  have hs : (α.2 : ℕ) ≤ m := Nat.lt_succ_iff.mp α.2.isLt
  unfold MatrixInProof.SubringLamCondition matrixInProof_119 matrixInProof_106 artinLSeries_10 MatrixInProof.matrixInProof_42
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj
    dsimp only
    by_cases h1 : j' < f α.1 k + (α.2 : ℕ) - m
    · have h2 : j < f α.1 k + (α.2 : ℕ) - m := lt_of_le_of_lt hjj h1
      simp [h1, h2]
    · simp [h1]
  · intro j k
    dsimp only
    split_ifs
    · simpa using hA
    · simp
  · intro j k hj
    dsimp only
    have hfkImpl := hf α.1 k
    have hn : ¬ j < f α.1 k + (α.2 : ℕ) - m := by omega
    simp [hn]
  · intro j k hNeInProof
    dsimp only at hNeInProof
    have hj : j < f α.1 k + (α.2 : ℕ) - m := by
      by_contra hc
      simp [hc] at hNeInProof
    have rEqZero : f α.1 k ≠ 0 := by omega
    obtain ⟨hk0Impl, hexpImpl⟩ := hIcoInclusion α.1 k rEqZero
    refine ⟨hk0Impl, ?_⟩
    have hl := Real.log_le_log (Real.exp_pos _) hexpImpl
    rw [Real.log_exp] at hl
    have hk : ((k : ℝ) + 1) ≤ Real.log 1.8 / η := by rw [le_div_iff₀ hη]; exact hl
    unfold logInProof_3
    exact Int.lt_ceil.mpr (by linarith)

theorem aevalCondition_4 {m : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} (hf : ∀ ℓ k, f ℓ k ≤ m) (A : ℝ≥0)
    (α : Λ × Fin (m + 1)) (h0 : (α.2 : ℕ) = 0) : AevalCondition_5 (matrixInProof_119 A (matrixInProof_106 m f)) α := by
  intro j k
  have hfkImpl := hf α.1 k
  have hn : ¬ j < f α.1 k + (α.2 : ℕ) - m := by omega
  simp [matrixInProof_119, matrixInProof_106, artinLSeries_10, MatrixInProof.matrixInProof_42, hn]

end ArtinLSeries.FilterExpCondition.LtCeilCoeNonnegTheory
