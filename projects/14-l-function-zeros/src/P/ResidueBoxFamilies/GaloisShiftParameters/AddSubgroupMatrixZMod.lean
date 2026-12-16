module

public import P.ResidueBoxFamilies.GaloisShiftParameters.SumLeftSumRight
public import P.ResidueBoxFamilies.GaloisShiftParameters.SumIdentity

@[expose] public section

namespace ArtinLSeries.SubTranscendentalCondition

open Real

variable {G : Type*} [Group G] [Fintype G]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

def artinLSeries_31 {K : Type} (g : K → ℕ → ℝ) : Option K → ℕ → ℝ
  | none => fun _ => 0
  | some t => g t

noncomputable def cardInProof_34 (intermediateFieldAlgebraicClosure : ℕ → Type) (g : ∀ n, intermediateFieldAlgebraicClosure n → ℕ → ℝ) (ρ : ∀ n, F → Option (intermediateFieldAlgebraicClosure n)) :
    G → ℕ → ℕ → ℕ → ℝ :=
  fun _ _ n j => (Fintype.card F : ℝ)⁻¹ * ∑ y, artinLSeries_31 (g n) (ρ n y) j

open scoped Classical in
noncomputable def addSubgroupMatrixZMod (η : ℝ) (intermediateFieldAlgebraicClosure : ℕ → Type) (g : ∀ n, intermediateFieldAlgebraicClosure n → ℕ → ℝ)
    (ρ : ∀ n, F → Option (intermediateFieldAlgebraicClosure n)) (lab : ι → G) (num start : ι → ℕ) (i : ι) (y : F) : G → ℝ → ℝ :=
  fun τ u => if lab i = τ then polyInProof η (artinLSeries_31 (g (num i)) (ρ (num i) y)) (start i) u else 0

theorem polyIdentity_11 {Y : Type} [Fintype Y] (η : ℝ) (ψ : Y → ℕ → ℝ) (c : ℝ) (s : ℕ) (u : ℝ) :
    c * ∑ y, polyInProof η (ψ y) s u = polyInProof η (fun j => c * ∑ y, ψ y j) s u := by
  unfold polyInProof
  split_ifs <;> simp

theorem cardEqSupportCoeff (η : ℝ) (intermediateFieldAlgebraicClosure : ℕ → Type) (g : ∀ n, intermediateFieldAlgebraicClosure n → ℕ → ℝ)
    (ρ : ∀ n, F → Option (intermediateFieldAlgebraicClosure n)) (lab : ι → G) (num start : ι → ℕ) (i : ι) :
    cardInProof_65 (addSubgroupMatrixZMod η intermediateFieldAlgebraicClosure g ρ lab num start i) =
      supportCoeff_4 η (cardInProof_34 (G := G) intermediateFieldAlgebraicClosure g ρ) lab num start i := by
  classical
  funext τ u
  simp only [cardInProof_65, addSubgroupMatrixZMod, supportCoeff_4, cardInProof_34, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  split_ifs
  · exact polyIdentity_11 η _ _ _ _
  · simp

theorem cardEqBelowHsupp (η : ℝ) (intermediateFieldAlgebraicClosure : ℕ → Type) (g : ∀ n, intermediateFieldAlgebraicClosure n → ℕ → ℝ)
    (ρ : ∀ n, F → Option (intermediateFieldAlgebraicClosure n)) (lab : ι → G) (num start : ι → ℕ) :
    ∑ i, cardInProof_65 (addSubgroupMatrixZMod η intermediateFieldAlgebraicClosure g ρ lab num start i) =
      belowHsupp η (cardInProof_34 (G := G) intermediateFieldAlgebraicClosure g ρ) lab num start := by
  rw [belowHsuppEqSupportCoeff]
  exact Finset.sum_congr rfl fun i _ => cardEqSupportCoeff η intermediateFieldAlgebraicClosure g ρ lab num start i

theorem cardEqArtinLSeries_2 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {η β : ℝ} (hη : 0 < η)
    (hβ : β ≤ Real.log 2) (intermediateFieldAlgebraicClosure : ℕ → Type) (g : ∀ n, intermediateFieldAlgebraicClosure n → ℕ → ℝ)
    (ρ : ∀ n, F → Option (intermediateFieldAlgebraicClosure n)) (hg0 : ∀ n t (j : ℕ), β < ((j : ℝ) + 1) * η → g n t j = 0)
    (hgb : ∀ n t j, |g n t j| ≤ n) (lab : ι → G) (num start : ι → ℕ) (e : ι → F)
    (he : Function.Injective e) :
    cardInProof_59 (fun differentiableOnIdentity => ArtinLSeries.iicRexp sh K0 T
        (artinLSeries_29 e (addSubgroupMatrixZMod η intermediateFieldAlgebraicClosure g ρ lab num start) differentiableOnIdentity)) =
      ArtinLSeries.iicRexp sh K0 T (belowHsupp η (cardInProof_34 (G := G) intermediateFieldAlgebraicClosure g ρ) lab num start) := by
  classical
  have hOptIdentity : ∀ n (o : Option (intermediateFieldAlgebraicClosure n)) (j : ℕ), β < ((j : ℝ) + 1) * η → artinLSeries_31 (g n) o j = 0 := by
    intro n o j hj
    cases o with
    | none => rfl
    | some t => exact hg0 n t j hj
  have hArtinLSeriesEqBy_2 : ∀ n (o : Option (intermediateFieldAlgebraicClosure n)) (j : ℕ), |artinLSeries_31 (g n) o j| ≤ n := by
    intro n o j
    cases o with
    | none => simp [artinLSeries_31]
    | some t => exact hgb n t j
  have hX : ∀ i y, lamInProof (addSubgroupMatrixZMod η intermediateFieldAlgebraicClosure g ρ lab num start i y) := by
    intro i y τ
    refine ⟨?_, num i, fun u => ?_⟩
    · unfold addSubgroupMatrixZMod
      split_ifs
      · exact measurablePoly _ _ _
      · exact measurable_const
    · unfold addSubgroupMatrixZMod
      split_ifs
      · exact polyRange (Nat.cast_nonneg _) (hArtinLSeriesEqBy_2 _ _) _ _
      · simp
  have hA : ∀ i, ∃ A : ℝ, ∀ y τ v, addSubgroupMatrixZMod η intermediateFieldAlgebraicClosure g ρ lab num start i y τ v ≠ 0 →
      A ≤ v ∧ v < A + β := by
    intro i
    refine ⟨(start i : ℝ) * η, fun y τ v hvImpl => ?_⟩
    unfold addSubgroupMatrixZMod at hvImpl
    split_ifs at hvImpl
    · exact mulLeAdd_26 hη (hOptIdentity _ _) hvImpl
    · exact absurd rfl hvImpl
  rw [← cardEqBelowHsupp]
  exact cardEqArtinLSeries sh K0 T e he _ hX hβ hA

end ArtinLSeries.SubTranscendentalCondition
