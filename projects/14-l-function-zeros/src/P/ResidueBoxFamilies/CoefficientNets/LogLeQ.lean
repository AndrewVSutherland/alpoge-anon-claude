module

public import P.ResidueBoxFamilies.CoefficientNets.IcoRowLeIcoIndicator
public import P.ResidueBoxFamilies.CoefficientNets.NumberFieldFinrankCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2.RowMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem logLeQ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {i₀ kl hMap m Q q' : ℕ} [NeZero Q] [NeZero q']
    (hmn : m ≤ sc.n) (hK : i₀ + hMap ≤ g.K) (hSMemQ : NumberFieldFinrankCondition_9 w sc g i₀ kl hMap m Q) (hsq : NumberFieldFinrankCondition_9 w sc g i₀ kl hMap m q')
    (row : ℕ) : ∀ (a : ℕ → ℝ → ℝ≥0), ZeroFreeHalfPlane.MeasurableCondition sc.n a → g.LamCondition a →
      (∀ j μ, a j μ ≤ icoRow_2 g i₀ kl hMap m row j μ) →
      (∀ (Q'' : ℕ) [NeZero Q''], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q'' → Real.log Q'' ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.AtTopMeasureCondition sc Q'' a)) ∧
      (∃ ζ : NeZeroFamZModCellData w sc Q a, ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ) ∧ (∃ ζ : NeZeroFamZModCellData w sc q' a, ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ) := by
  intro a ha hon hle
  have hz : ∀ j, m ≤ j → a j = 0 := by
    intro j hj
    funext μ
    have h := hle j μ
    have hs : icoRow_2 g i₀ kl hMap m row j μ = 0 := by
      unfold icoRow_2
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]
      omega
    rw [hs] at h
    exact nonpos_iff_eq_zero.mp h
  have hst : ZeroFreeHalfPlane.MeasurableCondition m a := ⟨ha.1, ha.2.1, ha.2.2.1, hz⟩
  have h01Impl := (measurableConditionEqIcoRow (kl := kl) (row := row) hK hmn).2.2
  have h1 : ∀ j μ, a j μ ≤ 1 := by
    intro j μ
    refine (hle j μ).trans ?_
    rcases h01Impl j μ with h | h <;> rw [h]
    exact zero_le_one
  have hsupp : ∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + hMap), μ ∈ g.tendstoGtElimDistinct i := by
    intro j μ hNeInProof
    have hs : icoRow_2 g i₀ kl hMap m row j μ ≠ 0 := by
      intro h0
      exact hNeInProof (nonpos_iff_eq_zero.mp ((hle j μ).trans h0.le))
    unfold icoRow_2 at hs
    obtain ⟨i, hi, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    refine ⟨i, hi, ?_⟩
    by_contra hμ
    apply hne'
    split_ifs
    · exact Set.indicator_of_notMem hμ _
    · rfl
  obtain ⟨sinInProof_4, hQ⟩ := hSMemQ a hst hon h1 hsupp
  exact ⟨sinInProof_4, hQ, (hsq a hst hon h1 hsupp).2⟩

end ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2.RowMeasureTheoryTheory
