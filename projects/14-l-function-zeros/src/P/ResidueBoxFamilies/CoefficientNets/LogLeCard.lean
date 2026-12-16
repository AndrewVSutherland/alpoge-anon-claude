module
public import P.ResidueBoxFamilies.CoefficientNets.ArtinLSeries
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.ResidueBoxFamilies.FamilyOperations.PushFamZMod
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem logLeCard_14 : ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {grImpl : TendstoFinsetSumCondition} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    {p g g' top : σ → ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}, lam ≤ 1 → ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, ZeroFreeHalfPlane.MeasurableCondition sc.n (p α) ∧ ZeroFreeHalfPlane.MeasurableCondition sc.n (g α) ∧ ZeroFreeHalfPlane.MeasurableCondition sc.n (g' α) ∧ ZeroFreeHalfPlane.MeasurableCondition sc.n (top α)) →
    (∀ α, grImpl.LamCondition (p α) ∧ grImpl.LamCondition (g α) ∧ grImpl.LamCondition (g' α) ∧ grImpl.LamCondition (top α)) →
    (∀ α j μ, g α j μ = 0 ∨ g α j μ = 1) → (∀ α j μ, g' α j μ = 0 ∨ g' α j μ = 1) →
    (∀ α j μ, top α j μ = 0 ∨ top α j μ = 1) →
    (∀ α j μ, g α j μ ≤ g' α j μ) → (∀ α j μ, p α j μ ≤ lam) → (∀ α j μ, g' α j μ ≠ 0 → p α j μ = lam) →
    (∀ α j μ, p α j μ + (1 - lam) * g' α j μ ≤ top α j μ) →
    (∀ α (a : ℕ → ℝ → ℝ≥0), ZeroFreeHalfPlane.MeasurableCondition sc.n a → grImpl.LamCondition a → (∀ j μ, a j μ ≤ top α j μ) →
      (∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.AtTopMeasureCondition sc Q a)) ∧
      (∃ ζ : NeZeroFamZModCellData w sc (q α) a, ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ) ∧ (∃ ζ : NeZeroFamZModCellData w sc (q' α) a, ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ)) →
    (∀ α, (q' α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, Real.log (q α) ≤ sc.T ^ (1 / 2000 : ℝ)) →
    ∀ (ζ₁ : ∀ α, NeZeroFamZModCellData w sc (q α) (p α + (1 - lam) • g' α)) (ζ₂ : ∀ α, NeZeroFamZModCellData w sc (q' α) (g α))
      (ζ : ∀ α, NeZeroFamZModCellData w sc (q α) (p α + (1 - lam) • g α)),
    (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ₁ α)) → (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ₂ α)) → (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
    FamilyOperations.CondSuccCondition (FamilyOperations.push (famZMod_18 lam (1 - lam) (FamImpl.productSubmodules fun α => (ζ₁ α).toFamImpl) (FamImpl.productSubmodules fun α => (ζ₂ α).toFamImpl)))
      (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) (ResidueFamilyEstimates.oneInProof sc 5 * √(Fintype.card σ)) := by
  intro w sc grImpl σ _ _ q q' _ _ p g g' top lam hlam hT hAddLeFoldl _ hst topInProof_65 hg hg' hTopIdentity_8 hgg' hp hLamIdentity_19 htop hsup
    hqqImpl hLogLePow_13 ζ₁ ζ₂ ζ hζ₁ hζ₂ hζ
  have hErrBound : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have hmainImpl := TilesHXTheory.pushFamZMod (w := w) lam (1 - lam) (F := fun α => (ζ₁ α).toFamImpl)
    (G := fun α => (ζ₂ α).toFamImpl) (H := fun α => (ζ α).toFamImpl) (e := fun _ => ResidueFamilyEstimates.oneInProof sc 5) (fun _ => hErrBound)
    (fun α _ _ setoidInProof_19 => TilesHXTheory.distBound_172 hlam hT hAddLeFoldl (hst α) (topInProof_65 α) (hg α) (hg' α) (hTopIdentity_8 α)
      (hgg' α) (hp α) (hLamIdentity_19 α) (htop α) (hsup α) (hqqImpl α) (hLogLePow_13 α) (hζ₁ α) (hζ₂ α) (hζ α) setoidInProof_19)
  intro X hX
  refine (hmainImpl X hX).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hErrBound]
  ring

end ArtinLSeries.CoefficientNets
