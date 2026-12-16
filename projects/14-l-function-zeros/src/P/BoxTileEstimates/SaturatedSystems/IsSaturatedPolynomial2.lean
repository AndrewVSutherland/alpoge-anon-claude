module
public import P.ResidueConePoints.ProfileSpans.DistLeLog
public import P.BoxTileEstimates.SaturatedSystems.SysCore
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.ArrowCongrApplyProdCongrApplyTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.FullImpl

theorem addGt_164 {m N : ℕ} [NeZero N] {E : MixedSampleSpace → Unit × Fin (m + 1) → ZMod N} (hE : IsUniformLocal E) :
    IsUniformLocal fun o (i : Fin (m + 1)) => E o ((), i) := by
  have h := ExportDependsOnTheory.submoduleIndep hE ((Equiv.uniqueProd (Fin (m + 1)) Unit).arrowCongr (Equiv.refl (ZMod N)))
  convert h using 1
  funext o i
  simp [Equiv.arrowCongr_apply, Equiv.uniqueProd]

theorem liftInProof_22 {m N : ℕ} [NeZero N] {E : MixedSampleSpace → Fin (m + 1) → ZMod N} (hE : IsUniformLocal E) :
    IsUniformLocal fun o (α : Unit × Fin (m + 1)) => E o α.2 := by
  have h := ExportDependsOnTheory.submoduleIndep hE
    ((Equiv.uniqueProd (Fin (m + 1)) Unit).symm.arrowCongr (Equiv.refl (ZMod N)))
  convert h using 1
  funext o α
  simp [Equiv.arrowCongr_apply, Equiv.uniqueProd]

theorem addGt_128 {m N : ℕ} [NeZero N] {E E' : MixedSampleSpace → Fin (m + 1) → ZMod N} (hE : IsUniformLocal (pairVariables E E')) :
    IsUniformLocal (pairVariables (fun o (α : Unit × Fin (m + 1)) => E o α.2) fun o (α : Unit × Fin (m + 1)) => E' o α.2) := by
  have h := ExportDependsOnTheory.submoduleIndep hE
    (((Equiv.uniqueProd (Fin (m + 1)) Unit).symm.arrowCongr (Equiv.refl (ZMod N))).prodCongr
      ((Equiv.uniqueProd (Fin (m + 1)) Unit).symm.arrowCongr (Equiv.refl (ZMod N))))
  convert h using 1
  funext o
  simp only [pairVariables, Equiv.prodCongr_apply, Prod.map]
  refine Prod.ext ?_ ?_ <;> funext α <;> simp [Equiv.arrowCongr_apply, Equiv.uniqueProd]

theorem isSaturatedPolynomial_3 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {n r : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (g : TendstoFinsetSumCondition)
    (f : ℕ → ℕ) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (asIdealInProof_4 : r < (P : ℕ)) (hAddBound_23 : IsSaturatedImpl.OfSupportFiniteCoeCondition (P : ℕ) n ϖ (rangeInProof_7 g f))
    {δ : ℝ} (hValueNonneg : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (coneInProof_46 : ∀ k ≤ r, DistSubmoduleCondition δ (coreInProof_17 (w := w) n (IsSaturatedImpl.centerInvariantNeNoneIffExists r k (IsSaturatedImpl.polynomialInProof_3 r (r - k) k (rangeInProof_7 g f))) P)
      (coreInProof n ϖ r 0 g f P))
    (h0 : ∀ E : MixedSampleSpace → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n), IsUniformLocal E → radius (polynomialIff (coreInProof (w := w) n ϖ r 0 g f P E)) ≤ δ)
    {E : MixedSampleSpace → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) :
    dist (coreInProof n ϖ r 0 g f P E) (coreInProof_17 (w := w) n (IsSaturatedImpl.matrixInProof_55 r (rangeInProof_7 g f)) P E) ≤
      100 * (r + 1) * (δ + √(δ * (r * √((r + 1) * n * Real.log (P : ℕ)) +
        r * √((r + 1) * n * Real.log (P : ℕ)) + r + 1))) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  set E' : MixedSampleSpace → Fin (r + 1) → ZMod ((P : ℕ) ^ n) := fun o i => E o ((), i) with submoduleZMod_142
  have hEImpl : IsUniformLocal E' := addGt_164 hE
  have hConeSys : ∀ k ≤ r, DistSubmoduleCondition δ (ZeroFreeHalfPlane.Cone.lNeCard (w.sys P h7) n (IsSaturatedImpl.centerInvariantNeNoneIffExists r k (IsSaturatedImpl.polynomialInProof_3 r (r - k) k (rangeInProof_7 g f))))
      (IsSaturatedImpl.existsDetNatAbs (w.sys P h7) n ϖ r 0 (rangeInProof_7 g f)) := by
    intro k hk E₁ E₂ h12
    have h := coneInProof_46 k hk (fun o α => E₁ o α.2) (fun o α => E₂ o α.2) (addGt_128 h12)
    simp only [coreInProof_17, coreInProof, dif_pos h7] at h
    exact h
  have h0Impl : ∀ F : MixedSampleSpace → Fin (r + 1) → ZMod ((P : ℕ) ^ n), IsUniformLocal F →
      radius (polynomialIff (IsSaturatedImpl.existsDetNatAbs (w.sys P h7) n ϖ r 0 (rangeInProof_7 g f) F)) ≤ δ := by
    intro F hF
    have h := h0 (fun o α => F o α.2) (liftInProof_22 hF)
    simp only [coreInProof, dif_pos h7] at h
    exact h
  have hres := ArtinLSeries.FullImpl.MulLeMulOfNonnegLeftCeilMonoTheory.distLeLog_14 (w.sys P h7) w.fueterPolyaConjectureStatement h7 hr asIdealInProof_4 hn hϖ hAddBound_23 hValueNonneg hδ1 hConeSys h0Impl hEImpl
  have hF : radius (entropyFiltration (w.core P).W' E') ^ 2 = (r + 1) * n * Real.log (P : ℕ) := by
    rw [radius_sq_entropyFiltration_eq_entropy hEImpl.1, hEImpl.H, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hF' : radius (entropyFiltration (w.core P).W' E') = √((r + 1) * n * Real.log (P : ℕ)) := by
    rw [← hF, Real.sqrt_sq (valueNonneg _)]
  simp only [coreInProof, coreInProof_17, dif_pos h7]
  rw [hF'] at hres
  exact hres

end ArtinLSeries.FullImpl.ArrowCongrApplyProdCongrApplyTheory
