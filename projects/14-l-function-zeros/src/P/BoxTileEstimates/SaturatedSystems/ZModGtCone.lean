module
public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.BoxTileEstimates.SaturatedSystems.HEAddGt
import P.ResidueConePoints.ProfileSpans.MulGt
import P.ResidueConePoints.ProfileSpans.OfBlowupDataOfSeq
import P.ResidueConePoints.ProfileSpans.SqrtBound
import P.ResidueConePoints.ProfileSpans.ValuePos
import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv
import P.WittLinearExtension.TeichmullerFibres.MatrixZMod
import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.IInfCongrConeEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.SysMeasurableSumTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FullImpl

section Local

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}

private theorem measurableConditionIsSaturated_4 {f : ℝ → ℕ} (hfm : Measurable f) (hfnImpl : ∀ μ, f μ ≤ n) : ZeroFreeHalfPlane.MeasurableCondition n (IsSaturatedImpl.adjoinEqTop f) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold IsSaturatedImpl.adjoinEqTop
    exact Measurable.ite (measurableSet_lt measurable_const hfm) measurable_const measurable_const
  · unfold IsSaturatedImpl.adjoinEqTop
    split_ifs <;> simp
  · unfold IsSaturatedImpl.adjoinEqTop
    split_ifs with h₁ h₂ <;> simp <;> omega
  · funext μ
    have := hfnImpl μ
    simp only [IsSaturatedImpl.adjoinEqTop, Pi.zero_apply]
    rw [ite_eq_right_iff]
    intro h
    exact absurd h (by omega)

private theorem isSaturated_12 {f : ℝ → ℕ} (hfm : Measurable f) (hfnImpl : ∀ μ, f μ ≤ n) {q : ℕ} (c : Fin (q + 1) → ℕ)
    (t : ℝ≥0) : MeasurableConditionCondition n (t • IsSaturatedImpl.artinLSeriesIsSaturated c f) := fun i => by
  have : (t • IsSaturatedImpl.artinLSeriesIsSaturated c f) i = (t * (c i : ℝ≥0)) • IsSaturatedImpl.adjoinEqTop f := by
    funext j μ
    simp [IsSaturatedImpl.artinLSeriesIsSaturated, nsmul_eq_mul, mul_assoc]
  rw [this]
  exact measurableCondition_2 (measurableConditionIsSaturated_4 hfm hfnImpl) _

private theorem locIdentity_38 {q : ℕ} {a : FinSignTypeAttributeData q} (ha : MeasurableConditionCondition n a) (g : mixedRenamingGroup) {E : MixedSampleSpace → Fin (q + 1) → ZMod (p ^ n)}
    (hE : IsUniformLocal E) (u : SpecAlgebraicClosureCarrier) : g • coneRev S n a E u = coneRev S n a (moveVar g E) u := by
  cases u with
  | none => exact (ZeroFreeHalfPlane.Cone.spanIdentityEqv S (fun i => ha _)).eqv g E hE
  | some w => exact (ZeroFreeHalfPlane.Cone.spanIdentityEqv S ha).eqv g _ (PrimeCharPCondition_5.aevalIdentityGt hE _)

private theorem eqvIsSaturated {ϖ : ℝ≥0} {f : ℝ → ℕ} (hfm : Measurable f) (hfnImpl : ∀ μ, f μ ≤ n) (m k : ℕ) :
    Eqv (IsSaturatedImpl.existsDetNatAbs S n ϖ m k f) := by
  intro g E hE
  have hT₁ := isSaturated_12 hfm hfnImpl (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) ϖ
  have hT₃ := isSaturated_12 hfm hfnImpl (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) ϖ
  unfold IsSaturatedImpl.existsDetNatAbs
  rw [smul_comm g ϖ⁻¹, actSubmoduleGt]
  refine congrArg (fun z => ϖ⁻¹ • fibZMod p (IsSaturatedImpl.onePointZMod_3 p) z (SpecAlgebraicClosureCarrier.idealInclusion p (some 0))) (funext fun v => ?_)
  unfold IsSaturatedImpl.onePointZMod_8
  split_ifs
  · exact locIdentity_38 S hT₃ g hE _
  · exact locIdentity_38 S hT₁ g hE _
  · exact locIdentity_38 S hT₁ g hE _

end Local

theorem nBound_9 (g : TendstoFinsetSumCondition) {f : ℕ → ℕ} {n : ℕ} (hfnImpl : ∀ i, f i ≤ n) (μ : ℝ) : rangeInProof_7 g f μ ≤ n := by
  have hdisj : ∀ i j : ℕ, ∀ μ, μ ∈ g.tendstoGtElimDistinct i → μ ∈ g.tendstoGtElimDistinct j → i = j := by
    intro i j μ hi hj
    by_contra hNeInProof
    rcases Nat.lt_or_gt_of_ne hNeInProof with h | h
    · have h1 : g.β * Real.exp ((i + 1 : ℕ) * g.η) ≤ g.β * Real.exp (j * g.η) := by
        gcongr
        · exact g.hValuePos.le
        · exact g.hValuePos_2.le
        · exact_mod_cast h
      have := hi.2
      have := hj.1
      push_cast at h1
      linarith
    · have h1 : g.β * Real.exp ((j + 1 : ℕ) * g.η) ≤ g.β * Real.exp (i * g.η) := by
        gcongr
        · exact g.hValuePos.le
        · exact g.hValuePos_2.le
        · exact_mod_cast h
      have := hj.2
      have := hi.1
      push_cast at h1
      linarith
  unfold rangeInProof_7
  by_cases hex : ∃ i ∈ Finset.range g.K, μ ∈ g.tendstoGtElimDistinct i
  · obtain ⟨i, hILeK, hμ⟩ := hex
    rw [Finset.sum_eq_single_of_mem i hILeK fun j _ hji => if_neg fun hFinsuppIdentity => hji (hdisj j i μ hFinsuppIdentity hμ)]
    rw [if_pos hμ]
    exact hfnImpl i
  · push_neg at hex
    rw [Finset.sum_eq_zero fun i hi => if_neg (hex i hi)]
    exact Nat.zero_le _

theorem measurableInProof_16 (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) : Measurable (rangeInProof_7 g f) := by
  unfold rangeInProof_7
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite measurableSet_Ioc measurable_const measurable_const

theorem eqvCore {w : ZeroFreeHalfPlane.PairMemDomUpperData} (n : ℕ) (ϖ : ℝ≥0) (m k : ℕ) (g : TendstoFinsetSumCondition) {f : ℕ → ℕ} (hfnImpl : ∀ i, f i ≤ n)
    (P : Nat.Primes) : Eqv (coreInProof (w := w) n ϖ m k g f P) := by
  intro γ E hE
  by_cases h : 7 ≤ (P : ℕ)
  · simp only [coreInProof, dif_pos h]
    exact eqvIsSaturated (w.sys P h) (measurableInProof_16 g f) (nBound_9 g hfnImpl) m k γ _ (addGt_34 hE)
  · simp only [coreInProof, dif_neg h]
    exact valueEqZero_4 γ

theorem zModGtCone {w : ZeroFreeHalfPlane.PairMemDomUpperData} (n m : ℕ) (hmn : m ≤ n) (g : TendstoFinsetSumCondition) (i₀ kl hMap : ℕ) (P : Nat.Primes) :
    Eqv (fun E : MixedSampleSpace → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n) => if h : 7 ≤ (P : ℕ) then
      ZeroFreeHalfPlane.Cone.lNeCard (w.sys P h) n (fun i => (5 * m : ℝ≥0) • CoefficientNets.icoIndicator_3 g (κ := 1) i₀ kl hMap ((0 : Fin 1), i))
        (fun o i => E o ((), i)) else (0 : (w.core P).W'.M.F)) := by
  intro γ E hE
  by_cases h : 7 ≤ (P : ℕ)
  · simp only [dif_pos h]
    exact (ZeroFreeHalfPlane.Cone.spanIdentityEqv (w.sys P h) fun i => measurableCondition_2 (unfoldMeasurableSum g hmn i₀ kl hMap _) _).eqv γ _
      (addGt_34 hE)
  · simp only [dif_neg h]
    exact valueEqZero_4 γ

end ArtinLSeries.FullImpl.SysMeasurableSumTheory
