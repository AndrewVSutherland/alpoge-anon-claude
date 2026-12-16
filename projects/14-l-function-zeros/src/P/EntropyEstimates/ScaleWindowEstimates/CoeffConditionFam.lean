module
public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InlBound
public import P.GaloisPrimeEstimates.DigitExpansions.IsRatLePrimes
public import P.EntropyEstimates.ScaleWindowEstimates.LogBound
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BelowInProof

open ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

theorem stepConditionLeMul {w : ZeroFreeHalfPlane.PairMemDomUpperData} {R δ : ℝ}
    (l : List w.A.M.F) (h : ∀ x ∈ l, ∃ u : w.A.M.F, StepCondition u R ∧ dist u x ≤ δ) :
    ∃ u : w.A.M.F, StepCondition u (l.length * R) ∧ dist u (l.foldr (· ⊞₂ ·) 0) ≤ l.length * δ := by
  induction l with
  | nil => exact ⟨0, by simpa using ExpectSumCommExpectConstTheory.negNonposTransLt (le_refl (0:ℝ)), by simp⟩
  | cons a t ih =>
    obtain ⟨u, hu, hd⟩ := h a (by simp)
    obtain ⟨u', hu', hd'⟩ := ih (fun x hx => h x (by simp [hx]))
    refine ⟨u ⊞₂ u', ?_, ?_⟩
    · have := hu.box hu'
      simp only [List.length_cons, Nat.cast_succ]
      convert this using 1; ring
    · simp only [List.foldr_cons, List.length_cons, Nat.cast_succ]
      calc dist (u ⊞₂ u') (a ⊞₂ t.foldr (· ⊞₂ ·) 0) ≤ dist u a + dist u' (t.foldr (· ⊞₂ ·) 0) := RadialMetricAction.distBound _ _ _ _
        _ ≤ δ + t.length * δ := add_le_add hd hd'
        _ = (t.length + 1) * δ := by ring

theorem logLeCoeffCondition {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (c : ℝ≥0) {σ δ : ℝ} (hσ : 1 ≤ σ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hH : ∀ X : MixedSampleSpace → Γ, IsUniformLocal X → ∀ i < m, H (fun o => artinLSeriesFilter_3 v i (T (X o))) ≤ σ ^ 2) :
    FamilyOperations.CoeffCondition_3 (FamImpl.smul c (famInProof (w := w) m v T)) (c * (m * (20 * σ * (1 + Real.log (σ / δ))))) (c * (m * δ)) := by
  intro X hX
  have hl : ∀ x ∈ ((Finset.range m).toList.map fun i => entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 v i (T (X o))),
      ∃ u : w.A.M.F, StepCondition u (20 * σ * (1 + Real.log (σ / δ))) ∧ dist u x ≤ δ := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi' : i < m := by simpa using hi
    obtain ⟨y, hy, distInProof_13, -⟩ := isRatLePrimes w.bGt (Z := fun o => artinLSeriesFilter_3 v i (T (X o)))
      (Loc.comp hX.1 (fun x => artinLSeriesFilter_3 v i (T x))) hσ hδ hδ₁ (hH X hX i hi')
    exact ⟨y, hy.range, distInProof_13⟩
  obtain ⟨u, hu, hd⟩ := stepConditionLeMul _ hl
  have hlen : (((Finset.range m).toList.map fun i => entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 v i (T (X o))).length : ℝ) = m := by
    simp
  rw [hlen] at hu hd
  refine ⟨c • u, ?_, ?_⟩
  · simpa [mul_assoc] using hu.smul c
  · show dist (c • u) (c • spanRange_16 v T X) ≤ _
    rw [RadialMetricAction.distIdentity]
    exact mul_le_mul_of_nonneg_left hd c.2

theorem coeffConditionFam_2 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (matrixInProof_2 κ m → ℤ)}
    (hinj : Function.Injective (matrixInProof_47 𝓔 N)) {qInProof : ℝ} (h1 : 1 ≤ qInProof) (hR : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof)
    (v : SpecAlgebraicClosureCarrier) (c : ℝ≥0) {σ δ : ℝ} (hσ : 1 ≤ σ) (hPowIdentity_13 : κ * (m + 1) * Real.log (3 * qInProof) ≤ σ ^ 2)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    FamilyOperations.CoeffCondition_3 (FamImpl.smul c (famInProof (w := w) m v (matrixInProof_47 𝓔 N))) (c * (m * (20 * σ * (1 + Real.log (σ / δ)))))
      (c * (m * δ)) :=
  logLeCoeffCondition v _ c hσ hδ hδ₁ fun X hX i _ =>
    (logIdentityCardBoundLe hX.1 (fun ω ω' h => by simp only [h])).trans
      ((FloorNonnegCardIccTheory.logBound_91 hinj h1 hR X hX).trans hPowIdentity_13)

theorem coeffConditionFam_3 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} (hc : 1 ≤ c)
    {ε Θ : ℝ} {r κ m N : ℕ} [NeZero N] {ϖ : ℝ≥0} {i₀ kl hMap : ℕ}
    (hLogLeZ : PairFilterLogUpdateCommData 8 c sc g ε Θ r κ m N ϖ i₀ kl hMap)
    {𝓔 : Finset (matrixInProof_2 κ m → ℤ)} (hinj : Function.Injective (matrixInProof_47 𝓔 N))
    {qInProof : ℝ} (matrixInProof_955 : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) (hLogLePow_15 : Real.log qInProof ≤ Θ ^ 2)
    {R : ℕ} (hR1 : (ϖ : ℝ) * Θ ^ 8 ≤ R) (hϖ : 0 < (ϖ : ℝ))
    {sc' : UltrafilterTendstoAtTopRepData} (hT : sc'.T = sc.T) (v : SpecAlgebraicClosureCarrier) :
    FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (famInProof (w := w) m v (matrixInProof_47 𝓔 N))) (R / ϖ) (ResidueFamilyEstimates.oneInProof sc' 2) := by
  have hΘ : (100 : ℝ) ≤ Θ := hLogLeZ.leTransLe
  have hm1 : 1 ≤ m := hLogLeZ.hOneLeM
  have hAStrictBound : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hMBound_6 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hLogLeZ.hMLeR) hLogLeZ.r_le
  have hLe_51 : (κ : ℝ) ≤ Θ := hLogLeZ.realInProof_6
  have hLeTransIdentity_9 : (100 : ℝ) ≤ sc'.T := sc'.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc'.T := by linarith
  have hLogBound_37 : Real.log sc'.T ≤ Θ := by
    have hε0 : 0 < ε := hLogLeZ.ε_pos
    have hSubMemPow : ε ≤ 1 / 10 := hLogLeZ.cardDepLe
    have h8Impl : (1 : ℝ) ≤ 8 / ε := by rw [le_div_iff₀ hε0]; linarith
    have hp : (1 : ℝ) ≤ (8 / ε) ^ r := one_le_pow₀ h8Impl
    have isPreconnectedInProof_12 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by rw [← hT]; linarith) (by omega)
    have hN := hLogLeZ.posCardLe
    push_cast at hN
    have hadmImpl : sc'.T ≤ (N : ℝ) := by
      rw [hT]
      have : sc.T ^ c ≤ (8 / ε) ^ r * sc.T ^ c := le_mul_of_one_le_left (by rw [← hT] at *; positivity) hp
      linarith
    exact (Real.log_le_log hT0Impl hadmImpl).trans hLogLeZ.hLogBound_19
  set maxInProof_122 : ℝ := max qInProof 1 with hMatrixEqLeTrans_5
  have h1 : 1 ≤ maxInProof_122 := le_max_right _ _
  have hR' : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ maxInProof_122 := fun x α => (matrixInProof_955 x α).trans (le_max_left _ _)
  have hFinrankIdentity_3 : Real.log maxInProof_122 ≤ Θ ^ 2 := by
    rcases le_total qInProof 1 with h | h
    · rw [hMatrixEqLeTrans_5, max_eq_right h, Real.log_one]; positivity
    · rw [hMatrixEqLeTrans_5, max_eq_left h]; exact hLogLePow_15
  set σ : ℝ := 2 * Θ ^ 2 with hRoots_5
  have hσ : 1 ≤ σ := by nlinarith
  have hPowIdentity_13 : (κ : ℝ) * (m + 1) * Real.log (3 * maxInProof_122) ≤ σ ^ 2 := by
    have realInProof_36 : Real.log (3 * maxInProof_122) ≤ Θ ^ 2 + 2 := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have hAlgebraMapNeZero : 0 ≤ Real.log (3 * maxInProof_122) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hLe_51 (by linarith) (by positivity) (by positivity)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * maxInProof_122) ≤ Θ * (Θ + 1) * (Θ ^ 2 + 2) :=
      mul_le_mul e1 realInProof_36 hAlgebraMapNeZero (by positivity)
    have f1 : Θ * (Θ + 1) ≤ 2 * Θ ^ 2 := by nlinarith
    have f2 : Θ ^ 2 + 2 ≤ 2 * Θ ^ 2 := by nlinarith
    have e3Impl : Θ * (Θ + 1) * (Θ ^ 2 + 2) ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) := mul_le_mul f1 f2 (by positivity) (by positivity)
    have e4 : (2 * Θ ^ 2) * (2 * Θ ^ 2) = σ ^ 2 := by rw [hRoots_5]; ring
    linarith
  have he0 : 0 < ResidueFamilyEstimates.oneInProof sc' 2 := by unfold ResidueFamilyEstimates.oneInProof; positivity
  have he1 : ResidueFamilyEstimates.oneInProof sc' 2 ≤ 1 := by
    unfold ResidueFamilyEstimates.oneInProof
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hLogIdentity_38 : Real.log (ResidueFamilyEstimates.oneInProof sc' 2) = -((1 / 3 : ℝ) ^ 2) * Real.log sc'.T := by
    unfold ResidueFamilyEstimates.oneInProof; rw [Real.log_rpow hT0Impl]
  set δ : ℝ := ResidueFamilyEstimates.oneInProof sc' 2 / (4 * m) with hAddIdentity_8
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [hAddIdentity_8, div_le_one (by positivity)]; nlinarith
  have h := coeffConditionFam_2 (w := w) hinj h1 hR' v (padicIntDistinct v) hσ hPowIdentity_13 hδ hδ₁
  have algebraMapInProof_149 : ((padicIntDistinct v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [padicIntDistinct]
  have hMemIcc : (0 : ℝ) ≤ ((padicIntDistinct v : ℝ≥0) : ℝ) := (padicIntDistinct v).2
  have hL : Real.log (σ / δ) = Real.log σ + Real.log (4 * m) + (1 / 9) * Real.log sc'.T := by
    have : σ / δ = σ * (4 * m) / ResidueFamilyEstimates.oneInProof sc' 2 := by rw [hAddIdentity_8]; field_simp
    rw [this, Real.log_div (by positivity) he0.ne', Real.log_mul (by positivity) (by positivity), hLogIdentity_38]
    ring
  have hLogEqLogNonneg_14 : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hltInProof : Real.log (4 * m) ≤ 4 * m - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hLogEqLogNonneg_22 : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have hLogEqLogNonneg_38 : 0 ≤ Real.log (4 * (m : ℝ)) := Real.log_nonneg (by linarith)
  have hValueNonneg_49 : 0 ≤ Real.log sc'.T := Real.log_nonneg (by linarith)
  have hA0Impl : 0 ≤ 1 + Real.log (σ / δ) := by rw [hL]; positivity
  have hA : 1 + Real.log (σ / δ) ≤ 3 * Θ ^ 2 := by
    rw [hL]; rw [hRoots_5] at hLogEqLogNonneg_14; nlinarith
  have hrange : ((padicIntDistinct v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ (R : ℝ) / ϖ := by
    have k1Impl : 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (3 * Θ ^ 2) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have k2Impl : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (20 * σ * (3 * Θ ^ 2)) :=
      mul_le_mul hMBound_6 k1Impl (by positivity) (by positivity)
    have k3 : ((padicIntDistinct v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ 4 * (Θ * (20 * σ * (3 * Θ ^ 2))) :=
      mul_le_mul algebraMapInProof_149 k2Impl (by positivity) (by norm_num)
    have k4 : 4 * (Θ * (20 * σ * (3 * Θ ^ 2))) = 480 * Θ ^ 5 := by rw [hRoots_5]; ring
    have k5 : 480 * Θ ^ 5 ≤ Θ ^ 8 := by
      have : (480 : ℝ) ≤ Θ ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 3]
      have h5 : (0 : ℝ) ≤ Θ ^ 5 := by positivity
      calc 480 * Θ ^ 5 ≤ Θ ^ 3 * Θ ^ 5 := mul_le_mul_of_nonneg_right this h5
        _ = Θ ^ 8 := by ring
    have k6 : Θ ^ 8 ≤ (R : ℝ) / ϖ := by rw [le_div_iff₀ hϖ]; linarith
    linarith
  have hErrBound : ((padicIntDistinct v : ℝ≥0) : ℝ) * (m * δ) ≤ ResidueFamilyEstimates.oneInProof sc' 2 := by
    have : (m : ℝ) * δ = ResidueFamilyEstimates.oneInProof sc' 2 / 4 := by rw [hAddIdentity_8]; field_simp
    rw [this]; nlinarith
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, StepCondition.mono hu hrange, hd.trans hErrBound⟩

end ArtinLSeries.BelowInProof
