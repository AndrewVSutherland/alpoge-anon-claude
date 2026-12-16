module
public import P.ResidueBoxFamilies.CoefficientNets.ArtinLSeries
public import P.EntropyEstimates.ScaleWindowEstimates.CoeffConditionFam

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.LogRpowCeilPosTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.CoefficientNets

theorem coeffCondition_4 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] {y : FamImpl w Γ} {r r' o o' : ℝ}
    (h : FamilyOperations.CoeffCondition_3 y r o) (hr : r ≤ r') (ho : o ≤ o') : FamilyOperations.CoeffCondition_3 y r' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, StepCondition.mono hu hr, hd.trans ho⟩

theorem coeffConditionFam_6 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] {F : ∀ α, FamImpl w (Γ α)} {r o : ℝ} (h : ∀ α, FamilyOperations.CoeffCondition_3 (F α) r o) :
    FamilyOperations.CoeffCondition_3 (FamImpl.productSubmodules F) (Fintype.card σ * r) (Fintype.card σ * o) := by
  intro X hX
  have hHyx_2 : ∀ α, IsUniformLocal fun ω => X ω α := fun α => ((iffCardSubmoduleIndep (E := fun α ω => X ω α)).mp hX).1 α
  have hl : ∀ x ∈ ((Finset.univ : Finset σ).toList.map fun α => (F α).Y fun o => X o α),
      ∃ u : w.A.M.F, StepCondition u r ∧ dist u x ≤ o := by
    intro x hx
    obtain ⟨α, -, rfl⟩ := List.mem_map.mp hx
    exact h α _ (hHyx_2 α)
  obtain ⟨u, hu, hd⟩ := ArtinLSeries.BelowInProof.stepConditionLeMul _ hl
  have hlen : (((Finset.univ : Finset σ).toList.map fun α => (F α).Y fun o => X o α).length : ℝ) =
      Fintype.card σ := by
    simp
  rw [hlen] at hu hd
  exact ⟨u, hu, hd⟩

theorem coeffConditionHu {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] {y : FamImpl w Γ} {r r' o o' : ℝ}
    (ρ : ℝ≥0) (hy : FamilyOperations.CoeffCondition_3 y r o) (hp : FamilyOperations.CoeffCondition_3 (FamImpl.filterLocal (w := w) (Γ := Γ) 1) r' o') :
    FamilyOperations.CoeffCondition_3 (FamilyOperations.distDistBound ρ id y) (r + ρ * r') (o + ρ * o') := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := hy X hX
  obtain ⟨u', hu', hd'⟩ := hp X hX
  refine ⟨u ⊞₂ ρ • u', hu.box (hu'.smul ρ), ?_⟩
  have hMulDvdMulIffLeftIdentity : dist u' (entropyFiltration w.A.toGaussianGeometry fun o => id (X o)) ≤ o' := by
    have : (FamImpl.filterLocal (w := w) (Γ := Γ) 1).Y X = entropyFiltration w.A.toGaussianGeometry X := one_smul _ _
    rw [this] at hd'
    exact hd'
  have h1 : dist (ρ • u') (ρ • entropyFiltration w.A.toGaussianGeometry fun o => id (X o)) ≤ ρ * o' := by
    rw [RadialMetricAction.distIdentity]
    exact mul_le_mul_of_nonneg_left hMulDvdMulIffLeftIdentity ρ.2
  exact (RadialMetricAction.distBound _ _ _ _).trans (add_le_add hd h1)

theorem coeffConditionFam_8 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (matrixInProof_2 κ m → ℤ)}
    (hinj : Function.Injective (matrixInProof_47 𝓔 N)) {qInProof : ℝ} (h1 : 1 ≤ qInProof)
    (hR : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) {σ δ : ℝ} (hσ : 1 ≤ σ)
    (hPowIdentity_13 : κ * (m + 1) * Real.log (3 * qInProof) ≤ σ ^ 2) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    FamilyOperations.CoeffCondition_3 (FamImpl.filterLocal (w := w) (Γ := CoeffEvalCondition 𝓔 N) 1) (20 * σ * (1 + Real.log (σ / δ))) δ := by
  intro X hX
  obtain ⟨y, hy, distInProof_13, -⟩ := isRatLePrimes w.bGt (Z := X) hX.1 hσ hδ hδ₁
    ((FloorNonnegCardIccTheory.logBound_91 hinj h1 hR X hX).trans hPowIdentity_13)
  refine ⟨y, hy.range, ?_⟩
  have : (FamImpl.filterLocal (w := w) (Γ := CoeffEvalCondition 𝓔 N) 1).Y X = entropyFiltration w.A.toGaussianGeometry X := one_smul _ _
  rw [this]
  exact distInProof_13


set_option maxHeartbeats 800000 in
theorem coeffConditionFam_7 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {c C : ℕ} (hc : 1 ≤ c) (hC : 1 ≤ C)
    {ε Θ : ℝ} {m κ N : ℕ} [NeZero N] (hε : 0 < ε) (hSubMemPow : ε ≤ 1 / 10) (hκ : κ = ⌈ε⁻¹ ^ 2⌉₊)
    (hm : 1 ≤ m) (hMBound_6 : (m : ℝ) ≤ Θ) (hLe_51 : (κ : ℝ) ≤ Θ) (hΘ : 100 ≤ Θ) (realInProof_72 : (C : ℝ) ≤ Θ)
    (hPowBound_140 : Θ ^ c ≤ sc.T)
    (hN : ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N) (hLogBound_38 : Real.log N ≤ Θ)
    {𝓔 : Finset (matrixInProof_2 κ m → ℤ)} (hinj : Function.Injective (matrixInProof_47 𝓔 N))
    (heightLeFinrank : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C)
    {ϖ : ℝ≥0} (hϖ : 0 < (ϖ : ℝ)) {R : ℕ} (hR1 : (ϖ : ℝ) * Θ ^ 8 ≤ R) :
    (∀ v : SpecAlgebraicClosureCarrier, FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (famInProof (w := w) m v (matrixInProof_47 𝓔 N))) (R / ϖ)
        (8 * Θ * (sc.T ^ 10)⁻¹)) ∧
    (∀ (v : SpecAlgebraicClosureCarrier) (ρ' : ℕ), (ρ' : ℝ) ≤ 4 * Θ →
        FamilyOperations.CoeffCondition_3 (FamilyOperations.distDistBound (ρ' : ℝ≥0) id (FamImpl.smul (padicIntDistinct v) (famInProof (w := w) m v (matrixInProof_47 𝓔 N)))) (R / ϖ)
          (8 * Θ * (sc.T ^ 10)⁻¹)) ∧
    FamilyOperations.CoeffCondition_3 (FamImpl.filterLocal (w := w) (Γ := CoeffEvalCondition 𝓔 N) 1) (R / ϖ) (8 * Θ * (sc.T ^ 10)⁻¹) := by
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hcomapImpl : (1 : ℝ) ≤ C := by exact_mod_cast (by omega : 1 ≤ C)
  have hOneStrictBound_3 : 1 ≤ κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
  have hLeMaxRightIdentity : (1 : ℝ) ≤ κ := by exact_mod_cast hOneStrictBound_3
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have realInProof_62 : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le hLeMaxRightIdentity hm1
  have hValueNonneg_48 : (1 : ℝ) ≤ (C : ℝ) / ε := by
    rw [le_div_iff₀ hε]; linarith
  have hadmImpl : sc.T ≤ (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hValueNonneg_48) (one_le_pow₀ realInProof_62)
    have h3 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
    have h4 : sc.T ^ c ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c :=
      le_mul_of_one_le_left (by positivity) h1
    linarith
  have inlInr : (0 : ℝ) < N := by linarith
  have hLogBound_37 : Real.log sc.T ≤ Θ := (Real.log_le_log hT0Impl hadmImpl).trans hLogBound_38
  have hLogBound_55 : Real.log Θ ≤ Θ - 1 := Real.log_le_sub_one_of_pos hFrameIdentity_4
  have hLogEqLogNonneg_64 : 0 ≤ Real.log Θ := Real.log_nonneg hOneStrictBound_2
  obtain ⟨qInProof, matrixInProof_955⟩ : ∃ r : ℝ, r = N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := ⟨_, rfl⟩
  rw [← matrixInProof_955] at heightLeFinrank
  have hCm : (1 : ℝ) ≤ (C : ℝ) ^ m := one_le_pow₀ hcomapImpl
  have hPowEqOneLePow_25 : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ C := one_le_pow₀ realInProof_62
  have hByIdentity_283 : 1 ≤ qInProof := by
    have : (1 : ℝ) ≤ N := by linarith
    rw [matrixInProof_955]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this hCm) hPowEqOneLePow_25
  have hLogEqBy_146 : Real.log (3 * qInProof) ≤ 2 + Θ + 3 * Θ * Real.log Θ := by
    have e1 : Real.log (3 * qInProof) = Real.log 3 + Real.log N + m * Real.log C + C * Real.log ((κ : ℝ) * m) := by
      rw [matrixInProof_955, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      ring
    have e2 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
    have e3Impl : (m : ℝ) * Real.log C ≤ Θ * Real.log Θ :=
      mul_le_mul hMBound_6 (Real.log_le_log (by linarith) realInProof_72) (Real.log_nonneg hcomapImpl) hFrameIdentity_4.le
    have e4 : (C : ℝ) * Real.log ((κ : ℝ) * m) ≤ Θ * (2 * Real.log Θ) := by
      have : Real.log ((κ : ℝ) * m) ≤ 2 * Real.log Θ := by
        rw [← Real.log_rpow hFrameIdentity_4, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact Real.log_le_log (by linarith) (by nlinarith)
      exact mul_le_mul realInProof_72 this (Real.log_nonneg realInProof_62) hFrameIdentity_4.le
    rw [e1]; nlinarith
  obtain ⟨σ, hRoots_5⟩ : ∃ s : ℝ, s = 2 * Θ ^ 2 := ⟨_, rfl⟩
  have algebraMapInProof_146 : 0 < σ := by rw [hRoots_5]; positivity
  have hσ : 1 ≤ σ := by rw [hRoots_5]; nlinarith
  have hPowIdentity_13 : (κ : ℝ) * (m + 1) * Real.log (3 * qInProof) ≤ σ ^ 2 := by
    have hAlgebraMapNeZero : 0 ≤ Real.log (3 * qInProof) := Real.log_nonneg (by linarith)
    have k1Impl : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hLe_51 (by linarith) (by positivity) (by positivity)
    have k2Impl : Real.log (3 * qInProof) ≤ 3 * Θ ^ 2 := by
      have q1Impl : 3 * Θ * Real.log Θ ≤ 3 * Θ * (Θ - 1) := mul_le_mul_of_nonneg_left hLogBound_55 (by positivity)
      have q2Impl : 3 * Θ * (Θ - 1) = 3 * Θ ^ 2 - 3 * Θ := by ring
      linarith
    have k3 : (κ : ℝ) * (m + 1) * Real.log (3 * qInProof) ≤ Θ * (Θ + 1) * (3 * Θ ^ 2) :=
      mul_le_mul k1Impl k2Impl hAlgebraMapNeZero (by positivity)
    have k4 : Θ * (Θ + 1) * (3 * Θ ^ 2) ≤ σ ^ 2 := by
      have q1Impl : 3 * Θ ^ 3 ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have q2Impl : Θ * (Θ + 1) * (3 * Θ ^ 2) = 3 * Θ ^ 4 + 3 * Θ ^ 3 := by ring
      have q3Impl : σ ^ 2 = 4 * Θ ^ 4 := by rw [hRoots_5]; ring
      have q4Impl : Θ * Θ ^ 3 = Θ ^ 4 := by ring
      linarith
    linarith
  obtain ⟨δ, hAddIdentity_8⟩ : ∃ d : ℝ, d = (sc.T ^ 10)⁻¹ := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hAddIdentity_8]; positivity
  have hδ₁ : δ ≤ 1 := by rw [hAddIdentity_8]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hL : Real.log (σ / δ) ≤ 12 * Θ := by
    have : Real.log (σ / δ) = Real.log σ + 10 * Real.log sc.T := by
      rw [Real.log_div algebraMapInProof_146.ne' hδ.ne', hAddIdentity_8, Real.log_inv, Real.log_pow]; push_cast; ring
    rw [this]
    have hs : Real.log σ ≤ 2 * Θ := by
      rw [hRoots_5, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      push_cast; nlinarith
    linarith only [hs, hLogBound_37]
  have hL0Impl : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hA : 20 * σ * (1 + Real.log (σ / δ)) ≤ 520 * Θ ^ 3 := by
    have : 1 + Real.log (σ / δ) ≤ 13 * Θ := by linarith
    calc 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (13 * Θ) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = 520 * Θ ^ 3 := by rw [hRoots_5]; ring
  have hA0Impl : 0 ≤ 20 * σ * (1 + Real.log (σ / δ)) := mul_nonneg (by linarith) (by linarith)
  have hTBound_8 : Θ ^ 8 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ hϖ]
    linarith
  have hbig : 4160 * Θ ^ 4 ≤ Θ ^ 8 := by
    have h4 : (4160 : ℝ) ≤ Θ ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 4]
    have : Θ ^ 8 = Θ ^ 4 * Θ ^ 4 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have hOneDivPosIdentity_3 : 0 ≤ δ := hδ.le
  have hToBlocksEqSym : ∀ v : SpecAlgebraicClosureCarrier, FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (famInProof (w := w) m v (matrixInProof_47 𝓔 N)))
      (2080 * Θ ^ 4) (4 * Θ * δ) := by
    intro v
    have h := ArtinLSeries.BelowInProof.coeffConditionFam_2 (w := w) hinj hByIdentity_283 heightLeFinrank v (padicIntDistinct v) hσ hPowIdentity_13 hδ hδ₁
    have algebraMapInProof_149 : ((padicIntDistinct v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [padicIntDistinct]
    have hMemIcc : (0 : ℝ) ≤ ((padicIntDistinct v : ℝ≥0) : ℝ) := (padicIntDistinct v).2
    refine coeffCondition_4 h ?_ ?_
    · have k2Impl : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (520 * Θ ^ 3) :=
        mul_le_mul hMBound_6 hA hA0Impl hFrameIdentity_4.le
      have k3 : ((padicIntDistinct v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ 4 * (Θ * (520 * Θ ^ 3)) :=
        mul_le_mul algebraMapInProof_149 k2Impl (by positivity) (by norm_num)
      nlinarith
    · have k1Impl : (m : ℝ) * δ ≤ Θ * δ := mul_le_mul_of_nonneg_right hMBound_6 hOneDivPosIdentity_3
      have : ((padicIntDistinct v : ℝ≥0) : ℝ) * (m * δ) ≤ 4 * (Θ * δ) := mul_le_mul algebraMapInProof_149 k1Impl (by positivity) (by norm_num)
      linarith
  have hMonoIdentity_9 : FamilyOperations.CoeffCondition_3 (FamImpl.filterLocal (w := w) (Γ := CoeffEvalCondition 𝓔 N) 1) (520 * Θ ^ 3) δ :=
    coeffCondition_4 (coeffConditionFam_8 (w := w) hinj hByIdentity_283 heightLeFinrank hσ hPowIdentity_13 hδ hδ₁) hA le_rfl
  have hMulIdentity_232 : δ ≤ 8 * Θ * δ := by nlinarith
  rw [← hAddIdentity_8]
  have hPowEqPowPos_2 : 0 < Θ ^ 4 := pow_pos hFrameIdentity_4 4
  refine ⟨fun v => coeffCondition_4 (hToBlocksEqSym v) (by linarith) (by nlinarith), fun v ρ' hLamBound_4 => ?_,
    coeffCondition_4 hMonoIdentity_9 (by nlinarith [pow_pos hFrameIdentity_4 3]) hMulIdentity_232⟩
  have h := coeffConditionHu (ρ' : ℝ≥0) (hToBlocksEqSym v) hMonoIdentity_9
  have kInProof : (0 : ℝ) ≤ ρ' := by positivity
  refine coeffCondition_4 h ?_ ?_
  · have : ((ρ' : ℝ≥0) : ℝ) * (520 * Θ ^ 3) ≤ 4 * Θ * (520 * Θ ^ 3) := by
      push_cast; exact mul_le_mul_of_nonneg_right hLamBound_4 (by positivity)
    nlinarith
  · have : ((ρ' : ℝ≥0) : ℝ) * δ ≤ 4 * Θ * δ := by
      push_cast; exact mul_le_mul_of_nonneg_right hLamBound_4 hOneDivPosIdentity_3
    linarith

end ArtinLSeries.LogRpowCeilPosTheory
