module

public import P.AbcPolynomialMethod.RankDimensionComparison.ArithmeticAbelianHeightsCondition
import P.AbcPolynomialMethod.GradedOperatorSlices.DepNonneg

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryMeasureRealMonoTheory
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : SubringGenEvalCanData dep)

def zMod_7 (τ : WittCoordinatePolynomials.elimInr dep → ℝ) (c N' : ℝ) : ℝ := S.P.r * volume.real (CoeffEvalCondition τ c N')
def logLeFinrank (τ : WittCoordinatePolynomials.elimInr dep → ℝ) (c : ℝ) : ℝ :=
  (pts (fun β : WittCoordinatePolynomials.elimInr dep => (S.p : ℝ) ^ β.1.2) τ c S.P.N).ncard
def submoduleInProof_3 (τ : WittCoordinatePolynomials.elimInr dep → ℝ) : Prop := (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ ∃ β, 1 / 2 ≤ τ β

theorem oneBound_44 : S.P.ε ≤ 1 := by
  exact ProbabilityTheoryInductionOnMinTheory.oneBound_44 S
theorem zModBound_5 (τ : WittCoordinatePolynomials.elimInr dep → ℝ) {c c' N₁ N₂ : ℝ} (hc : c ≤ c') (hN : N₁ ≤ N₂) :
    zMod_7 S τ c N₁ ≤ zMod_7 S τ c' N₂ := by
  exact mul_le_mul_of_nonneg_left (volumeBound hc hN) S.ok.r_pos.le
theorem volumeLeAnalyticAt_2 : S.P.r * volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N) ≤ 2 * S.X.analyticAtInProof S.P := by
  exact ProbabilityTheoryInductionOnMinTheory.volumeLeAnalyticAt S
theorem zModBound (τ : WittCoordinatePolynomials.elimInr dep → ℝ) (c : ℝ) : zMod_7 S τ c S.P.N ≤ 2 * S.X.analyticAtInProof S.P := by
  exact (mul_le_mul_of_nonneg_left (measureReal_mono
    (show CoeffEvalCondition τ c S.P.N ⊆ coeffCondition _ S.P.N from fun x hx => ⟨hx.1, hx.2.1, by simp⟩)
    (volumeNeTop _ _ _)) S.ok.r_pos.le).trans (volumeLeAnalyticAt_2 S)

theorem depLeCard (τ : WittCoordinatePolynomials.elimInr dep → ℝ) (c : ℝ) :
    |(existsCastSubmatrix (fIff dep) S.κ).real (S.P.subringInProof_55 (CoeffEvalCondition τ c S.P.N)) - zMod_7 S τ c S.P.N| ≤
    20 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε * S.X.analyticAtInProof S.P := by
  refine (S.ok.hMulBound_9 _ (measurableSetInProof_3 τ c S.P.N) fun x hx β => ⟨(singleLeSumMemUnivMem _ _ _ x hx β).1, by
    linarith [(singleLeSumMemUnivMem _ _ _ x hx β).2, S.valuePos_7]⟩).trans ?_
  have := mul_le_mul_of_nonneg_left (zModBound S τ c)
    (by positivity [S.ok.ε_pos] : (0 : ℝ) ≤ 10 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε)
  rw [zMod_7] at this
  linarith

theorem submoduleLeZMod (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (S : SubringGenEvalCanData dep) (τ : WittCoordinatePolynomials.elimInr dep → ℝ) (c : ℝ), submoduleInProof_3 τ →
    zMod_7 S τ (c + 4 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ)
      (S.P.N + 4 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ) ≤
      zMod_7 S τ c S.P.N + C * S.P.ε * S.X.analyticAtInProof S.P := by
  obtain ⟨C, hC, hvImpl⟩ := volumeBound_2 (WittCoordinatePolynomials.elimInr dep)
  refine ⟨8 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * C, by positivity, fun S τ c hτ => ?_⟩
  set b := (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ)
  have hN := S.valuePos_7
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hε := S.ok.ε_pos
  have h := (hvImpl S.P.N (4 * b * S.P.Δ) hN (by rw [S.ok.variableChangeEq]; positivity) (by
    rw [S.ok.variableChangeEq]; nlinarith [mul_le_mul_of_nonneg_right (ProbabilityTheoryInductionOnMinTheory.cardBound_79 S) hN.le])).2
      τ c hτ.1 hτ.2
  rw [show 4 * b * S.P.Δ / S.P.N = 4 * b * S.P.ε by rw [S.ok.variableChangeEq]; field_simp] at h
  have h1 := mul_le_mul_of_nonneg_left h S.ok.r_pos.le
  have h3 := mul_le_mul_of_nonneg_left (volumeLeAnalyticAt_2 S) (by positivity : 0 ≤ C * (4 * b * S.P.ε))
  simp only [zMod_7]
  linarith

variable {S} {t : WittCoordinatePolynomials.elimInr dep → ℕ} {C₀ : ℝ}
theorem mulBoundInProof_122 (h : S.GeneralPositionImpl t C₀) : |S.elimInrDep_6 * rank (S.oneLeValuation t) - S.P.r| ≤ |C₀| * S.P.ε * S.P.r := by
  exact h.mass.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) S.ok.ε_pos.le) S.ok.r_pos.le)

theorem zModLeAnalyticAt (h : S.GeneralPositionImpl t C₀) {τ : WittCoordinatePolynomials.elimInr dep → ℝ} (hτ : submoduleInProof_3 τ) (c : ℝ) :
    zMod_7 S τ c S.P.N ≤ logLeFinrank S τ c * rank (S.oneLeValuation t) + 2 * |C₀| * S.P.ε * S.X.analyticAtInProof S.P := by
  have h1 : S.elimInrDep_6 * volume.real (CoeffEvalCondition τ c S.P.N) ≤ logLeFinrank S τ c :=
    volumeLePts (ProbabilityTheoryInductionOnMinTheory.oneLeLam S) (fun β => (hτ.1 β).1) c S.P.N
  have h2 := (abs_le.1 (mulBoundInProof_122 h)).1
  have h3 : S.P.r * volume.real (CoeffEvalCondition τ c S.P.N) ≤ 2 * S.X.analyticAtInProof S.P := zModBound S τ c
  have hvImpl : 0 ≤ volume.real (CoeffEvalCondition τ c S.P.N) := measureReal_nonneg
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (abs_nonneg C₀) S.ok.ε_pos.le)
  have h5 := mul_le_mul_of_nonneg_left h1 (valueNonneg_5 (S.oneLeValuation t))
  have h6Impl := mul_le_mul_of_nonneg_right
    (by linarith : S.P.r ≤ S.elimInrDep_6 * rank (S.oneLeValuation t) + |C₀| * S.P.ε * S.P.r) hvImpl
  rw [zMod_7]
  linarith

theorem cardBound_94 (dep : ι → ℕ) (C₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SubringGenEvalCanData dep) t, S.GeneralPositionImpl t C₀ →
    ∀ (τ : WittCoordinatePolynomials.elimInr dep → ℝ) (c c' : ℝ), submoduleInProof_3 τ →
      c + Fintype.card (WittCoordinatePolynomials.elimInr dep) ≤
        c' + 4 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ →
      logLeFinrank S τ c * rank (S.oneLeValuation t) ≤ zMod_7 S τ c' S.P.N + C * S.P.ε * S.X.analyticAtInProof S.P := by
  obtain ⟨C, hC, hl⟩ := submoduleLeZMod dep
  refine ⟨C + |C₀| * (2 + C), by positivity, fun S t h τ c c' hτ hcc => ?_⟩
  set b := (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ)
  have hV : 0 ≤ volume.real (CoeffEvalCondition τ (c + b) (S.P.N + b)) := measureReal_nonneg
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hΔ : 1 ≤ S.P.Δ := by nlinarith [S.ok.factorialBound, oneBound_44 S, S.ok.ε_pos]
  have h1 : logLeFinrank S τ c ≤ S.elimInrDep_6 * volume.real (CoeffEvalCondition τ (c + b) (S.P.N + b)) :=
    ptsLeVolume (ProbabilityTheoryInductionOnMinTheory.oneLeLam S) hτ.1 c S.P.N
  have h2 := mul_le_mul_of_nonneg_right (abs_le.1 (mulBoundInProof_122 h)).2 hV
  have h3 : S.P.r * volume.real (CoeffEvalCondition τ (c + b) (S.P.N + b)) ≤
      zMod_7 S τ (c' + 4 * b * S.P.Δ) (S.P.N + 4 * b * S.P.Δ) :=
    zModBound_5 S τ hcc (by nlinarith [mul_le_mul_of_nonneg_left hΔ hb, hb])
  have hk : 0 ≤ |C₀| * S.P.ε := mul_nonneg (abs_nonneg _) S.ok.ε_pos.le
  have h4 := hl S τ c' hτ
  have h5 := mul_le_mul_of_nonneg_left h3 hk
  have h6Impl := mul_le_mul_of_nonneg_left (show zMod_7 S τ (c' + 4 * b * S.P.Δ) (S.P.N + 4 * b * S.P.Δ) ≤
    (2 + C) * S.X.analyticAtInProof S.P by nlinarith [zModBound S τ c', mul_nonneg hC S.analyticAtPos.le, oneBound_44 S]) hk
  linarith [mul_le_mul_of_nonneg_right h1 (valueNonneg_5 (S.oneLeValuation t))]

variable (S)
theorem ptsIff (ω : ι → ℝ) (c : ℝ) (a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep) :
    a ∈ pts (fun β : WittCoordinatePolynomials.elimInr dep => (S.p : ℝ) ^ β.1.2) (fun β => ω β.1.1) c S.P.N ↔
      WittCoordinatePolynomials.finsuppWeight S.p 1 a < S.P.N ∧ WittCoordinatePolynomials.finsuppWeight S.p ω a ≤ c := by
  rw [elimInrIdentity, elimInrIdentity]
  simp only [pts, CoeffEvalCondition, Set.mem_ofPred_eq, Pi.one_apply, one_mul]
  exact ⟨fun h => h.2, fun h => ⟨fun β => by positivity, h⟩⟩

theorem finrankIdentity_7 (t : WittCoordinatePolynomials.elimInr dep → ℕ)
    (b : Submodule (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.DualSubmoduleDepCarrier S.p dep (intermediateFieldAlgebraicClosure S.p) S.P.N)) :
    rank (S.subDep t b) = Module.finrank (intermediateFieldAlgebraicClosure S.p) b * rank (S.oneLeValuation t) := by
  rw [SubringGenEvalCanData.subDep, singleIdentityEqFinrank, LinearEquiv.finrank_map_eq]

theorem leRflSubmoduleLe (t : WittCoordinatePolynomials.elimInr dep → ℕ)
    {b b' : Submodule (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.DualSubmoduleDepCarrier S.p dep (intermediateFieldAlgebraicClosure S.p) S.P.N)} (h : b ≤ b') :
    S.subDep t b ≤ S.subDep t b' := by
  exact singleIdentityIffScalarColumnImage.2 fun v hvImpl => singleIdentityIffScalarColumnImage.1 le_rfl v (Submodule.map_mono h hvImpl)

theorem distSubmoduleLe (z : ι → ℤ) (T : Finset ι) {θ θ' : ℝ} (h : θ ≤ θ') :
    S.submoduleDep_11 z T θ ≤ S.submoduleDep_11 z T θ' := by
  rw [SubringGenEvalCanData.submoduleDep_11, SubringGenEvalCanData.submoduleDep_11, ← S.h.dist.realInProof_21 _ S.cutValuePosLe, ← S.h.dist.realInProof_21 _ S.cutValuePosLe]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a ha => le_trans ha h))

theorem finrankEqAevalIdentity (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (intermediateFieldAlgebraicClosure S.p) (S.submoduleDep_11 z T θ) : ℝ) = logLeFinrank S (fun β => aevalIdentity_3 (aevalEqZero_3 dep T) β) θ := by
  rw [SubringGenEvalCanData.submoduleDep_11, WittCoordinatePolynomials.finrankEqDep, logLeFinrank]
  simp_rw [aevalIdentityIdentity_32]
  congr 2
  ext a
  exact (ptsIff S (WittCoordinatePolynomials.valuationLtOne_2 T) θ a).symm

theorem cardLeFinrank_3 (ω : ι → ℝ≥0) (γ : ℝ) : (Fintype.card (toLexInProof S.p dep S.P.N) : ℝ) ≤
    Module.finrank (intermediateFieldAlgebraicClosure S.p) (S.submoduleDep_12 ω γ) + logLeFinrank S (fun β => ω β.1.1) γ := by
  have hw := ProbabilityTheoryInductionOnMinTheory.oneLeLam S
  rw [S.cardEqPts, SubringGenEvalCanData.submoduleDep_12, WittCoordinatePolynomials.finrankEqDep_3, logLeFinrank, ← Nat.cast_add, Nat.cast_le]
  refine (Set.ncard_le_ncard (fun a ha => ?_) (((pts_2 hw 0 0 S.P.N).subset
    fun a ha => ProbabilityTheoryInductionOnMinTheory.ptsIff.2 ha.1).union (pts_2 hw _ γ S.P.N))).trans
    (Set.ncard_union_le _ _)
  have h1 := ProbabilityTheoryInductionOnMinTheory.ptsIff.1 ha
  exact (le_total γ _).imp (⟨h1, ·⟩) fun h => (ptsIff S (fun l => (ω l : ℝ)) γ a).2 ⟨h1, h⟩

theorem submoduleGtAevalIdentity {T : Finset ι} (h : (aevalEqZero_3 dep T).Nonempty) :
    submoduleInProof_3 fun β => (aevalIdentity_3 (aevalEqZero_3 dep T) β : ℝ) := by
  obtain ⟨β, hβ⟩ := h
  exact ⟨fun β' => by by_cases hb : β' ∈ aevalEqZero_3 dep T <;> simp [aevalIdentity_3, hb], β, by norm_num [aevalIdentity_3, hβ]⟩

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryMeasureRealMonoTheory
