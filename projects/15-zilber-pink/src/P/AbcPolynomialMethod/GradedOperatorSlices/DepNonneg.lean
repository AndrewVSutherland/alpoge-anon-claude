module

public import P.AbcPolynomialMethod.ArtinHasseExponentials.DepRPos

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryInductionOnMinTheory
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

omit [DecidableEq ι] in
theorem sumIdentity_100 (p : ℕ) (a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep) :
    WittCoordinatePolynomials.finsuppWeight p 1 a = ∑ β, (a β : ℝ) / (p : ℝ) ^ β.1.2 := by
  rw [WittCoordinatePolynomials.finsuppWeight, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [div_eq_mul_inv]

omit [DecidableEq ι] in
theorem ptsIff {p : ℕ} {N : ℝ} {a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep} :
    a ∈ pts (fun β : WittCoordinatePolynomials.elimInr dep => (p : ℝ) ^ β.1.2) 0 0 N ↔
      WittCoordinatePolynomials.finsuppWeight p 1 a < N := by
  simp only [pts, CoeffEvalCondition, Set.mem_ofPred_eq, Pi.zero_apply, zero_mul, Finset.sum_const_zero, le_refl,
    and_true, sumIdentity_100]
  exact and_iff_right fun β => by positivity

theorem coeffConditionIdentity {B : Type} [Fintype B] {c : ℝ} (hc : 0 ≤ c) (N : ℝ) :
    CoeffEvalCondition (0 : B → ℝ) c N = coeffCondition B N := by
  ext x
  simp [CoeffEvalCondition, coeffCondition, hc]

variable (S : SubringGenEvalCanData dep)

theorem oneLeLam (β : WittCoordinatePolynomials.elimInr dep) : (1 : ℝ) ≤ (S.p : ℝ) ^ β.1.2 :=
  one_le_pow₀ (Nat.one_le_cast.mpr S.hp.out.one_le)

theorem oneBound_44 : S.P.ε ≤ 1 := by
  nlinarith [S.ok.cardDepLe, S.ok.ε_pos,
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep))]

theorem cardBound_79 : Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε ≤ 1 / 100 := by
  linarith [S.ok.cardDepLe, S.ok.ε_pos]

theorem volumeLeAnalyticAt : S.P.r * volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N) ≤ 2 * S.X.analyticAtInProof S.P := by
  have h0 : 0 ≤ S.P.r * volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N) :=
    mul_nonneg S.ok.r_pos.le measureReal_nonneg
  nlinarith [(abs_le.mp S.analyticAtLeCard).1, mul_le_mul_of_nonneg_right (cardBound_79 S) h0]

theorem depNonneg (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SubringGenEvalCanData dep,
    S.elimInrDep_6 * volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N) ≤
        (pts (fun β : WittCoordinatePolynomials.elimInr dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
      ((pts (fun β : WittCoordinatePolynomials.elimInr dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
        S.elimInrDep_6 * ((1 + C * S.P.ε) * volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N)) := by
  obtain ⟨C, hC, hl⟩ := volumeBound_2 (WittCoordinatePolynomials.elimInr dep)
  refine ⟨C * Fintype.card (WittCoordinatePolynomials.elimInr dep), by positivity, fun S =>
    ⟨volumeLePts (oneLeLam S) (fun _ => le_rfl) 0 S.P.N, ?_⟩⟩
  have h1 := ptsLeVolume (τ := 0) (oneLeLam S) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 S.P.N
  rw [coeffConditionIdentity (c := 0 + (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ)) (by positivity)] at h1
  have hx : (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ) / S.P.N ≤
      Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε := by
    rw [div_le_iff₀ S.valuePos_7, mul_assoc, ← S.ok.variableChangeEq]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [S.factorialBoundValuePosLe])
  obtain ⟨hlip, -⟩ := hl S.P.N _ S.valuePos_7 (Nat.cast_nonneg _)
    ((div_le_one S.valuePos_7).mp (hx.trans ((cardBound_79 S).trans (by norm_num))))
  refine h1.trans (mul_le_mul_of_nonneg_left (hlip.trans
    (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)) S.valuePos_41.le)
  nlinarith [mul_le_mul_of_nonneg_left hx hC]

theorem depNonneg_2 (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SubringGenEvalCanData dep, ∃ V' : ℝ,
    S.elimInrDep_6 * V' ≤ (pts (fun β : WittCoordinatePolynomials.elimInr dep => (S.p : ℝ) ^ β.1.2) 0 0
        (S.P.N - 4 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
      V' ≤ volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N) ∧
        (1 - C * S.P.ε) * volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N) ≤ V' := by
  obtain ⟨C, hC, hl⟩ := volumeBound_2 (WittCoordinatePolynomials.elimInr dep)
  refine ⟨8 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * C, by positivity, fun S => ?_⟩
  have hs' : 4 * (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ) * S.P.Δ =
      4 * (Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε) * S.P.N := by rw [S.ok.variableChangeEq]; ring
  generalize 4 * (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ) * S.P.Δ = s at hs' ⊢
  have hN := S.valuePos_7
  have hu : 0 ≤ (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ) * S.P.ε :=
    mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  have hb := cardBound_79 S
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by nlinarith [mul_le_mul_of_nonneg_right hb hN.le]
  obtain ⟨hlip, -⟩ := hl (S.P.N - s) s (by linarith) hs0 (by linarith)
  rw [sub_add_cancel] at hlip
  refine ⟨volume.real (coeffCondition _ (S.P.N - s)), volumeLePts (oneLeLam S) (fun _ => le_rfl) 0 _,
    measureReal_nonneg, volumeBound le_rfl (by linarith), ?_⟩
  have hx : s / (S.P.N - s) ≤ 8 * (Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hb (mul_nonneg hu hN.le)]
  have hW : volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) (S.P.N - s)) ≤
      volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N) :=
    volumeBound le_rfl (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hx hC
  have h2 : 0 ≤ C * (8 * (Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 (measureReal_nonneg (μ := volume)
      (s := coeffCondition (WittCoordinatePolynomials.elimInr dep) (S.P.N - s))), mul_le_mul_of_nonneg_left hW h2]

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryInductionOnMinTheory
