module

public import P.AbcPolynomialMethod.ArtinHasseExponentials.DepRPos
import P.AbcPolynomialMethod.RankDimensionComparison.PtsLeMatrixDep

@[expose] public section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace SubringGenEvalCanData
variable (S : SubringGenEvalCanData dep) (t : WittCoordinatePolynomials.elimInr dep → ℕ)
theorem liftInfMatrixDepEq (Z : S.Ω.Sub Unit) {Z' : S.Ω.Sub Unit} (h : S.X.idealMvPowerSeries S.P ≤ Z') :
    S.existsAlgebraicIndepOnInjective t (Z ⊓ Z') = S.existsAlgebraicIndepOnInjective t Z ⊓ S.existsAlgebraicIndepOnInjective t Z' := by
  unfold existsAlgebraicIndepOnInjective
  rw [S.m.lift_inf Z Z' (S.diffEventuallySubsetLe.trans h),
    (ProbabilityTheoryInductionOnMinTheory.galoisConnectionSub_3 S.matrixDep_2).u_inf, inf_inf_distrib_left]
theorem cardEqPts : (Fintype.card (toLexInProof S.p dep S.P.N) : ℝ) =
    (pts (fun β : WittCoordinatePolynomials.elimInr dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card,
    Nat.card_congr (α := toLexInProof S.p dep S.P.N)
      (Equiv.subtypeEquivRight fun _ => ProbabilityTheoryInductionOnMinTheory.ptsIff.symm)]

private theorem GeneralPositionImpl.valueNonneg_3 {S : SubringGenEvalCanData dep} {t : WittCoordinatePolynomials.elimInr dep → ℕ} {C₀ : ℝ}
    (h : S.GeneralPositionImpl t C₀) : 0 ≤ C₀ := by
  nlinarith [(abs_nonneg _).trans h.mass, mul_pos S.ok.ε_pos S.ok.r_pos]

private theorem subLeLift {Z : S.Ω.Sub Unit} (h : S.X.idealMvPowerSeries S.P ≤ Z) :
    rank (Z ⊓ S.X.M S.P) - rank (S.X.submoduleMatrix_5 S.P) ≤ rank (S.m.lift Z) ∧
      rank (S.m.lift Z) ≤ rank (Z ⊓ S.X.M S.P) - rank (S.X.submoduleMatrix_5 S.P) + 2 * S.P.ε * S.X.analyticAtInProof S.P := by
  have hK := inf_eq_right.2 (S.diffEventuallySubsetLe.trans h)
  have hε := S.ok.ε_pos.le
  have hr := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.factorialBoundValuePosLe] : (0 : ℝ) ≤ S.P.Δ)
    (Fintype.card (WittCoordinatePolynomials.elimInr dep)))
  refine ⟨hK ▸ S.m.hLiftBound Z, (hK ▸ S.m.logLePow Z).trans ?_⟩
  nlinarith [mul_le_mul (by nlinarith [ProbabilityTheoryInductionOnMinTheory.oneBound_44 S] : S.P.ε ^ 2 ≤ S.P.ε)
    S.cardLeAnalyticAt_2 hr hε]

private theorem analyticAtEqSub : S.X.analyticAtInProof S.P = rank (S.X.M S.P) - rank (S.X.idealMvPowerSeries S.P) := by
  rw [MatrixMvPolynomialMatrixZeroLocus.analyticAtInProof, RealValuedLattice.rel, inf_eq_right.2 S.interSubsetLeftEventuallyLELe]; rfl
end SubringGenEvalCanData

theorem disjointUnionImpl (dep : ι → ℕ) (C₀ : ℝ) : DepCondition_6 dep fun S C => ∀ t, S.GeneralPositionImpl t C₀ →
    |Fintype.card (toLexInProof S.p dep S.P.N) * rank (S.oneLeValuation t) - S.X.analyticAtInProof S.P| ≤
      C * S.P.ε * S.X.analyticAtInProof S.P := by
  obtain ⟨C, hC, count⟩ := ProbabilityTheoryInductionOnMinTheory.depNonneg dep
  refine ⟨2 * (C + (1 + C) * |C₀| + 10 * Fintype.card (WittCoordinatePolynomials.elimInr dep)), 1,
    by positivity, one_pos, fun S _ t ht => ?_⟩
  rw [S.cardEqPts, abs_of_nonneg ht.valueNonneg_3]
  set V := volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N)
  set b := (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ)
  set g := rank (S.oneLeValuation t)
  have hg : 0 ≤ g := FiniteMassSubmoduleSystem.rank_bot (M := S.m.N) (ι := Unit) ▸ strictMono_rank.monotone bot_le
  have hV : 0 ≤ V := measureReal_nonneg
  obtain ⟨n₁, n₂⟩ := count S
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.analyticAtLeCard
  have hε := S.ok.ε_pos; have := S.ok.r_pos; have h1 := ProbabilityTheoryInductionOnMinTheory.oneBound_44 S
  have h0 : 0 ≤ b := Nat.cast_nonneg _
  have hC₀ := ht.valueNonneg_3
  have e := mul_le_mul_of_nonneg_left (ProbabilityTheoryInductionOnMinTheory.volumeLeAnalyticAt S) hε.le
  rw [abs_le]; constructor
  · nlinarith [mul_le_mul_of_nonneg_right n₁ hg, mul_le_mul_of_nonneg_left m₁ hV,
      mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ C + C₀ + C * C₀ + 10 * b),
      (by positivity : 0 ≤ (C + C * C₀) * (S.P.ε * (S.P.r * V)))]
  · nlinarith [mul_le_mul_of_nonneg_right n₂ hg,
      mul_le_mul_of_nonneg_left m₂ (by positivity : 0 ≤ (1 + C * S.P.ε) * V),
      mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C * (C₀ * S.P.ε * S.P.r * V)),
      mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ C + C₀ + C * C₀ + 10 * b)]

private theorem depConditionGtGeneralPosition (dep : ι → ℕ) (C₀ : ℝ) : DepCondition_6 dep fun S C => ∀ t, S.GeneralPositionImpl t C₀ →
    rank (⊤ : S.m.N.Sub Unit) - rank (((S.oneLeValuation t).pow _).subInProof_34 S.matrixDep_2 ⊔ S.m.lift (S.X.idealMvPowerSeries S.P) :
      S.m.N.Sub Unit) ≤ C * S.P.ε * S.X.analyticAtInProof S.P := by
  obtain ⟨C, hC, count⟩ := ProbabilityTheoryInductionOnMinTheory.depNonneg_2 dep
  refine ⟨2 * (C + 2 * |C₀| + 10 * Fintype.card (WittCoordinatePolynomials.elimInr dep)) + 2, 1,
    by positivity, one_pos, fun S _ t ht => ?_⟩
  rw [abs_of_nonneg ht.valueNonneg_3]
  obtain ⟨V', c₁, c₂, c₃, c₄⟩ := count S
  set V := volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N)
  set b := (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ)
  have hk : rank (S.oneLeValuation t ⊓ S.cardEqLinearMap) ≤ rank (S.oneLeValuation t) := strictMono_rank.monotone inf_le_left
  have evalDistinct := ProbabilityTheoryInductionOnMinTheory.ptsLeMatrixDep S t ht.high
  have top := (S.subLeLift (le_top : S.X.idealMvPowerSeries S.P ≤ ⊤)).2
  have low := (S.subLeLift le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.interSubsetLeftEventuallyLELe] at low
  obtain ⟨m₁, -⟩ := abs_le.1 ht.mass
  obtain ⟨-, l₂⟩ := abs_le.1 S.analyticAtLeCard
  have hε := S.ok.ε_pos; have := S.ok.r_pos; have hC₀ := ht.valueNonneg_3
  have h0 : 0 ≤ b := Nat.cast_nonneg _
  have e := mul_le_mul_of_nonneg_left (ProbabilityTheoryInductionOnMinTheory.volumeLeAnalyticAt S) hε.le
  nlinarith [S.analyticAtEqSub, ht.ker, mul_le_mul_of_nonneg_right c₁ (sub_nonneg.2 hk),
    mul_le_mul_of_nonneg_left c₄ S.ok.r_pos.le,
    mul_le_mul_of_nonneg_left c₃ (by positivity : 0 ≤ C₀ * S.P.ε * S.P.r),
    mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ C + 2 * C₀ + 10 * b),
    mul_le_mul_of_nonneg_left (show S.P.r - 2 * (C₀ * S.P.ε * S.P.r) ≤
      S.elimInrDep_6 * (rank (S.oneLeValuation t) - rank (S.oneLeValuation t ⊓ S.cardEqLinearMap)) by linarith [ht.ker]) c₂]

theorem zBound (dep : ι → ℕ) (C₀ : ℝ) : DepCondition_6 dep fun S C => ∀ t, S.GeneralPositionImpl t C₀ → ∀ Z,
    S.X.idealMvPowerSeries S.P ≤ Z → Z ≤ S.X.M S.P →
    |rank (S.existsAlgebraicIndepOnInjective t Z) - (rank Z - rank (S.X.idealMvPowerSeries S.P))| ≤ C * S.P.ε * S.X.analyticAtInProof S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, tot⟩ := disjointUnionImpl dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, basInProof⟩ := depConditionGtGeneralPosition dep C₀
  refine ⟨C₁ + C₂ + 2, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂, fun S hε t ht Z hO hM => ?_⟩
  have elimNeZero := ProbabilityTheoryInductionOnMinTheory.subIdentity_41 S.matrixDep_2 ((S.oneLeValuation t).pow _) (S.m.lift Z)
  rw [subEqCard_2] at elimNeZero
  have mono : rank (((S.oneLeValuation t).pow _).subInProof_34 S.matrixDep_2 ⊔ S.m.lift (S.X.idealMvPowerSeries S.P) : S.m.N.Sub Unit) ≤
      rank (((S.oneLeValuation t).pow _).subInProof_34 S.matrixDep_2 ⊔ S.m.lift Z : S.m.N.Sub Unit) :=
    strictMono_rank.monotone (sup_le_sup_left (S.m.mono hO) _)
  have up := strictMono_rank.monotone
    (le_top : (((S.oneLeValuation t).pow _).subInProof_34 S.matrixDep_2 ⊔ S.m.lift Z : S.m.N.Sub Unit) ≤ ⊤)
  have top := S.subLeLift (le_top : S.X.idealMvPowerSeries S.P ≤ ⊤)
  have z := S.subLeLift hO
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 hM] at z
  have t₁ := abs_le.1 (tot S (hε.trans (min_le_left _ _)) t ht)
  have c := basInProof S (hε.trans (min_le_right _ _)) t ht
  have := S.ok.ε_pos; have := S.analyticAtPos
  rw [abs_le, SubringGenEvalCanData.existsAlgebraicIndepOnInjective]; constructor <;> nlinarith [S.analyticAtEqSub, top.1, top.2, z.1, z.2]

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
