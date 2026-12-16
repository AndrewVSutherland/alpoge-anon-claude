import P.AbcPolynomialMethod.RankDimensionComparison.ArithmeticConstantFamilyCondition
import P.CellFunctionalCalculus.CellBoxCounting.ElimInrDep
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound
import P.AbcPolynomialMethod.RankDimensionComparison.PtsLeMatrixDep

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

namespace ManyCoeEquivFunOnFiniteSymmTheory
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.RPosPiUnivIccTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
variable (S : SubringGenEvalCanData dep)

theorem subBound_75 {t t' : WittCoordinatePolynomials.elimInr dep → ℕ} (ht : t ∈ framePre (cellInProof S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ framePre (cellInProof S) (3 * S.P.Δ) S.P.Δ) : rank (S.oneLeValuation t) - rank (S.oneLeValuation t ⊓ S.cardEqLinearMap) ≤ rank (S.oneLeValuation t') := by
  rw [framePreIffMul (oneBound_81 S)] at ht ht'
  have pos : ∀ β, 0 < cellInProof S β := fun β => one_pos.trans_le (oneBound_81 S β)
  have le : t ≤ t' := fun β => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (pos β)).1
    (by linarith [(ht β).2, (ht' β).1]))
  have shift := S.expLeRange t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => by
    have h₁ : (t' β : ℝ) ≤ S.submoduleInProof_35 * cellInProof S β := (div_le_iff₀ (pos β)).1
      (by linarith [(ht' β).2, mulBoundInProof_65 S, S.factorialBoundValuePosLe, show S.P.N ≤ S.submoduleInProof_35 from Nat.le_ceil _])
    have h₂ : t' β ≤ S.p ^ β.1.2 * S.submoduleInProof_35 := by
      rw [mul_comm]
      exact_mod_cast h₁
    exact (Nat.sub_le _ _).trans h₂
  rwa [Finsupp.coe_equivFunOnFinite_symm, add_tsub_cancel_of_le le] at shift

theorem framePreIdentity_14 (a : ℝ) :
    ∑ t ∈ framePre (cellInProof S) a S.P.Δ, rank (S.oneLeValuation t) = rank (S.m.a.G.intermediateFieldGt (elimInrDep_7 S a)) := by
  simpa only [top_inf_eq] using (framePreIdentity_4 (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm

theorem framePreLeCard_2 : ∑ t ∈ framePre (cellInProof S) (2 * S.P.Δ) S.P.Δ, rank (S.oneLeValuation t ⊓ S.cardEqLinearMap) ≤
    5 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep)) := by
  simp only [inf_comm _ S.cardEqLinearMap]
  rw [← framePreIdentity_4 S.subInProof_79]
  refine le_trans (powLePowLeftSuccLeSuccLe (inf_le_inf_left _ (S.m.a.G.sBoundSubLe ?_))) S.kernel
  intro d hd _ β
  linarith [(aLeComap hd β).2, mulBoundInProof_65 S, S.factorialBoundValuePosLe, show S.P.N ≤ S.submoduleInProof_35 from Nat.le_ceil _]

theorem framePreLeCard_3 {a : ℝ} (ha : 0 ≤ a) : (framePre (cellInProof S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.elimInrDep_6 := by
  refine (insertLeSubfield (oneBound_81 S) ha (by linarith [S.factorialBoundValuePosLe])).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (powBoundInProof_126 (by linarith [S.factorialBoundValuePosLe]) zero_le_one S.ok.ε_pos.le
    (by linarith [S.ok.factorialBound]) (by linarith [cardLeOne S, cardNonneg S, S.ok.ε_pos])) S.valuePos_41.le

theorem cardLeFramePre_3 {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.elimInrDep_6 ≤
      (framePre (cellInProof S) a S.P.Δ).card := by
  refine le_trans ?_ (cardLeFramePre (oneBound_81 S) ha (by linarith [S.factorialBoundValuePosLe]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (powBoundInProof_143 _ (by linarith [S.factorialBoundValuePosLe]) (by linarith [cardDepLe S])
    (by linarith [S.ok.factorialBound])) S.valuePos_41.le

theorem subLeMul_11 {η : ℝ} (hη : η = (13 * Fintype.card (WittCoordinatePolynomials.elimInr dep) + 1) * S.P.ε) :
    ∃ t ∈ framePre (cellInProof S) (2 * S.P.Δ) S.P.Δ, |rank (S.oneLeValuation t) - S.P.r / S.elimInrDep_6| ≤ 5 * η * (S.P.r / S.elimInrDep_6) ∧
      rank (S.oneLeValuation t ⊓ S.cardEqLinearMap) ≤ 5 * η * (S.P.r / S.elimInrDep_6) := by
  have hΔ := S.factorialBoundValuePosLe
  have hN := mulBoundInProof_65 S
  have hb := cardLeOne S
  have hb₀ := cardNonneg S
  have hε := S.ok.ε_pos
  have hV : 0 < S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.elimInrDep_6 := mul_pos (pow_pos (by linarith) _) S.valuePos_41
  have total : S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.elimInrDep_6 * (S.P.r / S.elimInrDep_6) =
      S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep) := by field_simp [S.valuePos_41.ne']
  have up : 1 + 2 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε ≤ 1 + η := by linarith
  have down : 1 - η ≤ 1 - Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε := by linarith
  have many : ∀ a, 0 ≤ a → (1 - η) * (S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.elimInrDep_6) ≤ (framePre (cellInProof S) a S.P.Δ).card :=
    fun a ha => by linarith [cardLeFramePre_3 S ha, mul_le_mul_of_nonneg_right down hV.le]
  refine jLeFinrank (T₂ := framePre (cellInProof S) (3 * S.P.Δ) S.P.Δ) (m := fun t => rank (S.oneLeValuation t))
    (k := fun t => rank (S.oneLeValuation t ⊓ S.cardEqLinearMap)) hV (div_pos S.ok.r_pos S.valuePos_41) (by linarith) (by linarith) hε
    (by linarith) (fun _ => valueNonneg_5 _) ?_ ?_ (many _ (by linarith)) ?_ ?_ ?_ fun _ ht _ ht' => subBound_75 S ht ht'
  · exact Finset.card_pos.1 (Nat.cast_pos.1 ((mul_pos (by linarith) hV).trans_le (many _ (by linarith))))
  · linarith [framePreLeCard_3 S (a := 2 * S.P.Δ) (by linarith), mul_le_mul_of_nonneg_right up hV.le]
  · rw [total, framePreIdentity_14, hη]
    exact cardBound_67 le_rfl (by linarith)
  · rw [total, framePreIdentity_14, hη]
    exact cardBound_60 (by linarith) (by linarith)
  · rw [total]
    refine (framePreLeCard_2 S).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)))
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
end ManyCoeEquivFunOnFiniteSymmTheory

theorem depGeneralPosition : ArithmeticConstantFamilyCondition_11 := by
  intro ι _ _ dep S _
  show ∃ t, S.GeneralPositionImpl t (5 * (13 * (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ) + 1))
  obtain ⟨t, ht, mass, ker⟩ := ManyCoeEquivFunOnFiniteSymmTheory.subLeMul_11 S rfl
  rw [RPosPiUnivIccTheory.framePreIffMul (RPosPiUnivIccTheory.oneBound_81 S)] at ht
  have back : S.elimInrDep_6 * (S.P.r / S.elimInrDep_6) = S.P.r := mul_div_cancel₀ _ S.valuePos_41.ne'
  have bound : S.elimInrDep_6 * (5 * ((13 * Fintype.card (WittCoordinatePolynomials.elimInr dep) + 1) * S.P.ε) * (S.P.r / S.elimInrDep_6)) =
      5 * (13 * Fintype.card (WittCoordinatePolynomials.elimInr dep) + 1) * S.P.ε * S.P.r := by
    rw [mul_left_comm, back]
    ring
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, ?_⟩
  · rw [← bound, ← back, ← mul_sub, abs_mul, abs_of_pos S.valuePos_41, back]
    exact mul_le_mul_of_nonneg_left mass S.valuePos_41.le
  · exact (mul_le_mul_of_nonneg_left ker S.valuePos_41.le).trans_eq bound

section matrixPowerSeries
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem valueNonneg_361 {S : SubringGenEvalCanData dep} {t : WittCoordinatePolynomials.elimInr dep → ℕ} {C₀ : ℝ} (h : S.GeneralPositionImpl t C₀) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.mass) S.ok.r_pos) S.ok.ε_pos

theorem submoduleMatrixLeLift (S : SubringGenEvalCanData dep) {Z : S.Ω.Sub Unit} (h : S.X.idealMvPowerSeries S.P ≤ Z) :
    rank (Z ⊓ S.X.M S.P) - rank (S.X.submoduleMatrix_5 S.P) ≤ rank (S.m.lift Z) ∧
      rank (S.m.lift Z) ≤ rank (Z ⊓ S.X.M S.P) - rank (S.X.submoduleMatrix_5 S.P) + 2 * S.P.ε * S.X.analyticAtInProof S.P := by
  have lower := S.m.hLiftBound Z
  have upper := S.m.logLePow Z
  rw [inf_eq_right.2 (S.diffEventuallySubsetLe.trans h)] at lower upper
  have hε := S.ok.ε_pos
  have err : S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep)) ≤ S.P.ε * (2 * S.X.analyticAtInProof S.P) :=
    mul_le_mul (by nlinarith [ProbabilityTheoryInductionOnMinTheory.oneBound_44 S]) S.cardLeAnalyticAt_2
      (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.factorialBoundValuePosLe]) _)) hε.le
  exact ⟨lower, by linarith⟩

theorem analyticAtEqSub_2 (S : SubringGenEvalCanData dep) : S.X.analyticAtInProof S.P = rank (S.X.M S.P) - rank (S.X.idealMvPowerSeries S.P) := by
  rw [MatrixMvPolynomialMatrixZeroLocus.analyticAtInProof, RealValuedLattice.rel, inf_eq_right.2 S.interSubsetLeftEventuallyLELe]
  rfl
end matrixPowerSeries

theorem depCount_2 : ArithmeticConstantFamilyCondition_13 := by
  intro countInProof_10 ι _ _ dep C₀ S _ t ht
  have count := countInProof_10 dep
  have hC : 0 ≤ isAdicCompleteIdeal_2 (Fintype.card (WittCoordinatePolynomials.elimInr dep)) := by unfold isAdicCompleteIdeal_2 cVImpl; positivity
  show |Fintype.card (toLexInProof S.p dep S.P.N) * rank (S.oneLeValuation t) - S.X.analyticAtInProof S.P| ≤
    2 * (isAdicCompleteIdeal_2 (Fintype.card (WittCoordinatePolynomials.elimInr dep)) + (1 + isAdicCompleteIdeal_2 (Fintype.card (WittCoordinatePolynomials.elimInr dep))) * |C₀| +
      10 * Fintype.card (WittCoordinatePolynomials.elimInr dep)) * S.P.ε * S.X.analyticAtInProof S.P
  generalize isAdicCompleteIdeal_2 (Fintype.card (WittCoordinatePolynomials.elimInr dep)) = C at hC count ⊢
  obtain ⟨low, up⟩ := count S
  have hC₀ := valueNonneg_361 ht
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.analyticAtLeCard
  have hValuationBoundIdentity := ProbabilityTheoryInductionOnMinTheory.volumeLeAnalyticAt S
  have hε := S.ok.ε_pos
  have hε₁ := ProbabilityTheoryInductionOnMinTheory.oneBound_44 S
  have hr := S.ok.r_pos
  have hm : 0 ≤ rank (S.oneLeValuation t) := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hC₀, S.cardEqPts]
  set V := volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N)
  have hV : 0 ≤ V := measureReal_nonneg
  set E := S.P.ε * (S.P.r * V) with hE
  have hE0 : 0 ≤ E := by positivity
  have lower : S.P.r * V - C₀ * E ≤ V * (S.elimInrDep_6 * rank (S.oneLeValuation t)) := by
    nlinarith [mul_le_mul_of_nonneg_left m₁ hV]
  have upper : (1 + C * S.P.ε) * (V * (S.elimInrDep_6 * rank (S.oneLeValuation t))) ≤ S.P.r * V + (C + (1 + C) * C₀) * E := by
    have h₁ : V * (S.elimInrDep_6 * rank (S.oneLeValuation t)) ≤ S.P.r * V + C₀ * E := by nlinarith [mul_le_mul_of_nonneg_left m₂ hV]
    have h₂ : C * C₀ * E * S.P.ε ≤ C * C₀ * E := mul_le_of_le_one_right (by positivity) hε₁
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 + C * S.P.ε by positivity)]
  have scale : (C + (1 + C) * C₀ + 10 * Fintype.card (WittCoordinatePolynomials.elimInr dep)) * E ≤
      (C + (1 + C) * C₀ + 10 * Fintype.card (WittCoordinatePolynomials.elimInr dep)) * (S.P.ε * (2 * S.X.analyticAtInProof S.P)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hValuationBoundIdentity hε.le) (by positivity)
  have hCE : 0 ≤ (C + C * C₀) * E := by positivity
  have optionEquivLeftNeAeval := mul_le_mul_of_nonneg_right low hm
  have up' := mul_le_mul_of_nonneg_right up hm
  rw [abs_le]
  constructor <;> linarith

theorem depCount : ArithmeticConstantFamilyCondition_8 := by
  intro countInProof_10 ι _ _ dep C₀ S _ t ht
  have count := countInProof_10 dep
  have hC : 0 ≤ maxInProof_40 (Fintype.card (WittCoordinatePolynomials.elimInr dep)) := by unfold maxInProof_40 cVImpl; positivity
  show rank (⊤ : S.m.N.Sub Unit) - rank (((S.oneLeValuation t).pow _).subInProof_34 S.matrixDep_2 ⊔ S.m.lift (S.X.idealMvPowerSeries S.P) : S.m.N.Sub Unit) ≤
    (2 * (maxInProof_40 (Fintype.card (WittCoordinatePolynomials.elimInr dep)) + 2 * |C₀| + 10 * Fintype.card (WittCoordinatePolynomials.elimInr dep)) + 2) *
      S.P.ε * S.X.analyticAtInProof S.P
  generalize maxInProof_40 (Fintype.card (WittCoordinatePolynomials.elimInr dep)) = C at hC count ⊢
  obtain ⟨V', low, hV', V₁, V₂⟩ := count S
  have hC₀ := valueNonneg_361 ht
  have image := ProbabilityTheoryInductionOnMinTheory.ptsLeMatrixDep S t ht.high
  have top := (submoduleMatrixLeLift S (le_top (a := S.X.idealMvPowerSeries S.P))).2
  have bottomImpl := (submoduleMatrixLeLift S le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.interSubsetLeftEventuallyLELe] at bottomImpl
  have l₂ := (abs_le.1 S.analyticAtLeCard).2
  have hValuationBoundIdentity := ProbabilityTheoryInductionOnMinTheory.volumeLeAnalyticAt S
  have hε := S.ok.ε_pos
  have hr := S.ok.r_pos
  have hmkImpl : 0 ≤ rank (S.oneLeValuation t) - rank (S.oneLeValuation t ⊓ S.cardEqLinearMap) := sub_nonneg.2 (strictMono_rank.monotone inf_le_left)
  have mk : S.P.r - 2 * C₀ * S.P.ε * S.P.r ≤ S.elimInrDep_6 * (rank (S.oneLeValuation t) - rank (S.oneLeValuation t ⊓ S.cardEqLinearMap)) := by
    linarith [(abs_le.1 ht.mass).1, ht.ker]
  rw [abs_of_nonneg hC₀]
  set V := volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N)
  have h₁ := mul_le_mul_of_nonneg_right low hmkImpl
  have h₂ := mul_le_mul_of_nonneg_left mk hV'
  have h₃ := mul_le_mul_of_nonneg_left V₂ hr.le
  have h₄ := mul_le_mul_of_nonneg_left V₁ (show 0 ≤ 2 * C₀ * S.P.ε * S.P.r by positivity)
  have scale : (C + 2 * C₀ + 10 * Fintype.card (WittCoordinatePolynomials.elimInr dep)) * (S.P.ε * (S.P.r * V)) ≤
      (C + 2 * C₀ + 10 * Fintype.card (WittCoordinatePolynomials.elimInr dep)) * (S.P.ε * (2 * S.X.analyticAtInProof S.P)) := by gcongr
  linarith [analyticAtEqSub_2 S]

theorem totDep : ArithmeticConstantFamilyCondition := by
  intro tot basInProof ι _ _ dep C₀ S hS t ht Z hO hM
  have hC₂ : 0 ≤ maxInProof_45 (eighthPowerGapRatio dep) C₀ := by unfold maxInProof_45 maxInProof_40 cVImpl; positivity
  show |rank (S.existsAlgebraicIndepOnInjective t Z) - (rank Z - rank (S.X.idealMvPowerSeries S.P))| ≤ (maxInProof_30 (eighthPowerGapRatio dep) C₀ + maxInProof_45 (eighthPowerGapRatio dep) C₀ + 2) * S.P.ε * S.X.analyticAtInProof S.P
  obtain ⟨t₁, t₂⟩ := abs_le.1 (tot dep C₀ S hS t ht)
  have completionIdentity := basInProof dep C₀ S hS t ht
  have elimNeZero := ProbabilityTheoryInductionOnMinTheory.subIdentity_41 S.matrixDep_2 ((S.oneLeValuation t).pow _) (S.m.lift Z)
  have below := strictMono_rank.monotone (sup_le_sup_left (S.m.mono hO) (((S.oneLeValuation t).pow _).subInProof_34 S.matrixDep_2))
  have above := strictMono_rank.monotone (le_top (a := ((S.oneLeValuation t).pow _).subInProof_34 S.matrixDep_2 ⊔ S.m.lift Z))
  obtain ⟨u₁, lamSubmodule⟩ := submoduleMatrixLeLift S (le_top (a := S.X.idealMvPowerSeries S.P))
  obtain ⟨z₁, z₂⟩ := submoduleMatrixLeLift S hO
  rw [S.m.lift_top, top_inf_eq] at u₁ lamSubmodule
  rw [inf_eq_left.2 hM] at z₁ z₂
  rw [subEqCard_2] at elimNeZero
  have pos : 0 ≤ maxInProof_45 (eighthPowerGapRatio dep) C₀ * S.P.ε * S.X.analyticAtInProof S.P := mul_nonneg (mul_nonneg hC₂ S.ok.ε_pos.le) S.analyticAtPos.le
  rw [SubringGenEvalCanData.existsAlgebraicIndepOnInjective, abs_le]
  constructor <;> linarith [analyticAtEqSub_2 S]

end Arithmetic.E.ConstantFamily
