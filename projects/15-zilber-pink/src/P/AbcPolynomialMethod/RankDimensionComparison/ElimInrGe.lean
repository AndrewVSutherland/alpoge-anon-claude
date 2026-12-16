module

public import P.AbcPolynomialMethod.RankDimensionComparison.DisjointUnion
import P.AbcPolynomialMethod.RankDimensionComparison.Submodule

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}


namespace SubringGenEvalCanData
variable (S : SubringGenEvalCanData dep)
theorem leSupRightSupLeLe (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    S.X.idealMvPowerSeries S.P ≤ S.subInProof_73 z T θ ∧ S.subInProof_73 z T θ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.interSubsetLeftEventuallyLELe⟩
theorem leSupRightSupLeLe_2 (ω : ι → ℝ≥0) (γ : ℝ) : S.X.idealMvPowerSeries S.P ≤ S.subInProof_74 ω γ ∧ S.subInProof_74 ω γ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.interSubsetLeftEventuallyLELe⟩
theorem scalarColumnImageBound_8 {t C₀} (h : S.GeneralPositionImpl t C₀) (φ : WittCoordinatePolynomials.idealMvPowerSeries (intermediateFieldAlgebraicClosure S.p) dep)
    {Z : S.Ω.Sub Unit} (hZImpl : S.X.idealMvPowerSeries S.P ≤ Z)
    (hφ : (S.oneLeValuation t).subInProof_3 (S.h.ϱ φ) ≤ S.m.lift Z) :
    (S.oneLeValuation t).columnImage (S.h.bas.equivFun (S.h.π S.P.N φ)) ≤ S.existsAlgebraicIndepOnInjective t Z := by
  have hk : φ - ∑ a, S.h.bas.equivFun (S.h.π S.P.N φ) a • MvPolynomial.monomial a.1 1 ∈
      LinearMap.ker (S.h.π S.P.N) := by
    simp only [LinearMap.mem_ker, map_sub, map_sum, map_smul, ← S.h.xEqY_25,
      S.h.bas.sum_equivFun, sub_self]
  rw [S.h.dist.ker _ S.cutValuePosLe] at hk
  exact ProbabilityTheoryMeasureRealMonoTheory.scalarColumnImageBound_7 ((Submodule.sub_mem_iff_right _
    (show φ ∈ ProbabilityTheoryMeasureRealMonoTheory.finrankBound_4 S t (S.m.lift Z) from hφ)).1
    ((show (S.oneLeValuation t).subInProof_3 (S.h.ϱ _) ≤ _ from ProbabilityTheoryMeasureRealMonoTheory.submoduleDepLeFinrankBound h hk).trans
      (S.m.mono hZImpl)))
private theorem subDepBound_5 {t C₀} (h : S.GeneralPositionImpl t C₀)
    {U : Submodule (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.idealMvPowerSeries (intermediateFieldAlgebraicClosure S.p) dep)}
    {Z : S.Ω.Sub Unit} (hZImpl : S.X.idealMvPowerSeries S.P ≤ Z) (hU : U ≤ ProbabilityTheoryMeasureRealMonoTheory.finrankBound_4 S t (S.m.lift Z)) :
    S.subDep t (U.map (S.h.π S.P.N)) ≤ S.existsAlgebraicIndepOnInjective t Z :=
  singleIdentityIffScalarColumnImage.2 <| by rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩; exact S.scalarColumnImageBound_8 h φ hZImpl (hU hφ)
theorem subDepBound_3 {t C₀} (h : S.GeneralPositionImpl t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    S.subDep t (S.submoduleDep_11 z T (θ - 3 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ)) ≤
      S.existsAlgebraicIndepOnInjective t (S.subInProof_73 z T θ) := by
  rw [SubringGenEvalCanData.submoduleDep_11, ← S.h.dist.realInProof_21 _ S.cutValuePosLe]
  exact S.subDepBound_5 h (S.leSupRightSupLeLe z T θ).1 (ProbabilityTheoryMeasureRealMonoTheory.submoduleDepLeFinrankBound_3 h z T θ)
theorem subDepBound_4 {t C₀} (h : S.GeneralPositionImpl t C₀) (ω : ι → ℝ≥0) (γ : ℝ) :
    S.subDep t (S.submoduleDep_12 ω γ) ≤ S.existsAlgebraicIndepOnInjective t (S.subInProof_74 ω γ) := by
  rw [SubringGenEvalCanData.submoduleDep_12, ← S.h.dist.signIdentity _ S.cutValuePosLe (fun l => ω l) fun l => (ω l).coe_nonneg]
  exact S.subDepBound_5 h (S.leSupRightSupLeLe_2 ω γ).1 (ProbabilityTheoryMeasureRealMonoTheory.submoduleDepLeFinrankBound_2 h ω γ)
theorem subLeFIff (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    rank (S.subInProof_73 z T θ) - rank (S.X.idealMvPowerSeries S.P) ≤ (existsCastSubmatrix (fIff dep) S.κ).real
      (S.P.subringInProof_55 (CoeffEvalCondition (fun β => aevalIdentity_3 (aevalEqZero_3 dep T) β)
        (θ + Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ) S.P.N)) :=
  ProbabilityTheoryMeasureRealMonoTheory.aevalIdentityLeReal S.X S.P (by linarith [S.factorialBoundValuePosLe]) (fun β => z β.1.1) (aevalEqZero_3 dep T) θ
theorem subLeAnalyticAt_2 (ω : ι → ℝ≥0) (γ : ℝ) : rank (S.subInProof_74 ω γ) - rank (S.X.idealMvPowerSeries S.P) ≤
    S.X.analyticAtInProof S.P - (existsCastSubmatrix (fIff dep) S.κ).real (S.P.subringInProof_55 (CoeffEvalCondition (fun β => ω β.1.1) (γ - 1) S.P.N)) :=
  ProbabilityTheoryMeasureRealMonoTheory.subLeAnalyticAt S.X S.P (fun β => ω β.1.1) γ
end SubringGenEvalCanData
theorem depLeAnalyticAt (dep : ι → ℕ) (C₀ : ℝ) : DepCondition_6 dep fun S C => ∀ t, S.GeneralPositionImpl t C₀ → ∀ z T θ,
    (aevalEqZero_3 dep T).Nonempty →
    RealValuedLattice.rankDistance (S.existsAlgebraicIndepOnInjective t (S.subInProof_73 z T θ)) (S.subDep t (S.submoduleDep_11 z T θ)) ≤ C * S.P.ε * S.X.analyticAtInProof S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, hc⟩ := zBound dep C₀
  obtain ⟨C₂, hC₂, cardBound_2⟩ := ProbabilityTheoryMeasureRealMonoTheory.submoduleLeZMod dep
  obtain ⟨C₃, hValuePos_31, count⟩ := ProbabilityTheoryMeasureRealMonoTheory.cardBound_94 dep C₀
  refine ⟨C₁ + 20 * Fintype.card (WittCoordinatePolynomials.elimInr dep) + C₂ + C₃ + 4 * |C₀|, ε₁, by positivity,
    hε₁, fun S hS t ht z T θ hT => ?_⟩
  have h0 := Nat.cast_nonneg (α := ℝ) (Fintype.card (WittCoordinatePolynomials.elimInr dep))
  have hb := le_mul_of_one_le_right h0 (show 1 ≤ S.P.Δ by linarith [S.factorialBoundValuePosLe])
  have wt := ProbabilityTheoryMeasureRealMonoTheory.submoduleGtAevalIdentity hT
  obtain ⟨θ', hIcoMembership⟩ : ∃ θ', θ' = θ - 3 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ := ⟨_, rfl⟩
  have low := S.subDepBound_3 ht z T θ
  rw [← hIcoMembership] at low
  have e1 := subIdentity_3 low
  have e2 := (RealValuedLattice.supCommInfCommEq _ _).trans (subIdentity_3 (ProbabilityTheoryMeasureRealMonoTheory.leRflSubmoduleLe S t
    (ProbabilityTheoryMeasureRealMonoTheory.distSubmoduleLe S z T (show θ' ≤ θ by linarith))))
  rw [ProbabilityTheoryMeasureRealMonoTheory.finrankIdentity_7, ProbabilityTheoryMeasureRealMonoTheory.finrankEqAevalIdentity] at e1
  rw [ProbabilityTheoryMeasureRealMonoTheory.finrankIdentity_7, ProbabilityTheoryMeasureRealMonoTheory.finrankIdentity_7, ProbabilityTheoryMeasureRealMonoTheory.finrankEqAevalIdentity,
    ProbabilityTheoryMeasureRealMonoTheory.finrankEqAevalIdentity] at e2
  have m : ProbabilityTheoryMeasureRealMonoTheory.zMod_7 S (fun β => aevalIdentity_3 (aevalEqZero_3 dep T) β)
      (θ + Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ) S.P.N ≤ _ :=
    (ProbabilityTheoryMeasureRealMonoTheory.zModBound_5 S _ (by linarith) (by linarith)).trans (cardBound_2 S _ θ' wt)
  linarith [RealValuedLattice.relBound_4 (S.existsAlgebraicIndepOnInjective t (S.subInProof_73 z T θ)) (S.subDep t (S.submoduleDep_11 z T θ'))
      (S.subDep t (S.submoduleDep_11 z T θ)),
    abs_le.1 (hc S hS t ht _ (S.leSupRightSupLeLe z T θ).1 (S.leSupRightSupLeLe z T θ).2), S.subLeFIff z T θ,
    abs_le.1 (ProbabilityTheoryMeasureRealMonoTheory.depLeCard S (fun β => aevalIdentity_3 (aevalEqZero_3 dep T) β)
      (θ + Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ)),
    ProbabilityTheoryMeasureRealMonoTheory.zModLeAnalyticAt ht wt θ', count S t ht _ θ θ' wt (by linarith)]
theorem elimInrGe (dep : ι → ℕ) (C₀ : ℝ) : DepCondition_6 dep fun S C => ∀ t, S.GeneralPositionImpl t C₀ →
    ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : WittCoordinatePolynomials.elimInr dep, 1 / 2 ≤ ω β.1.1) →
    RealValuedLattice.rankDistance (S.existsAlgebraicIndepOnInjective t (S.subInProof_74 ω γ)) (S.subDep t (S.submoduleDep_12 ω γ)) ≤ C * S.P.ε * S.X.analyticAtInProof S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, hc⟩ := zBound dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, tot⟩ := disjointUnionImpl dep C₀
  obtain ⟨C₃, hValuePos_31, count⟩ := ProbabilityTheoryMeasureRealMonoTheory.cardBound_94 dep C₀
  refine ⟨C₁ + 20 * Fintype.card (WittCoordinatePolynomials.elimInr dep) + C₂ + C₃, min ε₁ ε₂, by positivity,
    lt_min hε₁ hε₂, fun S hS t ht ω γ hω hβ => ?_⟩
  obtain ⟨β, hβ⟩ := hβ
  have h1 : (1 : ℝ) ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) :=
    Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨β⟩)
  have hb := le_mul_of_one_le_right (zero_le_one.trans h1) (show 1 ≤ S.P.Δ by linarith [S.factorialBoundValuePosLe])
  have wt : ProbabilityTheoryMeasureRealMonoTheory.submoduleInProof_3 fun β : WittCoordinatePolynomials.elimInr dep => (ω β.1.1 : ℝ) :=
    ⟨fun _ => ⟨(ω _).coe_nonneg, by exact_mod_cast hω _⟩, β, by exact_mod_cast hβ⟩
  rw [subIdentity_3 (S.subDepBound_4 ht ω γ), ProbabilityTheoryMeasureRealMonoTheory.finrankIdentity_7]
  linarith [abs_le.1 (hc S (hS.trans (min_le_left ..)) t ht _ (S.leSupRightSupLeLe_2 ω γ).1
      (S.leSupRightSupLeLe_2 ω γ).2), S.subLeAnalyticAt_2 ω γ,
    abs_le.1 (ProbabilityTheoryMeasureRealMonoTheory.depLeCard S (fun β => ω β.1.1) (γ - 1)),
    abs_le.1 (tot S (hS.trans (min_le_right ..)) t ht), count S t ht _ γ (γ - 1) wt (by linarith),
    mul_le_mul_of_nonneg_right (ProbabilityTheoryMeasureRealMonoTheory.cardLeFinrank_3 S ω γ) (valueNonneg_5 (S.oneLeValuation t))]

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
