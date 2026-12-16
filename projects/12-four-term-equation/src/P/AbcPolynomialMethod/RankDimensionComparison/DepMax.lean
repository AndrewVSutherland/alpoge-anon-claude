import P.AbcPolynomialMethod.RankDimensionComparison.ArithmeticConstantFamilyCondition

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

theorem depWide : ArithmeticConstantFamilyCondition_2 := by
  intro depInProof_140 encardBoundDep encardBound_2
  intro ι _ _ dep C₀ S hε t h z T θ hT
  have hτ := ProbabilityTheoryMeasureRealMonoTheory.submoduleGtAevalIdentity hT
  have wide : (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ) * 1 ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ with hIcoMembership
  have below := S.subDepBound_3 h z T θ
  have hIioIdentity := ProbabilityTheoryMeasureRealMonoTheory.leRflSubmoduleLe S t (ProbabilityTheoryMeasureRealMonoTheory.distSubmoduleLe S z T (show θ' ≤ θ by linarith))
  have triImpl := RealValuedLattice.relBound_4 (S.existsAlgebraicIndepOnInjective t (S.subInProof_73 z T θ)) (S.subDep t (S.submoduleDep_11 z T θ')) (S.subDep t (S.submoduleDep_11 z T θ))
  rw [RealValuedLattice.supCommInfCommEq _ (S.subDep t (S.submoduleDep_11 z T θ')), RealValuedLattice.subIdentity_3 below, RealValuedLattice.subIdentity_3 hIioIdentity] at triImpl
  simp only [subCardEq, ProbabilityTheoryMeasureRealMonoTheory.finrankIdentity_7, ProbabilityTheoryMeasureRealMonoTheory.finrankEqAevalIdentity] at triImpl
  have len := (abs_le.1 (depInProof_140 dep C₀ S hε t h _ (S.leSupRightSupLeLe z T θ).1 (S.leSupRightSupLeLe z T θ).2)).2
  have sizeZMod := S.subLeFIff z T θ
  have flat := (abs_le.1 (ProbabilityTheoryMeasureRealMonoTheory.depLeCard S (fun β => aevalIdentity_3 (aevalEqZero_3 dep T) β)
    (θ + Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ))).2
  have cut := (ProbabilityTheoryMeasureRealMonoTheory.zModBound_5 S _ (c := θ + Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ) (N₁ := S.P.N)
    (by linarith) (by linarith)).trans (encardBoundDep dep S _ θ' hτ)
  have low := ProbabilityTheoryMeasureRealMonoTheory.zModLeAnalyticAt h hτ θ'
  have high := encardBound_2 dep C₀ S t h _ θ θ' hτ (by linarith)
  have split : maxInProof_22 (eighthPowerGapRatio dep) C₀ * S.P.ε * S.X.analyticAtInProof S.P = maxInProof_28 (eighthPowerGapRatio dep) C₀ * S.P.ε * S.X.analyticAtInProof S.P +
      20 * (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ) * S.P.ε * S.X.analyticAtInProof S.P + maxInProof_26 (eighthPowerGapRatio dep) * S.P.ε * S.X.analyticAtInProof S.P +
      maxInProof_35 (eighthPowerGapRatio dep) C₀ * S.P.ε * S.X.analyticAtInProof S.P + 2 * (2 * |C₀| * S.P.ε * S.X.analyticAtInProof S.P) := by
    simp only [maxInProof_22, eighthPowerGapRatio]; ring
  show _ ≤ maxInProof_22 (eighthPowerGapRatio dep) C₀ * S.P.ε * S.X.analyticAtInProof S.P
  rw [split]
  linarith

theorem depSubmodule_3 : ArithmeticConstantFamilyCondition_3 := by
  intro depInProof_140 encardBound_21 encardBound_2
  intro ι _ _ dep C₀ S hε t h ω γ hω mulMemOfReal
  have hτ : ProbabilityTheoryMeasureRealMonoTheory.submoduleInProof_3 fun β : WittCoordinatePolynomials.elimInr dep => (ω β.1.1 : ℝ) :=
    ⟨fun β => ⟨(ω _).2, hω _⟩, mulMemOfReal.imp fun β hβ => by exact_mod_cast hβ⟩
  have wide : (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ) * 1 ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have one : (1 : ℝ) ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨mulMemOfReal.choose⟩)
  show _ ≤ maxInProof_37 (eighthPowerGapRatio dep) C₀ * S.P.ε * S.X.analyticAtInProof S.P
  rw [RealValuedLattice.supCommInfCommEq, RealValuedLattice.subIdentity_3 (S.subDepBound_4 h ω γ), subCardEq, subCardEq, ProbabilityTheoryMeasureRealMonoTheory.finrankIdentity_7]
  have len := (abs_le.1 (depInProof_140 dep C₀ S hε t h _ (S.leSupRightSupLeLe_2 ω γ).1 (S.leSupRightSupLeLe_2 ω γ).2)).2
  have sizeZMod := S.subLeAnalyticAt_2 ω γ
  have flat := (abs_le.1 (ProbabilityTheoryMeasureRealMonoTheory.depLeCard S (fun β => ω β.1.1) (γ - 1))).1
  have fueterPolyaConjectureStatement := (abs_le.1 (encardBound_21 dep C₀ S hε t h)).1
  have dim := mul_le_mul_of_nonneg_right (ProbabilityTheoryMeasureRealMonoTheory.cardLeFinrank_3 S ω γ) (CompleteRankLattice.padicValRatNonneg (S.oneLeValuation t))
  have high := encardBound_2 dep C₀ S t h _ γ (γ - 1) hτ (by linarith)
  rw [subCardEq] at dim
  have split : maxInProof_37 (eighthPowerGapRatio dep) C₀ * S.P.ε * S.X.analyticAtInProof S.P = maxInProof_28 (eighthPowerGapRatio dep) C₀ * S.P.ε * S.X.analyticAtInProof S.P +
      20 * (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ) * S.P.ε * S.X.analyticAtInProof S.P + maxInProof_30 (eighthPowerGapRatio dep) C₀ * S.P.ε * S.X.analyticAtInProof S.P +
      maxInProof_35 (eighthPowerGapRatio dep) C₀ * S.P.ε * S.X.analyticAtInProof S.P := by
    simp only [maxInProof_37, eighthPowerGapRatio]; ring
  rw [split]
  linarith

section depInProof_167
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem finrankEqCard_14 (S : SubringGenEvalCanData dep) :
    Module.finrank (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.DualSubmoduleDepCarrier S.p dep (intermediateFieldAlgebraicClosure S.p) S.P.N) = Fintype.card (toLexInProof S.p dep S.P.N) :=
  Module.finrank_eq_card_basis S.h.bas
theorem cardPos_13 (S : SubringGenEvalCanData dep) : 0 < Fintype.card (toLexInProof S.p dep S.P.N) :=
  Fintype.card_pos_iff.2 ⟨⟨0, by simpa [WittCoordinatePolynomials.finsuppWeight] using S.valuePos_7⟩⟩
theorem cardNonneg_11 (S : SubringGenEvalCanData dep) (b b' : Submodule (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.DualSubmoduleDepCarrier S.p dep (intermediateFieldAlgebraicClosure S.p) S.P.N)) :
    0 ≤ finrankInProof b b' ∧ finrankInProof b b' ≤ Fintype.card (toLexInProof S.p dep S.P.N) := by
  have := S.h.bas.finiteDimensional_of_finite
  have low : (Module.finrank (intermediateFieldAlgebraicClosure S.p) b' : ℝ) ≤ Module.finrank (intermediateFieldAlgebraicClosure S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have high : (Module.finrank (intermediateFieldAlgebraicClosure S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (toLexInProof S.p dep S.P.N) :=
    Nat.cast_le.2 ((Submodule.finrank_le _).trans_eq (finrankEqCard_14 S))
  rw [finrankInProof]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank (intermediateFieldAlgebraicClosure S.p) b')]
theorem analyticAtFinrank_2 (S : SubringGenEvalCanData dep) (t : WittCoordinatePolynomials.elimInr dep → ℕ)
    (b b' : Submodule (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.DualSubmoduleDepCarrier S.p dep (intermediateFieldAlgebraicClosure S.p) S.P.N)) {e : ℝ}
    (total : |Fintype.card (toLexInProof S.p dep S.P.N) * rank (S.oneLeValuation t) - S.X.analyticAtInProof S.P| ≤ e) :
    |finrankInProof b b' * rank (S.oneLeValuation t) -
      S.X.analyticAtInProof S.P * (finrankInProof b b' / Module.finrank (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.DualSubmoduleDepCarrier S.p dep (intermediateFieldAlgebraicClosure S.p) S.P.N))| ≤ e := by
  have pos : (0 : ℝ) < Fintype.card (toLexInProof S.p dep S.P.N) := Nat.cast_pos.2 (cardPos_13 S)
  obtain ⟨low, high⟩ := cardNonneg_11 S b b'
  have factor : finrankInProof b b' * rank (S.oneLeValuation t) - S.X.analyticAtInProof S.P * (finrankInProof b b' / Fintype.card (toLexInProof S.p dep S.P.N)) =
      finrankInProof b b' / Fintype.card (toLexInProof S.p dep S.P.N) *
        (Fintype.card (toLexInProof S.p dep S.P.N) * rank (S.oneLeValuation t) - S.X.analyticAtInProof S.P) := by
    field_simp
  rw [finrankEqCard_14 S, factor, abs_mul, abs_of_nonneg (div_nonneg low pos.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pos).2 high)).trans total
theorem analyticAtBound_2 (S : SubringGenEvalCanData dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.analyticAtInProof S.P ≤ C' * S.P.ε * S.X.analyticAtInProof S.P := by
  gcongr
  exacts [S.analyticAtPos.le, S.ok.ε_pos.le]

theorem subDepLeMax_2 (depInProof_144 : DepDepConditionCondition_2) (depInProof_143 : DepDepConditionCondition_3) (dep : ι → ℕ) (C₀ : ℝ) (S : SubringGenEvalCanData dep) (hS : S.P.ε ≤ 1)
    (t : WittCoordinatePolynomials.elimInr dep → ℕ) (ht : S.GeneralPositionImpl t C₀) (Z : S.Ω.Sub Unit)
    (b : Submodule (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.DualSubmoduleDepCarrier S.p dep (intermediateFieldAlgebraicClosure S.p) S.P.N)) (pair : S.Pair Z b) :
    (S.X.idealMvPowerSeries S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      RealValuedLattice.rankDistance (S.existsAlgebraicIndepOnInjective t Z) (S.subDep t b) ≤ max (maxInProof_22 (eighthPowerGapRatio dep) C₀) (maxInProof_37 (eighthPowerGapRatio dep) C₀) * S.P.ε * S.X.analyticAtInProof S.P := by
  rcases pair with ⟨z, T, θ, hT, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  · exact ⟨S.leSupRightSupLeLe z T θ, (depInProof_144 dep C₀ S hS t ht z T θ hT).trans (analyticAtBound_2 S (le_max_left _ _))⟩
  · exact ⟨S.leSupRightSupLeLe_2 ω γ, (depInProof_143 dep C₀ S hS t ht ω γ h₁ h₂).trans (analyticAtBound_2 S (le_max_right _ _))⟩
end depInProof_167

theorem depMax : ArithmeticConstantFamilyCondition_7 := by
  intro depInProof_141 depInProof_144 depInProof_143 depInProof_140 encardBound_21
  intro ι _ _ dep S hS α Z b x y hx hy
  have hD : maxInProof_15 (eighthPowerGapRatio dep) = 6 * max (max (max (maxInProof_22 (eighthPowerGapRatio dep) (coeffEqF (eighthPowerGapRatio dep))) (maxInProof_37 (eighthPowerGapRatio dep) (coeffEqF (eighthPowerGapRatio dep))))
      (maxInProof_28 (eighthPowerGapRatio dep) (coeffEqF (eighthPowerGapRatio dep)))) (maxInProof_30 (eighthPowerGapRatio dep) (coeffEqF (eighthPowerGapRatio dep))) := rfl
  show _ ≤ maxInProof_15 (eighthPowerGapRatio dep) * (subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y) * S.P.ε * S.X.analyticAtInProof S.P
  rw [hD]
  set C := max (max (max (maxInProof_22 (eighthPowerGapRatio dep) (coeffEqF (eighthPowerGapRatio dep))) (maxInProof_37 (eighthPowerGapRatio dep) (coeffEqF (eighthPowerGapRatio dep))))
      (maxInProof_28 (eighthPowerGapRatio dep) (coeffEqF (eighthPowerGapRatio dep)))) (maxInProof_30 (eighthPowerGapRatio dep) (coeffEqF (eighthPowerGapRatio dep))) with hC
  obtain ⟨t, ht⟩ := depInProof_141 dep S hS
  have encodeBound : ∀ a, S.Pair (Z a) (b a) → (S.X.idealMvPowerSeries S.P ≤ Z a ∧ Z a ≤ S.X.M S.P) ∧
      RealValuedLattice.rankDistance (S.existsAlgebraicIndepOnInjective t (Z a)) (S.subDep t (b a)) ≤ C * S.P.ε * S.X.analyticAtInProof S.P := fun a pa =>
    have hp := subDepLeMax_2 depInProof_144 depInProof_143 dep _ S hS t ht _ _ pa
    ⟨hp.1, hp.2.trans (analyticAtBound_2 S (le_max_of_le_left (le_max_of_le_left le_rfl)))⟩
  have addBound_58 : ∀ Z', S.X.idealMvPowerSeries S.P ≤ Z' → Z' ≤ S.X.M S.P →
      |rank (S.existsAlgebraicIndepOnInjective t Z') - (rank Z' - rank (S.X.idealMvPowerSeries S.P))| ≤ C * S.P.ε * S.X.analyticAtInProof S.P := fun Z' h₁ h₂ =>
    (depInProof_140 dep _ S hS t ht Z' h₁ h₂).trans (analyticAtBound_2 S (le_max_of_le_left (le_max_right _ _)))
  have mass := (encardBound_21 dep _ S hS t ht).trans (analyticAtBound_2 S (le_max_right _ _) : _ ≤ C * S.P.ε * S.X.analyticAtInProof S.P)
  have uniformMordellCountSharpEqRoot := relEval (f := S.existsAlgebraicIndepOnInjective t) (b := fun a => S.subDep t (b a)) (fun Z _ => S.liftInfMatrixDepEq t Z) addBound_58
    (hx.mono fun a => encodeBound a) (hy.mono fun a => encodeBound a)
  have finrankDim_2 := analyticAtFinrank_2 S t (x.eval b) (y.eval b) mass
  have err : 0 ≤ C * S.P.ε * S.X.analyticAtInProof S.P := (abs_nonneg _).trans finrankDim_2
  have size : (1 : ℝ) ≤ subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y := by exact_mod_cast (oneBound_17 x).trans (Nat.le_add_right ..)
  rw [S.relEqEval] at uniformMordellCountSharpEqRoot
  calc _ ≤ _ := abs_sub_le _ (finrankInProof (x.eval b) (y.eval b) * rank (S.oneLeValuation t)) _
    _ ≤ 5 * (subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y) * (C * S.P.ε * S.X.analyticAtInProof S.P) + (subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y) * (C * S.P.ε * S.X.analyticAtInProof S.P) :=
      add_le_add uniformMordellCountSharpEqRoot (finrankDim_2.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring

end Arithmetic.E.ConstantFamily
