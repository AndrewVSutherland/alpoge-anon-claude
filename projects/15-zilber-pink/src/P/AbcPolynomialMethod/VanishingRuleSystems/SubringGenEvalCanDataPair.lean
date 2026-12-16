module

public import P.AbcPolynomialMethod.VanishingRuleSystems.SubalgebraMvPolynomial
public import P.AbcPolynomialMethod.RankDimensionComparison.ElimInrGe
public import P.CellFunctionalCalculus.CellBoxCounting.AppIdentity
public import P.AbcPolynomialMethod.VanishingRuleSystems.PrimeSubmodule
import P.AbcPolynomialMethod.RankDimensionComparison.Submodule

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def SubringGenEvalCanData.Pair (S : SubringGenEvalCanData dep) (Z : S.Ω.Sub Unit)
    (b : Submodule (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.DualSubmoduleDepCarrier S.p dep (intermediateFieldAlgebraicClosure S.p) S.P.N)) : Prop :=
  (∃ z T θ, (aevalEqZero_3 dep T).Nonempty ∧ Z = S.subInProof_73 z T θ ∧ b = S.submoduleDep_11 z T θ) ∨
  ∃ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) ∧ (∃ β : WittCoordinatePolynomials.elimInr dep, 1 / 2 ≤ ω β.1.1) ∧
    Z = S.subInProof_74 ω γ ∧ b = S.submoduleDep_12 ω γ
private theorem evalIdentity_200 {L L' α : Type} [Lattice L] [Lattice L'] {g : L → L'}
    (sup : ∀ a b, g (a ⊔ b) = g a ⊔ g b) (inf : ∀ a b, g (a ⊓ b) = g a ⊓ g b) (b : α → L)
    (x : submoduleInProof_6 α) : (x.eval fun a => g (b a)) = g (x.eval b) := by
  induction x <;> simp [submoduleInProof_6.eval, *]

namespace SubringGenEvalCanData
variable (S : SubringGenEvalCanData dep) (t : WittCoordinatePolynomials.elimInr dep → ℕ)
  (b b' : Submodule (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.DualSubmoduleDepCarrier S.p dep (intermediateFieldAlgebraicClosure S.p) S.P.N))
private theorem subDepIdentity_6 : S.subDep t (b ⊔ b') = S.subDep t b ⊔ S.subDep t b' := by
  simp only [subDep, Submodule.map_sup, singleIdentityIdentity_5]
private theorem subDepIdentity_7 : S.subDep t (b ⊓ b') = S.subDep t b ⊓ S.subDep t b' := by
  simp only [subDep, Submodule.map_inf _ S.h.bas.equivFun.injective, singleIdentityIdentity_3]
private theorem cardPos : 0 < Fintype.card (toLexInProof S.p dep S.P.N) := by
  have := S.ok.factorialBound
  rw [S.ok.variableChangeEq] at this
  refine Fintype.card_pos_iff.2 ⟨⟨0, ?_⟩⟩
  simp only [WittCoordinatePolynomials.finsuppWeight, map_zero]
  nlinarith [mul_pos S.ok.ε_pos S.ok.ε_pos]
private theorem cardNonneg_6 : 0 ≤ finrankInProof b b' ∧ finrankInProof b b' ≤ Fintype.card (toLexInProof S.p dep S.P.N) := by
  haveI := Module.Finite.of_basis S.h.bas
  have h₁ : (Module.finrank (intermediateFieldAlgebraicClosure S.p) b' : ℝ) ≤ Module.finrank (intermediateFieldAlgebraicClosure S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have h₂ : (Module.finrank (intermediateFieldAlgebraicClosure S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (toLexInProof S.p dep S.P.N) := by
    rw [← Module.finrank_eq_card_basis S.h.bas]; exact Nat.cast_le.2 (Submodule.finrank_le _)
  exact ⟨sub_nonneg.2 h₁, by
    unfold finrankInProof; linarith [(Module.finrank (intermediateFieldAlgebraicClosure S.p) b').cast_nonneg (α := ℝ)]⟩
private theorem analyticAtFinrank {e : ℝ}
    (total : |Fintype.card (toLexInProof S.p dep S.P.N) * rank (S.oneLeValuation t) - S.X.analyticAtInProof S.P| ≤ e) :
    |finrankInProof b b' * rank (S.oneLeValuation t) -
      S.X.analyticAtInProof S.P * (finrankInProof b b' /
        Module.finrank (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.DualSubmoduleDepCarrier S.p dep (intermediateFieldAlgebraicClosure S.p) S.P.N))| ≤ e := by
  obtain ⟨h₀, h₁⟩ := cardNonneg_6 S b b'
  have hn : (0 : ℝ) < Fintype.card (toLexInProof S.p dep S.P.N) := by exact_mod_cast cardPos S
  rw [Module.finrank_eq_card_basis S.h.bas]
  have : finrankInProof b b' * rank (S.oneLeValuation t) - S.X.analyticAtInProof S.P * (finrankInProof b b' / Fintype.card (toLexInProof S.p dep S.P.N)) =
      finrankInProof b b' / Fintype.card (toLexInProof S.p dep S.P.N) *
        (Fintype.card (toLexInProof S.p dep S.P.N) * rank (S.oneLeValuation t) - S.X.analyticAtInProof S.P) := by
    field_simp
  rw [this, abs_mul, abs_of_nonneg (div_nonneg h₀ hn.le)]
  exact (mul_le_mul (div_le_one_of_le₀ h₁ hn.le) total (abs_nonneg _) zero_le_one).trans
    (one_mul e).le
end SubringGenEvalCanData

theorem SubringGenEvalCanData.relEqEval (S : SubringGenEvalCanData dep) (t : WittCoordinatePolynomials.elimInr dep → ℕ) {α : Type}
    (b : α → Submodule (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.DualSubmoduleDepCarrier S.p dep (intermediateFieldAlgebraicClosure S.p) S.P.N)) (x y : submoduleInProof_6 α) :
    RealValuedLattice.rel (x.eval fun a => S.subDep t (b a)) (y.eval fun a => S.subDep t (b a)) =
      finrankInProof (x.eval b) (y.eval b) * rank (S.oneLeValuation t) := by
  rw [evalIdentity_200 (SubringGenEvalCanData.subDepIdentity_6 S t) (SubringGenEvalCanData.subDepIdentity_7 S t), evalIdentity_200 (SubringGenEvalCanData.subDepIdentity_6 S t) (SubringGenEvalCanData.subDepIdentity_7 S t),
    RealValuedLattice.relEqSub_2, ← SubringGenEvalCanData.subDepIdentity_6]
  show rank _ - rank _ = _
  rw [ProbabilityTheoryMeasureRealMonoTheory.finrankIdentity_7 S t, ProbabilityTheoryMeasureRealMonoTheory.finrankIdentity_7 S t, finrankInProof, sub_mul]

private theorem DepCondition_6.depGt {Q Q' : SubringGenEvalCanData dep → ℝ → Prop} (h : DepCondition_6 dep Q) (h' : DepCondition_6 dep Q')
    (mono : ∀ S C C', C ≤ C' → Q S C → Q S C') (mono' : ∀ S C C', C ≤ C' → Q' S C → Q' S C') :
    DepCondition_6 dep fun S C => Q S C ∧ Q' S C := by
  obtain ⟨C, ε, hC, hε, q⟩ := h
  obtain ⟨C', ε', -, hε', q'⟩ := h'
  exact ⟨max C C', min ε ε', le_max_of_le_left hC, lt_min hε hε', fun S hS =>
    ⟨mono S _ _ (le_max_left _ _) (q S (hS.trans (min_le_left _ _))),
      mono' S _ _ (le_max_right _ _) (q' S (hS.trans (min_le_right _ _)))⟩⟩

private theorem SubringGenEvalCanData.analyticAtBound (S : SubringGenEvalCanData dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.analyticAtInProof S.P ≤ C' * S.P.ε * S.X.analyticAtInProof S.P := by
  gcongr
  exacts [S.analyticAtPos.le, S.ok.ε_pos.le]

private theorem subDepLeMax (dep : ι → ℕ) (C₀ : ℝ) :
    DepCondition_6 dep fun S C => ∀ t, S.GeneralPositionImpl t C₀ → ∀ Z b, S.Pair Z b →
    (S.X.idealMvPowerSeries S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      RealValuedLattice.rankDistance (S.existsAlgebraicIndepOnInjective t Z) (S.subDep t b) ≤ C * S.P.ε * S.X.analyticAtInProof S.P := by
  obtain ⟨C, ε, hC, hε, q⟩ := (depLeAnalyticAt dep C₀).depGt (elimInrGe dep C₀)
    (fun S _ _ h q t g z T θ n => (q t g z T θ n).trans (S.analyticAtBound h))
    (fun S _ _ h q t g ω γ h₁ h₂ => (q t g ω γ h₁ h₂).trans (S.analyticAtBound h))
  refine ⟨C, ε, hC, hε, fun S hS t g Z b hP => ?_⟩
  rcases hP with ⟨z, T, θ, n, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  exacts [⟨⟨le_sup_right, sup_le inf_le_left S.interSubsetLeftEventuallyLELe⟩, (q S hS).1 t g z T θ n⟩,
    ⟨⟨le_sup_right, sup_le inf_le_left S.interSubsetLeftEventuallyLELe⟩, (q S hS).2 t g ω γ h₁ h₂⟩]

theorem forAllDataGtPair (dep : ι → ℕ) :
    DepCondition_6 dep fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : submoduleInProof_6 α),
    (x.ForAllDataInProof fun a => S.Pair (Z a) (b a)) → (y.ForAllDataInProof fun a => S.Pair (Z a) (b a)) →
    |RealValuedLattice.rel (x.eval Z) (y.eval Z) - S.X.analyticAtInProof S.P * (finrankInProof (x.eval b) (y.eval b) /
      Module.finrank (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.DualSubmoduleDepCarrier S.p dep (intermediateFieldAlgebraicClosure S.p) S.P.N))| ≤
        C * (subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y) * S.P.ε * S.X.analyticAtInProof S.P := by
  obtain ⟨C₀, ε₀, -, hε₀, gen⟩ := appIdentity_2 dep
  obtain ⟨C₁, ε₁, hC₁, hε₁, isOpenMemTarget⟩ := subDepLeMax dep C₀
  obtain ⟨C₂, ε₂, -, hε₂, existsAlgebraicIndepOnInjective⟩ := zBound dep C₀
  obtain ⟨C₃, ε₃, -, hENNRealIdentity_6, tot⟩ := disjointUnionImpl dep C₀
  refine ⟨6 * max C₁ (max C₂ C₃), min ε₀ (min ε₁ (min ε₂ ε₃)), by positivity,
    lt_min hε₀ (lt_min hε₁ (lt_min hε₂ hENNRealIdentity_6)), fun S hS α Z b x y hx hy => ?_⟩
  simp only [le_min_iff] at hS
  obtain ⟨s₀, s₁, s₂, s₃⟩ := hS
  obtain ⟨t, ht⟩ := gen S s₀
  have k₁ := S.analyticAtBound (le_max_left C₁ (max C₂ C₃))
  have k₂ := S.analyticAtBound ((le_max_left C₂ C₃).trans (le_max_right C₁ _))
  have k₃ := S.analyticAtBound ((le_max_right C₂ C₃).trans (le_max_right C₁ _))
  have pair : ∀ a, S.Pair (Z a) (b a) → _ := fun a h =>
    (isOpenMemTarget S s₁ t ht (Z a) (b a) h).imp_right fun d => d.trans k₁
  have rel := relEval (O := S.X.idealMvPowerSeries S.P) (M := S.X.M S.P) (c := rank (S.X.idealMvPowerSeries S.P))
    (fun A _ h => S.liftInfMatrixDepEq t A h) (fun A h₁ h₂ => (existsAlgebraicIndepOnInjective S s₂ t ht A h₁ h₂).trans k₂)
    (hx.mono pair) (hy.mono pair)
  rw [SubringGenEvalCanData.relEqEval] at rel
  have tt := (tot S s₃ t ht).trans k₃
  have fractionRingAlgebraMap := SubringGenEvalCanData.analyticAtFinrank S t (x.eval b) (y.eval b) tt
  have hw : (1 : ℝ) ≤ subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y := by exact_mod_cast (oneBound_17 x).trans (Nat.le_add_right _ _)
  have := abs_sub_le (RealValuedLattice.rel (x.eval Z) (y.eval Z)) (finrankInProof (x.eval b) (y.eval b) * rank (S.oneLeValuation t))
    (S.X.analyticAtInProof S.P * (finrankInProof (x.eval b) (y.eval b) /
      Module.finrank (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.DualSubmoduleDepCarrier S.p dep (intermediateFieldAlgebraicClosure S.p) S.P.N)))
  nlinarith [mul_nonneg (sub_nonneg.2 hw) ((abs_nonneg _).trans tt)]

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
