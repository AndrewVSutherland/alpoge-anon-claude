module
public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
public import P.ResidueGeometry.GroupActionModules.FrangeAct
public import P.WittLinearExtension.TeichmullerWords.MvPolynomial

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ProjectiveLineCones.FoldrConsToListTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction

variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ)

theorem topInProof_31 (N : MatrixZModCondition Ω) : N.DifferentiableOnIccCondition 0 := (N.topInProof.sEqStep 0).2 (by simp)

theorem eqOrNeTop {N : MatrixZModCondition Ω} {D : ℕ} {c : ℝ} {y : Ω.F} (h : N.TorCondition p D c y) (hc : 0 ≤ c) (a : ℝ≥0) :
    N.TorCondition p D (a * c) (a • y) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using MatrixZModCondition.TorCondition.zeroDivStab (N := N) (p := p) (D := D) (topInProof_31 N)
  · intro f hf hper b
    have h1 := h f hf hper (b / a)
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have e : (b - (a : ℝ) * c / (p : ℝ) ^ D) / a = b / a - c / (p : ℝ) ^ D := by
      field_simp
    rw [L2Filtration.stepBoundInProof ha, L2Filtration.stepBoundInProof ha, e]
    exact h1

theorem maxMonoGt {N : MatrixZModCondition Ω} {ι : Type} {y : ℕ → ι → Ω.F} (h : AtTopOfForallCondition N p y) (a : ℝ≥0) :
    AtTopOfForallCondition N p fun D i => a • y D i := by
  obtain ⟨c, hc⟩ := h
  exact ⟨a * max c 0, hc.mono fun D hD i => eqOrNeTop ((hD i).mono (le_max_left _ _)) (le_max_right _ _) a⟩

theorem powBoundGtSpan (k : ℕ →₀ ℤ) {ι : Type} [Fintype ι] (w : ι → VectorModPow p m) (j : ι → ℕ) (a : ι → ℝ≥0) :
    AtTopOfForallCondition (X.powBoundInProof_16 k) p fun _ (_ : Unit) => boxSum Finset.univ fun i => a i • X.ζ (isHomogeneousMemAlgebraMap (w i) (j i)) := by
  have hi : ∀ i, AtTopOfForallCondition (X.powBoundInProof_16 k) p fun _ (_ : Unit) => a i • X.ζ (isHomogeneousMemAlgebraMap (w i) (j i)) := fun i =>
    maxMonoGt (SingleNegSingleMemSupportedTheory.powBoundGt_2 X k (w i) (j i)) (a i)
  unfold boxSum
  generalize (Finset.univ : Finset ι).toList = l
  induction l with
  | nil => exact AtTopOfForallCondition.zeroDivStab fun _ _ => topInProof_31 _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (hi i).box ih

end ArtinLSeries.ProjectiveLineCones.FoldrConsToListTheory
