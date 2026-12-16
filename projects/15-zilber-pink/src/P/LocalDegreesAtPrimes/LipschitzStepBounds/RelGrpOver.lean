module
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MeasureLeScalarColumnImage
import P.LocalDegreesAtPrimes.LipschitzStepBounds.ENNRealLeRel

@[expose] public section

open scoped ENNReal

noncomputable section

namespace ArithmeticProofFramework.AddNeTopToRealLeAddTheory
open RealValuedLattice ClosedSubmoduleSystem SubalgebraIsFractionRingCondition

variable {A : ArithmeticGaussianGeometry} {ι : Type} [Fintype ι] (ℓ : Nat.Primes) {U U' : A.M.Sub ι} {φ : ℝ}

abbrev relGrpOver_5 (φ : ℝ) (U U' : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.realize ℓ U) ((A.pl ℓ).T.subInProof φ (A.realize ℓ U'))).toReal

variable {ℓ} in
private theorem relDistinct_24 (hφ : 0 ≤ φ) :
    (A.pl ℓ).T.rel (A.realize ℓ U) ((A.pl ℓ).T.subInProof φ (A.realize ℓ U')) ≠ ∞ :=
  relDistinct_4 (A.isPure_and_localRank_eq_rank ℓ U).1.2.1 hφ _

private theorem relDistinct_26 (d : ArakelovDegree A) (h : A.IsStepGenerated U) (h' : A.IsStepGenerated U') :
    (A.pl ℓ).T.rel (A.realize ℓ (U ⊔ U')) (A.realize ℓ U ⊔ A.realize ℓ U') ≠ ∞ := by
  classical
  rw [← ArithmeticGaussianGeometry.matrixEqRel]
  exact ArithmeticGaussianGeometry.matrixDistinct ℓ (d.summable _ _ (ArithmeticGaussianGeometry.submoduleSystemDirectSumSubmodules h h'))

theorem summableGtLog_3 (d : ArakelovDegree A) (h : A.IsStepGenerated U) (h' : A.IsStepGenerated U') :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.localJoinDefect ℓ U U' := by
  classical
  simp only [ArithmeticGaussianGeometry.matrixIdentity_86]
  exact ArithmeticGaussianGeometry.summableGtLog (d.summable _ _ (ArithmeticGaussianGeometry.submoduleSystemDirectSumSubmodules h h'))

theorem relBound_20 (hφ : 0 ≤ φ) (U U' : A.M.Sub ι) : relGrpOver_5 ℓ φ U U' ≤ φ * rel U U' := by
  have nn : ∀ V : A.M.Sub ι, 0 ≤ φ * FiniteMassSubmoduleSystem.rank V := fun V => mul_nonneg hφ (CompleteRankLattice.padicValRatNonneg V)
  have e := congrArg ENNReal.toReal
    (relIdentity_18 ((A.realize ℓ).mono (inf_le_left (a := U) (b := U'))) φ)
  simp only [relIdentity_17 (A.isPure_and_localRank_eq_rank ℓ _).1 hφ, relEqENNReal_6 (A.isPure_and_localRank_eq_rank ℓ _).1 hφ,
    (A.isPure_and_localRank_eq_rank ℓ _).2, ENNReal.toReal_ofReal (nn _),
    ENNReal.toReal_add (relDistinct_24 (U' := U ⊓ U') hφ) ENNReal.ofReal_ne_top] at e
  have le : relGrpOver_5 ℓ φ U U' ≤ relGrpOver_5 ℓ φ U (U ⊓ U') := ENNReal.toReal_mono (relDistinct_24 hφ)
    ((A.pl ℓ).T.relBound _ (sup_le_sup_right ((A.realize ℓ).mono inf_le_right) _))
  show _ ≤ φ * (FiniteMassSubmoduleSystem.rank U - FiniteMassSubmoduleSystem.rank (U ⊓ U'))
  linarith

theorem addBound_55 (hφ : 0 ≤ φ) (U U' hGt_10 : A.M.Sub ι) :
    relGrpOver_5 ℓ φ U hGt_10 ≤ relGrpOver_5 ℓ φ U U' + relGrpOver_5 ℓ φ U' hGt_10 :=
  ENNReal.toReal_le_add (relBound_47 φ _ _ _) (relDistinct_24 hφ) (relDistinct_24 hφ)

private theorem toRealBound_3 {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞)
    (he : e ≠ ∞) : a.toReal ≤ b.toReal + c.toReal + e.toReal :=
  (ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he).trans_eq
    (by rw [ENNReal.toReal_add hb hc])

theorem addBound_76 (d : ArakelovDegree A) (hφ : 0 ≤ φ) (h : A.IsStepGenerated U) (h' : A.IsStepGenerated U') (V : A.M.Sub ι) :
    relGrpOver_5 ℓ φ (U ⊔ U') V ≤ relGrpOver_5 ℓ φ U V + relGrpOver_5 ℓ φ U' V + A.localJoinDefect ℓ U U' :=
  toRealBound_3 (relBound_23 _ _ _ _) (relDistinct_24 hφ) (relDistinct_24 hφ)
    (relDistinct_26 ℓ d h h')

theorem addBound_75 (d : ArakelovDegree A) (hφ : 0 ≤ φ) (h : A.IsStepGenerated U) (h' : A.IsStepGenerated U') (V : A.M.Sub ι) :
    relGrpOver_5 ℓ φ V (U ⊓ U') ≤ relGrpOver_5 ℓ φ V U + relGrpOver_5 ℓ φ V U' + A.localJoinDefect ℓ U U' := by
  have key := relBound_36 (A.isPure_and_localRank_eq_rank ℓ U).1 (A.isPure_and_localRank_eq_rank ℓ U').1 (A.isPure_and_localRank_eq_rank ℓ (U ⊔ U')).1
    (by simp only [← ArithmeticGaussianGeometry.comapMatrixEq, (A.isPure_and_localRank_eq_rank ℓ _).2, FiniteMassSubmoduleSystem.rank_sup_add_rank_inf]) hφ (A.realize ℓ V)
  rw [← ArithmeticGaussianGeometry.comapMatrixEq] at key
  exact toRealBound_3 key (relDistinct_24 hφ) (relDistinct_24 hφ) (relDistinct_26 ℓ d h h')

theorem relLeAdd (d : ArakelovDegree A) (hφ : 0 ≤ φ) (h : A.IsStepGenerated U) (h' : A.IsStepGenerated U') :
    φ * rel U U' ≤ relGrpOver_5 ℓ φ U U' + A.localJoinDefect ℓ U U' := by
  have key := eNNRealLeRel (A.isPure_and_localRank_eq_rank ℓ U').1 (A.isPure_and_localRank_eq_rank ℓ (U ⊔ U')).1 ((A.realize ℓ).mono le_sup_right)
    hφ (A.realize ℓ U)
  simp only [(A.isPure_and_localRank_eq_rank ℓ _).2, ENNReal.ofReal_le_iff_le_toReal
    (ENNReal.add_ne_top.2 ⟨relDistinct_24 hφ, relDistinct_26 ℓ d h h'⟩)] at key
  show φ * (FiniteMassSubmoduleSystem.rank U - FiniteMassSubmoduleSystem.rank (U ⊓ U')) ≤ _
  exact (le_of_eq (by linear_combination -φ * FiniteMassSubmoduleSystem.rank_sup_add_rank_inf U U')).trans
    (key.trans ENNReal.toReal_add_le)

end ArithmeticProofFramework.AddNeTopToRealLeAddTheory
