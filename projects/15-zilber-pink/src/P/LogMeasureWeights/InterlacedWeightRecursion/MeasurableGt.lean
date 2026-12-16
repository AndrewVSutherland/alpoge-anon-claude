module
public import P.LogMeasureWeights.InterlacedWeightRecursion.MinEqLeftLe
public import P.LogMeasureWeights.InterlacedWeightRecursion.SubmoduleZModCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.IooEqEmptyMeasurableSetLtTheory
open ZeroFreeHalfPlane.SpaceIsCompactCondition

variable {e : ℝ} {n : ℕ}

section measurableInProof_46

variable {A P : ℝ → ℝ} {W : ℝ → ℕ → ℝ}

theorem measurableGt_16 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => SpaceIsCompactCondition.T e (A μ) (P μ) (W μ) i := by
  induction i with
  | zero =>
    simp only [SpaceIsCompactCondition.T, SpaceIsCompactCondition.minInProof_5]
    exact (measurable_const.min ((measurable_const.sub hA).add hP)).min
      (((hW 0).add_const _).sub_const _)
  | succ i ih =>
    simp only [SpaceIsCompactCondition.T]
    exact measurable_const.max ((ih.min (((hW _).add_const _).sub_const _)).min
      (((ih.add (hW i)).add (hW _)).sub_const _))

theorem measurableGt_14 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => SpaceIsCompactCondition.zilberPinkHeightsIdentity e (A μ) (P μ) (W μ) i := by
  have hT : Measurable fun μ => SpaceIsCompactCondition.T e (A μ) (P μ) (W μ) i := measurableGt_16 hA hP hW i
  unfold SpaceIsCompactCondition.zilberPinkHeightsIdentity
  exact Measurable.ite (measurableSet_lt (hA.sub hP) hT) hT (hT.min hP)

theorem measurableGt_7 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => SpaceIsCompactCondition.q e (A μ) (P μ) (W μ) n i := by
  unfold SpaceIsCompactCondition.q
  exact (measurableGt_14 hA hP hW i).add
    (Finset.measurable_sum _ fun l _ => (measurableGt_16 hA hP hW l).add (measurableGt_14 hA hP hW l))

theorem measurableGt_11 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => SpaceIsCompactCondition.p e (A μ) (P μ) (W μ) n i := by
  unfold SpaceIsCompactCondition.p SpaceIsCompactCondition.rankLeMinpoly
  exact (measurableGt_7 hA hP hW i).add ((measurableGt_16 hA hP hW i).sub (measurableGt_14 hA hP hW i))

theorem measurableGt_6 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => SpaceIsCompactCondition.a' e (A μ) (P μ) (W μ) n i := by
  unfold SpaceIsCompactCondition.a'
  exact ((hW i).add_const 1).add (measurableGt_7 hA hP hW i)

theorem measurableGt_4 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => SpaceIsCompactCondition.c' e (A μ) (P μ) (W μ) n i := by
  unfold SpaceIsCompactCondition.c'
  exact (hW i).add (measurableGt_11 hA hP hW i)

theorem measurableGt_9 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => SpaceIsCompactCondition.minInProof_2 e (A μ) (P μ) (W μ) n i := by
  cases i with
  | zero =>
    simp only [SpaceIsCompactCondition.minInProof_2]
    exact measurableGt_6 hA hP hW 0
  | succ i =>
    simp only [SpaceIsCompactCondition.minInProof_2, SpaceIsCompactCondition.eNNRealLeBall]
    exact (measurableGt_6 hA hP hW _).min (((measurableGt_6 hA hP hW _).add (measurableGt_4 hA hP hW i)).div_const 2)

theorem measurableGt_10 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => SpaceIsCompactCondition.spanUniv_5 e (A μ) (P μ) (W μ) n i := by
  unfold SpaceIsCompactCondition.spanUniv_5 SpaceIsCompactCondition.eNNRealLeBall
  exact (measurableGt_4 hA hP hW i).max (((measurableGt_6 hA hP hW _).add (measurableGt_4 hA hP hW i)).div_const 2)

theorem measurableGt_5 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => SpaceIsCompactCondition.mvPolynomialBound_3 e (A μ) (P μ) (W μ) i := by
  unfold SpaceIsCompactCondition.mvPolynomialBound_3 MaxLeMaxAntitoneTheory.toNNRealInProof_2 MaxLeMaxAntitoneTheory.prevImpl_2 SpaceIsCompactCondition.gam
  exact (((((Measurable.ite (MeasurableSet.const (i = 0))
    ((hW 0).add ((((hA.const_mul 2).sub_const 1).sub (hP.const_mul 2)).max measurable_const))
    (hW (i - 1))).add (hW i)).div_const 2).sub_const e).max measurable_const)

theorem measurableGt_8 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => SpaceIsCompactCondition.minInProof e (A μ) (P μ) (W μ) n i := by
  have hb : Measurable fun μ => SpaceIsCompactCondition.mvPolynomialBound_3 e (A μ) (P μ) (W μ) i := measurableGt_5 hA hP hW i
  unfold SpaceIsCompactCondition.minInProof
  exact ((measurableGt_11 hA hP hW i).add hb).add (measurableGt_14 hA hP hW i)

theorem measurableGt_3 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => SpaceIsCompactCondition.toNNRealInProof_9 e (A μ) (P μ) (W μ) n i := by
  have hb : Measurable fun μ => SpaceIsCompactCondition.toNNRealInProof_4 e (W μ) i := by
    unfold SpaceIsCompactCondition.toNNRealInProof_4 MaxLeMaxAntitoneTheory.toNNRealInProof_3
    exact ((((hW i).add (hW (i + 1))).div_const 2).sub_const e).max measurable_const
  unfold SpaceIsCompactCondition.toNNRealInProof_9
  exact ((measurableGt_7 hA hP hW i).add hb).sub (measurableGt_14 hA hP hW i)

end measurableInProof_46

end ZeroFreeHalfPlane.IooEqEmptyMeasurableSetLtTheory
