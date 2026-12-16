import P.ArithmeticMiyaokaYau.BranchFrames.FrameConst

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

theorem algMon_2 : TangentPointsCondition := by
  intro mapMulMulNeZeroEq S K _ A z ν ω ⟨m1, prodEqMul, maxLeMaxRightMap, modelInProof, sizeInProof, modelInProof_3, lieInProof_5⟩ hω
  have al := mapMulMulNeZeroEq.alg K A
  have finsuppAntidiagIffDegree := mapMulMulNeZeroEq.mon K A
  have a0 : AlgImpl A fun _ => 0 := by simpa using al.nat 0
  have a1 : AlgImpl A fun _ => 1 := by simpa using al.nat 1
  have h1 (i t) : AlgImpl A fun τ => (z.map τ.φ).rangeEqTop ν i t := by
    rcases t with t | t | t
    · exact al.mul _ _ (al.sub _ _ (al.mul _ _ (al.atom _ (maxLeMaxRightMap _ _).1) (al.atom _ (maxLeMaxRightMap _ _).2))
        (al.mul _ _ (al.atom _ (maxLeMaxRightMap _ _).1) (al.atom _ (maxLeMaxRightMap _ _).2))) (al.atom _ (modelInProof _ _))
    · simp only [MatrixDimDimData.rangeEqTop, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
      split_ifs
      exacts [al.mul _ _ (al.atom _ (prodEqMul _ _)) (al.atom _ (sizeInProof _ _)), a0]
    · exact al.mul _ _ (al.atom _ m1) (al.atom _ (modelInProof_3 _ _))
  have h2 (i t) : AlgImpl A fun τ => (z.map τ.φ).matrixDim_2 ν i t := by
    rcases t with t | t
    · simp only [MatrixDimDimData.matrixDim_2, Matrix.of_apply, Sum.elim_inl]
      split_ifs
      exacts [a1, a0]
    · refine al.det _ _ fun j l => ?_
      simp only [Matrix.updateCol_apply]
      split_ifs
      exacts [al.mul _ _ (al.atom _ (prodEqMul _ _)) (al.atom _ (sizeInProof _ _)), h1 _ _]
  have h3 (t) : ProjectiveVarietiesCondition A fun τ => (z.map τ.φ).dimCarrier τ.v ν t := by
    rcases t with t | t
    exacts [finsuppAntidiagIffDegree.one, finsuppAntidiagIffDegree.inv _ (mapMulMulNeZeroEq.mat K _ A _ _ (fun _ => 1) h1 fun _ => finsuppAntidiagIffDegree.one).1]
  have h4 {r} (M : Matrix (Fin r) (Fin S.M) K) (h : ∀ i j, M i j ∈ (A : Set K)) (w) :
      ProjectiveVarietiesCondition A fun τ => maxTop τ.v (M.map τ.φ) (ω τ w) :=
    (mapMulMulNeZeroEq.mat K _ A _ (fun τ => M.map τ.φ) (fun τ => ω τ w) (fun i j => al.atom _ (h i j)) (hω w)).2.1
  exact ⟨(mapMulMulNeZeroEq.trop K A).log _ (finsuppAntidiagIffDegree.max _ _ finsuppAntidiagIffDegree.one (finsuppAntidiagIffDegree.sup _ _ fun a =>
      (mapMulMulNeZeroEq.mat K _ A _ _ _ h2 h3).2.2 (fun τ => (z.map τ.φ).p a) fun i => al.atom _ (lieInProof_5 a i))),
    (mapMulMulNeZeroEq.trop K A).log _ (finsuppAntidiagIffDegree.mul _ _ (finsuppAntidiagIffDegree.mul _ _ (finsuppAntidiagIffDegree.mul _ _ (finsuppAntidiagIffDegree.mul _ _ (h4 _ prodEqMul _) (h4 _ (fun i j => (maxLeMaxRightMap i j).1) _))
      (h4 _ modelInProof _)) (h4 _ sizeInProof _)) (h4 _ modelInProof_3 _))⟩

end Arithmetic.Parshin.DataImpl
