import P.ArithmeticMiyaokaYau.BranchFrames.FrameConst

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

theorem algMon : TangentPointsCondition_2 := by
  intro mapMulMulNeZeroEq ce K _ A
  have al := mapMulMulNeZeroEq.alg K A
  have finsuppAntidiagIffDegree := mapMulMulNeZeroEq.mon K A
  have tr := mapMulMulNeZeroEq.trop K A
  have h1 (s M w : ℕ) (b : Fin s → K) (ξ : Fin M → K) (hb : ∀ i, b i ∈ A) (hξ : ∀ j, ξ j ∈ A) (j) :
      ProjectiveVarietiesCondition A fun τ => wt τ.v (fun i => τ.φ (b i)) (fun j => τ.φ (ξ j)) w j :=
    finsuppAntidiagIffDegree.pow _ w (finsuppAntidiagIffDegree.inf _ _ fun l => finsuppAntidiagIffDegree.atom _ (al.sub _ _ (al.atom _ (hξ j)) (al.atom _ (hb l))))
  refine ⟨h1, fun S z ⟨m1, prodEqMul, maxLeMaxRightMap, modelInProof, sizeInProof, modelInProof_3, lieInProof_5, modelInProof_4⟩ => ?_⟩
  have sub (f g) (hf : EvenEvenData A f) (hg : EvenEvenData A g) : EvenEvenData A fun τ => f τ - g τ := by
    simpa [sub_eq_add_neg] using tr.add _ _ hf (tr.neg _ hg)
  have mul (f) (c : ℝ) (n : ℤ) (h : c = n) (hf : EvenEvenData A f) : EvenEvenData A fun τ => c * f τ := h ▸ tr.int f n hf
  have h2 (n) : EvenEvenData A fun τ => valuationEqOne_2 τ.v (z.map τ.φ).b (z.map τ.φ).u n :=
    tr.log _ (finsuppAntidiagIffDegree.sup _ _ fun q => finsuppAntidiagIffDegree.sup _ _ fun σ => finsuppAntidiagIffDegree.atom _ (al.det _ _ fun i j => al.div _ _
      (al.sub _ _ (al.atom _ (prodEqMul _ _)) (al.atom _ (prodEqMul _ _))) (al.sub _ _ (al.atom _ (m1 _)) (al.atom _ (m1 _)))))
  have h3 (ν) : EvenEvenData A fun τ => (z.map τ.φ).existsIdealMvPolynomial τ.v ν := by
    obtain ⟨c1, c2⟩ := ce S K A (z.c ν) ν (fun τ => wt τ.v (z.map τ.φ).b (z.map τ.φ).ξ) (modelInProof_4 ν)
      fun w j => h1 _ _ w _ _ m1 maxLeMaxRightMap j
    exact tr.add _ _ (tr.add _ _ (mul _ _ (2 * S.g - 2) (by simp) (sub _ _ (tr.add _ _ c1 (h2 _)) (h2 _)))
      (mul _ _ (3 * (ν : ℕ)) (by simp) (tr.max _ _ tr.zero (tr.neg _ (tr.log _ (finsuppAntidiagIffDegree.atom _ (al.atom _ (modelInProof_4 ν).1)))))))
      (mul _ _ S.A (by simp) c2)
  have h4 : EvenEvenData A fun τ => (z.map τ.φ).dimInProof τ.v :=
    tr.min _ _ (mul _ _ (2 * S.g - 2) (by simp) (h2 _)) (tr.inf _ _ h3)
  exact ⟨h4, sub _ _ (tr.add _ _ (mul _ _ (S.m.choose 2) (by simp [Nat.cast_choose_two]) h4)
    (tr.log _ (mapMulMulNeZeroEq.mat K _ A _ (fun τ => z.V.map τ.φ) _ (fun i j => al.atom _ (modelInProof_3 i j)) (h1 _ _ _ _ _ m1 modelInProof)).1))
    (tr.log _ (mapMulMulNeZeroEq.mat K _ A _ (fun τ => z.V₁.map τ.φ) _ (fun i j => al.atom _ (lieInProof_5 i j)) (h1 _ _ _ _ _ m1 sizeInProof)).1)⟩

end Arithmetic.Parshin.DataImpl
