import P.ArithmeticMiyaokaYau.BranchFrames.Coord2

noncomputable section

namespace Arithmetic.Parshin.DataImpl.SubringOrderExponentTestData

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

section

variable {K : Type} [Field K] {A : Subfield K} (tr : GenLogNegSpanData A) {f g : IsCompactContDiffCondition K → ℝ}

theorem ArithmeticSubmoduleMatrixCondition.subringLinearMap (h : EvenEvenData A f) : ArithmeticSubmoduleMatrixCondition A f := ⟨1, one_ne_zero, by simpa using h⟩

include tr

theorem ArithmeticSubmoduleMatrixCondition.all {ι : Type} [Finite ι] {f : ι → IsCompactContDiffCondition K → ℝ} (h : ∀ i, ArithmeticSubmoduleMatrixCondition A (f i)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ i, EvenEvenData A fun τ => n * f i τ := by
  have := Fintype.ofFinite ι
  choose n h0 h using h
  refine ⟨∏ i, n i, Finset.prod_ne_zero_iff.mpr fun i _ => h0 i, fun i => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  convert tr.int _ c (h i) using 2
  rw [hc]
  push_cast
  ring

theorem ArithmeticSubmoduleMatrixCondition.starIdentity (hf : ArithmeticSubmoduleMatrixCondition A f) (hg : ArithmeticSubmoduleMatrixCondition A g) :
    ∃ n : ℕ, n ≠ 0 ∧ (EvenEvenData A fun τ => n * f τ) ∧ EvenEvenData A fun τ => n * g τ :=
  (ArithmeticSubmoduleMatrixCondition.all tr (f := ![f, g]) (Fin.forall_fin_two.mpr ⟨hf, hg⟩)).imp fun _ h => ⟨h.1, h.2 0, h.2 1⟩

theorem ArithmeticSubmoduleMatrixCondition.add (hf : ArithmeticSubmoduleMatrixCondition A f) (hg : ArithmeticSubmoduleMatrixCondition A g) : ArithmeticSubmoduleMatrixCondition A fun τ => f τ + g τ :=
  (hf.starIdentity tr hg).imp fun _ h => ⟨h.1, by simpa only [mul_add] using tr.add _ _ h.2.1 h.2.2⟩

theorem ArithmeticSubmoduleMatrixCondition.intermediateFieldGt (hf : ArithmeticSubmoduleMatrixCondition A f) (hg : ArithmeticSubmoduleMatrixCondition A g) : ArithmeticSubmoduleMatrixCondition A fun τ => f τ - g τ := (hf.starIdentity tr hg).imp fun _ h =>
  ⟨h.1, by simpa only [sub_eq_add_neg, mul_add, mul_neg] using tr.add _ _ h.2.1 (tr.neg _ h.2.2)⟩

theorem ArithmeticSubmoduleMatrixCondition.submoduleEqTop (hf : ArithmeticSubmoduleMatrixCondition A f) (hg : ArithmeticSubmoduleMatrixCondition A g) : ArithmeticSubmoduleMatrixCondition A fun τ => max (f τ) (g τ) := (hf.starIdentity tr hg).imp fun n h =>
  ⟨h.1, by simpa only [mul_max_of_nonneg _ _ (Nat.cast_nonneg (α := ℝ) n)] using tr.max _ _ h.2.1 h.2.2⟩

theorem ArithmeticSubmoduleMatrixCondition.degreeOfLeN (hf : ArithmeticSubmoduleMatrixCondition A f) (hg : ArithmeticSubmoduleMatrixCondition A g) : ArithmeticSubmoduleMatrixCondition A fun τ => min (f τ) (g τ) := (hf.starIdentity tr hg).imp fun n h =>
  ⟨h.1, by simpa only [mul_min_of_nonneg _ _ (Nat.cast_nonneg (α := ℝ) n)] using tr.min _ _ h.2.1 h.2.2⟩

theorem ArithmeticSubmoduleMatrixCondition.natDegreeEqZeroLocus {ι : Type} [Finite ι] {f : ι → IsCompactContDiffCondition K → ℝ} (h : ∀ i, ArithmeticSubmoduleMatrixCondition A (f i)) : ArithmeticSubmoduleMatrixCondition A fun τ => ⨅ i, f i τ :=
  (ArithmeticSubmoduleMatrixCondition.all tr h).imp fun n h =>
    ⟨h.1, by simpa only [Real.mul_iInf_of_nonneg (Nat.cast_nonneg n)] using tr.inf _ _ h.2⟩

theorem ArithmeticSubmoduleMatrixCondition.totalDegreeEqAeval (hf : ArithmeticSubmoduleMatrixCondition A f) (q : ℚ) {c : ℝ} (e : c = q) : ArithmeticSubmoduleMatrixCondition A fun τ => c * f τ := by
  obtain ⟨n, h0, h⟩ := hf
  refine ⟨q.den * n, mul_ne_zero q.den_ne_zero h0, ?_⟩
  convert tr.int _ q.num h using 2
  rw [e, Rat.cast_def]
  push_cast
  field_simp

end

theorem algMonGt (mapMulMulNeZeroEq : SpecialisationHeights.ModelCondition) {S : DepTauCardDepData} {K : Type} [Field K] {A : Subfield K} {z : MatrixDimDimData K S} (ν : ℕ)
    (m : ℕ → ℕ) (hz : z.SubalgebraCondition A) : EvenEvenData A fun τ => (z.map τ.φ).maximalIdealIdentity τ.v ν m := by
  obtain ⟨m1, prodEqMul, maxLeMaxRightMap, modelInProof, sizeInProof, modelInProof_3, -⟩ := hz
  have al := mapMulMulNeZeroEq.alg K A
  have finsuppAntidiagIffDegree := mapMulMulNeZeroEq.mon K A
  have a0 : AlgImpl A fun _ => 0 := by simpa using al.nat 0
  have h1 (i t) : AlgImpl A fun τ => (z.map τ.φ).rangeEqTop ν i t := by
    rcases t with t | t | t
    · exact al.mul _ _ (al.sub _ _ (al.mul _ _ (al.atom _ (maxLeMaxRightMap _ _).1) (al.atom _ (maxLeMaxRightMap _ _).2))
        (al.mul _ _ (al.atom _ (maxLeMaxRightMap _ _).1) (al.atom _ (maxLeMaxRightMap _ _).2))) (al.atom _ (modelInProof _ _))
    · simp only [MatrixDimDimData.rangeEqTop, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
      split_ifs
      exacts [al.mul _ _ (al.atom _ (prodEqMul _ _)) (al.atom _ (sizeInProof _ _)), a0]
    · exact al.mul _ _ (al.atom _ m1) (al.atom _ (modelInProof_3 _ _))
  refine (mapMulMulNeZeroEq.trop K A).log _ (finsuppAntidiagIffDegree.max _ _ finsuppAntidiagIffDegree.one (finsuppAntidiagIffDegree.sup _ _ fun ⟨t, j⟩ => finsuppAntidiagIffDegree.mul _ _ (finsuppAntidiagIffDegree.atom _ (al.div _ _
    (al.det _ _ fun i l => ?_) (al.det _ _ fun i l => al.atom _ (modelInProof_3 _ _)))) ?_))
  · simp only [Matrix.updateRow_apply]
    split_ifs
    exacts [h1 _ _, al.atom _ (modelInProof_3 _ _)]
  · rcases t with t | t | t
    exacts [finsuppAntidiagIffDegree.inv _ (finsuppAntidiagIffDegree.pow _ _ (finsuppAntidiagIffDegree.atom _ (al.atom _ m1))), finsuppAntidiagIffDegree.inv _ (finsuppAntidiagIffDegree.atom _ (al.atom _ m1)), finsuppAntidiagIffDegree.zero]

theorem modelAlg (mapMulMulNeZeroEq : SpecialisationHeights.ModelCondition) (ce : SubfieldSubalgebraConditionCondition_2) (addBound_2 : SubfieldSubalgebraConditionCondition) : SubfieldSubalgebraConditionCondition_3 := by
  intro K _ A S z J ⟨m1, prodEqMul, maxLeMaxRightMap, modelInProof, sizeInProof, modelInProof_3, lieInProof_5, modelInProof_4⟩
  have al := mapMulMulNeZeroEq.alg K A
  have finsuppAntidiagIffDegree := mapMulMulNeZeroEq.mon K A
  have tr := mapMulMulNeZeroEq.trop K A
  have h1 := (addBound_2 K A).1
  have h2 (n) : ArithmeticSubmoduleMatrixCondition A fun τ => valuationEqOne_2 τ.v (z.map τ.φ).b (z.map τ.φ).u n := .subringLinearMap <|
    tr.log _ (finsuppAntidiagIffDegree.sup _ _ fun q => finsuppAntidiagIffDegree.sup _ _ fun σ => finsuppAntidiagIffDegree.atom _ (al.det _ _ fun i j => al.div _ _
      (al.sub _ _ (al.atom _ (prodEqMul _ _)) (al.atom _ (prodEqMul _ _))) (al.sub _ _ (al.atom _ (m1 _)) (al.atom _ (m1 _)))))
  have h3 (x) : ArithmeticSubmoduleMatrixCondition A fun τ => (z.map τ.φ).maxAevalIdentity J τ.v x := by
    obtain ⟨ν, κ⟩ := x
    obtain ⟨c1, c2⟩ := ce S K A (z.c ν) κ.ν (fun τ => wt τ.v (z.map τ.φ).b (z.map τ.φ).ξ) (modelInProof_4 ν)
      fun w j => h1 _ _ w _ _ m1 maxLeMaxRightMap j
    have c3Impl : ArithmeticSubmoduleMatrixCondition A fun τ => rankLeMinpoly τ.v ((z.map τ.φ).c ν).q :=
      .subringLinearMap (tr.max _ _ tr.zero (tr.neg _ (tr.log _ (finsuppAntidiagIffDegree.atom _ (al.atom _ (modelInProof_4 ν).1)))))
    have ofNatCond := c3Impl.totalDegreeEqAeval tr ((κ.2.2 : ℕ) / (J + 1)) (c := κ.α) (by simp [IntMetricSpaceMulActionDepClass.α])
    have ofNatCond_2 := c3Impl.totalDegreeEqAeval tr (3 * (((κ.2.2 : ℕ) / (J + 1)) ^ 2 * ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℚ))) (c := 3 * κ.z)
      (by simp [IntMetricSpaceMulActionDepClass.z, IntMetricSpaceMulActionDepClass.α])
    exact ((((((ArithmeticSubmoduleMatrixCondition.subringLinearMap c1).submoduleEqTop tr ((h2 1).intermediateFieldGt tr ofNatCond)).add tr (h2 _)).intermediateFieldGt tr (h2 1)).totalDegreeEqAeval tr (2 * S.g - 2)
      (by simp)).add tr ofNatCond_2).add tr ((ArithmeticSubmoduleMatrixCondition.subringLinearMap (tr.add _ _ c2 (algMonGt mapMulMulNeZeroEq κ.ν κ.m (modelInProof_4 ν)))).totalDegreeEqAeval tr S.A (by simp))
  have h4 : ArithmeticSubmoduleMatrixCondition A fun τ => (z.map τ.φ).minInProof_6 J τ.v := ((h2 _).totalDegreeEqAeval tr (2 * S.g - 2) (by simp)).degreeOfLeN tr (.natDegreeEqZeroLocus tr h3)
  exact ⟨h4, ((h4.totalDegreeEqAeval tr (S.m * (S.m - 1) / 2) (by simp)).add tr (.subringLinearMap
    (tr.log _ (mapMulMulNeZeroEq.mat K _ A _ (fun τ => z.V.map τ.φ) _ (fun i j => al.atom _ (modelInProof_3 i j)) (h1 _ _ _ _ _ m1 modelInProof)).1))).intermediateFieldGt tr
    (.subringLinearMap (tr.log _ (mapMulMulNeZeroEq.mat K _ A _ (fun τ => z.V₁.map τ.φ) _ (fun i j => al.atom _ (lieInProof_5 i j)) (h1 _ _ _ _ _ m1 sizeInProof)).1))⟩

theorem valuationBound_6 (ad : NormValuationMeanVData) (tendstoGtCoeff : SpecialisationHeights.ModelCondition) (sp : UnivFilterCondition.ModelCondition) (injectiveIdentity : ExtIsNonarchimedeanCondition) (addBound_2 : SubfieldSubalgebraConditionCondition_3) (ta : TangentImpl) (aMemIntermediateField : MatrixMvPolynomialMatrixZeroLocus)
    (arrGt : PushAckBoundCondition) : ValuationBoundUltrafilterCarrier := by
  intro I U K _ _ _ φ κ _ a hφ halg S F _ _ _ D J n' p A hD hn htan hmem ε hε
  obtain ⟨h0, n, n0, h⟩ := addBound_2 K A S D.ackBound J hmem
  have n1 : (0 : ℝ) < n := by positivity
  obtain ⟨C, Z, hZImpl, hC⟩ := tendstoGtCoeff.transfer I U K φ κ a hφ halg A _ h (fun L Ω _ _ _ t hB i => by
    have := hB.closed
    have matrixIdentity_5 := ad.mean L Ω t hB
    have siImpl {f} (h : ArithmeticSubmoduleMatrixCondition A f) : SubmoduleColIdentityCondition fun b : FieldPointAbsoluteValueStrictData L t => f ⟨Ω, i, avImpl b.1⟩ := by
      obtain ⟨n, n0, h⟩ := h
      have := (tendstoGtCoeff.meanInProof K L Ω t hB i).1 A _ h
      simpa [n0] using matrixIdentity_5.map₂ (fun a _ => (n : ℝ)⁻¹ * a) _ _ (by simp) this this
    obtain ⟨F', _, _, _, j, hl⟩ := (sp.extend K F).1 Ω i
    obtain ⟨X, hX⟩ := sp.frames _ _ K F Ω _ _ _ hl D.X
    obtain ⟨σ, hσ⟩ := sp.maximalIdealEqLog _ _ K F Ω _ _ _ hl
    obtain ⟨x, ⟨h1, h2⟩, h3⟩ := ((arrGt _ _ K F Ω _ _ _ hl D.X X σ hX hσ S D rfl hD).and
      ((ta K S.s S.r n' p D.b D.u).2 _ Ω _ _ hl.const)).exists
    have h4 := aMemIntermediateField S Ω F' _ h1 L t J n' p hB hn (h3.mpr htan)
    rw [h2] at h4
    exact (mul_nonneg n1.le (h4 (siImpl h0))).trans_eq (matrixIdentity_5.vInProof.smul n _ (siImpl ⟨n, n0, h⟩)).symm) (n * ε) (by positivity)
  refine ⟨C / n, Z, hZImpl, hC.mono fun i hi E _ _ _ T hT => ?_⟩
  obtain ⟨h1, h2⟩ := hi E T hT
  have h3 : submonoidAbsoluteValue T fun v => (D.ackBound.map (φ i)).minIntegralIdentity J v := h1.subset fun v hvImpl => mul_ne_zero n1.ne' hvImpl
  refine ⟨h3, le_of_mul_le_mul_left (le_of_eq_of_le ?_ (h2.trans_eq ((injectiveIdentity E T).2.2.1 _ n h3).2)) n1⟩
  field_simp

end Arithmetic.Parshin.DataImpl.SubringOrderExponentTestData
