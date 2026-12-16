import P.ArithmeticMiyaokaYau.FrameNormalForms.FactorialBoundPos
import P.ArithmeticMiyaokaYau.FrameNormalForms.ManySubmatrixManyFin
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis
import P.CurvesOverFunctionFields.LocalNodalReduction.RedHa

noncomputable section

namespace Arithmetic.Parshin.SlopeInequality.MatrixAddRightEmbeddingData

open Module FunctionFieldCurves SpecialisationHeights UnivFilterCondition DataImpl DynamicalSetting Filter

variable {g s M N : ℕ}

theorem MatrixInProof.logGtComapDistinct (mapMulMulNeZeroEq : SpecialisationHeights.ModelCondition) (addBound_2 : SubfieldSubalgebraConditionCondition) {K : Type} [Field K] (z : MatrixInProof K g s M) :
    EvenEvenData ⊤ (fun τ => (z.map τ.φ).logInProof_16 τ.v) ∧ EvenEvenData ⊤ (fun τ => (z.map τ.φ).logSubmatrixDet τ.v) ∧
      EvenEvenData ⊤ fun τ => (z.map τ.φ).comapDistinct τ.v := by
  have al := mapMulMulNeZeroEq.alg K ⊤
  have finsuppAntidiagIffDegree := mapMulMulNeZeroEq.mon K ⊤
  have tr := mapMulMulNeZeroEq.trop K ⊤
  have hw (w) := (addBound_2 K ⊤).1 s M w z.b z.ξ (fun _ => trivial) fun _ => trivial
  have hc {r : ℕ} (A A' : Matrix (Fin r) (Fin M) K) (x j) : AlgImpl ⊤ fun τ => fderivEqZero (A.map τ.φ) (A'.map τ.φ) x j :=
    al.det _ _ (UpdateColSelfUpdateColNeTheory.algGtUpdateCol_2 _ _ _ (fun _ _ => al.atom _ trivial) fun _ => al.atom _ trivial)
  have hu {r : ℕ} (A : Matrix (Fin r) (Fin M) K) (w x) :
      ProjectiveVarietiesCondition ⊤ fun τ => detNeAlgebraMap τ.v (A.map τ.φ) (wt τ.v (z.map τ.φ).b (z.map τ.φ).ξ w) x :=
    finsuppAntidiagIffDegree.inv _ (finsuppAntidiagIffDegree.sup _ _ fun j => finsuppAntidiagIffDegree.mul _ _ (finsuppAntidiagIffDegree.atom _ (hc A A x j)) (hw w j))
  exact ⟨tr.neg _ (tr.log _ (mapMulMulNeZeroEq.mat K _ ⊤ _ (fun τ => z.V₁.map τ.φ) _ (fun _ _ => al.atom _ trivial) (hw 1)).1),
    tr.neg _ (tr.log _ (mapMulMulNeZeroEq.mat K _ ⊤ _ (fun τ => z.V₂.map τ.φ) _ (fun _ _ => al.atom _ trivial) (hw 2)).1),
    tr.max _ _ tr.zero (tr.neg _ (tr.log _ (finsuppAntidiagIffDegree.sup _ _ fun a => finsuppAntidiagIffDegree.mul _ _
      (mapMulMulNeZeroEq.mat K _ ⊤ _ (fun τ => (z.map τ.φ).row.submatrix a id) _ (fun _ _ => al.mul _ _ (al.sub _ _
        (al.mul _ _ (hc _ _ _ _) (hc _ _ _ _)) (al.mul _ _ (hc _ _ _ _) (hc _ _ _ _))) (hc _ _ _ _)) (hw 32)).1
      (finsuppAntidiagIffDegree.prod _ _ _ fun _ _ => finsuppAntidiagIffDegree.mul _ _ (finsuppAntidiagIffDegree.mul _ _ (hu _ _ _) (hu _ _ _)) (hu _ _ _)))))⟩

section Base

variable (k : SchemeBranchSmoothCurveIntegralData) (branchInProof_27 : GenusConditionMatrixCondition) (mapMulMulNeZeroEq : SpecialisationHeights.ModelCondition) (sp : UnivFilterCondition.ModelCondition) (re : RegularImpl) (evalIdentity_4 : PointsImpl) (ixImpl : CardCarrier)
  {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] {t : Ω} (hB : ElimInrCondition L t)
  {D : FramePlaceDimDimData Ω F g s M} (h : D.InjOnSubmoduleCondition N)
include k branchInProof_27 mapMulMulNeZeroEq sp re evalIdentity_4 ixImpl hB h

theorem indexDistinct_2 (β : FieldPointAbsoluteValueStrictData L t) : D.matrixEqAeval.comapDistinct (avImpl β.1) ≤ delta L D.X β.1 := by
  have hg : 2 ≤ genusImpl Ω F := h.genusImpl ▸ h.two
  obtain ⟨C, hC⟩ := k.family L Ω F t hB D.X
  refine max_le (Real.sInf_nonneg ?_) (le_of_forall_pos_le_add fun η hη => ?_)
  · rintro _ ⟨S, M', hm, -, rfl⟩
    exact div_nonneg (Finset.sum_nonneg fun γ hγ =>
      ((k.model.coord L Ω F t hB D.X β S M' hm.pre γ).2.2.2 hγ).1.le) zero_le_two
  have := hB.char
  have hu : avImpl β.1 (N.factorial : Ω) = 1 := by
    have := β.2.1 (N.factorial : L) (Nat.cast_ne_zero.mpr N.factorial_ne_zero)
    rw [map_natCast] at this
    simp [arithmeticGt_7, this]
  have finrankEqProd {w r : ℕ} (h0 : 0 < w) (h1 : w ≤ 32) (f : Fin r → F) (hf : ∀ i, f i ∈ D.X.R w 0) (a : Fin r → Ω) :
      idealEqLog (avImpl β.1) (valuationBound_9 D.Q f) (wt (avImpl β.1) D.matrixEqAeval.b D.matrixEqAeval.ξ w) a = sSupInProof D.X w β.1 (∑ i, a i • f i) :=
    (((evalIdentity_4 Ω F D.X s D.b h.branch N w M D.Q r f h0 (h.valuationBound_2.mono h1) h.normLePow hf).2.2 (avImpl β.1)).2 (isNonarchimedeanInProof _) hu a).symm.trans
      (branchInProof_27 L Ω F t hB D.X β hg s D.b h.branch w h0 _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf i)))
  obtain ⟨r, e, he, hon⟩ := (k.toLexInProof_2 L Ω F t hB hg C 32 (by omega)).1.1 β
  obtain rfl : r = dim g 32 := by
    rw [← PeriodPairMatrixPrimData.finrankIdentity_3 hon he, ← h.genusImpl, hC]
    exact (sp.dim Ω F D.X 32 hg).2.2 (by omega)
  obtain ⟨γ, h0, h1, h2⟩ := ixImpl L Ω F t hB hg C β _ e η hη he hon
  rw [MvPolynomialDenCondition.ν] at hon
  rw [hC] at he hon h1 h2
  have hmem (i) : e i ∈ D.X.R (32 : ℕ) 0 := he.le (Submodule.subset_span ⟨i, rfl⟩)
  have h3 : submatrixDet (avImpl β.1) (valuationBound_9 D.Q e) (wt (avImpl β.1) D.matrixEqAeval.b D.matrixEqAeval.ξ 32) = 1 := by
    refine ((mapMulMulNeZeroEq.polynomialMvPolynomial_2 Ω _ _ (avImpl β.1) _ _ (isNonarchimedeanInProof _) fun j =>
      (h.cDistinct_9 _ evalIdentity_4 (by omega) le_rfl j).imp fun _ h => h.2).2 fun a => ?_).1
    rw [finrankEqProd (by omega) le_rfl e hmem]
    exact (congrArg _ (hon a)).trans (by rw [Finset.sup_univ_eq_ciSup, NNReal.coe_iSup]; rfl)
  have h4 := h.evalIffLeOne (avImpl β.1) k.aevalEqAlgebraMap re evalIdentity_4 mapMulMulNeZeroEq.mvPolynomialIffEval (isNonarchimedeanInProof _) (fun i => ∑ j, γ i j • e j) fun i => by
    obtain ⟨n, c, q, h5, h6Impl⟩ := h2 i
    refine ⟨n, c, q, fun l => ⟨?_, (h5 l).2⟩, h6Impl⟩
    obtain ⟨_, ⟨a, ha, a', ha', rfl⟩, c, hc, e⟩ := (h5 l).1
    obtain ⟨a, rfl⟩ := sumIdentity_405 h.p ha.1
    obtain ⟨a', rfl⟩ := sumIdentity_405 h.p ha'.1
    obtain ⟨c, rfl⟩ := sumIdentity_405 h.q hc.1
    exact ⟨a, a', c, (finrankEqProd (by omega) (by omega) _ (BijectiveOfRealCondition.zModIff h.p) a).trans_le ha.2,
      (finrankEqProd (by omega) (by omega) _ (BijectiveOfRealCondition.zModIff h.p) a').trans_le ha'.2,
      (finrankEqProd (by omega) (by omega) _ (BijectiveOfRealCondition.zModIff h.q) c).trans_le hc.2, e⟩
  rw [((evalIdentity_4 Ω F D.X s D.b h.branch N 32 M D.Q _ e (by omega) h.valuationBound_2 h.normLePow hmem).2.1 _ γ).1,
    ((mapMulMulNeZeroEq.mvPolynomialIffEval Ω _ _ (valuationBound_9 D.Q e)).2 (avImpl β.1) _ fun j => (h.valuePos_27 _ evalIdentity_4 (by omega) le_rfl j).le).1, h3, mul_one] at h4
  exact (neg_le_neg (Real.log_le_log ((avImpl β.1).pos h0) h4)).trans h1

theorem aMemIntermediateField (no : GenusConditionCondition) (existsAnalyticAtMulPos : ElimConditionValuationCondition) (xiImpl : GenusCondition_3) (hs : SubmoduleColIdentityCondition fun β : FieldPointAbsoluteValueStrictData L t => D.matrixEqAeval.comapDistinct (avImpl β.1)) :
    0 ≤ (4 - 5 * g : ℤ) * eNNRealLeBall (fun β : FieldPointAbsoluteValueStrictData L t => D.matrixEqAeval.logInProof_16 (avImpl β.1)) +
      (g : ℤ) * eNNRealLeBall (fun β : FieldPointAbsoluteValueStrictData L t => D.matrixEqAeval.logSubmatrixDet (avImpl β.1)) +
      (0 : ℤ) * eNNRealLeBall (fun β : FieldPointAbsoluteValueStrictData L t => D.matrixEqAeval.comapDistinct (avImpl β.1)) ∧
    0 ≤ (-(2 * g + 1) : ℤ) * eNNRealLeBall (fun β : FieldPointAbsoluteValueStrictData L t => D.matrixEqAeval.logInProof_16 (avImpl β.1)) +
      (2 * g + 1 : ℤ) * eNNRealLeBall (fun β : FieldPointAbsoluteValueStrictData L t => D.matrixEqAeval.logSubmatrixDet (avImpl β.1)) +
      (1 - g : ℤ) * eNNRealLeBall (fun β : FieldPointAbsoluteValueStrictData L t => D.matrixEqAeval.comapDistinct (avImpl β.1)) := by
  have hg : 2 ≤ genusImpl Ω F := h.genusImpl ▸ h.two
  obtain ⟨C, hC⟩ := k.family L Ω F t hB D.X
  have matrixIdentity_5 := k.spanRange_3.mean L Ω t hB
  have neg (ψ : FieldPointAbsoluteValueStrictData L t → ℝ) (hψ : SubmoduleColIdentityCondition ψ) : eNNRealLeBall (fun β => -ψ β) = -eNNRealLeBall ψ :=
    show eNNRealLeBall (-ψ) = _ by simpa using matrixIdentity_5.vInProof.smul (-1) ψ hψ
  obtain ⟨n1, n2Impl, -⟩ := no L Ω F t hB hg C
  obtain ⟨m1, -, prodEqMul⟩ := k.heightInProof_2 L Ω F t hB hg C
  obtain ⟨v1, v2⟩ := existsAnalyticAtMulPos L Ω F t hB hg C s N 1 M _ D.b D.Q D.f₁ (hC ▸ h.branch) one_pos (hC ▸ h.valuationBound_2.mono (by omega))
    (hC ▸ h.normLePow) (hC ▸ h.one) n1 _ fun _ => rfl
  obtain ⟨w1Impl, w2Impl⟩ := existsAnalyticAtMulPos L Ω F t hB hg C s N 2 M _ D.b D.Q D.f₂ (hC ▸ h.branch) two_pos (hC ▸ h.valuationBound_2.mono (by omega))
    (hC ▸ h.normLePow) (hC ▸ h.distBound_4) (k.toLexInProof_2 L Ω F t hB hg C 2 le_rfl).1 _ fun _ => rfl
  have e1 : eNNRealLeBall (fun β : FieldPointAbsoluteValueStrictData L t => D.matrixEqAeval.logInProof_16 (avImpl β.1)) = C.la := by
    have := neg _ v1
    rw [v2, neg_neg, Nat.cast_one, n2Impl, hC] at this
    exact this
  have e2 : eNNRealLeBall (fun β : FieldPointAbsoluteValueStrictData L t => D.matrixEqAeval.logSubmatrixDet (avImpl β.1)) = C.la + C.isNonarchimedeanFactorial := by
    have := neg _ w1Impl
    rw [w2Impl, neg_neg, Nat.cast_ofNat, prodEqMul 2 le_rfl, hC] at this
    exact this.trans (by push_cast; ring)
  have e3Impl : eNNRealLeBall (fun β : FieldPointAbsoluteValueStrictData L t => D.matrixEqAeval.comapDistinct (avImpl β.1)) ≤ C.existsFderivContDiff := by
    have s1 : SubmoduleColIdentityCondition fun β : FieldPointAbsoluteValueStrictData L t => -D.matrixEqAeval.comapDistinct (avImpl β.1) := matrixIdentity_5.map₂ (fun a _ => -a) _ _ (by simp) hs hs
    have := matrixIdentity_5.vInProof.nonneg _ (matrixIdentity_5.map₂ (fun a b => a + b) _ _ (by simp) m1 s1) fun β => by
      have := indexDistinct_2 k branchInProof_27 mapMulMulNeZeroEq sp re evalIdentity_4 ixImpl hB h β
      rw [← hC] at this
      exact sub_nonneg.mpr this
    have h2 := matrixIdentity_5.vInProof.add _ _ m1 s1
    rw [neg _ hs] at h2
    exact sub_nonneg.mp (this.trans_eq h2)
  have x := xiImpl L Ω F t hB hg C
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast h.two
  have hk : C.existsFderivContDiff = 12 * C.la - C.isNonarchimedeanFactorial := by rw [MvPolynomialDenCondition.isNonarchimedeanFactorial]; ring
  simp only [h.genusImpl] at x
  rw [hk] at e3Impl
  rw [e1, e2]
  push_cast
  exact ⟨by linarith, by nlinarith⟩

end Base

theorem yLeComapDistinct (cl : CardInjectiveSupportMonomialPrimes) (re : RegularImpl) (evalIdentity_4 : PointsImpl) (toPArithmeticAction : TruncCarrier) (inrLeValuation : AbsoluteValuePlaceCondition) (sp : UnivFilterCondition.ModelCondition) (valuationSubringInProof_3 : FrameGenusCondition)
    {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K] {D : FramePlaceDimDimData AlgebraicClosureCarrier K g s M} (h : D.InjOnSubmoduleCondition N)
    (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (hvImpl : IsNonarchimedean v) {y : ℝ} (hy : ValFrameCondition g v D.X D.b N y) : y ≤ D.matrixEqAeval.comapDistinct v := by
  have pt {w r : ℕ} (h0 : 0 < w) (h1 : w ≤ 32) {f : Fin r → K} (hf : BijectiveOfRealCondition D.X w f) (x : AtTopCondition_4 r M) : ∃ c,
      detNeAlgebraMap v (valuationBound_9 D.Q f) (wt v D.matrixEqAeval.b D.matrixEqAeval.ξ w) x = v c ∧ ∑ i, (c • countableLeIntermediateField (valuationBound_9 D.Q f) x) i • f i ∈ D.X.R w 0 ∧
        ConeFintypeDecEqLabelData.Pt v D.X D.b N w (∑ i, (c • countableLeIntermediateField (valuationBound_9 D.Q f) x) i • f i) := by
    obtain ⟨c, c1, c2⟩ := aMemSubfield v (valuationBound_9 D.Q f) (h.cDistinct_9 v evalIdentity_4 h0 h1) x
    refine ⟨c, c1, addMemIcc hf _, fun Q hQ => ?_⟩
    by_cases hb : Q.val D.X.x ∈ Set.range D.b
    · obtain ⟨l, hl⟩ := hb
      have : ⨅ l, v (Q.val D.X.x - D.b l) = 0 := le_antisymm
        ((ciInf_le (Set.finite_range _).bddBelow l).trans (by simp [hl])) (Real.iInf_nonneg fun _ => v.nonneg _)
      simp [this, h0.ne']
    · obtain ⟨j, rfl⟩ : Q ∈ Set.range D.Q := h.normLePow ▸ ⟨hQ.1, hb, hQ.2⟩
      rw [(h.valuationBoundGt_3 cl re hf _ j).1.2]
      exact c2 j
  choose c c1 c2 using pt (by omega) (by omega) h.p
  choose c' c3Impl ofNatCond using pt (by omega) (by omega) h.q
  have h1 : D.matrixEqAeval.factorialBound v ≤ (Real.exp y)⁻¹ := by
    refine Real.iSup_le (fun a => ?_) (by positivity)
    have h2 := hy (fun i => (_, _, _)) fun i => ⟨c2 (a i).1, c2 (a i).2.1, ofNatCond (a i).2.2⟩
    have h3 : (valuationBound_9 D.Q fun i => D.pderivDivisibility (c (a i).1 • countableLeIntermediateField D.matrixEqAeval.B (a i).1) (c (a i).2.1 • countableLeIntermediateField D.matrixEqAeval.B (a i).2.1)
        (c' (a i).2.2 • countableLeIntermediateField D.matrixEqAeval.C (a i).2.2)) =
        Matrix.diagonal (fun i => c (a i).1 * c (a i).2.1 * c' (a i).2.2) * D.matrixEqAeval.row.submatrix a id := by
      ext i j
      rw [Matrix.diagonal_mul, valuationBound_9, Matrix.of_apply, FramePlaceDimDimData.pderivDivisibilityIdentity_4]
      exact ((h.genRow cl re (a i) j).smul cl _).2
    have h4 := inrLeValuation AlgebraicClosureCarrier K D.X s D.b h.branch N 32 M D.Q _ _ (by omega) h.valuationBound_2 h.normLePow (fun i => h.pderivDivisibilityMembership re
      (c (a i).1 • countableLeIntermediateField D.matrixEqAeval.B (a i).1) (c (a i).2.1 • countableLeIntermediateField D.matrixEqAeval.B (a i).2.1) (c' (a i).2.2 • countableLeIntermediateField D.matrixEqAeval.C (a i).2.2)) v
    rw [h3] at h4
    replace h4 := h4.trans (((toPArithmeticAction AlgebraicClosureCarrier _ _ _).2 v _ fun j => (h.valuePos_27 v evalIdentity_4 (by omega) le_rfl j).le).1 _)
    rw [← one_div, le_div_iff₀' (Real.exp_pos y)]
    refine le_of_eq_of_le (congrArg _ (Eq.trans ?_ h4.symm)) h2
    rw [Matrix.det_diagonal, map_prod, mul_comm]
    refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
    rw [map_mul, map_mul, ← c1, ← c1, ← c3Impl]
    rfl
  have h5 := Real.log_le_log (h.factorialBoundPos v cl re evalIdentity_4 toPArithmeticAction sp valuationSubringInProof_3 hvImpl) h1
  rw [Real.log_inv, Real.log_exp] at h5
  exact le_max_of_le_right (by linarith)

end Arithmetic.Parshin.SlopeInequality.MatrixAddRightEmbeddingData
