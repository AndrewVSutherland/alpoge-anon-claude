import P.ArithmeticMiyaokaYau.BranchFrames.Done
import P.ArithmeticMiyaokaYau.BranchFrames.BasCell
import P.ArithmeticMiyaokaYau.BranchFrames.MulIdentityBranch
import P.ArithmeticMiyaokaYau.BranchFrames.ArithmeticSubmoduleMatrixConditionAll
import P.ArithmeticMiyaokaYau.BranchFrames.AMemIntermediateField
import P.ArithmeticMiyaokaYau.BranchFrames.LogHeightLeFinrank
import P.ArithmeticMiyaokaYau.BranchFrames.FieldRangeDim2

noncomputable section

namespace Arithmetic.Parshin.DataImpl.SubringOrderExponentTestData

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

theorem oddBound (hN : OddGenusCondition) (g : ℕ) :
    ∃ n₀ n₁ : ℕ, 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧ ∃ A : ℕ, GenusDimCondition g n₀ n₁ A := by
  obtain ⟨n₀, n₁, h0, h1, h2, A, hA⟩ := hN g
  refine ⟨n₀, n₁, h0, h1, h2, ⌈A⌉₊, ?_⟩
  intro L Ω F _ _ _ _ _ _ t ht X β hg2 s b hb hg r J κ u ξ G q δ θ hδ hθ hξ hc hc' ε hε
  obtain ⟨S, M, P, w, h3, h3Impl, h4⟩ := hA L Ω F t ht X β hg2 s b hb hg r κ.ν κ.m u ξ G q κ.α δ θ κ.dimBound_7 κ.matrixPos_2
    κ.valueNonneg_90 κ.oneBound_32 hδ hθ hξ hc hc' ε hε
  refine ⟨S, M, P, w, h3, h3Impl, h4.trans ?_⟩
  rw [IntMetricSpaceMulActionDepClass.z]
  have : A * δ ≤ (⌈A⌉₊ : ℝ) * δ := mul_le_mul_of_nonneg_right (Nat.le_ceil A) hδ
  linarith

theorem detNeZMod (hN : OddGenusCondition) (hL : GenElimCondition) (hS : GenusBoxCondition) (hF : SubmoduleSubgroupEquivCondition) : OddMvPolynomialCondition_2 := by
  intro g n hg
  obtain ⟨n₀, n₁, h0, h1, h2, A', hA'⟩ := oddBound hN g
  obtain ⟨N, A₀, hA₀, hSt⟩ := hS g n n₀ n₁ hg h0 h1
  have onePointData := fun (J m s n' : ℕ) (p : Fin n' → MvPolynomial (Fin s) ℤ) (ε : ℝ) (hm : 2 ≤ m) (hε : 0 < ε) =>
    hF g n n₀ n₁ A' N ((N + 1) ^ 2) J m s n' A₀ ε p hA₀ hA' hm hε
  refine ⟨n₀, n₁, N, A₀, h0, h1, h2,
    fun J m s n' p ε => if h : 2 ≤ m ∧ 0 < ε then Classical.choose (onePointData J m s n' p ε h.1 h.2) else 0, ?_⟩
  intro F K _ _ _ _ _ _ C hToNatIdentity
  obtain ⟨L, X, s, b, e, hX, hValuationIdentity_2⟩ := hSt F K C hToNatIdentity
  have sinInProof_4 : AtTopMeasureCondition X s 1 ((N + 1) ^ 2) := (addGePow hX.card 1).2 _ le_rfl
  obtain ⟨f, hf⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch sinInProof_4).1 hToNatIdentity hg
  obtain ⟨Z, V, hV⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch sinInProof_4).2 f hf
  refine ⟨X, s, b, e, V, hValuationIdentity_2, ⟨f, Z, hf.1, hf.2, fun E _ _ _ T hZImpl => (hV.2 E T hZImpl).2.ge⟩, ?_⟩
  intro J m hm r n' p u hu ε hε
  have key := Classical.choose_spec (onePointData J m s n' p ε hm hε) F K C L X b e r u f Z V hX le_rfl hV hValuationIdentity_2.height hu
  beta_reduce
  rw [dif_pos ⟨hm, hε⟩]
  exact key

theorem done (k : SchemeBranchSmoothCurveIntegralData) (n : GenusConditionCondition) (v : Val.ModelCondition) (p : PluricanonicalDegree.NumberFieldPlaceCondition) (t : SpecialisationHeights.ModelCondition) (s : UnivFilterCondition.ModelCondition)
    (l : GenusConditionCondition_5) (f : GenusConditionDerivationCondition_2) : OddMvPolynomialCondition_2 :=
  have re := hcardHunit k.aevalEqAlgebraMap v.cardIffValuationIdentity
  have evalIdentity_4 := idealBoundTwo k.aevalEqAlgebraMap v.valuationInProof_4 re (powBoundEvalDistinct k.aevalEqAlgebraMap v re) (twoFin k.aevalEqAlgebraMap v v.valuationInProof_7 (evalIdentityValuation v.poly) re)
  have en := finParam k.aevalEqAlgebraMap v.cardIffValuationIdentity
  have no := hruleMatrix t.mvPolynomialIffEval evalIdentity_4
  have ce := mulIdentityBranch l.1 t evalIdentity_4 (genGenBound k.aevalEqAlgebraMap t re)
  have polynomialMvPolynomial := basCell k.aevalEqAlgebraMap re
  have addBound_2 := algMon t (algMon_2 t)
  have ta := tangentInProof_2 t.mvPolynomialIffEval
  have injectiveIdentity := disjointUnionUnion v.valuationInProof_4 p
  have inrLeValuation := powNonnegIInfNonneg k.aevalEqAlgebraMap v.cardIffValuationIdentity t.mvPolynomialIffEval
  have finsuppAntidiagIffDegree := matrixIdentityStarIdentity t.mvPolynomialIffEval (schemeSettingToFinset k.aevalEqAlgebraMap v.cardIffValuationIdentity re) (charZeroAlgebraRat k.aevalEqAlgebraMap v v.valuationInProof_7 re)
  have totalDegreeIffEval := dimRange s
  detNeZMod l.2.2.2 (arithmeticInProof_12 t s en addBound_2 inrLeValuation)
    (genusZeroLe p t s (keyDim s (algebraMapAdjoin k.aevalEqAlgebraMap k.heightInProof) finsuppAntidiagIffDegree) totalDegreeIffEval (leSelfPowNatAbs s finsuppAntidiagIffDegree totalDegreeIffEval) (famCondition t s evalIdentity_4 en addBound_2 totalDegreeIffEval))
    (finish p s ta (genusLow s) (valuationBound_6 k.spanRange_3 t s injectiveIdentity (modelAlg t (algMon_2 t) addBound_2) ta
      (aMemIntermediateField k n l.1 l.2.2.1 f ce polynomialMvPolynomial ta (charAlg_2 k.aevalEqAlgebraMap) (evalIdentityMatrixIdentity k.spanRange_3 l.2.1 t evalIdentity_4)) (genusLow s)) (submoduleSpanInProof p injectiveIdentity)
      (logHeightLeFinrank_3 t.mvPolynomialIffEval evalIdentity_4 no ce polynomialMvPolynomial injectiveIdentity inrLeValuation) (ultrafilterEventuallyExistsIff k.aevalEqAlgebraMap s finsuppAntidiagIffDegree) (coneExacts s en no) (mulIdentityEvalIdentity l.1 s evalIdentity_4 en no))

end Arithmetic.Parshin.DataImpl.SubringOrderExponentTestData
