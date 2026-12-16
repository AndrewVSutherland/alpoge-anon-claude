import P.ArithmeticMiyaokaYau.BranchFrames.Tangent2
import P.ArithmeticMiyaokaYau.BranchFrames.AuxNatCast

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

theorem genusLow : DualConditionTangentCondition := by
  intro sp I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hl X₀ X σ hX hσ S D hFactorialIdentity hD
  subst hFactorialIdentity
  have hg : 2 ≤ genusImpl k₀ F₀ := hD.genusImpl ▸ hD.low.1
  have arrGt := sp.formsImpl I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ
  have hc (ν : Fin S.g) : ∀ᶠ i in U, (D.push (X i) (φ i) (Φ i) (σ i)).oneLeValuation ν = (D.oneLeValuation ν).map (φ i) := by
    filter_upwards [valuationBoundIdentity_13 hσ D.Q (D.G ν 2), valuationBoundIdentity_13 hσ D.Q (D.G ν S.n₀), valuationBoundIdentity_13 hσ D.Q fun j => D.X.D (D.G ν S.n₀ j),
      valuationBoundIdentity_13 hσ D.Q (D.G ν S.n₁), valuationBoundIdentity_13 hσ D.Q (D.G ν (2 * S.n₀ + S.n₁ - 1)),
      valuationBoundIdentity_13 hσ D.Q (D.G ν (2 * S.n₀ + S.n₁ + 1)), hX,
      eventually_all.mpr fun j => sp.deriv I U k₀ F₀ k F φ Φ hl D.X (fun i => (X i).D) (D.G ν S.n₀ j),
      eventually_all.mpr fun a => eventually_all.mpr fun j => sp.mvPolynomialLeCard I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ S.s D.b
        (D.u a) hD.branch _ (BijectiveOfRealCondition.zModIff ((hD.cell ν).2.2 2 (wBound _ _).1) j)] with i h1 h2 h3 h4 h5 h6Impl h7 h8Impl h9Impl
    simp only [← h7, (X i).hD, mul_one] at h8Impl
    simp only [BaseRedAlgebraMapOnFunData.oneLeValuation, BaseRedAlgebraMapOnFunData.push, MatrixDimDimData.map, h1, h2, h4, h5, h6Impl, h8Impl, h3, h9Impl]
    rfl
  filter_upwards [eventually_all.mpr hc, valuationBoundIdentity_13 hσ D.Q' D.f, valuationBoundIdentity_13 hσ D.Q₁ D.f₁, filterUpwardsEventuallyAllGt hσ hX D.Q, filterUpwardsEventuallyAllGt hσ hX D.Q',
    filterUpwardsEventuallyAllGt hσ hX D.Q₁, (sp.canon I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ).2.2,
    (sp.leadingInProof_3 I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ S.s D.b).1, rangeIdentity_33 sp hl hσ hX hD.normLePow.1,
    rangeIdentity_33 sp hl hσ hX hD.normLePow.2.1, rangeIdentity_33 sp hl hσ hX hD.normLePow.2.2, totalDegreeBound_4 sp hl hX,
    eventually_all.mpr fun ν => hl.const.lamNeZero (hD.cell ν).1,
    eventually_all.mpr fun ν => (hl.const.lamNeZero (hD.cell ν).2.1).and
      (hl.const.det ((D.oneLeValuation ν).E.submatrix id S.σ)),
    eventually_all.mpr fun ν => (eventually_all_finset _).mpr fun w hw => (arrGt w).2 hg
      (by have := addBound_45 hD.low.2.1 hD.low.2.2.1 hw; omega) _ _ ((hD.cell ν).2.2 w hw),
    (arrGt S.m).2 hg (by have := hD.low; omega) _ _ hD.basis.1, (arrGt 1).2 hg one_pos _ _ hD.basis.2, hl.const.one,
    hl.const.aevalIff] with i h1 h2 h3 h4 h5 h6Impl h7 h8Impl h9Impl h10Impl h11Impl h12 h13 depCondition_6 depInProof_131 expInProof_148 depInProof_132 memComplSingletonIff_4 memComplSingletonIff_6
  have hn : (D.push (X i) (φ i) (Φ i) (σ i)).ackBound = D.ackBound.map (φ i) := by
    simp only [BaseRedAlgebraMapOnFunData.ackBound, PowBoundAddBoundLamSqLeData.map, funext h1]
    simp only [BaseRedAlgebraMapOnFunData.push, h2, h3, h4, h5, h6Impl]
  refine ⟨⟨hD.low, h7.trans hD.genusImpl, h8Impl.mpr hD.branch, ⟨h9Impl, h10Impl, h11Impl⟩, ?_, fun ν => ⟨h13 ν, ?_, depInProof_131 ν⟩, ⟨expInProof_148, depInProof_132⟩,
    ?_⟩, hn⟩
  · have := hD.valuationBound_2
    simp only [AtTopMeasureCondition, ← h12] at this
    exact this
  · rw [h1 ν]
    exact fun h => (depCondition_6 ν).1 ((depCondition_6 ν).2.trans h)
  · rw [hn]
    exact ⟨(congrArg (·.map (φ i)) hD.unit.1).trans (Matrix.map_one _ memComplSingletonIff_6 memComplSingletonIff_4),
      (congrArg (·.map (φ i)) hD.unit.2).trans (Matrix.map_one _ memComplSingletonIff_6 memComplSingletonIff_4)⟩

end Arithmetic.Parshin.DataImpl
