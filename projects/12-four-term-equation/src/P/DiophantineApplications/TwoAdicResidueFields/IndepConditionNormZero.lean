import P.DiophantineApplications.TwoAdicOcticApproximation.ChoiceOne
import P.DiophantineApplications.TwoAdicResidueFields.Term
import P.DiophantineApplications.TwoAdicResidueFields.MulLeOfLeOneRightLastc
import P.DiophantineApplications.TwoAdicResidueFields.Term5

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers.elimInProof_16 Arithmetic.TwoAdicEighthPowers.StdElimCondition Arithmetic.TwoAdicEighthPowers.SupportMonomialCondition_2 Arithmetic.TwoAdicEighthPowers.AlgEtaleCoordinatesCondition Arithmetic.TwoAdicEighthPowers.ArithmeticBoundConditionCondition

theorem indepConditionNormZero : ForAllDataIndepConditionCondition := by
  intro K F _ _ _ _ _ _ D a la h2
  show SubringOrderExponentTestData D → IndepCondition D a la → SubReadSurjReadData D a la
  intro hW hs G μ κ π y0Impl y1Impl hG hμ hμ1 hsi hAlgebraMapNeMapPow hκ hy0 hy1 hslImpl
  have hπ : π ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hκ
    nlinarith [norm_nonneg (2 * κ), sq_nonneg μ]
  have hD : D (a 1) ≠ 0 := by
    have := hs.bindEqAdd.atTopAlgebraMap 1 3 (by decide)
    intro h; apply this
    rw [coordinateWronskian, hs.one, Derivation.map_one_eq_zero, h]; ring
  have ht0Impl : a 1 ≠ 0 := hs.bindEqAdd.ne 1
  let Y : (F → F) → F := fun δ => (algebraMap K F κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 3 / algebraMap K F la - y0Impl) / algebraMap K F π
  let Y' : (F → F) → F := fun δ =>
    (-(algebraMap K F κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1) / (a 1 * algebraMap K F la) - y1Impl) / algebraMap K F π
  let base : Set F := {1, a 1, y0Impl, y1Impl} ∪ Set.range a ∪ Set.range (fun ijImpl : Fin 4 × Fin 4 => natDegreeEqEval D a la ijImpl.1 ijImpl.2) ∪
    Prod.snd '' G
  let algebraMapIff : (F → F) → Set F := fun δ => {a 1, (a 1)⁻¹, algebraMap K F (8 * κ / π), Y δ, Y' δ, Y δ / 1 ^ 3,
    Y' δ / 1 ^ 3, Y δ / a 1 ^ 3, Y' δ / a 1 ^ 3} ∪ Set.range a ∪
    Set.range (fun ijImpl : Fin 4 × Fin 4 => natDegreeEqEval D a la ijImpl.1 ijImpl.2) ∪ Prod.snd '' G ∪ (fun s : ℕ × F => s.2 / a 1 ^ s.1) '' G
  have hbf : base.Finite :=
    (((Set.toFinite _).union (Set.finite_range _)).union (Set.finite_range _)).union (hG.image _)
  have htf : ∀ δ, (algebraMapIff δ).Finite := fun δ =>
    ((((Set.toFinite _).union (Set.finite_range _)).union (Set.finite_range _)).union (hG.image _)).union (hG.image _)
  obtain ⟨C, ⟨core⟩, hcnImpl, hcov, hlast⟩ := hW base algebraMapIff hbf htf
  have hN : ∀ x, InfDetFinDimData K (C.S x).finsuppStrictBound := fun x => (hcnImpl x).2
  have hc : ∀ x, LevelSeven.PrimrecSuccBaseCondition (C.S x) ∅ := fun x => (hcnImpl x).1
  have h1 : (1 : F) ∈ base := by simp [base]
  have ha1Impl : a 1 ∈ base := by simp [base]
  have hab : ∀ i, a i ∈ base := fun i => by simp [base]
  have hpb : ∀ i j, natDegreeEqEval D a la i j ∈ base := fun i j => Or.inl (Or.inr ⟨(i, j), rfl⟩)
  have hyb : y0Impl ∈ base ∧ y1Impl ∈ base := ⟨by simp [base], by simp [base]⟩
  have hBaseMembership : ∀ s ∈ G, s.2 ∈ base := fun s hs => Or.inr ⟨s, hs, rfl⟩
  have tendstoFilter_6 : ∀ δ, a 1 ∈ algebraMapIff δ ∧ (a 1)⁻¹ ∈ algebraMapIff δ := fun δ => ⟨by simp [algebraMapIff], by simp [algebraMapIff]⟩
  have hcov' : ∀ w ∈ valuationInProof K (a 1), ∃ x, (C.S x).finsuppStrictBound.IsEquiv w := fun w hw =>
    hcov (a 1) ha1Impl 1 h1 w (by rwa [div_one])
  obtain ⟨x0, hx0⟩ := existsValuationCondition_2 C core hN h1 ha1Impl (fun δ => (tendstoFilter_6 δ).1) hD
  obtain ⟨θ, hθ, hF, hF'⟩ : ∃ θ < 0, FamImpl C Y (a 1) 3 θ ∧ FamImpl C Y' (a 1) 3 θ :=
    EdgeEdgeTheory.famGt_13 C core hN hs h2 hμ hκ hπ hy0 hy1 h1 hab hpb hyb fun δ =>
      ⟨(tendstoFilter_6 δ).1, (tendstoFilter_6 δ).2, by simp [algebraMapIff], fun i => Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))),
        fun i j => Or.inl (Or.inl (Or.inr ⟨(i, j), rfl⟩)), by simp [algebraMapIff, Y], by simp [algebraMapIff, Y']⟩
  have hflatImpl : ∀ z : C.V, ¬ ValuationCondition_21 C (a 1) z → logLeNatAbs ((C.S z).finsuppStrictBound (a 1)) = 0 → ∀ d, primrecSucc ((C.S z).w d (a 1)) = 0 :=
    fun z hz h0 d => by rw [flat (C.S z) ht0Impl (fun ⟨p, q⟩ => hz (valuationInProof_8 _ (hN z) p q)) h0 d, normRightCongrRight]
  have hsG : ∀ x, ValuationCondition_21 C (a 1) x → (C.S x).finsuppStrictBound (a 1 ^ 7 * Y (C.S x).δ0 + Y' (C.S x).δ0) ≤ 1 := by
    intro x hx
    have L := LastcLtIffLtOfLeIffLeTheory.algebraMapMemEval (C.S x) hx hs h2 hμ hμ1 hsi hAlgebraMapNeMapPow hκ hπ y0Impl y1Impl
    have hs1 : (C.S x).finsuppStrictBound ((algebraMap K F κ * eeImpl a ^ 2 * natDegreeEqEval D a la 0 2 / 2 - a 1 ^ 7 * y0Impl - y1Impl) /
        algebraMap K F π) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hπ)))]
      exact hslImpl _ hx π le_rfl
    rw [show a 1 ^ 7 * Y (C.S x).δ0 + Y' (C.S x).δ0 =
      (algebraMap K F κ * eeImpl a ^ 2 * natDegreeEqEval D a la 0 2 / 2 - a 1 ^ 7 * y0Impl - y1Impl) / algebraMap K F π -
      ((algebraMap K F κ * eeImpl a ^ 2 * natDegreeEqEval D a la 0 2 / 2 - a 1 ^ 7 * y0Impl - y1Impl) / algebraMap K F π -
        a 1 ^ 7 * Y (C.S x).δ0 - Y' (C.S x).δ0) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hs1 L.le)
  have hb := submoduleBound_50 hF hF' hθ ht0Impl ha1Impl hflatImpl hx0 hsG
  refine ⟨fieldIdentity hc hcov' ⟨x0, hx0⟩, completionIdentityGt core hN hc hcov' ⟨x0, hx0⟩ G hD h1 ha1Impl hBaseMembership
    (fun δ => ⟨(tendstoFilter_6 δ).1, (tendstoFilter_6 δ).2, fun s hs => ⟨Or.inl (Or.inr ⟨s, hs, rfl⟩), Or.inr ⟨s, hs, rfl⟩⟩⟩) hlast,
    fun x => Y (C.S x.1).δ0, fun x => Y' (C.S x.1).δ0,
    elimGtSubmodule hN hc hcov' ⟨x0, hx0⟩ hF hθ ht0Impl ha1Impl (fun δ => by simp [algebraMapIff]) (fun δ => by simp [algebraMapIff])
      (fun z => (hb z).1) hlast,
    elimGtSubmodule hN hc hcov' ⟨x0, hx0⟩ hF' hθ ht0Impl ha1Impl (fun δ => by simp [algebraMapIff]) (fun δ => by simp [algebraMapIff])
      (fun z => (hb z).2) hlast,
    fun x => LastcLtIffLtOfLeIffLeTheory.algebraMapMemEval (C.S x.1) x.2 hs h2 hμ hμ1 hsi hAlgebraMapNeMapPow hκ hπ y0Impl y1Impl⟩

end Arithmetic.TwoAdicEighthPowers
