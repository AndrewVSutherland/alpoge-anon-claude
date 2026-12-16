module
public import P.SmallPlaneModels.BranchClasses.SubmoduleEqAeval
public import P.SmallPlaneModels.BranchClasses.QuotientIdeal
public import P.SmallPlaneModels.BranchClasses.FinInf4

@[expose] public section

noncomputable section

open ArithmeticProofFramework AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module Arithmetic.V.EffectiveForm
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

theorem BaseClassesClassesData.LeadingDenominatorCondition.finInf_4 {s : BasisBranchData} {φ A : Type} [CommRing A] {t : BaseClassesClassesData s φ A}
    {c : PivotLineConeClassesData s φ} {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ} (h : t.LeadingDenominatorCondition c) (hs : s.SizePolyCentreClassesData (G^[i] b))
    (hc : c.SizePolyCentreClassesData (G^[i] b)) (hdegImpl : t.SizePolyCentreClassesData (sizeSizeZero A) (G^[i] b)) :
    PrimeSubmoduleCondition_6 (G^[i + 20] b) (t.cardLeN c) (t.finInf c) := by
  classical
  set K₀ := Fintype.card (BranchCarrierCarrier s.σ.g) * s.branchInProof_2 with hK₀
  obtain ⟨D, hD, hDf⟩ := PadicValNatData.LeadingDenominatorCondition.submoduleEqAeval_2 hG h.base h.classes hdegImpl.classes
  have hk : s.σ.irredInProof + c.A + 13 + D * (3 + K₀) ≤ G^[i + 20] b := by
    have hF : Fintype.card (BranchCarrierCarrier s.σ.g) ≤ G^[i + 11] b :=
      Fintype.card_eq_nat_card.trans_le (cardLePow_12 hG hs.model.genusImpl)
    have hT : s.branchInProof_2 ≤ G^[i + 11] b := hG.up (hs.powBoundInProof_240 hG) (by omega)
    have hK : K₀ ≤ G^[i + 12] b := hG.mulLeMax hF hT
    have h3 : 3 + K₀ ≤ G^[i + 13] b := hG.add_memInProof (hG.subalgebraBound (i := i + 10) (by norm_num)) hK
    have algebraMapInProof_152 : D * (3 + K₀) ≤ G^[i + 14] b := hG.mulLeMax (hG.up hD (by omega)) h3
    have hP : s.σ.irredInProof ≤ G^[i + 14] b := hG.up (hs.model.powBoundInProof_39 hG) (by omega)
    have hA : c.A ≤ G^[i + 14] b := hG.up hc.toAlgebraSubtype (by omega)
    have h₁ : s.σ.irredInProof + c.A ≤ G^[i + 15] b := hG.add_memInProof hP hA
    have h₂ : s.σ.irredInProof + c.A + 13 ≤ G^[i + 16] b :=
      hG.add_memInProof h₁ (hG.subalgebraBound (i := i + 13) (by norm_num))
    have h₃ : s.σ.irredInProof + c.A + 13 + D * (3 + K₀) ≤ G^[i + 17] b :=
      hG.add_memInProof h₂ (hG.up algebraMapInProof_152 (by omega))
    exact hG.up h₃ (by omega)
  refine PrimeSubmoduleCondition_6.mono ?_ hk
  rcases isEmpty_or_nonempty φ with hφ | ⟨⟨f₀⟩⟩
  · exact fun p _ _ _ => ⟨1, one_ne_zero, fun f => (IsEmpty.false f).elim⟩
  intro p _ hp x₀
  have hp3 : 3 ≤ p := by omega
  obtain ⟨m, j, hM, hj, hj', hmp⟩ := addIdentity_286 (n := 4) (by norm_num) hp3
  have hg := s.σ.two_le
  let w : ValuationSubringNeZeroUnitGermData s.σ.g := ⟨j, by simp only [Finset.mem_Icc]; omega⟩
  have hC : ∀ x : IsPointWittVectorCondition p A, Nonempty (NumberFieldMvPolynomialCondition (t.toFunAdditive x.existsPresheafStalk).base.core) := fun x =>
    (h.map x.existsPresheafStalk).base.core.coreInProof_65 (charPCastEqZeroIff _ (by omega))
  let EncArrTopEncData : ∀ x : IsPointWittVectorCondition p A, NumberFieldMvPolynomialCondition (t.toFunAdditive x.existsPresheafStalk).base.core := fun x => (hC x).some
  have hf : ∀ x : IsPointWittVectorCondition p A, submoduleInProof_62 (ResidueGeometry.PrimeFieldClosure p) (EncArrTopEncData x).ξ 4 ≤
      Submodule.span (ResidueGeometry.PrimeFieldClosure p) (Set.range ((t.toFunAdditive x.existsPresheafStalk).baseTwoLe (EncArrTopEncData x))) :=
    fun x =>
    (h.map x.existsPresheafStalk).base.submoduleBound_28 (EncArrTopEncData x) (ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le)
  have hα : ∀ x : IsPointWittVectorCondition p A, ∀ f, ValuationSubringCondition_11 (ResidueGeometry.PrimeFieldClosure p) (EncArrTopEncData x).ξ ((t.toFunAdditive x.existsPresheafStalk).baseTwoLe (EncArrTopEncData x))
      (fun a => if a = c.pivot then 1 else 0) ((t.toFunAdditive x.existsPresheafStalk).valuationSubringInProof_43 c (EncArrTopEncData x) f) := fun x f =>
    (h.map x.existsPresheafStalk).pivotIdentity_2 (EncArrTopEncData x) f
  have hη : submoduleInProof_62 (ResidueGeometry.PrimeFieldClosure p) (EncArrTopEncData x₀).ξ j ≤ Submodule.span (ResidueGeometry.PrimeFieldClosure p)
      (Set.range fun a => (t.toFunAdditive x₀.existsPresheafStalk).base.chartSizeCore (EncArrTopEncData x₀) ⟨w, a⟩) :=
    (h.map x₀.existsPresheafStalk).base.submoduleBound_28 (EncArrTopEncData x₀) w
  have sumApply := (t.toFunAdditive x₀.existsPresheafStalk).base.submoduleMembership_50 (EncArrTopEncData x₀) ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, c.pivot⟩
  have hδ : (if c.pivot = c.pivot then (1 : ResidueGeometry.PrimeFieldClosure p) else 0) ≠ 0 := by simp
  obtain ⟨τ, a, hNeInProof⟩ := ValuationSubringCondition_11.valuationSubringNeZero
    ((t.toFunAdditive x₀.existsPresheafStalk).base.chartMonic_2 (EncArrTopEncData x₀))
    ((t.toFunAdditive x₀.existsPresheafStalk).base.genusBound (EncArrTopEncData x₀)) (n := 4) (m := m) (j := j) (by norm_num) hj hM (hf x₀)
    hη (hα x₀ f₀) sumApply hδ
  let Φ : SubfieldCarrier p A := fun x => valuationSubringInProof_13 (ResidueGeometry.PrimeFieldClosure p) (EncArrTopEncData x).ξ
    (((∏ n, (t.toFunAdditive x.existsPresheafStalk).baseTwoLe (EncArrTopEncData x) (τ n)) *
      (t.toFunAdditive x.existsPresheafStalk).base.chartSizeCore (EncArrTopEncData x) ⟨w, a⟩) • (t.toFunAdditive x.existsPresheafStalk).valuationSubringInProof_43 c (EncArrTopEncData x) f₀ ^ p)
  refine ⟨Φ, hNeInProof, fun f => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, 8 * p = 8 * m + c.A + p + r := ⟨8 * p - (8 * m + c.A + p), by omega⟩
  choose Q hQmem hQ using fun l => hDf p f (c.line f l) (c.coneInProof_12 f l) (c.singleInl p f l τ ⟨w, a⟩)
  have hZImpl : t.classes.cardLeN c.toLinesBranchData t.base f ⊆ t.cardLeN c f := fun z hz =>
    Set.mem_union_left _ (Set.mem_union_left _ hz)
  have hlev : ∀ z ∈ t.cardLeN c f, depthInProof_2 p z ∈ submoduleInProof_17 p (t.cardLeN c f) 1 := fun z hz => depthMemSubmodule hz
  have hcoeff : ∀ l, (Q l).coeff (p * (c.index f l + 1) - 1) ∈
      submoduleInProof_17 p (t.cardLeN c f) (D * (m + 1 + p + p * K₀ + 1)) := by
    intro l
    have hle : D * (∑ i, c.singleInl p f l τ ⟨w, a⟩ i + 1) ≤ D * (m + 1 + p + p * K₀ + 1) :=
      Nat.mul_le_mul_left D (by have := c.singleInlLeCard p f l τ ⟨w, a⟩; rw [← hK₀] at this; omega)
    by_cases hi : p * (c.index f l + 1) - 1 ≤ D * (∑ i, c.singleInl p f l τ ⟨w, a⟩ i + 1)
    · exact monotoneInProof_3 hZImpl (by omega) (((hQmem l) _).1 hi)
    · rw [((hQmem l) _).2 (by omega)]
      exact Submodule.zero_mem _
  refine ⟨depthInProof_2 p (t.base.computableGt_4 ^ c.ε f) ^ r * (∏ n, depthInProof_2 p (t.θ f (τ n))) *
      ∑ l, depthInProof_2 p (t.M f l) ^ p * (Q l).coeff (p * (c.index f l + 1) - 1), ?_, ?_⟩
  · have h1 : depthInProof_2 p (t.base.computableGt_4 ^ c.ε f) ^ r ∈ submoduleInProof_17 p (t.cardLeN c f) (r * 1) :=
      powMemMul (hlev _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_insert _ _)))) r
    have h2 : ∏ n, depthInProof_2 p (t.θ f (τ n)) ∈ submoduleInProof_17 p (t.cardLeN c f) (∑ _n : Fin m, 1) :=
      prodCoeff _ fun n _ => hlev _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨τ n, rfl⟩))
    have h3 : ∑ l, depthInProof_2 p (t.M f l) ^ p * (Q l).coeff (p * (c.index f l + 1) - 1) ∈
        submoduleInProof_17 p (t.cardLeN c f) (p * 1 + D * (m + 1 + p + p * K₀ + 1)) :=
      Submodule.sum_mem _ fun l _ =>
        mulMemAdd (powMemMul (hlev _ (Set.mem_union_right _ ⟨l, rfl⟩)) p) (hcoeff l)
    refine monotoneInProof_3 subset_rfl ?_ (mulMemAdd (mulMemAdd h1 h2) h3)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hN : D * (m + 1 + p + p * K₀ + 1) ≤ D * (3 + K₀) * p := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left D (by nlinarith)
    nlinarith
  · funext x
    have hx := (t.toFunAdditive x.existsPresheafStalk).base.chartMonic_2 (EncArrTopEncData x)
    have hmono := prodMemAdd (k := ResidueGeometry.PrimeFieldClosure p) (x := (EncArrTopEncData x).ξ) (n := 4) (j := j)
      (f := fun n => (t.toFunAdditive x.existsPresheafStalk).baseTwoLe (EncArrTopEncData x) (τ n))
      (fun n => (t.toFunAdditive x.existsPresheafStalk).base.submoduleMembership_50 (EncArrTopEncData x) ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, τ n⟩)
      ((t.toFunAdditive x.existsPresheafStalk).base.submoduleMembership_50 (EncArrTopEncData x) ⟨w, a⟩)
    have h4 : 4 * m + j + p = p * 4 + 1 := hM
    have hmult : (t.toFunAdditive x.existsPresheafStalk).finInf c f = x.existsPresheafStalk (t.finInf c f) := by
      simp only [BaseClassesClassesData.finInf, BaseClassesClassesData.toFunAdditive, CoreBranchComputableGtBranchData.toFunAdditive, map_mul, map_pow]
    change valuationSubringInProof_13 _ _ _ = _
    rw [ValuationSubringCondition_11.valuationSubringIdentity_16 hx h4 (hf x) (hα x f₀) (hα x f) hmono,
      (h.map x.existsPresheafStalk).baseEqFinInf (EncArrTopEncData x) f τ ⟨w, a⟩ (show 6 ≤ j by omega) (show j ≤ 9 by omega)
        (show 4 * m + j + p = p * 4 + 1 from hM) hr (fun l => hQ l x (EncArrTopEncData x)), hmult]
    have hL : ∀ z, depthInProof_2 p z x = x.existsPresheafStalk z := fun _ => rfl
    simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, Finset.sum_apply, coeff_map, Pi.evalRingHom_apply, hL,
      map_pow]
    rfl


end Arithmetic.CurveReduction
