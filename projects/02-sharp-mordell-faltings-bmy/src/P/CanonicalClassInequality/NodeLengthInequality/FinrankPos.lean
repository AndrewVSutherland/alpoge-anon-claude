import P.CanonicalClassInequality.NodeLengthInequality.Points
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod
import P.CanonicalClassInequality.NodeLengthInequality.IsUnitEqFinsupp

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.SubmoduleSpanCondition_12

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]
  {t : Ω} {X : Frame Ω F} {b : FieldPointAbsoluteValueStrictData L t} {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S}

theorem genInProof_2 (k : Arithmetic.Parshin.SchemeBranchSmoothCurveIntegralData) (hB : ElimInrCondition L t) (hM : IdealMvPolynomialCutMoveData X b.1 M) {q : F} (hq : q ∈ X.R 2 0)
    {β : S.endInProof} {x : PlaceImpl Ω F} (hx : M.Over x β) : x.oneLeFinrank 0 (q * M.gen X β ^ 2) := by
  by_cases hp : q * M.gen X β ^ 2 = 0
  · exact Or.inl hp
  have h0 : q ≠ 0 := fun h => hp (by rw [h, zero_mul])
  have hg := (k.form.redInProof L Ω F t hB X b S M hM.pre β 2 q).2.2.1 h0 x hx
  have hR := (k.aevalEqAlgebraMap.placeCondition Ω F ((2 : ℤ) • X.K + 0) q).1 hq x
  rw [x.valuationIdentityIff h0] at hR
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, add_zero] at hR
  rw [x.valuationIdentityIff hp]
  simp only [zpow_ofNat] at hg
  rw [hg]
  linarith

theorem genMembership_2 (k : Arithmetic.Parshin.SchemeBranchSmoothCurveIntegralData) (hB : ElimInrCondition L t) (hM : IdealMvPolynomialCutMoveData X b.1 M) {q : F} (hq : q ∈ X.R 2 0)
    (hn : sSupInProof X 2 b.1 q ≤ 1) (β : S.endInProof) : q * M.gen X β ^ 2 ∈ M.idealMvPowerSeries β := by
  have hc := (k.form.sSupInProof L Ω F t hB X b S M hM.pre 2 (by norm_num) q hq).2
  have hg := k.form.redInProof L Ω F t hB X b S M hM.pre β 2 q
  simp only [zpow_ofNat] at hg
  rw [hc] at hn
  refine ⟨fun x hx => genInProof_2 k hB hM hq hx, ?_, ?_⟩
  · rw [hg.1]
    exact (Finset.le_sup (f := fun i => M.mvPolynomialEqEval_2 X 2 i q) (Finset.mem_univ _)).trans hn
  · rw [hg.2.1]
    exact (Finset.le_sup (f := fun i => M.mvPolynomialEqEval_2 X 2 i q) (Finset.mem_univ _)).trans hn

omit [Algebra L Ω] in
theorem mapOneAlgebraMapMem (k : Arithmetic.Parshin.SchemeBranchSmoothCurveIntegralData) (β : S.endInProof) : (1 : F) ∈ M.idealMvPowerSeries β := by
  refine ⟨fun x _ => ?_, by rw [map_one], by rw [map_one]⟩
  have := x.algebraMapInProof_4 k.aevalEqAlgebraMap.ratFunc (1 : Ω)
  rwa [map_one] at this

omit [Algebra L Ω] in
theorem subMembership_25 (k : Arithmetic.Parshin.SchemeBranchSmoothCurveIntegralData) {β : S.endInProof} {a a' : F} (ha : a ∈ M.idealMvPowerSeries β) (ha' : a' ∈ M.idealMvPowerSeries β) :
    a - a' ∈ M.idealMvPowerSeries β :=
  ⟨fun x hx => x.subEqAddNeg k.aevalEqAlgebraMap.unfoldVAdd k.aevalEqAlgebraMap.addValuationWithTop (ha.1 x hx) (ha'.1 x hx),
    (Valuation.map_sub _ _ _).trans (max_le ha.2.1 ha'.2.1),
    (Valuation.map_sub _ _ _).trans (max_le ha.2.2 ha'.2.2)⟩

omit [IrreducibleSubmoduleCondition Ω F] in
theorem oneBound_121 (hM : IdealMvPolynomialCutMoveData X b.1 M) {β : S.endInProof} {a : F} (ha : a ∈ M.idealMvPowerSeries β) {x : PlaceImpl Ω F}
    (hx : M.Over x β) : b.1 (x.val a) ≤ 1 := by
  have h := (hM.value β a ha).2 x hx
  have e : x.val a = (x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) + algebraMap L Ω (β.2.val (M.red β.1 a)) := by
    ring
  rw [e]
  exact (b.1.map_add _ _).trans (max_le h.le (b.algebraMapLeOne_2 _))

theorem algebraMapEqSum (k : Arithmetic.Parshin.SchemeBranchSmoothCurveIntegralData) (hB : ElimInrCondition L t) (hM : IdealMvPolynomialCutMoveData X b.1 M) {β : S.endInProof} {x : PlaceImpl Ω F}
    (hx : M.Over x β) {ι : Type} (s : Finset ι) (a : ι → Ω) (q : ι → F) (hq : ∀ i, q i ∈ X.R 2 0) :
    x.val ((∑ i ∈ s, a i • q i) * M.gen X β ^ 2) = ∑ i ∈ s, a i * x.val (q i * M.gen X β ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, zero_mul, Finset.sum_empty]
    exact (x.iffAlgebraMap k.aevalEqAlgebraMap (Or.inl rfl)).2 (Or.inl rfl)
  | insert j s hj ih =>
    have hs : ∑ i ∈ s, a i • q i ∈ X.R 2 0 := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hq i)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, add_mul,
      x.addNePadicValRat k.aevalEqAlgebraMap.unfoldVAdd k.aevalEqAlgebraMap.addValuationWithTop k.aevalEqAlgebraMap.ratFunc k.aevalEqAlgebraMap.ratFunc_2
        (genInProof_2 k hB hM (Submodule.smul_mem _ _ (hq j)) hx) (genInProof_2 k hB hM hs hx), ih, smul_mul_assoc,
      x.algebraMapIdentity_12 k.aevalEqAlgebraMap _ (genInProof_2 k hB hM (hq j) hx)]

theorem weierstrassPIdentity (k : Arithmetic.Parshin.SchemeBranchSmoothCurveIntegralData) (hB : ElimInrCondition L t) (hM : IdealMvPolynomialCutMoveData X b.1 M) {P : Finset S.endInProof}
    (hP : Arithmetic.Parshin.ModelRangeBoundGenParData X b.1 M P) (hfin : Module.Finite Ω (X.R 2 0)) :
    FunctionFieldCurves.PeriodPairMatrixPrimData b.1 (sSupInProof X 2 b.1) (X.R 2 0) := by
  obtain ⟨i₀⟩ := S.pos
  have := k.aevalEqAlgebraMap.ratFunc_8 L (S.K i₀)
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (PlaceImpl L (S.K i₀)))
  have hD : X.D (M.z i₀) ≠ 0 := by
    intro hD
    obtain ⟨s₃, -, -, hvalImpl⟩ := hP.gen ⟨i₀, P₀⟩
    have hg := (k.form.redInProof L Ω F t hB X b S M hM.pre ⟨i₀, P₀⟩ 3 s₃).1
    have h0 : M.mvPolynomialEqEval_2 X 3 i₀ s₃ = 0 := by simp [EtaleCoordinates.mvPolynomialEqEval_2, hD]
    simp only [zpow_ofNat] at hg
    rw [h0, Valuation.zero_iff] at hg
    apply hvalImpl
    rw [hg, (hM.polynomialIdentityEqZero _ 0 (by simp)).2 (by simp)]
    exact (P₀.iffAlgebraMap k.aevalEqAlgebraMap (Or.inl rfl)).2 (Or.inl rfl)
  have hs : (fun i => (X.D (M.z i) ^ (2 : ℤ))⁻¹) ≠ 0 := by
    intro h
    have := congrFun h i₀
    simp [hD] at this
  refine (hM.dim _ (X.R 2 0) hs hfin).congr fun q hq => ?_
  rw [(k.form.sSupInProof L Ω F t hB X b S M hM.pre 2 (by norm_num) q hq).2]
  simp [EtaleCoordinates.mvPolynomialEqEval_2, div_eq_mul_inv]

theorem valuationLeMul_2 (k : Arithmetic.Parshin.SchemeBranchSmoothCurveIntegralData) (hB : ElimInrCondition L t) (hM : IdealMvPolynomialCutMoveData X b.1 M)
    (submoduleSpanInProof_52 : FunctionFieldCurves.PeriodPairMatrixPrimData b.1 (sSupInProof X 2 b.1) (X.R 2 0)) {q : F} (hq : q ∈ X.R 2 0) {β : S.endInProof}
    {x : PlaceImpl Ω F} (hx : M.Over x β) : b.1 (x.val (q * M.gen X β ^ 2)) ≤ sSupInProof X 2 b.1 q := by
  obtain ⟨r, f, hs, hf⟩ := submoduleSpanInProof_52
  have hfR : ∀ i, f i ∈ X.R 2 0 := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨a, rfl⟩ := UnivSupCondition.yMemSubmodule_2 q (hs ▸ hq)
  rw [algebraMapEqSum k hB hM hx _ a f hfR, hf]
  refine b.1.map_sum_le fun i _ => ?_
  rw [map_mul]
  refine (mul_le_of_le_one_right zero_le ?_).trans (Finset.le_sup (f := fun j => b.1 (a j)) (Finset.mem_univ i))
  exact oneBound_121 hM (genMembership_2 k hB hM (hfR i) (hf.apply i).le β) hx

theorem logHeightLeLog (k : Arithmetic.Parshin.SchemeBranchSmoothCurveIntegralData) (hB : ElimInrCondition L t) (hM : IdealMvPolynomialCutMoveData X b.1 M)
    (submoduleSpanInProof_52 : FunctionFieldCurves.PeriodPairMatrixPrimData b.1 (sSupInProof X 2 b.1) (X.R 2 0)) {q : F} (hq : q ∈ X.R 2 0) {β : S.endInProof}
    {x x' : PlaceImpl Ω F} (hx : M.Over x β) (hx' : M.Over x' β) :
    b.1 (x.val (q * M.gen X β ^ 2) + x'.val (q * M.gen X β ^ 2)) ≤ sSupInProof X 2 b.1 q :=
  (b.1.map_add _ _).trans (max_le (valuationLeMul_2 k hB hM submoduleSpanInProof_52 hq hx) (valuationLeMul_2 k hB hM submoduleSpanInProof_52 hq hx'))

theorem cardGt_3 (k : Arithmetic.Parshin.SchemeBranchSmoothCurveIntegralData) (hB : ElimInrCondition L t) (hM : IdealMvPolynomialCutMoveData X b.1 M) {P : Finset S.endInProof}
    (hP : Arithmetic.Parshin.ModelRangeBoundGenParData X b.1 M P) : ∀ β ∈ P, S.topInProof β ∉ P := by
  intro β hβ hβ'
  obtain ⟨φ, hφ, hn, hvImpl⟩ := hP.free β hβ
  have elimNode : β ∈ S.rangeBound := hP.sub hβ
  have hNeInProof : S.topInProof β ≠ β := by
    unfold FintFieldAlgRedData.rangeBound at elimNode
    exact (Set.Finite.mem_toFinset _).1 elimNode
  have h1 := hvImpl β hβ
  have h2 := hvImpl (S.topInProof β) hβ'
  simp only [↓reduceIte] at h1
  simp only [hNeInProof, ↓reduceIte] at h2
  rw [(k.model.parInProof L Ω F t hB X b S M hM.pre β elimNode).1, neg_sq] at h2
  have h3 := hM.redEqTop_3 b.2.1 (genMembership_2 k hB hM hφ hn β)
  rw [h1, h2] at h3
  exact one_ne_zero h3

theorem finrankPos_5 (k : Arithmetic.Parshin.SchemeBranchSmoothCurveIntegralData) (hg : 2 ≤ genusImpl Ω F) : 0 < finrank Ω (X.R 2 0) := by
  have h0 : (0 : EqnLocallyOpensToBaseData Ω F).asIdealEqP = 0 := by simp [EqnLocallyOpensToBaseData.asIdealEqP]
  have hK := k.aevalEqAlgebraMap.ratFunc_7 Ω F X
  have hd := k.aevalEqAlgebraMap.ratFunc_10 Ω F ((2 : ℤ) • X.K + 0) (by
    rw [EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree, hK, h0]
    have : (2 : ℤ) ≤ genusImpl Ω F := by exact_mod_cast hg
    linarith)
  have hR : (finrank Ω (X.R 2 0) : ℤ) = _ := hd
  rw [EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree, hK, h0] at hR
  have : (2 : ℤ) ≤ genusImpl Ω F := by exact_mod_cast hg
  have : (0 : ℤ) < finrank Ω (X.R 2 0) := by rw [hR]; linarith
  exact_mod_cast this

end Arithmetic.Parshin.CanonicalClassInequality.SubmoduleSpanCondition_12
