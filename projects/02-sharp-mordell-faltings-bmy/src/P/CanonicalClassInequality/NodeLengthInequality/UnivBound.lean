import P.CanonicalClassInequality.NodeLengthInequality.Points
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.PointsImpl

open Module FunctionFieldCurves
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] {t : Ω}

theorem genInProof_13 (hK : SchemeBranchSmoothCurveIntegralData) (hB : ElimInrCondition L t) (X : Frame Ω F) (b : FieldPointAbsoluteValueStrictData L t) {S : FintFieldAlgRedData L}
    {M : EtaleCoordinates Ω F S} (hM : ValuationEtaleCoordinatesSlopePar b.1 M) {q : F} (hq : q ∈ X.R 2 0) {β : S.endInProof} {x : PlaceImpl Ω F}
    (hx : M.Over x β) : x.oneLeFinrank 0 (q * M.gen X β ^ 2) := by
  by_cases hq0Impl : q = 0
  · subst hq0Impl
    rw [zero_mul]
    exact Or.inl rfl
  have h := (hK.form.redInProof L Ω F t hB X b S M hM β 2 q).2.2.1 hq0Impl x hx
  have hL := (hK.aevalEqAlgebraMap.placeCondition Ω F _ q).mp hq x
  refine Or.inr ?_
  rw [show M.gen X β ^ 2 = M.gen X β ^ (2 : ℤ) by norm_num, h]
  rcases hL with h0 | h1
  · exact absurd h0 hq0Impl
  · simp at h1
    omega

theorem finsuppEqCard_2 {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (s : Finset (PlaceImpl k K)) :
    (∑ P ∈ s, Finsupp.single P (1 : ℤ) : EqnLocallyOpensToBaseData k K).asIdealEqP = s.card := by
  induction s using Finset.induction_on with
  | empty => simp [EqnLocallyOpensToBaseData.asIdealEqP]
  | insert P s hP ih =>
    rw [Finset.sum_insert hP, EqnLocallyOpensToBaseData.mLeAdd, ih, Finset.card_insert_of_notMem hP]
    simp [EqnLocallyOpensToBaseData.asIdealEqP, Finsupp.sum_single_index]
    ring

theorem univBound (hK : SchemeBranchSmoothCurveIntegralData) (hB : ElimInrCondition L t) (hg : 2 ≤ genusImpl Ω F) (X : Frame Ω F) (b : FieldPointAbsoluteValueStrictData L t)
    {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} (hM : IdealMvPolynomialCutMoveData X b.1 M) (T : ∀ i, Finset (PlaceImpl L (S.K i)))
    (hT : ∀ i, ∀ P ∈ T i, (⟨i, P⟩ : S.endInProof) ∉ S.rangeBound) (hcard : ∀ i, 2 * S.d i < (T i).card)
    (y : S.endInProof → PlaceImpl Ω F) (hy : ∀ β ∈ Finset.univ.sigma T, M.sp (y β) = β) {q : F} (hq : q ∈ X.R 2 0) :
    sSupInProof X 2 b.1 q ≤ (Finset.univ.sigma T).sup fun β => b.1 ((y β).val (q * M.gen X β ^ 2)) := by
  have hC := hK.aevalEqAlgebraMap
  have hpre := hM.pre
  have := S.pos
  set m := (Finset.univ.sigma T).sup fun β => b.1 ((y β).val (q * M.gen X β ^ 2)) with hm
  have hcnImpl := (hK.form.sSupInProof L Ω F t hB X b S M hpre 2 (by norm_num) q hq).2
  by_contra hlt
  rw [not_le, hcnImpl] at hlt
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => M.mvPolynomialEqEval_2 X 2 i q
  rw [hi] at hlt
  obtain ⟨c, hc⟩ := hM.group i (q / X.D (M.z i) ^ (2 : ℤ))
  have hviImpl : M.mvPolynomialEqEval_2 X 2 i q = b.1 c := hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [hviImpl, map_zero] at hlt
    exact absurd hlt (not_lt.mpr zero_le)
  have hbc : b.1 c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  set q' := c⁻¹ • q with hcuspInProof
  have hq' : q' ∈ X.R 2 0 := Submodule.smul_mem _ _ hq
  have hvf : ∀ j, M.mvPolynomialEqEval_2 X 2 j q' = (b.1 c)⁻¹ * M.mvPolynomialEqEval_2 X 2 j q := by
    intro j
    simp only [EtaleCoordinates.mvPolynomialEqEval_2, hcuspInProof, smul_div_assoc]
    rw [hM.toValuationAlgebraMapInjRedData.mulIdentity_27, map_inv₀]
  have hle : ∀ j, M.mvPolynomialEqEval_2 X 2 j q' ≤ 1 := by
    intro j
    rw [hvf]
    have hj := Finset.le_sup (f := fun i => M.mvPolynomialEqEval_2 X 2 i q) (Finset.mem_univ j)
    rw [hi, hviImpl] at hj
    calc (b.1 c)⁻¹ * M.mvPolynomialEqEval_2 X 2 j q ≤ (b.1 c)⁻¹ * b.1 c := mul_le_mul' le_rfl hj
      _ = 1 := inv_mul_cancel₀ hbc
  have honeImpl : M.mvPolynomialEqEval_2 X 2 i q' = 1 := by rw [hvf, hviImpl, inv_mul_cancel₀ hbc]
  have hsecImpl := ((hK.form.formsImpl L Ω F t hB hg X b S M hM).2.2.2.2 2 0
    (fun x hx => (hx (Finsupp.zero_apply)).elim)).1 q' hq' hle
  have hsk := hK.model.skel L S
  have hmem := ((hsk.2.2.2.2.2.1 2 (M.push 0) (M.ratFuncEqTop X 2 q')
    (fun β _ => by rw [M.pushEqZero]; rfl)).mp hsecImpl).1 i
  rw [M.pushEqZero, add_zero] at hmem
  have rEqZero : M.ratFuncEqTop X 2 q' i ≠ 0 := (hM.toValuationAlgebraMapInjRedData.redIff (hle i)).mp honeImpl
  have hzeroImpl : ∀ P ∈ T i, 1 - 2 * (S.X i).K P ≤ P.valuationIdentity (M.ratFuncEqTop X 2 q' i) := by
    intro P hP
    have expInProof_153 : (⟨i, P⟩ : S.endInProof) ∈ Finset.univ.sigma T := Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hP⟩
    have hPowBound_87 := hT i P hP
    have ihInProof_2 : S.topInProof ⟨i, P⟩ = ⟨i, P⟩ := S.rangeBoundIffTop.mp hPowBound_87
    have hx : M.Over (y ⟨i, P⟩) ⟨i, P⟩ := Or.inl (hy _ expInProof_153)
    obtain ⟨hv1, -, -, u, hu0, hu, -, hred⟩ := hK.form.redInProof L Ω F t hB X b S M hpre ⟨i, P⟩ 2 q'
    have ha2Impl : q' * M.gen X ⟨i, P⟩ ^ 2 = q' * M.gen X ⟨i, P⟩ ^ (2 : ℤ) := by norm_num
    have haO : q' * M.gen X ⟨i, P⟩ ^ 2 ∈ M.idealMvPowerSeries ⟨i, P⟩ := by
      refine ⟨fun x' hx' => genInProof_13 hK hB X b hpre hq' hx', ?_, ?_⟩
      · rw [ha2Impl, hv1]
        exact hle _
      · rw [ihInProof_2, ha2Impl, hv1]
        exact hle _
    obtain ⟨hgeImpl, valuationAlgebraMap_5⟩ := hM.value ⟨i, P⟩ _ haO
    have finsuppSingle_53 : b.1 ((y ⟨i, P⟩).val (q' * M.gen X ⟨i, P⟩ ^ 2)) < 1 := by
      have hreg := genInProof_13 hK hB X b hpre hq hx
      rw [hcuspInProof, smul_mul_assoc, (y ⟨i, P⟩).algebraMapIdentity_12 hC _ hreg, map_mul, map_inv₀]
      have hxm : b.1 ((y ⟨i, P⟩).val (q * M.gen X ⟨i, P⟩ ^ 2)) ≤ m :=
        Finset.le_sup (f := fun β => b.1 ((y β).val (q * M.gen X β ^ 2))) expInProof_153
      rw [hviImpl] at hlt
      calc (b.1 c)⁻¹ * b.1 ((y ⟨i, P⟩).val (q * M.gen X ⟨i, P⟩ ^ 2)) ≤ (b.1 c)⁻¹ * m :=
            mul_le_mul' le_rfl hxm
        _ < (b.1 c)⁻¹ * b.1 c := mul_lt_mul_of_pos_left hlt (inv_pos.mpr (pos_iff_ne_zero.mpr hbc))
        _ = 1 := inv_mul_cancel₀ hbc
    have hDetDistinct : P.val (M.red i (q' * M.gen X ⟨i, P⟩ ^ 2)) = 0 := by
      by_contra hNeInProof
      have h1 := valuationAlgebraMap_5 _ hx
      have h2 : b.1 (algebraMap L Ω (P.val (M.red i (q' * M.gen X ⟨i, P⟩ ^ 2)))) = 1 := b.algebraMapEqOne hNeInProof
      have h3 := Valuation.map_sub b.1 ((y ⟨i, P⟩).val (q' * M.gen X ⟨i, P⟩ ^ 2))
        ((y ⟨i, P⟩).val (q' * M.gen X ⟨i, P⟩ ^ 2) -
          algebraMap L Ω (P.val (M.red i (q' * M.gen X ⟨i, P⟩ ^ 2))))
      rw [sub_sub_cancel, h2] at h3
      exact lt_irrefl _ (lt_of_le_of_lt h3 (max_lt finsuppSingle_53 h1))
    have primeCondition_25 := hred (hle i)
    rw [← ha2Impl] at primeCondition_25
    change M.red i (q' * M.gen X ⟨i, P⟩ ^ 2) = M.ratFuncEqTop X 2 q' i * S.gen ⟨i, P⟩ ^ (2 : ℤ) * u at primeCondition_25
    rw [primeCondition_25] at hDetDistinct hgeImpl
    have hgen := (hsk.2.2.1 ⟨i, P⟩)
    have hcusp : S.wittVectorRangeBound i P = 0 := by simp [hsk.2.1 i P, hPowBound_87]
    have hg0 : M.ratFuncEqTop X 2 q' i * S.gen ⟨i, P⟩ ^ (2 : ℤ) * u ≠ 0 :=
      mul_ne_zero (mul_ne_zero rEqZero (zpow_ne_zero _ hgen.1)) hu0
    have h1 := (P.iffAlgebraMap hC hgeImpl).mp hDetDistinct
    rw [P.valuationIdentityIff hg0] at h1
    have hM' := hC.unfoldVAdd L (S.K i)
    rw [hM' P _ _ (mul_ne_zero rEqZero (zpow_ne_zero _ hgen.1)) hu0, hM' P _ _ rEqZero (zpow_ne_zero _ hgen.1),
      P.valuationIdentityIdentity hC.unfoldVAdd hgen.1] at h1
    change P.valuationIdentity u = 0 at hu
    have hgen2 : P.valuationIdentity (S.gen ⟨i, P⟩) = (S.X i).K P + S.wittVectorRangeBound i P := hgen.2
    rw [hgen2, hcusp, hu] at h1
    omega
  have hlength : M.ratFuncEqTop X 2 q' i ∈ pImpl L ((2 : ℤ) • (S.X i).K + (2 : ℤ) • S.wittVectorRangeBound i - ∑ P ∈ T i, Finsupp.single P 1) := by
    rw [hC.placeCondition L (S.K i)]
    intro P
    have hP0 := (hC.placeCondition L (S.K i) _ _).mp hmem P
    refine Or.inr ?_
    have hs : (∑ P' ∈ T i, Finsupp.single P' (1 : ℤ)) P = if P ∈ T i then 1 else 0 := by
      rw [Finsupp.finsetSum_apply]
      simp [Finsupp.single_apply]
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hs]
    split_ifs with hP
    · have h := hzeroImpl P hP
      have hcusp : S.wittVectorRangeBound i P = 0 := by simp [hsk.2.1 i P, hT i P hP]
      omega
    · rcases hP0 with h | h
      · exact absurd h rEqZero
      · simp at h
        omega
  have hdegImpl : ((2 : ℤ) • (S.X i).K + (2 : ℤ) • S.wittVectorRangeBound i - ∑ P ∈ T i, Finsupp.single P 1).asIdealEqP < 0 := by
    rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree, EqnLocallyOpensToBaseData.minpolyLeNatDegree, finsuppEqCard_2]
    have hd : S.d i = ((S.X i).K + S.wittVectorRangeBound i).asIdealEqP := rfl
    rw [EqnLocallyOpensToBaseData.mLeAdd] at hd
    have := hcard i
    omega
  rw [hC.arithmeticCondition_5 L (S.K i) _ hdegImpl] at hlength
  exact rEqZero ((Submodule.mem_bot L).mp hlength)

end Arithmetic.Parshin.CanonicalClassInequality.PointsImpl
