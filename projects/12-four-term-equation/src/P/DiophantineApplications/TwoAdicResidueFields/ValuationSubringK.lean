import P.DiophantineApplications.TwoAdicResidueFields.MapEqOfSubLtAll

noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven TwoAdicEighthPowers

variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D E : Derivation K F F} {S : DualNumberInProof 2 K F D}
  {u θ η : Fin 4 → F} {q : S.Dir → F → F}
local notation "ι" => algebraMap K F
variable (E S u θ η q) in
structure ValuationSubringValuationSubringData : Prop where
  pt : Pt E u θ η S.finsuppStrictBound 1
  hz : S.finsuppStrictBound (1 ^ 7 * ZcImpl E u θ) ≤ S.finsuppStrictBound 8
  fr : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)
  hs : ∃ (s : Fin 4 → F) (k : Fin 4 → K), ∀ d i, s i * s i = θ i - θ 3 ∧
    2 * s i * S.δ d (s i) = η i - η 3 + 2 * ι (k i) ∧ ι (k i) ∈ S.finsuppStrictBound.valuationSubring
  hH : ∀ d, S.finsuppStrictBound (natDegreeIdentity E (S.δ d) (q d) (germFilter u 0) (germFilter u 1)) < 1 ∧ S.finsuppStrictBound (natDegreeIdentity E (S.δ d) (q d) (germFilter u 1) (germFilter u 2)) < 1
  addBound_2 : ∀ i, ∃ c, θ i - θ 3 = ι c
  mv : ∃ i j, ∀ c, ¬ S.finsuppStrictBound (u j / u i - ι c) < 1
omit [CharZero F] in
theorem submoduleIdentity_24 {x : F} (h : S.finsuppStrictBound x = 1) : submoduleInProof_2 S x⁻¹ * submoduleInProof_2 S x = 1 := by
  rw [← submoduleIdentity_6 (subsemiringDepEqMul h) h.le, inv_mul_cancel₀ fun z => by simp [z] at h, submoduleEqW]
omit [CharZero F] in
theorem germFilterIdentity_4 (hu : ∀ i, u i ≠ 0) : ∀ m, germFilter u 0 * germFilter u 1 * germFilter u 2 =
    germFilter (algebraMapMemV m u) 0 * germFilter (algebraMapMemV m u) 1 * germFilter (algebraMapMemV m u) 2 * germFilter u (algebraMapMemV m id 3) ^ 4 := by
  have := hu 0; have := hu 1; have := hu 2; have := hu 3
  refine castAddEqV ?_ ?_ ?_ ?_ <;> simp only [algebraMapMemV, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, germFilter, id] <;> field_simp
namespace ValuationSubringValuationSubringData
variable (h : ValuationSubringValuationSubringData E S u θ η q)
include h
omit [CharZero F] in
theorem submoduleMembership_4 (i : Fin 4) (hi : i ≠ 3) : submoduleInProof_2 S (θ i - θ 3) ∈ coeffEqSupport S := by
  obtain ⟨c, e⟩ := h.addBound_2 i
  exact ⟨c, e ▸ (h.pt.un i 3 hi).le, by rw [e]⟩
omit [CharZero F] in
theorem continuousLinearMapInProof : submoduleInProof_2 S (germFilter u 3) = 1 := by
  rw [germFilter, neg_div, div_self (h.pt.ne 3), ← zero_sub, submoduleIdentity_105 (zero_mem _) (one_mem _), submoduleEqZero_3, submoduleEqW]
  c2 (trdegBound_3 (S := S)), (trdegBound_3 (S := S))
omit [CharZero F] in
theorem matrixInProof_49 {z : ZetaCarrier S} (ez : ∀ i, i ≠ 3 → submoduleInProof_2 S (θ i - θ 3) ≠ 0 ∧ submoduleInProof_2 S (germFilter u i) = 1 + submoduleInProof_2 S (θ i - θ 3) * z) :
    z ∉ coeffEqSupport S := fun hz => by
  obtain ⟨i, j, mv⟩ := h.mv
  have u1 := (sumEqSubmodule h.pt).1
  have c : ∀ i, submoduleInProof_2 S (germFilter u i) ∈ coeffEqSupport S := fun i => by
    rcases eq_or_ne i 3 with rfl | hi
    · rw [h.continuousLinearMapInProof]; exact one_mem _
    · rw [(ez i hi).2]; exact add_mem (one_mem _) (mul_mem (h.submoduleMembership_4 i hi) hz)
  obtain ⟨k, k1Impl, k2Impl⟩ := mul_mem (c j) (inv_mem (c i))
  rw [← eq_inv_of_mul_eq_one_left (submoduleIdentity_24 (u1 i)), ← submoduleIdentity_6 (u1 j).le (subsemiringDepEqMul (u1 i))] at k2Impl
  have := h.pt.ne i; have := h.pt.ne 3
  refine mv k ?_
  rw [show u j / u i = germFilter u j * (germFilter u i)⁻¹ by simp only [germFilter]; field_simp]
  exact (submoduleIffToR (eNNRealBound_2 (u1 j).le (subsemiringDepEqMul (u1 i))) k1Impl).1 k2Impl.symm
theorem aaImpl {Y : Γ} (d : S.Dir) (h2 : S.finsuppStrictBound 2 ≤ Y) (hL : S.finsuppStrictBound (submoduleInProof_19 E u θ η (S.δ d)) ≤ Y) :
    S.finsuppStrictBound (submoduleSubfield E u θ η (S.δ d) 1) ≤ Y ∧ S.finsuppStrictBound (Yc E u θ η (S.δ d) - submoduleInProof_19 E u θ η (S.δ d)) < Y := by
  have a : S.finsuppStrictBound (submoduleSubfield E u θ η (S.δ d) 1) ≤ Y := le_of_not_gt fun c => by
    have p := zero_le'.trans_lt c
    have n : submoduleSubfield E u θ η (S.δ d) 1 ≠ 0 := S.finsuppStrictBound.ne_zero_iff.1 p.ne'
    have smImpl : ∀ {x}, S.finsuppStrictBound x ≤ Y → S.finsuppStrictBound (x * (submoduleSubfield E u θ η (S.δ d) 1)⁻¹) < 1 := fun b => by
      rw [← div_eq_mul_inv, map_div₀, div_lt_one₀ p]; exact b.trans_lt c
    obtain ⟨s, k, hs⟩ := h.hs
    obtain ⟨z, e0, ez⟩ := aevalNeIdeal h.pt
    have := injectiveEqAlgebraMap (k := fun i => ι (k i)) (maxChoiceMapMul S d) (boundDualNumber S d (h.fr d)) h.pt h.hz (hs d) (h.hH d) e0 ez (smImpl h2).le
      (smImpl hL).le (by rw [mul_inv_cancel₀ n]; exact one_mem _)
    rw [submoduleEqZero_8 (smImpl h2), submoduleEqZero_8 (smImpl hL), mul_inv_cancel₀ n, submoduleEqW] at this
    exact pow_ne_zero 2 (mul_ne_zero (fun c : z = 0 => h.matrixInProof_49 ez (by rw [c]; exact zero_mem _)) (mul_ne_zero (mul_ne_zero (ez 0 (by decide)).1
      (ez 1 (by decide)).1) (ez 2 (by decide)).1)) (by linear_combination -this)
  obtain ⟨r, hr, e, -⟩ := submoduleSubfieldEqSubmodule (η := η) (boundDualNumber S d (h.fr d)) h.pt (by decide) (by decide) (h.hH d).1
  have b := S.finsuppStrictBound.map_add_le ((xLeY hr e).trans h2) ((xLeY ((sumEqSubmodule h.pt).2 0 (by decide)).2.1.le rfl).trans a)
  rw [sub_add_cancel, map_mul, h.pt.hasDerivAtGtAeval, mul_one] at b
  obtain ⟨g, hg, eg⟩ := polynomialDvdP h.pt.subringInProof_22
  refine ⟨a, (xLeY (y := 2 * submoduleSubfield E u θ η (S.δ d) 0) (mul_mem (mul_mem (h.pt.M1Impl h.hz).le hg) h.pt.valuationSubringMembership)
    (by rw [Yc]; linear_combination subalgebraInProof_6 E u * submoduleSubfield E u θ η (S.δ d) 0 / 7 * eg)).trans_lt ?_⟩
  rw [map_mul]
  exact (mul_le_mul' le_rfl b).trans_lt (mul_lt_of_lt_one_left
    ((zero_lt_iff.2 (S.finsuppStrictBound.ne_zero_iff.2 two_ne_zero)).trans_le h2) h.pt.two)
theorem jjImpl (d : S.Dir) : S.w d (NumberFieldIsCMCondition E u (S.δ d)) ≤ S.w d 2 := by
  obtain ⟨u1, primrecGtUnpair⟩ := sumEqSubmodule h.pt
  have a : ∀ i, i ≠ 3 → S.w d (q d (germFilter u i) / germFilter u i ^ 2) ≤ 1 ∧ subringIdentityColIdentity E u i 3 ∈ (S.w d).valuationSubring := fun i hi => by
    obtain ⟨c, e⟩ := h.addBound_2 i
    refine ⟨?_, (isOpenMemTarget S d (((primrecGtUnpair i hi).1.trans_lt h.pt.two).trans_eq (h.pt.un i 3 hi).symm)).trans_le ?_⟩
    · rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((S.w d).ne_zero_iff.2 (h.pt.toDt.g0Impl i))) 2)]
      exact (h.fr d).bound _
    · rw [e, algebraMapIdentity_66, ← e]; exact (h.pt.un i 3 hi).le
  have H := yStrictBound S d normRightCongrRight (h.hH d).1
  rw [natDegreeIdentity, h.pt.toDt.existsIsIntegralStar, h.pt.toDt.existsIsIntegralStar] at H
  obtain ⟨a1, a2⟩ := a 0 (by decide)
  obtain ⟨a3, a4Impl⟩ := a 1 (by decide)
  have := h.pt.toDt.g0Impl 0; have := h.pt.toDt.g0Impl 1
  refine xLeY (r := LevelSeven.jjImpl E (S.δ d) (germFilter u 0) (germFilter u 1)) (evalMemPow ((congrArg (S.w d) (by ring)).trans_le
    ((S.w d).map_sub_le H.le (add_mem (s := (S.w d).valuationSubring) (add_mem (mul_mem a1 (pow_mem a4Impl 2))
      (mul_mem a3 (pow_mem a2 2))) (mul_mem a2 a4Impl))))) ?_
  simp only [NumberFieldIsCMCondition, LevelSeven.jjImpl, symbol, h.pt.toDt.AevalCondition_6]
  field_simp
theorem exit (cm : PrimrecSuccBaseCondition S ∅) {y : K} {L : F} (h2 : 2 * ι y ∈ S.finsuppStrictBound.valuationSubring) (hL : L ∈ S.finsuppStrictBound.valuationSubring)
    (h0 : S.finsuppStrictBound (2 * ι y) = 1 ∨ S.finsuppStrictBound L = 1) (hl : ∀ d, S.finsuppStrictBound (submoduleInProof_19 E u θ η (S.δ d) * ι y - L) < 1)
    (hA : ∀ d, (∀ i, S.w d (germFilter u i) = 1) → S.w d L ≤ 1 ∧ S.w d (submoduleSubfield E u θ η (S.δ d) 1 * ι y) ≤ 1)
    (hP : ∀ d, ∃ j, S.w d (germFilter u 0 * germFilter u 1 * germFilter u 2 * L ^ 4) ≤ S.w d (germFilter u j) ^ 4) :
    ∃ d i, S.w d (germFilter u i) < 1 ∧ (∀ j, S.w d (germFilter u j) ≤ 1) ∧ 1 ≤ S.w d (germFilter u 0 * germFilter u 1 * germFilter u 2 * L ^ 4) := by
  obtain ⟨u1, primrecGtUnpair⟩ := sumEqSubmodule h.pt
  obtain ⟨s, k, hs⟩ := h.hs
  obtain ⟨z, e0, ez⟩ := aevalNeIdeal h.pt
  have two := trdegBound_3 (S := S)
  have g0Impl : germFilter u 0 ∈ S.finsuppStrictBound.valuationSubring := (u1 0).le
  have g1 : germFilter u 1 ∈ S.finsuppStrictBound.valuationSubring := (u1 1).le
  have g2 : germFilter u 2 ∈ S.finsuppStrictBound.valuationSubring := (u1 2).le
  have isoInProof_2 : germFilter u 0 * germFilter u 1 * germFilter u 2 * L ^ 4 ∈ S.finsuppStrictBound.valuationSubring := by vr
  have matrixVandermondeEq : ∀ d i, val d (submoduleInProof_2 S (germFilter u i)) = S.w d (germFilter u i) := fun d i => morGtIdentity_2 d (u1 i)
  have c0 : submoduleInProof_2 S (θ 0 - θ 3) ∈ (tosubmoduleCompletion cm).C := h.submoduleMembership_4 0 (by decide)
  have c1 : submoduleInProof_2 S (θ 1 - θ 3) ∈ (tosubmoduleCompletion cm).C := h.submoduleMembership_4 1 (by decide)
  have c3Impl : submoduleInProof_2 S (θ 2 - θ 3) ∈ (tosubmoduleCompletion cm).C := h.submoduleMembership_4 2 (by decide)
  have subIffAsIdeal : submoduleInProof_2 S (2 * ι y) ∈ (tosubmoduleCompletion cm).C := ⟨2 * y, by rwa [map_mul, map_ofNat], by rw [map_mul, map_ofNat]⟩
  have matrixInProof_23 : ∀ i, submoduleInProof_2 S (ι (k i)) ∈ (tosubmoduleCompletion cm).C := fun i => by
    by_cases c : S.finsuppStrictBound (ι (k i)) ≤ 1
    exacts [⟨_, c, rfl⟩, by rw [submoduleInProof_2, dif_neg c]; exact zero_mem _]
  have toFunInvFun_3 : ∀ d j, S.w d (germFilter u j) ≤ max 1 (val d z) := fun d j => by
    rw [← matrixVandermondeEq]
    rcases eq_or_ne j 3 with rfl | hj
    · rw [h.continuousLinearMapInProof, map_one]; exact le_max_left _ _
    · have c : submoduleInProof_2 S (θ j - θ 3) ∈ (tosubmoduleCompletion cm).C := h.submoduleMembership_4 j hj
      rw [(ez j hj).2, ← pow_one (max _ _)]
      exact (show (tosubmoduleCompletion cm).H z 1 (1 + submoduleInProof_2 S (θ j - θ 3) * z) by hh) d
  have mulBoundInProof_3 : submoduleInProof_2 S (subalgebraInProof_6 E u)⁻¹ * (submoduleInProof_2 S (θ 0 - θ 3) * submoduleInProof_2 S (θ 1 - θ 3) * submoduleInProof_2 S (θ 2 - θ 3)) = 1 := by
    have oneMemPow : subringIdentityColIdentity E u 1 3 ∈ S.finsuppStrictBound.valuationSubring := h.pt.hasDerivAtGtAeval.le
    have powBoundInProof : subringIdentityColIdentity E u 2 3 ∈ S.finsuppStrictBound.valuationSubring := h.pt.b1Impl.le
    have monomialOrder : subalgebraInProof_6 E u ∈ S.finsuppStrictBound.valuationSubring := (h.pt.M1Impl h.hz).le
    have a := submoduleEqZero_8 ((h.pt.coreInProof_2 h.hz).trans_lt h.pt.two)
    rw [sub_neg_eq_add] at a
    simp (disch := vr) only [submoduleIdentity_74, submoduleIdentity_105, smulApplyMulSmulCommEq, submoduleMatrix_63, submoduleEqZero_12, submoduleEqZero_3, submoduleEqW] at a
    rw [(primrecGtUnpair 1 (by decide)).2.2, (primrecGtUnpair 2 (by decide)).2.2] at a
    rw [e0]
    c2 two, submoduleIdentity_24 (h.pt.M1Impl h.hz) + submoduleInProof_2 S (subalgebraInProof_6 E u)⁻¹ * a
  have toNNRealSubmodule := right_ne_zero_of_mul (mulBoundInProof_3.trans_ne one_ne_zero)
  have three : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i, P i := fun a b c i => by
    fin_cases i
    exacts [a, b, c]
  obtain ⟨d, i, b1Impl, b2Impl⟩ := addEqOne_14 (G := tosubmoduleCompletion cm) (P := submoduleInProof_2 S (germFilter u 0 * germFilter u 1 * germFilter u 2 * L ^ 4))
    (t := ![submoduleInProof_2 S (θ 0 - θ 3), submoduleInProof_2 S (θ 1 - θ 3), submoduleInProof_2 S (θ 2 - θ 3)]) (h.matrixInProof_49 ez)
    (three ⟨c0, (ez 0 (by decide)).1⟩ ⟨c1, (ez 1 (by decide)).1⟩ ⟨c3Impl, (ez 2 (by decide)).1⟩) e0
    (pow_mem (mul_mem (mul_mem subIffAsIdeal (mul_mem (mul_mem c0 c1) c3Impl)) (add_mem (add_mem (matrixInProof_23 0) (matrixInProof_23 1)) (matrixInProof_23 2))) 4)
    (mul_mem (pow_mem subIffAsIdeal 2) (pow_mem (mul_mem (mul_mem c0 c1) c3Impl) 3))
    (fun (d : S.Dir) => by
      obtain ⟨j, hj⟩ := hP d
      exact ((morGtBound_2 d isoInProof_2).trans hj).trans (pow_le_pow_left' (toFunInvFun_3 d j) 4))
    (by
      by_cases c : submoduleInProof_2 S (2 * ι y) = 0
      · refine Or.inr ⟨by rw [c]; ring, fun c' => ((submoduleEqZero isoInProof_2).1 c').ne ?_⟩
        rw [map_mul, map_mul, map_mul, map_pow, u1, u1, u1, h0.resolve_left ((submoduleEqZero h2).1 c).ne]; simp
      · exact Or.inl (mul_ne_zero (pow_ne_zero 2 c) (pow_ne_zero 3 toNNRealSubmodule)))
    (fun (d : S.Dir) hd => by
      have hd' : val d z < 1 := hd
      have k1Impl : ∀ {x}, x ∈ (tosubmoduleCompletion cm).C → x ∈ (val d).valuationSubring := fun c => (tosubmoduleCompletion cm).const d _ c
      have un : ∀ i, S.w d (germFilter u i) = 1 := fun i => by
        rw [← matrixVandermondeEq]
        rcases eq_or_ne i 3 with rfl | hi
        · rw [h.continuousLinearMapInProof, map_one]
        · rw [(ez i hi).2]
          refine Valuation.map_one_add_of_lt _ ?_
          rw [mul_comm, map_mul]; exact mul_lt_one_of_lt_of_le hd' (k1Impl (h.submoduleMembership_4 i hi))
      have k2Impl : ∀ {x}, S.w d x ≤ 1 → submoduleInProof_2 S x ∈ (val d).valuationSubring := fun c => (morGtBound_2 d (aMemIntermediateField_2 S d normRightCongrRight c)).trans c
      have IntermediateFieldFiniteDimensional_2 := S.finsuppStrictBound.map_add_le (hl d).le hL
      rw [sub_add_cancel] at IntermediateFieldFiniteDimensional_2
      have sc := injectiveEqAlgebraMap (k := fun i => ι (k i)) (maxChoiceMapMul S d) (boundDualNumber S d (h.fr d)) h.pt h.hz (hs d) (h.hH d) e0 ez h2 IntermediateFieldFiniteDimensional_2
        (aMemIntermediateField_2 S d normRightCongrRight (hA d un).2)
      rw [(submoduleIffToR IntermediateFieldFiniteDimensional_2 hL).2 (hl d)] at sc
      have m1 := k2Impl (hA d un).1
      have prodEqMul := k2Impl (hA d un).2
      have maxLeMaxRightMap := k2Impl (x := q d (germFilter u 1) * (germFilter u 1)⁻¹ ^ 2) (mul_mem (s := (S.w d).valuationSubring)
        (((h.fr d).bound _).trans (pow_le_one' (un 1).le 2)) (pow_mem (subsemiringDepEqMul (un 1)) 2))
      have modelInProof := k1Impl c1; have sizeInProof := k1Impl c3Impl; have modelInProof_3 := k1Impl subIffAsIdeal
      have lieInProof_5 := k1Impl (matrixInProof_23 0); have modelInProof_4 := k1Impl (matrixInProof_23 1); have modelInProof_5 := k1Impl (matrixInProof_23 2)
      have idealMvPolynomial : z ∈ (val d).valuationSubring := hd'.le
      have n1 := (ez 1 (by decide)).1
      show val d _ ≤ val d z ^ 4
      rw [← map_pow, smulApplyMulSmulCommEq (by vr) (by vr), smulApplyMulSmulCommEq (by vr) g2, smulApplyMulSmulCommEq g0Impl g1, submoduleMatrix_63 hL]
      simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [(ez 0 (by decide)).2, (ez 1 (by decide)).2, (ez 2 (by decide)).2] at sc ⊢
      rw [e0] at sc mulBoundInProof_3 ⊢
      generalize submoduleInProof_2 S (θ 1 - θ 3) = t1, submoduleInProof_2 S (θ 2 - θ 3) = t2, submoduleInProof_2 S L = l, submoduleInProof_2 S (2 * ι y) = e, submoduleInProof_2 S (ι (k 0)) = mvPolynomialInProof,
        submoduleInProof_2 S (ι (k 1)) = k1', submoduleInProof_2 S (ι (k 2)) = matrixIdentity_41, submoduleInProof_2 S (submoduleSubfield E u θ η (S.δ d) 1 * ι y) = x,
        submoduleInProof_2 S (q d (germFilter u 1) * (germFilter u 1)⁻¹ ^ 2) = n, submoduleInProof_2 S (subalgebraInProof_6 E u)⁻¹ = m at sc mulBoundInProof_3 m1 prodEqMul maxLeMaxRightMap modelInProof sizeInProof modelInProof_3 lieInProof_5 modelInProof_4 modelInProof_5 n1 ⊢
      obtain ⟨X, hX⟩ : ∃ X, X = ((t1 + t2) * t1 * t2) ^ 2 * (((t1 + t2) * t2) ^ 2 * (x ^ 2 + e ^ 2 * n) +
        e ^ 2 * ((t1 + t2) * t1 * t2 * t1 + (mvPolynomialInProof * (t1 + t2) + k1' * t1 + matrixIdentity_41 * t2) ^ 2)) := ⟨_, rfl⟩
      have hValuationSubringIdentity_7 : X ∈ (val d).valuationSubring := by rw [hX]; vr
      have s1 : ((1 + (t1 + t2) * z) * l) ^ 2 = z ^ 2 * X + e ^ 2 * ((t1 + t2) * t1 * t2) ^ 3 * z +
          (e * ((t1 + t2) * t1 * t2) * (mvPolynomialInProof + k1' + matrixIdentity_41)) ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 n1) (by
        c2 two, ((t1 + t2) * t1 * t2) ^ 2 * sc + (t1 * z) ^ 2 * hX +
          (t1 * (1 + (t1 + t2) * z) * l) ^ 2 * (m * ((t1 + t2) * t1 * t2) + 1) * mulBoundInProof_3)
      have subInProof_39 : e ^ 2 * ((t1 + t2) * t1 * t2) ^ 3 ∈ (val d).valuationSubring := by vr
      generalize e ^ 2 * ((t1 + t2) * t1 * t2) ^ 3 = b, e * ((t1 + t2) * t1 * t2) * (mvPolynomialInProof + k1' + matrixIdentity_41) = a at s1 subInProof_39 ⊢
      exact xLeY (r := (1 + (t1 + t2) * z) * (1 + t1 * z) * (1 + t2 * z) * (X ^ 2 + (t1 + t2) ^ 4 * l ^ 4) +
        b ^ 2 * (t1 ^ 2 + t1 * t2 + t2 ^ 2 + (t1 + t2) * t1 * t2 * z)) (by vr) (by
        c2 two, (1 + (t1 + t2) * z) * (1 + t1 * z) * (1 + t2 * z) *
          (((1 + (t1 + t2) * z) * l) ^ 2 + z ^ 2 * X + b * z + a ^ 2) * s1))
  change S.Dir at d
  obtain ⟨j, hj, b3Impl⟩ : ∃ j, j ≠ 3 ∧ val d (1 + submoduleInProof_2 S (θ j - θ 3) * z) < 1 := by
    fin_cases i
    exacts [⟨0, by decide, b1Impl⟩, ⟨1, by decide, b1Impl⟩, ⟨2, by decide, b1Impl⟩]
  have z1Impl := (val d).map_sub_le b3Impl.le (val d).map_one.le
  rw [add_sub_cancel_left, map_mul, show val d (submoduleInProof_2 S (θ j - θ 3)) = 1 from
    submoduleCompletion.mvPolynomialIdentity (G := tosubmoduleCompletion cm) (h.submoduleMembership_4 j hj) (ez j hj).1 d, one_mul] at z1Impl
  rw [← (ez j hj).2, matrixVandermondeEq] at b3Impl
  exact ⟨d, j, b3Impl, fun j => (toFunInvFun_3 d j).trans (max_le le_rfl z1Impl), b2Impl.ge.trans (morGtBound_2 d isoInProof_2)⟩
end ValuationSubringValuationSubringData

end Arithmetic.FourTermFunctionFields
