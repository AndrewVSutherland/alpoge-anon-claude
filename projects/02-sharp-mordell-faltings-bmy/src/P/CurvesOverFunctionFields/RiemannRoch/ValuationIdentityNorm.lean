import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical
open Polynomial IntermediateField

section MvPolynomialPolynomialConstBallData

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

private theorem aNeValuationIdentity (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (P : PlaceImpl k F) {n : ℤ} {a b : F}
    (h : P.oneLeFinrank n (a - b)) (hb : b ≠ 0) (hbnImpl : P.valuationIdentity b < n) : a ≠ 0 ∧ P.valuationIdentity a = P.valuationIdentity b := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_sub] at h
    rcases h with h | h
    · exact hb (neg_eq_zero.mp h)
    · rw [P.valuationIdentityIdentity_6 hM] at h
      omega
  refine ⟨ha, le_antisymm ?_ ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have h1 : P.oneLeFinrank (P.valuationIdentity b + 1) a := Or.inr (by omega)
    have h2 : P.oneLeFinrank (P.valuationIdentity b + 1) (a - b) := P.leTransInProof (by omega) h
    have h3 := P.subEqAddNeg hM hA h1 h2
    rw [sub_sub_cancel] at h3
    rcases h3 with h3 | h3
    · exact hb h3
    · omega
  · have h1 : P.oneLeFinrank (P.valuationIdentity b) (a - b) := P.leTransInProof hbnImpl.le h
    have h2 := hA k F P (P.valuationIdentity b) _ _ h1 (Or.inr le_rfl)
    rw [sub_add_cancel] at h2
    exact (P.valuationIdentityIff ha).mp h2

private theorem cardGt_6 (hM : PlaceValuationIdentityCondition_2) (P : PlaceImpl k F) {ι : Type} (s : Finset ι) (x : ι → F)
    (hx : ∀ i ∈ s, x i ≠ 0) : P.valuationIdentity (∏ i ∈ s, x i) = ∑ i ∈ s, P.valuationIdentity (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [P.valuationIdentityIffExp hM]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      hM k F P _ _ (hx j (Finset.mem_insert_self j s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hx i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hx i (Finset.mem_insert_of_mem hi)]

private theorem valuationIdentityEqZero_33 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hP : PlaceValuationIdentityCondition_5)
    (hW : PlaceCondition_5) (S : Finset (PlaceImpl k F)) (Q : PlaceImpl k F) :
    ∃ π : F, π ≠ 0 ∧ Q.valuationIdentity π = 1 ∧ ∀ Q' ∈ S, Q' ≠ Q → Q'.valuationIdentity π = 0 := by
  obtain ⟨π, hπ⟩ := hW k F (insert Q S) (fun R => if R = Q then R.aevalIff_4 else 1)
    (fun R => if R = Q then 2 else 1)
  have hQ := hπ Q (Finset.mem_insert_self Q S)
  simp only [↓reduceIte] at hQ
  have hparImpl := Q.evalIdentity_6 hP
  obtain ⟨hValueNeZero, hAlgebraicNumbersEqBy_3⟩ := aNeValuationIdentity hM hA Q hQ (Q.aevalIffNeZero hP) (by omega)
  refine ⟨π, hValueNeZero, hAlgebraicNumbersEqBy_3.trans hparImpl, fun Q' hQ' hNeInProof => ?_⟩
  have h := hπ Q' (Finset.mem_insert_of_mem hQ')
  simp only [hNeInProof, ↓reduceIte] at h
  have h1 := Q'.valuationIdentityIffExp hM
  rw [(aNeValuationIdentity hM hA Q' h one_ne_zero (by omega)).2, h1]

private theorem wIdentity_39 (hM : PlaceValuationIdentityCondition_2) (hR : PlaceCondition_3) (hP : PlaceValuationIdentityCondition_5)
    (P : PlaceImpl k F) (W : ValuationSubring F) (hle : P.R ≤ W) (hW : W ≠ ⊤) : W = P.R := by
  by_contra hNeInProof
  obtain ⟨a, haW, hAsIdealIffValuation⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle (Ne.symm hNeInProof))
  have ha0 : a ≠ 0 := fun h => hAsIdealIffValuation (h ▸ P.R.zero_mem)
  have hPrimrecSuccEqZero_4 : P.valuationIdentity a < 0 := by
    have h := (hR k F P a).not.mp hAsIdealIffValuation
    simp only [PlaceImpl.oneLeFinrank, not_or, not_le] at h
    exact h.2
  have ht1Impl : P.valuationIdentity P.aevalIff_4 = 1 := P.evalIdentity_6 hP
  have ht0Impl : P.aevalIff_4 ≠ 0 := P.aevalIffNeZero hP
  have hmem : ∀ x : F, x ≠ 0 → 0 ≤ P.valuationIdentity x → x ∈ P.R :=
    fun x _ h => (hR k F P x).mpr (Or.inr h)
  have hPowEqPowLePowRight_55 : ∀ n : ℕ, P.aevalIff_4 ^ n ∈ P.R := fun n =>
    hmem _ (pow_ne_zero _ ht0Impl) (by rw [P.orderIdentity_3 hM ht0Impl, ht1Impl]; positivity)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = -P.valuationIdentity a := ⟨(-P.valuationIdentity a).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hu0 : a * P.aevalIff_4 ^ (m + 1) ≠ 0 := mul_ne_zero ha0 (pow_ne_zero _ ht0Impl)
  have onePosFinrank : P.valuationIdentity (a * P.aevalIff_4 ^ (m + 1)) = 0 := by
    rw [hM k F P _ _ ha0 (pow_ne_zero _ ht0Impl), P.orderIdentity_3 hM ht0Impl, ht1Impl]
    omega
  have hUnitsIdentity : (a * P.aevalIff_4 ^ (m + 1))⁻¹ ∈ P.R :=
    hmem _ (inv_ne_zero hu0) (by rw [P.orderIdentity hM hu0, onePosFinrank]; simp)
  have hAlgOfSizeIdentity : P.aevalIff_4⁻¹ ∈ W := by
    have h : P.aevalIff_4⁻¹ = a * P.aevalIff_4 ^ m * (a * P.aevalIff_4 ^ (m + 1))⁻¹ := by
      field_simp
      ring
    rw [h]
    exact mul_mem (mul_mem haW (hle (hPowEqPowLePowRight_55 _))) (hle hUnitsIdentity)
  apply hW
  rw [eq_top_iff]
  intro b _
  by_cases hb0Impl : b = 0
  · rw [hb0Impl]
    exact W.zero_mem
  by_cases hobImpl : 0 ≤ P.valuationIdentity b
  · exact hle (hmem b hb0Impl hobImpl)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = -P.valuationIdentity b := ⟨(-P.valuationIdentity b).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hbt : b * P.aevalIff_4 ^ j ∈ P.R :=
    hmem _ (mul_ne_zero hb0Impl (pow_ne_zero _ ht0Impl))
      (by rw [hM k F P _ _ hb0Impl (pow_ne_zero _ ht0Impl), P.orderIdentity_3 hM ht0Impl, ht1Impl]; omega)
  have h : b = b * P.aevalIff_4 ^ j * P.aevalIff_4⁻¹ ^ j := by
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0Impl, one_pow, mul_one]
  rw [h]
  exact mul_mem (hle hbt) (pow_mem hAlgOfSizeIdentity j)

end MvPolynomialPolynomialConstBallData

section Ext

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IrreducibleSubmoduleCondition k F] [IrreducibleSubmoduleCondition k E]

omit [IrreducibleSubmoduleCondition k F] [IrreducibleSubmoduleCondition k E] in
private theorem algebraMapIff_51 {P : PlaceImpl k F} {Q : PlaceImpl k E} (hQ : Q.finitePlaceEqFinrank F = P) (a : F) :
    a ∈ P.R ↔ algebraMap F E a ∈ Q.R := by
  subst hQ
  exact ValuationSubring.mem_comap

omit [IrreducibleSubmoduleCondition k E] in
private theorem isIntegralInProof_5 (hM : PlaceValuationIdentityCondition_2) (hR : PlaceCondition_3) (hP : PlaceValuationIdentityCondition_5)
    (P : PlaceImpl k F) [Algebra P.R E] [IsScalarTower P.R F E] (f : E)
    (hf : ∀ Q : PlaceImpl k E, Q.finitePlaceEqFinrank F = P → f ∈ Q.R) : IsIntegral P.R f := by
  by_contra hfi
  have hAlgebraMapEqAeval_2 : f ∉ (integralClosure P.R E).toSubring := fun h => hfi h
  obtain ⟨V, dvdRefl, hfVImpl⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hAlgebraMapEqAeval_2
  have himgImpl : ∀ a : F, a ∈ P.R → algebraMap F E a ∈ V := by
    intro a ha
    apply dvdRefl
    have h : algebraMap F E a = algebraMap P.R E ⟨a, ha⟩ := by
      rw [IsScalarTower.algebraMap_apply P.R F E]
      rfl
    rw [h]
    exact isIntegral_algebraMap
  let Q : PlaceImpl k E :=
    { R := V
      hAlgebraMapMemR := fun c => by
        rw [IsScalarTower.algebraMap_apply k F E]
        exact himgImpl _ (P.hAlgebraMapMemR c)
      ne_top := fun h => hfVImpl (h ▸ ValuationSubring.mem_top f) }
  have hQ : Q.finitePlaceEqFinrank F = P := by
    apply PlaceImpl.pEqQ
    exact wIdentity_39 hM hR hP P _
      (fun a ha => ValuationSubring.mem_comap.mpr (himgImpl a ha)) (comapNeTop Q)
  exact hfVImpl (hf Q hQ)

private theorem valuationIdentityPos_6 (hM : PlaceValuationIdentityCondition_2) (hR : PlaceCondition_3) (hP : PlaceValuationIdentityCondition_5)
    (hAintInProof : FiniteDimensionalPlaceCondition) (P : PlaceImpl k F) {f : E} (rEqZero : f ≠ 0)
    (hf : ∀ Q : PlaceImpl k E, Q.finitePlaceEqFinrank F = P → f ∈ Q.R) :
    0 ≤ P.valuationIdentity (Algebra.norm F f) ∧
      ∀ Q : PlaceImpl k E, Q.finitePlaceEqFinrank F = P → 0 < Q.valuationIdentity f → 0 < P.valuationIdentity (Algebra.norm F f) := by
  let : Algebra P.R E := ((algebraMap F E).comp (algebraMap P.R F)).toAlgebra
  have : IsScalarTower P.R F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx : IsIntegral P.R f := isIntegralInProof_5 hM hR hP P f hf
  have hxF : IsIntegral F f := hx.tower_top
  have hminImpl : minpoly F f = (minpoly P.R f).map (algebraMap P.R F) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' F hx
  have hcoeff : (minpoly F f).coeff 0 = algebraMap P.R F ((minpoly P.R f).coeff 0) := by
    rw [hminImpl, Polynomial.coeff_map]
  set c : F := algebraMap P.R F ((minpoly P.R f).coeff 0) with hc
  have hc0 : c ≠ 0 := by rw [← hcoeff]; exact minpoly.coeff_zero_ne_zero hxF rEqZero
  have hnorm : Algebra.norm F f =
      ((-1) ^ (minpoly F f).natDegree * c) ^ Module.finrank F⟮f⟯ E := by
    rw [Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hxF,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen hxF, minpoly_gen,
      adjoin.powerBasis_dim, hcoeff]
  have hm : 0 < Module.finrank F⟮f⟯ E := Module.finrank_pos
  have hLtInProof_10 : ((-1 : F) ^ (minpoly F f).natDegree) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hordImpl : P.valuationIdentity (Algebra.norm F f) = (Module.finrank F⟮f⟯ E : ℤ) * P.valuationIdentity c := by
    rw [hnorm, P.orderIdentity_3 hM (mul_ne_zero hLtInProof_10 hc0), hM k F P _ _ hLtInProof_10 hc0,
      P.orderIdentity_3 hM (neg_ne_zero.mpr one_ne_zero), P.valuationIdentityEqZero_5 hM]
    ring
  have hcR : c ∈ P.R := ((minpoly P.R f).coeff 0).2
  have hValuationIdentityEqResolveLeft : 0 ≤ P.valuationIdentity c := ((hR k F P c).mp hcR).resolve_left hc0
  refine ⟨by rw [hordImpl]; positivity, fun Q hQ hpos => ?_⟩
  set g : E := aeval f (minpoly P.R f).divX with hg
  have heq : f * g + algebraMap F E c = 0 := by
    have h := minpoly.aeval P.R f
    rw [← X_mul_divX_add (minpoly P.R f), map_add, map_mul, aeval_X, aeval_C,
      IsScalarTower.algebraMap_apply P.R F E] at h
    exact h
  have hMulBound_24 : g ∈ Q.R := by
    rw [hg, aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply P.R F E]
    refine mul_mem ?_ (pow_mem ?_ _)
    · exact (algebraMapIff_51 hQ _).mp ((minpoly P.R f).divX.coeff i).2
    · exact hf Q hQ
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_add, map_eq_zero_iff _ (algebraMap F E).injective] at heq
    exact hc0 heq
  have hDivNonnegIdentity_2 : 0 ≤ Q.valuationIdentity g := ((hR k E Q g).mp hMulBound_24).resolve_left hg0
  have hMulLeJ : algebraMap F E c = -(f * g) := by linear_combination heq
  have h1 : Q.valuationIdentity (algebraMap F E c) = Q.valuationIdentity f + Q.valuationIdentity g := by
    rw [hMulLeJ, Q.valuationIdentityIdentity_6 hM, hM k E Q f g rEqZero hg0]
  have h2 : Q.valuationIdentity (algebraMap F E c) = (Q.hasDerivAtEqEta F : ℤ) * P.valuationIdentity c := by
    rw [hAintInProof k F E Q c hc0, hQ]
  have hcpos : 0 < P.valuationIdentity c := by
    rcases hValuationIdentityEqResolveLeft.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, mul_zero] at h2
      omega
  rw [hordImpl]
  positivity

end Ext

theorem valuationIdentityNorm : PlaceConditionCondition_30 := by
  intro hSR hAintInProof _ hM hA _ hR hP _ hW k F E _ _ _ _ _ _ _ _ _ _ P f hf
  obtain ⟨S, hS, hsum⟩ := hSR k F E P
  refine ⟨S, hS, ?_⟩
  have hValuationIdentityIdentity_13 : ∀ x y : E, x ≠ 0 → y ≠ 0 → P.valuationIdentity (Algebra.norm F (x * y)) =
      P.valuationIdentity (Algebra.norm F x) + P.valuationIdentity (Algebra.norm F y) := fun x y hx hy => by
    rw [map_mul]
    exact hM k F P _ _ (Algebra.norm_ne_zero_iff.mpr hx) (Algebra.norm_ne_zero_iff.mpr hy)
  have hNormIdentity_10 : ∀ x : E, Algebra.norm F x⁻¹ = (Algebra.norm F x)⁻¹ := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul, inv_mul_cancel₀ hx, map_one]
  have hValuationIdentityIdentity_51 : ∀ (x : E) (n : ℤ), x ≠ 0 → P.valuationIdentity (Algebra.norm F (x ^ n)) =
      n * P.valuationIdentity (Algebra.norm F x) := fun x n hx => by
    rw [map_zpow' (Algebra.norm F) hNormIdentity_10, P.valuationIdentityIdentity hM (Algebra.norm_ne_zero_iff.mpr hx)]
  have hreg : ∀ g : E, (∀ Q ∈ S, 0 ≤ Q.valuationIdentity g) → ∀ Q : PlaceImpl k E, Q.finitePlaceEqFinrank F = P → g ∈ Q.R :=
    fun g h Q hQ => (hR k E Q g).2 (Or.inr (h Q ((hS Q).1 hQ)))
  have hunit : ∀ u : E, u ≠ 0 → (∀ Q ∈ S, Q.valuationIdentity u = 0) → P.valuationIdentity (Algebra.norm F u) = 0 := by
    intro u hu h
    have h1 := (valuationIdentityPos_6 hM hR hP hAintInProof P hu
      (hreg u fun Q hQ => (h Q hQ).ge)).1
    have h2 := (valuationIdentityPos_6 hM hR hP hAintInProof P (inv_ne_zero hu)
      (hreg u⁻¹ fun Q hQ => by rw [Q.orderIdentity hM hu, h Q hQ]; rfl)).1
    rw [hNormIdentity_10, P.orderIdentity hM (Algebra.norm_ne_zero_iff.mpr hu)] at h2
    omega
  have hπ : ∀ Q ∈ S, ∃ π : E, π ≠ 0 ∧ Q.valuationIdentity π = 1 ∧ ∀ Q' ∈ S, Q' ≠ Q → Q'.valuationIdentity π = 0 :=
    fun Q _ => valuationIdentityEqZero_33 hM hA hP hW S Q
  choose! π hValueNeZero primrecSuccPolynomial hAsIdealNotMem using hπ
  have hValuationIdentityIdentity_5 : ∀ Q ∈ S, ∀ Q' ∈ S, Q'.valuationIdentity (π Q) = if Q' = Q then 1 else 0 := by
    intro Q hQ Q' hQ'
    split_ifs with h
    · rw [h, primrecSuccPolynomial Q hQ]
    · exact hAsIdealNotMem Q hQ Q' hQ' h
  have hc1 : ∀ Q ∈ S, 1 ≤ P.valuationIdentity (Algebra.norm F (π Q)) := by
    intro Q hQ
    have := (valuationIdentityPos_6 hM hR hP hAintInProof P (hValueNeZero Q hQ)
      (hreg _ fun Q' hQ' => by rw [hValuationIdentityIdentity_5 Q hQ Q' hQ']; split_ifs <;> norm_num)).2 Q
      ((hS Q).2 hQ) (by rw [primrecSuccPolynomial Q hQ]; norm_num)
    omega
  have hkeyImpl : ∀ g : E, g ≠ 0 → P.valuationIdentity (Algebra.norm F g) =
      ∑ Q ∈ S, Q.valuationIdentity g * P.valuationIdentity (Algebra.norm F (π Q)) := by
    intro g hg
    set w : E := ∏ Q ∈ S, π Q ^ Q.valuationIdentity g with hw
    have hw0 : w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun Q hQ => zpow_ne_zero _ (hValueNeZero Q hQ)
    have hSubalgebraEqLog : ∀ Q' ∈ S, Q'.valuationIdentity w = Q'.valuationIdentity g := by
      intro Q' hQ'
      rw [hw, cardGt_6 hM Q' S _ fun Q hQ => zpow_ne_zero _ (hValueNeZero Q hQ)]
      rw [Finset.sum_eq_single Q']
      · rw [Q'.valuationIdentityIdentity hM (hValueNeZero Q' hQ'), primrecSuccPolynomial Q' hQ', mul_one]
      · intro Q hQ hNeInProof
        rw [Q'.valuationIdentityIdentity hM (hValueNeZero Q hQ), hAsIdealNotMem Q hQ Q' hQ' (Ne.symm hNeInProof), mul_zero]
      · intro h; exact absurd hQ' h
    have hu0 : g * w⁻¹ ≠ 0 := mul_ne_zero hg (inv_ne_zero hw0)
    have hu : P.valuationIdentity (Algebra.norm F (g * w⁻¹)) = 0 := by
      refine hunit _ hu0 fun Q' hQ' => ?_
      rw [hM k E Q' _ _ hg (inv_ne_zero hw0), Q'.orderIdentity hM hw0, hSubalgebraEqLog Q' hQ']
      ring
    have hEvalEqZero : P.valuationIdentity (Algebra.norm F g) = P.valuationIdentity (Algebra.norm F (g * w⁻¹ * w)) := by
      rw [inv_mul_cancel_right₀ hw0]
    rw [hEvalEqZero, hValuationIdentityIdentity_13 _ _ hu0 hw0, hu, zero_add, hw, map_prod,
      cardGt_6 hM P S _ fun Q hQ => Algebra.norm_ne_zero_iff.mpr (zpow_ne_zero _ (hValueNeZero Q hQ))]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    exact hValuationIdentityIdentity_51 _ _ (hValueNeZero Q hQ)
  set t : F := P.aevalIff_4 with ht
  have ht1Impl : P.valuationIdentity t = 1 := P.evalIdentity_6 hP
  have ht0Impl : t ≠ 0 := P.aevalIffNeZero hP
  have hQMembership : ∀ Q ∈ S, Q.valuationIdentity (algebraMap F E t) = Q.hasDerivAtEqEta F := by
    intro Q hQ
    rw [hAintInProof k F E Q t ht0Impl, (hS Q).2 hQ, ht1Impl, mul_one]
  have isDedekindDomainHeightOneSpectrum_8 : ∀ Q ∈ S, 0 < Q.hasDerivAtEqEta F := by
    intro Q hQ
    by_contra h0
    have h0Impl : Q.hasDerivAtEqEta F = 0 := by omega
    have hordImpl : Q.valuationIdentity (algebraMap F E t) = 0 := by rw [hQMembership Q hQ, h0Impl]; rfl
    have hmem : algebraMap F E t⁻¹ ∈ Q.R := by
      rw [map_inv₀]
      refine (hR k E Q _).2 (Or.inr ?_)
      rw [Q.orderIdentity hM ((_root_.map_ne_zero _).mpr ht0Impl), hordImpl]; rfl
    have hP' := (hR k F P t⁻¹).1 ((algebraMapIff_51 ((hS Q).2 hQ) t⁻¹).2 hmem)
    rcases hP' with h | h
    · exact inv_ne_zero ht0Impl h
    · rw [P.orderIdentity hM ht0Impl, ht1Impl] at h; omega
  have hdegImpl := hkeyImpl (algebraMap F E t) ((_root_.map_ne_zero _).mpr ht0Impl)
  rw [Algebra.norm_algebraMap, P.orderIdentity_3 hM ht0Impl, ht1Impl, mul_one] at hdegImpl
  have hsum' : ∑ Q ∈ S, (Q.hasDerivAtEqEta F : ℤ) * (P.valuationIdentity (Algebra.norm F (π Q)) - 1) = 0 := by
    have h1 : ((∑ Q ∈ S, Q.hasDerivAtEqEta F : ℕ) : ℤ) = (Module.finrank F E : ℤ) := by rw [hsum]
    push_cast at h1
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [h1, hdegImpl]
    rw [sub_eq_zero]
    exact Finset.sum_congr rfl fun Q hQ => by rw [hQMembership Q hQ]
  have hc : ∀ Q ∈ S, P.valuationIdentity (Algebra.norm F (π Q)) = 1 := by
    intro Q hQ
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun Q hQ =>
      mul_nonneg (by positivity) (sub_nonneg.mpr (hc1 Q hQ))).1 hsum' Q hQ
    rcases mul_eq_zero.1 h with h | h
    · have := isDedekindDomainHeightOneSpectrum_8 Q hQ; omega
    · omega
  rw [hkeyImpl f hf]
  exact Finset.sum_congr rfl fun Q hQ => by rw [hc Q hQ, mul_one]

end Arithmetic.FunctionFieldCurves
