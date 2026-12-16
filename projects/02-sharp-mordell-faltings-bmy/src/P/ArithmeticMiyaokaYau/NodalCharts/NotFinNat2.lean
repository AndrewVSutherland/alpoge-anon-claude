import P.ArithmeticMiyaokaYau.NodalCharts.Split
import P.ArithmeticMiyaokaYau.NodalCharts.RevAtLeCOfNat

noncomputable section

namespace Arithmetic.Parshin.SlopeInequality.MaxDepthApplyRulesTheory

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting Val DataImpl
open notInPrime (split powDvdIdeal)
open scoped NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem valuationLeMul (V : ValuationSubring K) {c s x a : K} (hc : c ∈ V) (hx : x ≠ 0) (ha : a ≠ 0)
    (e : a = x ^ 8 - c * x ^ 6 - x ^ 2 + c) (h0 : V.valuation (6 * (1 - c ^ 3) ^ 2) = 1)
    (h1 : (1 / x) ^ 2 * (s * a) ∈ V) (h2 : (x * (8 * x ^ 6 - 6 * c * x ^ 4 - 2) / a) ^ 2 * (s * a) ∈ V) : s ∈ V := by
  have aux {u : K} (hu : V.valuation u = 1) (h : u * s ∈ V) : s ∈ V := by
    rwa [← V.valuation_le_one_iff, map_mul, hu, one_mul, V.valuation_le_one_iff] at h
  by_cases h : x ∈ V
  · have h3 : s * (8 * x ^ 6 - 6 * c * x ^ 4 - 2) ∈ V := by
      rw [← V.valuation_le_one_iff, ← pow_le_one_iff two_ne_zero, ← map_pow, V.valuation_le_one_iff]
      convert mul_mem h1 h2 using 1
      field_simp
    refine aux h0 ?_
    convert add_mem (mul_mem (mul_mem (zModIff hc h).1 (pow_mem h 2)) h1) (mul_mem (zModIff hc h).2 h3) using 1
    rw [← normIdentity_2 c x, ← e]
    field_simp
  · have h3 := (V.mem_or_inv_mem x).resolve_left h
    have h4 : V.valuation x⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.mp ((V.valuation_le_one_iff x).not.mpr h))
    have h5 : c * x⁻¹ ^ 7 - x⁻¹ ^ 5 - c * x⁻¹ ∈ V := by apply_rules [sub_mem, mul_mem, pow_mem]
    refine aux (V.valuation.map_one_add_of_lt (x := x⁻¹ * (c * x⁻¹ ^ 7 - x⁻¹ ^ 5 - c * x⁻¹)) ?_) ?_
    · rw [map_mul]
      exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).mpr h5)).trans_lt h4
    · convert mul_mem h1 (pow_mem h3 6) using 1
      rw [e]
      field_simp
      ring

theorem tendstoBound (X : Frame k K) (c : ℕ) :
    X.D (X.x ^ 8 - c * X.x ^ 6 - X.x ^ 2 + c) = X.x * (8 * X.x ^ 6 - 6 * c * X.x ^ 4 - 2) := by
  simp only [map_add, map_sub, X.D.leibniz, X.D.leibniz_pow, X.hD, X.D.map_natCast, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

theorem algebraMapEqPow_5 (c : ℕ) : algebraMap k K (6 * (1 - c ^ 3) ^ 2) = 6 * (1 - c ^ 3) ^ 2 := by
  simp only [map_mul, map_pow, map_sub, map_one, map_ofNat, map_natCast]

theorem natDegreeIdentity [IrreducibleSubmoduleCondition k K] (cl : CardInjectiveSupportMonomialPrimes) (derivationRatFunc_2 : NodalReduction.FramePlaceCondition) (X : Frame k K) {y : K} (hy : y ≠ 0) {c : ℕ}
    (c1 : (6 * (1 - c ^ 3) ^ 2 * c : k) ≠ 0) (e : y ^ 2 = X.x ^ 8 - c * X.x ^ 6 - X.x ^ 2 + c) :
    (y ^ 2)⁻¹ ∈ X.R (2 : ℕ) 0 := by
  refine (formsIffCoeff cl).mpr fun Q => ?_
  obtain ⟨-, d1, d2⟩ := derivationRatFunc_2 k K X Q
  have hD := tendstoBound X c
  rw [← e, X.D.leibniz_pow] at hD
  generalize X.x = x at *
  by_cases h : Q.oneLeFinrank 0 x
  · have hx := (cl.placeCondition_2 k K Q x).mpr h
    have hc := natCast_mem Q.R c
    have h1 : Q.oneLeFinrank 0 y := by
      have : y ^ 2 ∈ Q.R := by rw [e]; apply_rules [sub_mem, add_mem, mul_mem, pow_mem]
      rw [cl.placeCondition_2, Q.valuationIdentityIff (pow_ne_zero 2 hy), Q.orderIdentity_3 cl.unfoldVAdd hy] at this
      exact .inr (by omega)
    obtain ⟨hp, hq⟩ := zModIff hc hx
    have h2 : 6 * (1 - c ^ 3) ^ 2 - (x ^ 7 - c * x ^ 5 - x) * x * p (c : K) x ∈ Q.R ∧
        (x ^ 7 - c * x ^ 5 - x) * q (c : K) x * 2 ∈ Q.R := by
      constructor <;> apply_rules (maxDepth := 80) [sub_mem, mul_mem, pow_mem, one_mem, ofNat_mem]
    rw [cl.placeCondition_2, cl.placeCondition_2] at h2
    have h3 := Q.algebraMapInProof_3 cl.unfoldVAdd (Q.algebraMapInProof_4 cl.ratFunc (6 * (1 - c ^ 3) ^ 2 * c)⁻¹) (Q.subEqAddNeg cl.unfoldVAdd cl.addValuationWithTop
      (Q.algebraMapInProof_3 cl.unfoldVAdd h2.1 (Q.leTransInProof (neg_nonpos.mpr (d1 h)) h1)) (Q.algebraMapInProof_3 cl.unfoldVAdd h2.2 (valuationIdentityExistsLe cl X h1)))
    convert algebraMapSucc cl h3 2 using 1
    · ring
    rw [← inv_pow, map_inv₀]
    congr 1
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hD
    rw [eq_inv_mul_iff_mul_eq₀ ((map_ne_zero _).mpr c1), mul_inv_eq_iff_eq_mul₀ hy, map_mul, algebraMapEqPow_5, map_natCast]
    linear_combination -(6 * (1 - c ^ 3) ^ 2 - (x ^ 7 - c * x ^ 5 - x) * x * p (c : K) x) * e +
      (x ^ 7 - c * x ^ 5 - x) * q (c : K) x * hD + (x ^ 7 - c * x ^ 5 - x) * x * normIdentity_2 (c : K) x
  · have t := SrcCompatAevalIffTgtData.valuationEqOne_2 cl h
    have x0 : x ≠ 0 := fun e => h (.inl e)
    rw [Q.valuationIdentityIff x0] at h
    have ofNatCond_2 := SrcCompatAevalIffTgtData.const cl (y := Q) c
    have h1 := (((((ofNatCond_2.mul cl (t.pow cl 8)).intermediateFieldGt cl (t.pow cl 6)).intermediateFieldGt cl (ofNatCond_2.mul cl (t.pow cl 2))).add cl
      (.const cl 1)).fderivIdentity cl (by simp)).1
    have h2 := d2 1 0 one_ne_zero
    simp only [one_smul, map_zero, add_zero] at h2
    have h3 := Q.algebraMapInProof_3 cl.unfoldVAdd (algebraMapSucc cl (.inr (Q.orderIdentity cl.unfoldVAdd x0).ge : Q.oneLeFinrank (-Q.valuationIdentity x) x⁻¹) 8) h1
    refine Q.leTransInProof (m := (8 : ℕ) * -Q.valuationIdentity x + 0) (by omega) ?_
    convert h3 using 1
    rw [inv_pow x 8, ← mul_inv, e, map_natCast, map_one]
    congr 1
    field_simp
    ring

theorem notFinNat (cl : CardInjectiveSupportMonomialPrimes) (derivationRatFunc_2 : NodalReduction.FramePlaceCondition) (va : Val.ModelCondition) (pl : PluricanonicalDegree.NumberFieldPlaceCondition) {F K : Type} [Field F]
    [NumberField F] [Algebra F AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K] {n g : ℕ} (P : ComputableIrreducibleCondition F K n)
    (X : Frame AlgebraicClosureCarrier K) {y : K} (l : FinitePlace F) (top : adjoin AlgebraicClosureCarrier {X.x, y} = ⊤) (hy : y ≠ 0) {c : ℕ} (c0 : c ≠ 0)
    (ofNatCond_2 : 5 ∣ c) (e : y ^ 2 = X.x ^ 8 - c * X.x ^ 6 - X.x ^ 2 + c) (rat : P.RationalPointInProof F X.x) (hl : l 5 < 1) :
    ¬DimSubmoduleCondition P X g l 0 := by
  rintro ⟨G, T, h1, h2⟩
  obtain ⟨E, hE⟩ := pl.ext F
  obtain ⟨h2, h3⟩ := h2 (E.fin l) fun a => by rw [E.evalEqZero_10]
  have nat (n : ℕ) : E.fin l n ≤ 1 := (hE.fin l).apply_natCast_le_one (by simp) (by simp)
  rw [← E.evalEqZero_10, up, map_ofNat] at hl
  obtain ⟨β, hβ⟩ := va.valuationInProof_4 AlgebraicClosureCarrier _ nat
  generalize E.fin l = v at *
  have hvImpl (a) : v a = β a := congrFun hβ a
  replace nat (n : ℕ) : β n ≤ 1 := by exact_mod_cast hvImpl n ▸ nat n
  replace hl : β 5 < 1 := by exact_mod_cast hvImpl 5 ▸ hl
  replace ofNatCond_2 : β c < 1 := by
    obtain ⟨d, rfl⟩ := ofNatCond_2
    rw [Nat.cast_mul, map_mul]
    exact (mul_le_of_le_one_right' (nat d)).trans_lt hl
  have hSupportEqSumLeCardNsmul : β 6 = 1 := by
    rw [show (6 : AlgebraicClosureCarrier) = 1 + 5 by norm_num]
    exact β.map_one_add_of_lt hl
  have unit : β (6 * (1 - c ^ 3) ^ 2) = 1 := by
    rw [map_mul, map_pow, hSupportEqSumLeCardNsmul, β.map_one_sub_of_lt (by rw [map_pow]; exact pow_lt_one' ofNatCond_2 three_ne_zero), one_pow, one_mul]
  have c1 : (6 * (1 - c ^ 3) ^ 2 * c : AlgebraicClosureCarrier) ≠ 0 :=
    mul_ne_zero (fun h => by rw [h, map_zero] at unit; exact zero_ne_one unit) (Nat.cast_ne_zero.mpr c0)
  have primrecGtUnpair : β 2 = 1 := le_antisymm (nat 2) (by
    rw [← hSupportEqSumLeCardNsmul, show (6 : AlgebraicClosureCarrier) = 2 * 3 by norm_num, map_mul]
    exact mul_le_of_le_one_right' (nat 3))
  have x0 : X.x ≠ 0 := by simpa using algebraMapDistinct_3 X 0
  have y2 := pow_ne_zero 2 hy
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun AlgebraicClosureCarrier).mp ((h1 2 le_rfl).1.ge (natDegreeIdentity cl derivationRatFunc_2 X hy c1 e))
  have int (j) : β (a j) ≤ 1 := by
    have : Nonempty (Fin (dim g 2)) := ⟨j⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun j => v (a j)
    by_cases h0 : a i = 0
    · have := hi j
      rw [h0, map_zero, hvImpl] at this
      exact_mod_cast this.trans zero_le_one
    classical
    obtain ⟨V, Vleft, Vright⟩ := h2 2 le_rfl (fun j => (a i)⁻¹ * a j) {X.x, y ^ 2}
      (fun j => by rw [map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (hi j) (v.nonneg _)) ⟨i, by simp [h0]⟩
    simp only [mul_smul, ← Finset.smul_sum, ha] at Vright
    simp only [Algebra.smul_def, map_inv₀, ← mul_inv, div_inv_eq_mul] at Vright
    have h4 : V.valuation (algebraMap AlgebraicClosureCarrier K (6 * (1 - c ^ 3) ^ 2)) = 1 := by
      have h5 := (V.valuation_le_one_iff _).mpr ((Vleft (6 * (1 - c ^ 3) ^ 2)⁻¹).mpr (by rw [hvImpl, map_inv₀, unit]; simp))
      rw [map_inv₀, map_inv₀, inv_le_one_iff₀] at h5
      refine le_antisymm ((V.valuation_le_one_iff _).mpr ((Vleft _).mpr (by rw [hvImpl, unit]; simp))) (h5.resolve_left ?_)
      rw [le_zero_iff, map_eq_zero, map_eq_zero]
      exact left_ne_zero_of_mul c1
    rw [algebraMapEqPow_5] at h4
    have := (hi j).trans ((Vleft _).mp (valuationLeMul V (natCast_mem V c) x0 y2 e h4 (X.hD ▸ Vright X.x (by simp))
      (by rw [← tendstoBound X c, ← e]; exact Vright _ (by simp))))
    exact_mod_cast hvImpl _ ▸ this
  choose r hr using fun m : ℕ => IsAlgClosed.exists_pow_nat_eq (c : AlgebraicClosureCarrier) (n := m + 2) m.succ.succ_pos
  have pointSubmoduleLePow : 0 < β c := (Valuation.pos_iff β).mpr (right_ne_zero_of_mul c1)
  have hboundaryEq (m) : β (r m) ^ (m + 2) = β c := by rw [← map_pow, hr]
  have tendstoGtAtTop (m) : 0 < β (r m) := pos_iff_ne_zero.mpr fun h => by simpa [h, pointSubmoduleLePow.ne] using hboundaryEq m
  have r1 (m) : β (r m) < 1 := (pow_lt_one_iff m.succ.succ_ne_zero).mp (hboundaryEq m ▸ ofNatCond_2)
  have := (cl.sumMax AlgebraicClosureCarrier K X.x (algebraMapDistinct_3 X)).1
  choose μ hμ using fun m => (va.metricStrictBound AlgebraicClosureCarrier K β X.x 0).1 (β (r m)) (tendstoGtAtTop m)
    (fun h => (minpoly.mem_range_of_degree_eq_one AlgebraicClosureCarrier _ (IsAlgClosed.degree_eq_one_of_irreducible AlgebraicClosureCarrier
      (minpoly.irreducible h.isIntegral))).elim fun a ha => algebraMapDistinct_3 X a ha.symm) inferInstance
  have matrixInProof_8 (m a) : μ m (algebraMap AlgebraicClosureCarrier K a) = β a := by
    have := hμ m (.C a)
    rw [Polynomial.aeval_C, (va.poly AlgebraicClosureCarrier β 0 (β (r m)) (tendstoGtAtTop m)).const] at this
    exact_mod_cast this
  have sizeInProof (m) : μ m c = β (r m) ^ (m + 2) := by rw [hboundaryEq, ← matrixInProof_8 m, map_natCast (algebraMap AlgebraicClosureCarrier K)]
  have valuationBound (m) : μ m X.x = β (r m) := by
    have := hμ m (.X - .C 0)
    rw [(va.poly AlgebraicClosureCarrier β 0 (β (r m)) (tendstoGtAtTop m)).lin] at this
    simpa using this
  have mem (m m' : ℕ) : X.x ^ (m + 2) / c ∈ {φ ∈ (μ m').valuationSubring | P.RationalPointInProof F φ} ↔ m' ≤ m := by
    rw [Set.mem_setOf_eq,
      and_iff_left (show P.RationalPointInProof F _ from fun γ hγ => by rw [map_div₀, map_pow, rat γ hγ, map_natCast]),
      Valuation.mem_valuationSubring_iff, map_div₀, map_pow, valuationBound, sizeInProof, div_le_one₀ (pow_pos (tendstoGtAtTop _) _),
      pow_le_pow_iff_right_of_lt_one₀ (tendstoGtAtTop _) (r1 _), add_le_add_iff_right]
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset (T.preimage (fun m => {φ ∈ (μ m).valuationSubring | P.RationalPointInProof F φ})
    fun m _ m' _ h => le_antisymm ((mem m' m).mp (h.ge ((mem m' m').mpr le_rfl)))
      ((mem m m').mp (h.le ((mem m m).mpr le_rfl))))
  obtain ⟨_, -, -, -, h4⟩ := h3 (μ m).valuationSubring fun c => by
    rw [Valuation.mem_valuationSubring_iff, matrixInProof_8, hvImpl]
    exact NNReal.coe_le_coe.symm
  have subringInProof_57 : y ^ 2 ∈ AlgebraicClosureCarrier⟮X.x⟯ := by
    have := mem_adjoin_simple_self AlgebraicClosureCarrier X.x
    rw [e]
    apply_rules [sub_mem, add_mem, mul_mem, pow_mem, _root_.natCast_mem]
  have h5 (u) : μ m (X.x * X.D u) ≤ μ m u := by
    obtain ⟨p, hp, q, hq, rfl⟩ := split top subringInProof_57 u
    refine powDvdIdeal (X.x • X.D) (μ m) _ (by rw [← primrecGtUnpair, ← matrixInProof_8 m, map_ofNat (algebraMap AlgebraicClosureCarrier K)]) (fun a ha => ?_) hp
      (by rw [mul_pow]; exact mul_mem (pow_mem hq 2) subringInProof_57)
    rw [Derivation.smul_apply, smul_eq_mul, map_mul, valuationBound]
    exact_mod_cast RangeRestrictFieldMemFieldRangeTheory.valuationLeH va.poly X β 0 (ρ := β (r m)) (tendstoGtAtTop m) _ (hμ m) a ha
  have h6Impl : μ m (X.x ^ 2 * (y ^ 2)⁻¹) < 1 := by
    rw [← ha, Finset.mul_sum]
    refine (μ m).map_sum_lt one_ne_zero fun j _ => ?_
    obtain ⟨c, hc, u, hu⟩ := (h4 (by simpa using hm)).2 j (Nat.zero_le _)
    rw [hu, Algebra.smul_def, show ∀ A : K, X.x ^ 2 * (A * (c * (X.D u / u) ^ 2)) = A * ((X.x * X.D u / u) ^ 2 * c) from
      fun _ => by ring, map_mul, map_mul, matrixInProof_8, map_pow, map_div₀]
    exact ((mul_le_of_le_one_left' (int j)).trans (mul_le_of_le_one_left' (pow_le_one'
      (div_le_one_of_le₀ (h5 u) zero_le) 2))).trans_lt
      ((Valuation.isEquiv_valuation_valuationSubring (μ m)).lt_one_iff_lt_one.mpr hc)
  rw [map_mul, map_inv₀, mul_inv_lt_iff₀ ((Valuation.pos_iff _).mpr y2), one_mul, map_pow, valuationBound, e] at h6Impl
  have h7 (n : ℕ) (h : 2 ≤ n) : β (r m) ^ n ≤ β (r m) ^ 2 := pow_le_pow_right_of_le_one' (r1 m).le h
  refine h6Impl.not_ge ((μ m).map_add_le ((μ m).map_sub_le ((μ m).map_sub_le ?_ ?_) ?_) ?_) <;>
    simp only [map_mul, map_pow, valuationBound, sizeInProof, ← pow_add] <;> exact h7 _ (by omega)

end Arithmetic.Parshin.SlopeInequality.MaxDepthApplyRulesTheory
