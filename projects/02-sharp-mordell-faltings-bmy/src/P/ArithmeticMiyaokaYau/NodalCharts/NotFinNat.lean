import P.ArithmeticMiyaokaYau.NodalCharts.Split

noncomputable section

namespace Arithmetic.Parshin.ValuationIdentityCondition

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting Val DataImpl
open notInPrime (split powDvdIdeal)
open scoped NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem valuationLeMul (V : ValuationSubring K) {c x a : K} (hx : x ≠ 0) (ha : a ≠ 0)
    (e : a = x ^ 8 - 25 * x ^ 6 - x ^ 2 + 25)
    (h0 : V.valuation 244109376 = 1) (h1 : (1 / x) ^ 2 * (c * a) ∈ V)
    (h2 : ((8 * x ^ 7 - 150 * x ^ 5 - 2 * x) / a) ^ 2 * (c * a) ∈ V) : c ∈ V := by
  have aux {u : K} (hu : V.valuation u = 1) (h : u * c ∈ V) : c ∈ V := by
    rwa [← V.valuation_le_one_iff, map_mul, hu, one_mul, V.valuation_le_one_iff] at h
  by_cases h : x ∈ V
  · have h3 : c * (8 * x ^ 6 - 150 * x ^ 4 - 2) ∈ V := by
      rw [← V.valuation_le_one_iff, ← pow_le_one_iff two_ne_zero, ← map_pow, V.valuation_le_one_iff]
      convert mul_mem h1 h2 using 1
      field_simp
    have h4 : (-41672 * x ^ 6 + 260350 * x ^ 4 + 9763750 * x ^ 2) ∈ V ∧
        5209 * x ^ 6 - 65100 * x ^ 4 - 1627500 * x ^ 2 - 7813 ∈ V := by
      constructor <;> apply_rules [sub_mem, add_mem, mul_mem, pow_mem, neg_mem, ofNat_mem]
    refine aux h0 ?_
    convert add_mem (mul_mem h4.1 h1) (mul_mem h4.2 h3) using 1
    rw [e]
    field_simp
    ring
  · have h3 := (V.mem_or_inv_mem x).resolve_left h
    have h4 : V.valuation x⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.mp ((V.valuation_le_one_iff x).not.mpr h))
    have h5 : 25 * x⁻¹ ^ 7 - x⁻¹ ^ 5 - 25 * x⁻¹ ∈ V := by apply_rules [sub_mem, mul_mem, pow_mem, ofNat_mem]
    refine aux (V.valuation.map_one_add_of_lt (x := x⁻¹ * (25 * x⁻¹ ^ 7 - x⁻¹ ^ 5 - 25 * x⁻¹)) ?_) ?_
    · rw [map_mul]
      exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).mpr h5)).trans_lt h4
    · convert mul_mem h1 (pow_mem h3 6) using 1
      rw [e]
      field_simp
      ring

theorem tendstoBound (X : Frame k K) :
    X.D (X.x ^ 8 - 25 * X.x ^ 6 - X.x ^ 2 + 25) = 8 * X.x ^ 7 - 150 * X.x ^ 5 - 2 * X.x := by
  have h5 : X.D 25 = 0 := X.D.map_natCast 25
  simp only [map_add, map_sub, X.D.leibniz, X.D.leibniz_pow, X.hD, h5, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

theorem natDegreeIdentity [IrreducibleSubmoduleCondition k K] (cl : CardInjectiveSupportMonomialPrimes) (derivationRatFunc_2 : NodalReduction.FramePlaceCondition) (X : Frame k K) {y : K} (hy : y ≠ 0)
    (e : y ^ 2 = X.x ^ 8 - 25 * X.x ^ 6 - X.x ^ 2 + 25) : (y ^ 2)⁻¹ ∈ X.R (2 : ℕ) 0 := by
  have := IrreducibleSubmoduleCondition.charZeroInProof (k := k) K
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  refine (formsIffCoeff cl).mpr fun Q => ?_
  obtain ⟨-, d1, d2⟩ := derivationRatFunc_2 k K X Q
  have hD := tendstoBound X
  rw [← e, X.D.leibniz_pow] at hD
  generalize X.x = x at *
  by_cases h : Q.oneLeFinrank 0 x
  · have hx := (cl.placeCondition_2 k K Q x).mpr h
    have h1 : Q.oneLeFinrank 0 y := by
      have : y ^ 2 ∈ Q.R := by rw [e]; apply_rules [sub_mem, add_mem, mul_mem, pow_mem, ofNat_mem]
      rw [cl.placeCondition_2, Q.valuationIdentityIff (pow_ne_zero 2 hy), Q.orderIdentity_3 cl.unfoldVAdd hy] at this
      exact .inr (by omega)
    have h2 : 244109376 - (x ^ 7 - 25 * x ^ 5 - x) * (-41672 * x ^ 5 + 260350 * x ^ 3 + 9763750 * x) ∈ Q.R ∧
        (x ^ 7 - 25 * x ^ 5 - x) * (5209 * x ^ 6 - 65100 * x ^ 4 - 1627500 * x ^ 2 - 7813) * 2 ∈ Q.R := by
      constructor <;> apply_rules (maxDepth := 80) [sub_mem, add_mem, mul_mem, pow_mem, neg_mem, ofNat_mem]
    rw [cl.placeCondition_2, cl.placeCondition_2] at h2
    have h3 := Q.algebraMapInProof_3 cl.unfoldVAdd (Q.algebraMapInProof_4 cl.ratFunc 6102734400⁻¹) (Q.subEqAddNeg cl.unfoldVAdd cl.addValuationWithTop
      (Q.algebraMapInProof_3 cl.unfoldVAdd h2.1 (Q.leTransInProof (neg_nonpos.mpr (d1 h)) h1)) (Q.algebraMapInProof_3 cl.unfoldVAdd h2.2 (valuationIdentityExistsLe cl X h1)))
    convert algebraMapSucc cl h3 2 using 1
    · ring
    rw [← inv_pow, map_inv₀, map_ofNat]
    congr 1
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hD
    field_simp
    linear_combination (exp := 1)
      (-244109376 + (x ^ 7 - 25 * x ^ 5 - x) * (-41672 * x ^ 5 + 260350 * x ^ 3 + 9763750 * x)) * e +
      (x ^ 7 - 25 * x ^ 5 - x) * (5209 * x ^ 6 - 65100 * x ^ 4 - 1627500 * x ^ 2 - 7813) * hD
  · have t := SrcCompatAevalIffTgtData.valuationEqOne_2 cl h
    have x0 : x ≠ 0 := fun e => h (.inl e)
    rw [Q.valuationIdentityIff x0] at h
    have ofNatCond_2 := SrcCompatAevalIffTgtData.const cl (y := Q) 25
    have h1 := (((((ofNatCond_2.mul cl (t.pow cl 8)).intermediateFieldGt cl (t.pow cl 6)).intermediateFieldGt cl (ofNatCond_2.mul cl (t.pow cl 2))).add cl
      (.const cl 1)).fderivIdentity cl (by simp)).1
    have h2 := d2 1 0 one_ne_zero
    simp only [one_smul, map_zero, add_zero] at h2
    have h3 := Q.algebraMapInProof_3 cl.unfoldVAdd (algebraMapSucc cl (.inr (Q.orderIdentity cl.unfoldVAdd x0).ge : Q.oneLeFinrank (-Q.valuationIdentity x) x⁻¹) 8) h1
    refine Q.leTransInProof (m := (8 : ℕ) * -Q.valuationIdentity x + 0) (by omega) ?_
    convert h3 using 1
    rw [inv_pow x 8, ← mul_inv, e, map_ofNat, map_one]
    congr 1
    field_simp
    ring

theorem notFinNat (cl : CardInjectiveSupportMonomialPrimes) (derivationRatFunc_2 : NodalReduction.FramePlaceCondition) (va : Val.ModelCondition) (pl : PluricanonicalDegree.NumberFieldPlaceCondition) {F K : Type} [Field F]
    [NumberField F] [Algebra F AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K] {n g : ℕ} (P : ComputableIrreducibleCondition F K n)
    (X : Frame AlgebraicClosureCarrier K) {y : K} (l : FinitePlace F) (top : adjoin AlgebraicClosureCarrier {X.x, y} = ⊤) (hy : y ≠ 0)
    (e : y ^ 2 = X.x ^ 8 - 25 * X.x ^ 6 - X.x ^ 2 + 25) (rat : P.RationalPointInProof F X.x) (hl : l 25 < 1) : ¬DimSubmoduleCondition P X g l 0 := by
  rintro ⟨G, T, h1, h2⟩
  obtain ⟨E, hE⟩ := pl.ext F
  obtain ⟨h2, h3⟩ := h2 (E.fin l) fun a => by rw [E.evalEqZero_10]
  have nat (n : ℕ) : E.fin l n ≤ 1 := (hE.fin l).apply_natCast_le_one (by simp) (by simp)
  rw [← E.evalEqZero_10, up, map_ofNat] at hl
  obtain ⟨β, hβ⟩ := va.valuationInProof_4 AlgebraicClosureCarrier _ nat
  generalize E.fin l = v at *
  have hvImpl (a) : v a = β a := congrFun hβ a
  replace nat (n : ℕ) : β n ≤ 1 := by exact_mod_cast hvImpl n ▸ nat n
  replace hl : β 25 < 1 := by exact_mod_cast hvImpl 25 ▸ hl
  have unit : β 244109376 = 1 := by
    rw [show (244109376 : AlgebraicClosureCarrier) = 1 + 25 * 9764375 by norm_num]
    exact β.map_one_add_of_lt (by rw [map_mul]; exact (mul_le_of_le_one_right' (nat 9764375)).trans_lt hl)
  have primrecGtUnpair : β 2 = 1 := le_antisymm (nat 2) (by
    rw [← unit, show (244109376 : AlgebraicClosureCarrier) = 2 * 122054688 by norm_num, map_mul]
    exact mul_le_of_le_one_right' (nat 122054688))
  have x0 : X.x ≠ 0 := by simpa using algebraMapDistinct_3 X 0
  have y2 := pow_ne_zero 2 hy
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun AlgebraicClosureCarrier).mp ((h1 2 le_rfl).1.ge (natDegreeIdentity cl derivationRatFunc_2 X hy e))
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
    have h4 : V.valuation 244109376 = 1 := by
      have h5 := (V.valuation_le_one_iff _).mpr ((Vleft 244109376⁻¹).mpr (by simp [hvImpl, unit]))
      rw [map_inv₀, map_ofNat, map_inv₀, inv_le_one_iff₀] at h5
      refine le_antisymm ((V.valuation_le_one_iff _).mpr (ofNat_mem V _)) (h5.resolve_left ?_)
      rw [← map_ofNat (algebraMap AlgebraicClosureCarrier K)]
      simp
    have := (hi j).trans ((Vleft _).mp (valuationLeMul V x0 y2 e h4 (X.hD ▸ Vright X.x (by simp))
      (by rw [← tendstoBound X, ← e]; exact Vright _ (by simp))))
    exact_mod_cast hvImpl _ ▸ this
  choose r hr using fun m : ℕ => IsAlgClosed.exists_pow_nat_eq (25 : AlgebraicClosureCarrier) (n := m + 2) m.succ.succ_pos
  have pointSubmoduleLePow : 0 < β 25 := (Valuation.pos_iff β).mpr (by norm_num)
  have hboundaryEq (m) : β (r m) ^ (m + 2) = β 25 := by rw [← map_pow, hr]
  have tendstoGtAtTop (m) : 0 < β (r m) := pos_iff_ne_zero.mpr fun h => by simpa [h, pointSubmoduleLePow.ne] using hboundaryEq m
  have r1 (m) : β (r m) < 1 := (pow_lt_one_iff m.succ.succ_ne_zero).mp (hboundaryEq m ▸ hl)
  have := (cl.sumMax AlgebraicClosureCarrier K X.x (algebraMapDistinct_3 X)).1
  choose μ hμ using fun m => (va.metricStrictBound AlgebraicClosureCarrier K β X.x 0).1 (β (r m)) (tendstoGtAtTop m)
    (fun h => (minpoly.mem_range_of_degree_eq_one AlgebraicClosureCarrier _ (IsAlgClosed.degree_eq_one_of_irreducible AlgebraicClosureCarrier
      (minpoly.irreducible h.isIntegral))).elim fun c hc => algebraMapDistinct_3 X c hc.symm) inferInstance
  have matrixInProof_8 (m c) : μ m (algebraMap AlgebraicClosureCarrier K c) = β c := by
    have := hμ m (.C c)
    rw [Polynomial.aeval_C, (va.poly AlgebraicClosureCarrier β 0 (β (r m)) (tendstoGtAtTop m)).const] at this
    exact_mod_cast this
  have sizeInProof (m) : μ m 25 = β (r m) ^ (m + 2) := by rw [hboundaryEq, ← matrixInProof_8 m, map_ofNat (algebraMap AlgebraicClosureCarrier K)]
  have valuationBound (m) : μ m X.x = β (r m) := by
    have := hμ m (.X - .C 0)
    rw [(va.poly AlgebraicClosureCarrier β 0 (β (r m)) (tendstoGtAtTop m)).lin] at this
    simpa using this
  have mem (m m' : ℕ) : X.x ^ (m + 2) / 25 ∈ {φ ∈ (μ m').valuationSubring | P.RationalPointInProof F φ} ↔ m' ≤ m := by
    rw [Set.mem_setOf_eq, and_iff_left (show P.RationalPointInProof F _ from fun γ hγ => by rw [map_div₀, map_pow, rat γ hγ, map_ofNat]),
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
    apply_rules [sub_mem, add_mem, mul_mem, pow_mem, ofNat_mem]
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

end Arithmetic.Parshin.ValuationIdentityCondition
