import P.DiophantineApplications.DirectionalValuations.Local

noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

namespace arithmeticInProof_193
open Polynomial IntermediateField

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def isomorphicImpl_2 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) : RatFunc k ≃ₐ[k] L :=
  (RatFunc.algEquivOfTranscendental t ht).trans ((equivOfEq htop).trans topEquiv)

theorem isomorphicEqT (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) :
    isomorphicImpl_2 t ht htop RatFunc.X = t := by
  simp [isomorphicImpl_2, RatFunc.algEquivOfTranscendental_X]

theorem isomorphicEqAeval (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) (q : k[X]) :
    isomorphicImpl_2 t ht htop (algebraMap k[X] (RatFunc k) q) = aeval t q := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap]
  have h := (Polynomial.aeval_algHom_apply (isomorphicImpl_2 t ht htop).toAlgHom RatFunc.X q).symm
  simpa [isomorphicEqT] using h

theorem mvPolynomialNeZero {t : L} (ht : Transcendental k t) {q : k[X]} (hq : q ≠ 0) :
    aeval t q ≠ 0 := fun h => ht ⟨q, hq, h⟩

def trivSqZeroExt (t : L) : TrivSqZeroExt L L := TrivSqZeroExt.inl t + TrivSqZeroExt.inr t

theorem aevalIdentity_424 (t : L) (q : k[X]) : (aeval (trivSqZeroExt t) q).fst = aeval t q := by
  have h := Polynomial.aeval_algHom_apply (TrivSqZeroExt.fstHom k L L) (trivSqZeroExt t) q
  simpa [trivSqZeroExt] using h.symm

theorem isUnitAeval_4 {t : L} (ht : Transcendental k t) (y : nonZeroDivisors k[X]) :
    IsUnit (aeval (trivSqZeroExt t) (y : k[X])) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, aevalIdentity_424, isUnit_iff_ne_zero]
  exact mvPolynomialNeZero ht (nonZeroDivisors.coe_ne_zero y)

def maxLeRange (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) : L →ₐ[k] TrivSqZeroExt L L :=
  (IsLocalization.liftAlgHom (M := nonZeroDivisors k[X]) (S := RatFunc k)
    (isUnitAeval_4 ht)).comp (isomorphicImpl_2 t ht htop).symm.toAlgHom

theorem xIdentity_145 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) (x : L) :
    (maxLeRange t ht htop x).fst = x := by
  have h : (TrivSqZeroExt.fstHom k L L).comp (IsLocalization.liftAlgHom
      (M := nonZeroDivisors k[X]) (S := RatFunc k) (isUnitAeval_4 ht)) =
      (isomorphicImpl_2 t ht htop).toAlgHom := by
    apply IsLocalization.algHom_ext (nonZeroDivisors k[X])
    apply Polynomial.algHom_ext
    change (IsLocalization.lift (isUnitAeval_4 ht) (algebraMap k[X] (RatFunc k) X)).fst =
      isomorphicImpl_2 t ht htop (algebraMap k[X] (RatFunc k) X)
    rw [IsLocalization.lift_eq, isomorphicEqAeval]
    exact aevalIdentity_424 (k := k) t X
  have h2 := congrArg (fun φ : RatFunc k →ₐ[k] L => φ ((isomorphicImpl_2 t ht htop).symm x)) h
  simpa [maxLeRange] using h2

theorem isomorphicAlgebraMapEq (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) :
    maxLeRange t ht htop t = trivSqZeroExt t := by
  have h : (isomorphicImpl_2 t ht htop).symm t = algebraMap k[X] (RatFunc k) X := by
    rw [AlgEquiv.symm_apply_eq, isomorphicEqAeval, aeval_X]
  change IsLocalization.lift (isUnitAeval_4 ht) ((isomorphicImpl_2 t ht htop).symm t) = _
  rw [h, IsLocalization.lift_eq]
  exact aeval_X _

def aevalEqPolynomial (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) : Derivation k L L :=
  Derivation.mk' (((TrivSqZeroExt.sndHom L L).restrictScalars k).comp
    (maxLeRange t ht htop).toLinearMap) (by
      intro a b
      simp [TrivSqZeroExt.snd_mul, xIdentity_145, mul_comm])

theorem tIdentity_45 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) : aevalEqPolynomial t ht htop t = t := by
  simp [aevalEqPolynomial, isomorphicAlgebraMapEq, trivSqZeroExt]

end arithmeticInProof_193

namespace arithmeticInProof_193
open Polynomial IntermediateField Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem oneIdentity_311 {γ : Γ} (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) (ho : primrecSucc γ = 0) : γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, not_false_eq_true, dif_neg, WithZero.unzero_coe]
    at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · simpa using hl
  · simpa using ho

theorem algebraMapEqOne_2 {u : Valuation L Γ} (hu : PlaceImpl k u) {c : k} (hc : c ≠ 0) :
    u (algebraMap k L c) = 1 :=
  oneIdentity_311 (by simpa using hc) (hu.1 _) (hu.2 c)

theorem algebraMapLeOne_37 {u : Valuation L Γ} (hu : PlaceImpl k u) (c : k) :
    u (algebraMap k L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (algebraMapEqOne_2 hu hc).le

theorem valuationLeOne_28 {u : Valuation L Γ} (hk : ∀ c : k, u (algebraMap k L c) ≤ 1)
    {z : L} (hz : u z ≤ 1) (q : k[X]) : u (aeval z q) ≤ 1 := by
  rw [aeval_eq_sum_range]
  apply u.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (hk _) (pow_le_one' hz i)

theorem aevalLePow_4 {u : Valuation L Γ} (hk : ∀ c : k, u (algebraMap k L c) ≤ 1)
    {z : L} (hz : 1 ≤ u z) {q : k[X]} {m : ℕ} (hq : q.natDegree ≤ m) :
    u (aeval z q) ≤ u z ^ m := by
  rw [aeval_eq_sum_range]
  apply u.map_sum_le
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Algebra.smul_def, map_mul, map_pow]
  calc u (algebraMap k L (q.coeff i)) * u z ^ i ≤ 1 * u z ^ m :=
        mul_le_mul' (hk _) (pow_le_pow_right₀ hz (by omega))
    _ = u z ^ m := one_mul _

theorem aevalEqNatDegree_7 {u : Valuation L Γ} (hu : PlaceImpl k u) {z : L} (hz : 1 < u z)
    {q : k[X]} (hq : q ≠ 0) : u (aeval z q) = u z ^ q.natDegree := by
  have hk := algebraMapLeOne_37 (k := k) hu
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have htop : u (aeval z (C q.leadingCoeff * X ^ q.natDegree)) = u z ^ q.natDegree := by
    rw [map_mul, aeval_C, aeval_X_pow, map_mul, map_pow, algebraMapEqOne_2 hu hlc, one_mul]
  rcases Nat.eq_zero_or_pos q.natDegree with h | h
  · rw [← htop, ← eraseLead_add_C_mul_X_pow q]
    rw [eraseLead_natDegree_lt_or_eraseLead_eq_zero q |>.resolve_left (by omega)]
    simp [h]
  · conv_lhs => rw [← eraseLead_add_C_mul_X_pow q]
    rw [map_add, u.map_add_eq_of_lt_right, htop]
    rw [htop]
    calc u (aeval z q.eraseLead) ≤ u z ^ (q.natDegree - 1) :=
          aevalLePow_4 hk hz.le (eraseLead_natDegree_le q)
      _ < u z ^ q.natDegree := pow_lt_pow_right₀ hz (by omega)

theorem aevalEqOne_17 {u : Valuation L Γ} (hk : ∀ c : k, u (algebraMap k L c) ≤ 1)
    {z : L} (hz : u z ≤ 1) {a b : k[X]} (hab : IsCoprime a b)
    (hle : u (aeval z a) ≤ u (aeval z b)) : u (aeval z b) = 1 := by
  obtain ⟨r, s, h⟩ := hab
  have h1 : aeval z r * aeval z a + aeval z s * aeval z b = 1 := by
    simpa using congrArg (aeval z) h
  refine le_antisymm (valuationLeOne_28 hk hz b) ?_
  by_contra hlt
  push_neg at hlt
  have : u (1 : L) < 1 := by
    rw [← h1]
    refine lt_of_le_of_lt (u.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuationLeOne_28 hk hz r))
        (lt_of_le_of_lt hle hlt)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuationLeOne_28 hk hz s)) hlt
  simp at this

end arithmeticInProof_193

namespace arithmeticInProof_193
open Polynomial IntermediateField Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem rep {z : L} (hz : Transcendental k z) (htop : k⟮z⟯ = ⊤) (g : L) :
    ∃ a b : k[X], IsCoprime a b ∧ b ≠ 0 ∧ g = aeval z a / aeval z b := by
  have hg : g ∈ k⟮z⟯ := by rw [htop]; trivial
  set r := (RatFunc.algEquivOfTranscendental z hz).symm ⟨g, hg⟩
  refine ⟨r.num, r.denom, RatFunc.isCoprime_num_denom _, RatFunc.denom_ne_zero _, ?_⟩
  rw [← RatFunc.algEquivOfTranscendental_apply z hz, AlgEquiv.apply_symm_apply]

theorem derivativeEqZero_11 {p : k[X]} (h : p ∣ derivative p) : derivative p = 0 := by
  by_contra hNeInProof
  have h1 := natDegree_le_of_dvd h hNeInProof
  have h2 : p.natDegree ≠ 0 := by
    intro h0
    exact hNeInProof (by rw [eq_C_of_natDegree_eq_zero h0, derivative_C])
  exact absurd (natDegree_derivative_lt h2) (not_lt.mpr h1)

theorem repHztopLe (D : Derivation k L L) {u : Valuation L Γ}
    (hk : ∀ c : k, u (algebraMap k L c) ≤ 1) {z : L} (hzt : Transcendental k z)
    (hztop : k⟮z⟯ = ⊤) (hz : u z ≤ 1) (g : L) (hg : u g ≤ 1) : u (D g) ≤ u (D z) := by
  obtain ⟨a, b, hab, hb, rfl⟩ := rep hzt hztop g
  have hb0Impl : aeval z b ≠ 0 := mvPolynomialNeZero hzt hb
  have hle : u (aeval z a) ≤ u (aeval z b) := by
    have e : aeval z a = (aeval z a / aeval z b) * aeval z b := by field_simp
    rw [e, map_mul]
    exact mul_le_of_le_one_left' hg
  have hb1 := aevalEqOne_17 hk hz hab hle
  have ha1Impl : u (aeval z a) ≤ 1 := hb1 ▸ hle
  rw [Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval]
  simp only [smul_eq_mul]
  rw [map_mul, map_pow, map_inv₀, hb1, inv_one, one_pow, one_mul]
  refine le_trans (u.map_sub _ _) (max_le ?_ ?_)
  · rw [map_mul, map_mul, hb1, one_mul]
    exact mul_le_of_le_one_left' (valuationLeOne_28 hk hz _)
  · rw [map_mul, map_mul]
    calc u (aeval z a) * (u (aeval z (derivative b)) * u (D z)) ≤ 1 * (1 * u (D z)) :=
          mul_le_mul' ha1Impl (mul_le_mul' (valuationLeOne_28 hk hz _) le_rfl)
      _ = u (D z) := by rw [one_mul, one_mul]

def toFunToLex : ℤ →+ ℝ ×ₗ ℤ where
  toFun n := toLex (0, n)
  map_zero' := rfl
  map_add' a b := by
    apply ofLex.injective
    ext <;> simp

def withZeroMultiplicative : WithZero (Multiplicative ℤ) →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative toFunToLex)

theorem strictMonoInProof_9 : StrictMono withZeroMultiplicative := by
  apply WithZero.map'_strictMono
  intro x y h
  change toLex ((0 : ℝ), Multiplicative.toAdd x) < toLex (0, Multiplicative.toAdd y)
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, h⟩

theorem valueEqZero_920 (y : WithZero (Multiplicative ℤ)) : logLeNatAbs (withZeroMultiplicative y) = 0 := by
  induction y using WithZero.recZeroCoe with
  | zero => simp [logLeNatAbs, withZeroMultiplicative]
  | coe n => simp [logLeNatAbs, withZeroMultiplicative, toFunToLex] <;> rfl

theorem valuationEqIdeal {z : L} (hz : Transcendental k z) (htop : k⟮z⟯ = ⊤) {π : k[X]}
    (hπ : Irreducible π) : ∃ u : Valuation L Γ, PlaceImpl k u ∧ (∀ q : k[X], u (aeval z q) ≤ 1) ∧
      u (aeval z π) < 1 ∧ ∀ q, IsCoprime q π → u (aeval z q) = 1 := by
  let v : IsDedekindDomain.HeightOneSpectrum k[X] :=
    ⟨Ideal.span {π}, (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ.prime,
      by simpa using hπ.ne_zero⟩
  let u : Valuation L Γ := ((v.valuation (RatFunc k)).comap
    (isomorphicImpl_2 z hz htop).symm.toAlgHom.toRingHom).map withZeroMultiplicative strictMonoInProof_9.monotone
  have hvalImpl : ∀ q, u (aeval z q) = withZeroMultiplicative (v.intValuation q) := by
    intro q
    have h : (isomorphicImpl_2 z hz htop).symm (aeval z q) = algebraMap k[X] (RatFunc k) q := by
      rw [AlgEquiv.symm_apply_eq, isomorphicEqAeval]
    simp only [u, Valuation.map_apply, Valuation.comap_apply]
    erw [h, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  have hcop : ∀ q, IsCoprime q π → u (aeval z q) = 1 := by
    intro q hq
    rw [hvalImpl, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr, map_one]
    intro hmem
    exact hπ.not_isUnit (hq.isUnit_of_dvd' (Ideal.mem_span_singleton.mp hmem) dvd_rfl)
  refine ⟨u, ⟨fun g => ?_, fun c => ?_⟩, fun q => ?_, ?_, hcop⟩
  · simp only [u, Valuation.map_apply]
    exact valueEqZero_920 _
  · by_cases hc : c = 0
    · simp [hc, primrecSucc]
    · have h := hcop (C c) ⟨C c⁻¹, 0, by simp [← C_mul, inv_mul_cancel₀ hc]⟩
      rw [aeval_C] at h
      rw [h]
      simp [primrecSucc] <;> rfl
  · rw [hvalImpl, ← map_one withZeroMultiplicative]
    exact strictMonoInProof_9.monotone (IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _)
  · rw [hvalImpl, ← map_one withZeroMultiplicative]
    apply strictMonoInProof_9
    rw [IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
    exact Ideal.mem_span_singleton_self π

end arithmeticInProof_193

namespace arithmeticInProof_193
open Polynomial IntermediateField Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem transcendentalInProof_44 {t : L} (hc : IsCurveFunctionField k L) (htop : k⟮t⟯ = ⊤) :
    Transcendental k t := by
  intro halg
  obtain ⟨⟨s, hs, _⟩, hk⟩ := hc
  obtain ⟨c, hc⟩ := hk t halg
  have hbot : k⟮t⟯ = ⊥ := adjoin_simple_eq_bot_iff.mpr (hc ▸ IntermediateField.algebraMap_mem _ c)
  have hsbImpl : s ∈ (⊥ : IntermediateField k L) := by rw [← hbot, htop]; trivial
  obtain ⟨c', hc'⟩ := IntermediateField.mem_bot.mp hsbImpl
  exact hs (hc' ▸ isAlgebraic_algebraMap c')

theorem transcendentalEqTop {t : L} (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) :
    Transcendental k t⁻¹ ∧ k⟮t⁻¹⟯ = ⊤ := by
  refine ⟨fun h => ht (IsAlgebraic.inv_iff.mp h), ?_⟩
  rw [eq_top_iff, ← htop, adjoin_simple_le_iff]
  simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)

theorem rangeEqIdeal (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (t : L)
    (hc : IsCurveFunctionField k L) (htop : k⟮t⟯ = ⊤) : ∃ (D : Derivation k L L) (u : Valuation L Γ),
      PairSpaceCondition D ∧ PlaceImpl k u ∧ ∀ g, u g ≤ 1 → u (D g) < 1 := by
  have ht := transcendentalInProof_44 hc htop
  have ht0Impl : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  obtain ⟨hs, hstop⟩ := transcendentalEqTop ht htop
  set D := aevalEqPolynomial t ht htop with hD
  have hDt : D t = t := tIdentity_45 t ht htop
  have hDs : D t⁻¹ = -t⁻¹ := by
    rw [Derivation.leibniz_inv, hDt, smul_eq_mul]
    field_simp
  obtain ⟨u0, hu0, -, hIrreducibleX, -⟩ := valuationEqIdeal ht htop irreducible_X
  rw [aeval_X] at hIrreducibleX
  refine ⟨D, u0, ⟨?_, ?_, ?_⟩, hu0, fun g hg => ?_⟩
  · intro g hg
    obtain ⟨a, b, hab, hb, rfl⟩ := rep ht htop g
    have hb0Impl := mvPolynomialNeZero ht hb
    rw [Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval, hDt] at hg
    simp only [smul_eq_mul] at hg
    have h0 : (aeval t b * aeval t (derivative a) - aeval t a * aeval t (derivative b)) * t
        = 0 := by
      rcases mul_eq_zero.mp hg with h | h
      · simp [hb0Impl] at h
      · linear_combination h
    have h1 : aeval t (b * derivative a - a * derivative b) = 0 := by
      rw [map_sub, map_mul, map_mul]
      exact (mul_eq_zero.mp h0).resolve_right ht0Impl
    have h2 : b * derivative a - a * derivative b = 0 := by
      by_contra hNeInProof
      exact mvPolynomialNeZero ht hNeInProof h1
    have hda : derivative a = 0 := derivativeEqZero_11
      (hab.dvd_of_dvd_mul_left ⟨derivative b, by linear_combination h2⟩)
    have hdb : derivative b = 0 := derivativeEqZero_11
      (hab.symm.dvd_of_dvd_mul_left ⟨derivative a, by linear_combination -h2⟩)
    rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_derivative_eq_zero hda),
      eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_derivative_eq_zero hdb)]
    exact ⟨a.coeff 0 / b.coeff 0, by simp [map_div₀]⟩
  · intro u hu g hg
    have hk := algebraMapLeOne_37 (k := k) hu
    rcases le_or_gt (u t) 1 with h | h
    · have h' := repHztopLe D hk ht htop h g hg
      rw [hDt] at h'
      exact le_trans h' h
    · have hs1 : u t⁻¹ ≤ 1 := by
        rw [map_inv₀]
        exact inv_le_one_of_one_le₀ h.le
      have h' := repHztopLe D hk hs hstop hs1 g hg
      rw [hDs, Valuation.map_neg] at h'
      exact le_trans h' hs1
  · intro g hg
    obtain ⟨a, b, hab, hb, rfl⟩ := rep ht htop g
    have hb0Impl := mvPolynomialNeZero ht hb
    have e : aeval t a = (aeval t a / aeval t b) * aeval t b := by field_simp
    by_cases hbdImpl : b.natDegree = 0
    · by_cases sumBound : a.natDegree = 0
      · rw [eq_C_of_natDegree_eq_zero sumBound, eq_C_of_natDegree_eq_zero hbdImpl]
        exact ⟨a.coeff 0 / b.coeff 0, by simp [map_div₀]⟩
      · exfalso
        obtain ⟨u, hu, -, hus, -⟩ := valuationEqIdeal hs hstop irreducible_X
        rw [aeval_X] at hus
        have hut : 1 < u t := by
          by_contra hle
          push_neg at hle
          have h3 : u (t * t⁻¹) < 1 := by
            rw [map_mul]
            exact lt_of_le_of_lt (mul_le_of_le_one_left' hle) hus
          simp [ht0Impl] at h3
        have ha0 : a ≠ 0 := by
          rintro rfl
          simp at sumBound
        have hua := aevalEqNatDegree_7 hu hut ha0
        have hb1 : b.coeff 0 ≠ 0 := fun h3 => hb (by rw [eq_C_of_natDegree_eq_zero hbdImpl, h3, C_0])
        have hubImpl : u (aeval t b) = 1 := by
          rw [eq_C_of_natDegree_eq_zero hbdImpl, aeval_C]
          exact algebraMapEqOne_2 hu hb1
        have h4 : u (aeval t a) ≤ 1 := by
          rw [e, map_mul, hubImpl, mul_one]
          exact hg u hu
        rw [hua] at h4
        exact absurd h4 (not_le.mpr (one_lt_pow₀ hut sumBound))
    · exfalso
      have hbu : ¬ IsUnit b := fun h3 => hbdImpl (natDegree_eq_zero_of_isUnit h3)
      obtain ⟨π, hπ, hSubring_6⟩ := WfDvdMonoid.exists_irreducible_factor hbu hb
      obtain ⟨u, hu, hle, primrecSuccPolynomial, hcop⟩ := valuationEqIdeal ht htop hπ
      have hua : u (aeval t a) = 1 := hcop a (hab.of_isCoprime_of_dvd_right hSubring_6)
      have hubImpl : u (aeval t b) < 1 := by
        obtain ⟨c, hc⟩ := hSubring_6
        rw [hc, map_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle c)) primrecSuccPolynomial
      have h1 : u (aeval t a) < 1 := by
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hg u hu)) hubImpl
      rw [hua] at h1
      exact lt_irrefl _ h1
  · have hk := algebraMapLeOne_37 (k := k) hu0
    have h' := repHztopLe D hk ht htop hIrreducibleX.le g hg
    rw [hDt] at h'
    exact lt_of_le_of_lt h' hIrreducibleX

end arithmeticInProof_193

theorem arithmeticInProof_193 : CharZeroDerivationCondition_12 := by
  intro k L _ _ _ _ t hc htop
  exact Arithmetic.FourTermEighthPowers.arithmeticInProof_193.rangeEqIdeal k L t hc htop

end Arithmetic.FourTermEighthPowers
