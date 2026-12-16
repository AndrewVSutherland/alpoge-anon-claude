import P.CurvesOverFunctionFields.LieDerivativeTraces.ArithmeticConditionCondition

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open IntermediateField Polynomial
open scoped NNReal Classical

namespace IsPWOIffIsWFIsWFTheory

section MvPolynomialPolynomialConstBallData
variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

theorem valueEqZero_2 (IsDomainHenselianLocalRingCondition : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) : P.val 0 = 0 := by
  unfold PlaceImpl.val
  split_ifs with h
  · have hs := Classical.choose_spec h
    by_contra hNeInProof
    rcases hs with hs | hs
    · rw [zero_sub, neg_eq_zero] at hs
      exact hNeInProof ((algebraMap k F).injective (hs.trans (map_zero _).symm))
    · rw [zero_sub, ← map_neg] at hs
      have h2 := IsDomainHenselianLocalRingCondition.ratFunc k F P _ (neg_ne_zero.mpr hNeInProof)
      omega
  · rfl

theorem valueEqZero_380 (IsDomainHenselianLocalRingCondition : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) (z : F) : ∀ n, P.polynomialMvPolynomial_17 z 0 n = 0
  | 0 => by simp [PlaceImpl.polynomialMvPolynomial_17]
  | n + 1 => by simp [PlaceImpl.polynomialMvPolynomial_17, valueEqZero_380 IsDomainHenselianLocalRingCondition P z n, valueEqZero_2 IsDomainHenselianLocalRingCondition P]

theorem valueEqZero_111 (IsDomainHenselianLocalRingCondition : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) (z : F) (i : ℤ) : P.aevalEqZero_4 z i 0 = 0 := by
  unfold PlaceImpl.aevalEqZero_4
  split_ifs
  · rfl
  · rw [valueEqZero_380 IsDomainHenselianLocalRingCondition P z, valueEqZero_2 IsDomainHenselianLocalRingCondition P]

theorem valueEqZero_981 (IsDomainHenselianLocalRingCondition : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {z : F} (hz : P.valuationIdentity z = 1) {f : F} {n : ℤ}
    (hf : P.oneLeFinrank n f) {i : ℤ} (hi : i < n) : P.aevalEqZero_4 z i f = 0 := by
  by_cases h0 : f = 0
  · subst h0; exact valueEqZero_111 IsDomainHenselianLocalRingCondition P z i
  · rcases hf with h | h
    · exact absurd h h0
    · exact (IsDomainHenselianLocalRingCondition.ratFunc_17 k F P z f hz h0).1 i (by omega)

theorem inlInr_71 (IsDomainHenselianLocalRingCondition : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {z : F} (hz : P.valuationIdentity z = 1) {f : F} {n : ℤ}
    (h : ∀ i < n, P.aevalEqZero_4 z i f = 0) : P.oneLeFinrank n f := by
  by_cases h0 : f = 0
  · exact Or.inl h0
  · right
    by_contra hlt
    push_neg at hlt
    exact (IsDomainHenselianLocalRingCondition.ratFunc_17 k F P z f hz h0).2 (h _ hlt)

theorem coeffEqAeval_6 (IsDomainHenselianLocalRingCondition : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {z : F} (hz : P.valuationIdentity z = 1) (f : F) (i : ℤ) :
    (P.powerSeriesExpand z f).coeff i = P.aevalEqZero_4 z i f := by
  have hSupportEqIsWF : (Function.support fun i => P.aevalEqZero_4 z i f).IsPWO := by
    by_cases h0 : f = 0
    · subst h0; simp [valueEqZero_111 IsDomainHenselianLocalRingCondition P z]
    · refine Set.isPWO_iff_isWF.mpr (BddBelow.isWF ⟨P.valuationIdentity f, fun i hi => ?_⟩)
      by_contra h
      exact hi ((IsDomainHenselianLocalRingCondition.ratFunc_17 k F P z f hz h0).1 i (not_le.mp h))
  unfold PlaceImpl.powerSeriesExpand
  rw [dif_pos hSupportEqIsWF]

theorem algebraMapEqMul_12 (IsDomainHenselianLocalRingCondition : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {z : F} (hz : P.valuationIdentity z = 1) (f g : F) (c : k)
    (i : ℤ) : P.aevalEqZero_4 z i (f - algebraMap k F c * g) = P.aevalEqZero_4 z i f - c * P.aevalEqZero_4 z i g := by
  obtain ⟨φ, hφ, -⟩ := IsDomainHenselianLocalRingCondition.ratFunc_30 k F P z hz
  have hs : ∀ x : LaurentSeries k, (algebraMap k (LaurentSeries k) c * x).coeff i = c * x.coeff i := fun x => by
    simp [HahnSeries.algebraMap_apply']
  rw [← coeffEqAeval_6 IsDomainHenselianLocalRingCondition P hz, ← hφ, map_sub, map_mul, AlgHom.commutes, HahnSeries.coeff_sub, hs, hφ, hφ,
    coeffEqAeval_6 IsDomainHenselianLocalRingCondition P hz, coeffEqAeval_6 IsDomainHenselianLocalRingCondition P hz]

end MvPolynomialPolynomialConstBallData

theorem powIdentity_775 {Ω : Type} [Field Ω] (d : Derivation ℤ Ω Ω) (x : Ω) : d x⁻¹ = -(x⁻¹ ^ 2 * d x) := by
  rw [Derivation.leibniz_inv, smul_eq_mul, neg_mul]

def mulIdentity_44 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (N : IntermediateField K Ω) (d : Derivation ℤ Ω Ω)
    (h : ∀ x ∈ N, d x ∈ N) : Derivation ℤ N N :=
  Derivation.mk'
    { toFun := fun x => ⟨d x, h x x.2⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun n x => Subtype.ext (by simp) }
    fun x y => Subtype.ext (by simp [Derivation.leibniz, smul_eq_mul])

theorem mulIdentityIdentity_5 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (N : IntermediateField K Ω)
    (d : Derivation ℤ Ω Ω) (h : ∀ x ∈ N, d x ∈ N) (x : N) : (mulIdentity_44 N d h x : Ω) = d x := rfl

noncomputable def derivationInProof_128 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (d : Derivation ℤ Ω Ω)
    (h : ∀ c : L, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c') : Derivation ℤ L L :=
  Derivation.mk'
    { toFun := fun c => Classical.choose (h c)
      map_add' := fun x y => (algebraMap L Ω).injective (by
        have e1 := (Classical.choose_spec (h x)).symm
        have e2 := (Classical.choose_spec (h y)).symm
        have e3Impl := (Classical.choose_spec (h (x + y))).symm
        rw [e3Impl]; simp only [e1, e2, map_add])
      map_smul' := fun n x => (algebraMap L Ω).injective (by
        have e1 := (Classical.choose_spec (h x)).symm
        have e3Impl := (Classical.choose_spec (h (n • x))).symm
        rw [e3Impl]; simp only [RingHom.id_apply, e1, map_zsmul]) }
    fun x y => (algebraMap L Ω).injective (by
      have e1 := (Classical.choose_spec (h x)).symm
      have e2 := (Classical.choose_spec (h y)).symm
      have e3Impl := (Classical.choose_spec (h (x * y))).symm
      show algebraMap L Ω (Classical.choose (h (x * y))) =
        algebraMap L Ω (x • Classical.choose (h y) + y • Classical.choose (h x))
      rw [e3Impl]; simp only [e1, e2, map_add, map_mul, smul_eq_mul, Derivation.leibniz])

theorem algebraMapIdentity_328 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (d : Derivation ℤ Ω Ω)
    (h : ∀ c : L, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c') (c : L) :
    algebraMap L Ω (derivationInProof_128 d h c) = d (algebraMap L Ω c) := (Classical.choose_spec (h c)).symm

theorem intermediateFieldAlgebraicNumbers {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hB : ElimInrCondition L t)
    (d : Derivation ℤ Ω Ω) (algebraMapInProof_150 : ∀ c : L, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c')
    (N : IntermediateField L⟮t⟯ Ω) (ht : d t ∈ N) : ∀ x ∈ N, d x ∈ N := by
  haveI := hB.char
  have hsub : ∀ y : Ω, y ∈ L⟮t⟯ → y ∈ N := fun y hy => N.algebraMap_mem ⟨y, hy⟩
  let T : Subfield Ω :=
    { carrier := {x | x ∈ N ∧ d x ∈ N}
      mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem hx.1 hy.2) (mul_mem hy.1 hx.2)⟩
      one_mem' := ⟨one_mem N, by rw [Derivation.map_one_eq_zero]; exact zero_mem N⟩
      add_mem' := fun {x y} hx hy => ⟨add_mem hx.1 hy.1, by rw [map_add]; exact add_mem hx.2 hy.2⟩
      zero_mem' := ⟨zero_mem N, by rw [map_zero]; exact zero_mem N⟩
      neg_mem' := fun {x} hx => ⟨neg_mem hx.1, by rw [map_neg]; exact neg_mem hx.2⟩
      inv_mem' := fun x hx => ⟨inv_mem hx.1, by
        rw [powIdentity_775 d x]
        exact neg_mem (mul_mem (pow_mem (inv_mem hx.1) 2) hx.2)⟩ }
  have hLogBound_47 : ∀ c : L, algebraMap L Ω c ∈ T := fun c => by
    obtain ⟨c', hc'⟩ := algebraMapInProof_150 c
    exact ⟨hsub _ (IntermediateField.algebraMap_mem _ c), by
      rw [hc']; exact hsub _ (IntermediateField.algebraMap_mem _ c')⟩
  have hle : L⟮t⟯ ≤ T.toIntermediateField hLogBound_47 :=
    IntermediateField.adjoin_simple_le_iff.mpr ⟨hsub _ (IntermediateField.mem_adjoin_simple_self L t), ht⟩
  have h1 : ∀ y ∈ L⟮t⟯, d y ∈ N := fun y hy => (hle hy).2
  intro x hx
  have key : ∀ p : (L⟮t⟯)[X], d (aeval x p) - aeval x (derivative p) * d x ∈ N := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have e : d (aeval x (p + q)) - aeval x (derivative (p + q)) * d x =
          (d (aeval x p) - aeval x (derivative p) * d x) + (d (aeval x q) - aeval x (derivative q) * d x) := by
        simp only [map_add, Polynomial.derivative_add]; ring
      rw [e]; exact add_mem hp hq
    | monomial n a =>
      have e : d (aeval x (monomial n a)) - aeval x (derivative (monomial n a)) * d x =
          x ^ n * d (algebraMap L⟮t⟯ Ω a) := by
        rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
          Derivation.leibniz, Derivation.leibniz_pow]
        simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
        ring
      rw [e]; exact mul_mem (pow_mem hx n) (h1 _ a.2)
  have halg : IsIntegral L⟮t⟯ x := (hB.alg.isAlgebraic x).isIntegral
  haveI : CharZero L⟮t⟯ := charZero_of_injective_algebraMap (algebraMap L L⟮t⟯).injective
  have hsep : (minpoly L⟮t⟯ x).Separable := (minpoly.irreducible halg).separable
  have h0 := key (minpoly L⟮t⟯ x)
  rw [minpoly.aeval, map_zero, zero_sub] at h0
  have hNeInProof := hsep.aeval_derivative_ne_zero (minpoly.aeval L⟮t⟯ x)
  have hmem : aeval x (derivative (minpoly L⟮t⟯ x)) ∈ N := by
    have := Polynomial.aeval_algebraMap_apply Ω (⟨x, hx⟩ : N) (derivative (minpoly L⟮t⟯ x))
    rw [show algebraMap N Ω ⟨x, hx⟩ = x from rfl] at this
    rw [this]; exact SetLike.coe_mem _
  have := mul_mem (inv_mem hmem) (neg_mem h0)
  rwa [neg_neg, ← mul_assoc, inv_mul_cancel₀ hNeInProof, one_mul] at this

end IsPWOIffIsWFIsWFTheory

set_option maxHeartbeats 2000000 in
open IsPWOIffIsWFIsWFTheory in
theorem meanHaveI : DerivativeConditionCondition_4 := by
  intro IsDomainHenselianLocalRingCondition SubmoduleCompletionIterateCondition L Ω _ _ _ t hB b d u algebraMapInProof_150 hu0 hu1 hdu
  have ExpSpanBoundCondition := SubmoduleCompletionIterateCondition.mean L Ω t hB
  haveI := hB.char
  have core : ∀ c : Ω, b.1 (d c) ≤ b.1 c ∧ ((∀ c, d (algebraMap L Ω c) = 0) → d u = u → c ≠ 0 →
      ∃ ρ : ℚ, logLeNatAbs (b.1 c) = ρ * logLeNatAbs (b.1 u) ∧ b.1 (d c / c - ρ) < 1) := by
    intro c
    obtain ⟨N, -, hs, -⟩ := ExpSpanBoundCondition.level ⟨⊥, inferInstance⟩ {d t, u, c}
    have hdt : d t ∈ N.1 := hs _ (by simp)
    have hu : u ∈ N.1 := hs _ (by simp)
    have hc : c ∈ N.1 := hs _ (by simp)
    have hst := intermediateFieldAlgebraicNumbers hB d algebraMapInProof_150 N.1 hdt
    obtain ⟨hPolynomialMembership, π, -, -, hlg, -⟩ := ExpSpanBoundCondition.maximalIdealEqLog N
    obtain ⟨hunit, -, -⟩ := ExpSpanBoundCondition.valuationIdentity_2 N b
    letI := hPolynomialMembership
    set P := π b with hP
    obtain ⟨z, hz⟩ := IsDomainHenselianLocalRingCondition.ratFunc_3 L N.1 P
    set a := mulIdentity_44 N.1 d hst with ha
    set bL := derivationInProof_128 d algebraMapInProof_150 with hbL
    have hcomp : ∀ c : L, a (algebraMap L N.1 c) = algebraMap L N.1 (bL c) := fun c =>
      Subtype.ext ((algebraMapIdentity_328 d algebraMapInProof_150 c).symm)
    obtain ⟨-, hform⟩ := IsDomainHenselianLocalRingCondition.ratFunc_11 L N.1 P z a bL hz hcomp
    have hExpIdentity_94 : ∀ y : N.1, y ≠ 0 → (b.1 (y : Ω) : ℝ) = Real.exp (-(P.valuationIdentity y * b.mvPolynomialIdentity N)) := by
      intro y hy
      have hpos : (0 : ℝ) < b.1 (y : Ω) := by
        have : b.1 (y : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr (fun h => hy (Subtype.ext h))
        exact_mod_cast pos_iff_ne_zero.mpr this
      have h := hlg b y
      unfold logLeNatAbs at h
      rw [← Real.exp_log hpos]
      congr 1
      linarith
    have rootIdentity_2 : ∀ y y' : N.1, y' ≠ 0 → P.oneLeFinrank (P.valuationIdentity y') y → b.1 (y : Ω) ≤ b.1 (y' : Ω) := by
      intro y y' hy' h
      by_cases hy : y = 0
      · rw [hy]; simp
      · rcases h with h | h
        · exact absurd h hy
        · rw [← NNReal.coe_le_coe, hExpIdentity_94 y hy, hExpIdentity_94 y' hy', Real.exp_le_exp]
          have : (P.valuationIdentity y' : ℝ) ≤ P.valuationIdentity y := by exact_mod_cast h
          nlinarith
    have hByIdentity_537 : ∀ y y' : N.1, y' ≠ 0 → P.oneLeFinrank (P.valuationIdentity y' + 1) y → b.1 (y : Ω) < b.1 (y' : Ω) := by
      intro y y' hy' h
      by_cases hy : y = 0
      · rw [hy]
        have : b.1 (y' : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr (fun h => hy' (Subtype.ext h))
        simpa using pos_iff_ne_zero.mpr this
      · rcases h with h | h
        · exact absurd h hy
        · rw [← NNReal.coe_lt_coe, hExpIdentity_94 y hy, hExpIdentity_94 y' hy', Real.exp_lt_exp]
          have : (P.valuationIdentity y' : ℝ) + 1 ≤ P.valuationIdentity y := by exact_mod_cast h
          nlinarith
    have hValuationIdentityEqBy_6 : ∀ y y' : N.1, y' ≠ 0 → b.1 (y : Ω) ≤ b.1 (y' : Ω) → P.oneLeFinrank (P.valuationIdentity y') y := by
      intro y y' hy' h
      by_cases hy : y = 0
      · exact Or.inl hy
      · right
        rw [← NNReal.coe_le_coe, hExpIdentity_94 y hy, hExpIdentity_94 y' hy', Real.exp_le_exp] at h
        have : (P.valuationIdentity y' : ℝ) ≤ P.valuationIdentity y := by nlinarith
        exact_mod_cast this
    set iccSelf : N.1 := ⟨u, hu⟩ with isUnitSubmoduleSubfield
    have hSubtypeDistinct_8 : iccSelf ≠ 0 := fun h => hu0 (congrArg Subtype.val h)
    set e := P.valuationIdentity iccSelf with he
    have he1 : 1 ≤ e := by
      have h := NNReal.coe_lt_coe.mpr hu1
      rw [show (u : Ω) = (iccSelf : Ω) from rfl, hExpIdentity_94 iccSelf hSubtypeDistinct_8, NNReal.coe_one, ← Real.exp_zero, Real.exp_lt_exp] at h
      by_contra hh
      have : (e : ℝ) ≤ 0 := by exact_mod_cast (by omega : e ≤ 0)
      nlinarith
    have hau : P.oneLeFinrank e (a iccSelf) := hValuationIdentityEqBy_6 (a iccSelf) iccSelf hSubtypeDistinct_8 hdu
    have hInrIdentity_49 : P.oneLeFinrank e iccSelf := Or.inr le_rfl
    have hce : P.aevalEqZero_4 z e iccSelf ≠ 0 := (IsDomainHenselianLocalRingCondition.ratFunc_17 L N.1 P z iccSelf hz hSubtypeDistinct_8).2
    have hELeL : (e : L) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hz1Impl : P.oneLeFinrank 1 (a z) := by
      by_contra hcon
      have hInlDistinct_7 : a z ≠ 0 := fun h => hcon (Or.inl h)
      have hm : P.valuationIdentity (a z) ≤ 0 := by
        by_contra h'; exact hcon (Or.inr (by omega))
      set m := P.valuationIdentity (a z) with hm'
      have h := hform iccSelf (e + m - 1)
      rw [show e + m - 1 + 1 - P.valuationIdentity iccSelf = m by omega, Finset.Icc_self, Finset.sum_singleton,
        show e + m - 1 - m + 1 = e by ring, valueEqZero_981 IsDomainHenselianLocalRingCondition P hz hau (by omega : e + m - 1 < e),
        valueEqZero_981 IsDomainHenselianLocalRingCondition P hz hInrIdentity_49 (by omega : e + m - 1 < e), map_zero, zero_add] at h
      have hcmImpl : P.aevalEqZero_4 z m (a z) ≠ 0 := (IsDomainHenselianLocalRingCondition.ratFunc_17 L N.1 P z (a z) hz hInlDistinct_7).2
      exact mul_ne_zero (mul_ne_zero hcmImpl hELeL) hce h.symm
    have hValuationIdentityEqBy_7 : ∀ y : N.1, y ≠ 0 → P.oneLeFinrank (P.valuationIdentity y) (a y) := by
      intro y hy
      by_contra hcon
      have hInlDistinct_4 : a y ≠ 0 := fun h => hcon (Or.inl h)
      have hlt : P.valuationIdentity (a y) < P.valuationIdentity y := by
        by_contra h'; exact hcon (Or.inr (by omega))
      have h := (IsDomainHenselianLocalRingCondition.ratFunc_17 L N.1 P z (a y) hz hInlDistinct_4).2
      apply h
      rw [hform y, valueEqZero_981 IsDomainHenselianLocalRingCondition P hz (Or.inr le_rfl : P.oneLeFinrank (P.valuationIdentity y) y) hlt, map_zero, zero_add]
      refine Finset.sum_eq_zero fun j hj => ?_
      by_cases hHouseEqBy : a z = 0
      · rw [hHouseEqBy, valueEqZero_111 IsDomainHenselianLocalRingCondition P z, zero_mul, zero_mul]
      · rcases hz1Impl with h1 | h1
        · exact absurd h1 hHouseEqBy
        · rw [Finset.mem_Icc] at hj; omega
    refine ⟨?_, fun h0 h1 hc0 => ?_⟩
    · by_cases hc0 : c = 0
      · simp [hc0]
      · have hy : (⟨c, hc⟩ : N.1) ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
        exact rootIdentity_2 (a ⟨c, hc⟩) ⟨c, hc⟩ hy (hValuationIdentityEqBy_7 _ hy)
    · have hAlgebraMapIdentity_248 : ∀ x, bL x = 0 := fun x => (algebraMap L Ω).injective (by
        rw [map_zero, hbL, algebraMapIdentity_328, h0])
      have haU : a iccSelf = iccSelf := Subtype.ext h1
      have hInlDistinct_7 : a z ≠ 0 := by
        intro hz0Impl
        have h := hform iccSelf e
        rw [haU, hAlgebraMapIdentity_248, zero_add, Finset.sum_eq_zero (fun j _ => by rw [hz0Impl, valueEqZero_111 IsDomainHenselianLocalRingCondition P z, zero_mul, zero_mul])]
          at h
        exact hce h
      have hm1 : P.valuationIdentity (a z) = 1 := by
        rcases hz1Impl with h | h
        · exact absurd h hInlDistinct_7
        · by_contra hNeInProof
          have h2 := hform iccSelf e
          rw [haU, hAlgebraMapIdentity_248, zero_add, Finset.Icc_eq_empty (by omega), Finset.sum_empty] at h2
          exact hce h2
      have hγ : P.aevalEqZero_4 z 1 (a z) * (e : L) = 1 := by
        have h2 := hform iccSelf e
        rw [haU, hAlgebraMapIdentity_248, zero_add, hm1, show e + 1 - P.valuationIdentity iccSelf = 1 by omega, Finset.Icc_self, Finset.sum_singleton,
          show e - 1 + 1 = e by ring] at h2
        have : P.aevalEqZero_4 z e iccSelf * (P.aevalEqZero_4 z 1 (a z) * (e : L)) = P.aevalEqZero_4 z e iccSelf * 1 := by
          rw [mul_one]; nth_rewrite 2 [h2]; ring
        exact mul_left_cancel₀ hce this
      set y : N.1 := ⟨c, hc⟩ with hy'
      have hy : y ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
      set r := P.valuationIdentity y with hr
      refine ⟨(r : ℚ) / e, ?_, ?_⟩
      · rw [show (c : Ω) = (y : Ω) from rfl, show (u : Ω) = (iccSelf : Ω) from rfl, hlg b y, hlg b iccSelf]
        have : (e : ℝ) ≠ 0 := by exact_mod_cast (by omega : e ≠ 0)
        rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
        field_simp
        try ring
      · set ρ : ℚ := (r : ℚ) / e with hρ
        set g : N.1 := a y - algebraMap L N.1 (ρ : L) * y with hg
        have isIntegralIntermediateField_3 : (ρ : L) = (r : L) / (e : L) := by rw [hρ]; push_cast; ring
        have hcg : ∀ i < r + 1, P.aevalEqZero_4 z i g = 0 := by
          intro i hi
          rw [hg, algebraMapEqMul_12 IsDomainHenselianLocalRingCondition P hz]
          rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hi) with hi | hi
          · rw [valueEqZero_981 IsDomainHenselianLocalRingCondition P hz (hValuationIdentityEqBy_7 y hy) hi, valueEqZero_981 IsDomainHenselianLocalRingCondition P hz (Or.inr le_rfl : P.oneLeFinrank r y) hi, mul_zero,
              sub_zero]
          · subst hi
            rw [hform y, hAlgebraMapIdentity_248, zero_add, hm1, show P.valuationIdentity y + 1 - P.valuationIdentity y = 1 by ring, Finset.Icc_self,
              Finset.sum_singleton, show P.valuationIdentity y - 1 + 1 = P.valuationIdentity y by ring, isIntegralIntermediateField_3,
              eq_inv_of_mul_eq_one_left hγ]
            field_simp
            ring
        have hgb : b.1 (g : Ω) < b.1 (y : Ω) := hByIdentity_537 g y hy (inlInr_71 IsDomainHenselianLocalRingCondition P hz hcg)
        have hgcImpl : (g : Ω) = d c - (ρ : Ω) * c := by
          rw [hg, ← map_ratCast (algebraMap L Ω)]
          rfl
        have : d c / c - (ρ : Ω) = (d c - (ρ : Ω) * c) / c := by field_simp
        rw [this, map_div₀, ← hgcImpl]
        have hpos : 0 < b.1 (y : Ω) := by
          have : b.1 (y : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr (fun h => hy (Subtype.ext h))
          exact pos_iff_ne_zero.mpr this
        exact (div_lt_one hpos).mpr hgb
  exact ⟨fun c => (core c).1, fun h0 h1 c hc => (core c).2 h0 h1 hc⟩

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
