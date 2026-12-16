import P.CurvesOverFunctionFields.SemistableReduction.Subring

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {b : Valuation Ω ℝ≥0}

private noncomputable def algebraMapRootMultiplicity (b : Valuation Ω ℝ≥0) (l : L) (p : Polynomial Ω) : ℤ :=
  ∑ᶠ (c : Ω) (_ : b (c - algebraMap L Ω l) < 1), (p.rootMultiplicity c : ℤ)

private theorem algebraMapDistinct_17 (l : L) {p : Polynomial Ω} (hp : p ≠ 0) :
    {c | b (c - algebraMap L Ω l) < 1 ∧ (p.rootMultiplicity c : ℤ) ≠ 0}.Finite := by
  refine (p.roots.toFinset.finite_toSet).subset fun c hc => ?_
  have h0 : 0 < p.rootMultiplicity c := by
    have := hc.2
    omega
  simpa [Multiset.mem_toFinset, mem_roots hp] using (rootMultiplicity_pos hp).1 h0

private theorem mulEqAdd_174 (l : L) {p q : Polynomial Ω} (hp : p ≠ 0) (hq : q ≠ 0) :
    algebraMapRootMultiplicity b l (p * q) = algebraMapRootMultiplicity b l p + algebraMapRootMultiplicity b l q := by
  unfold algebraMapRootMultiplicity
  rw [← sumIdentity_115 _ (algebraMapDistinct_17 l hp) (algebraMapDistinct_17 l hq)]
  refine finsum_congr fun c => finsum_congr fun _ => ?_
  rw [rootMultiplicity_mul (mul_ne_zero hp hq)]
  push_cast
  rfl

private theorem valueEqZero_975 (l : L) (a : Ω) : algebraMapRootMultiplicity b l (C a) = 0 := by
  simp [algebraMapRootMultiplicity, rootMultiplicity_C]

private theorem subEqAlgebraMap_2 (l : L) (c : Ω) :
    algebraMapRootMultiplicity b l (X - C c) = if b (c - algebraMap L Ω l) < 1 then 1 else 0 := by
  unfold algebraMapRootMultiplicity
  rw [sumIdentity_37 _ _ {c} fun x _ hx => by
    rw [rootMultiplicity_X_sub_C] at hx
    by_contra h
    simp_all]
  by_cases h : b (c - algebraMap L Ω l) < 1 <;> simp [h, rootMultiplicity_X_sub_C]

private theorem eqZeroOrPosCoeffC {a : Ω} {a' : L} (h : b (a - algebraMap L Ω a') < 1) :
    InlConditionLamCondition b (C a) (C a') := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using h
  · simp [coeff_C, hk.ne']

private theorem mapNegCoeffXZero {c : Ω} {c' : L} (h : b (c - algebraMap L Ω c') < 1) :
    InlConditionLamCondition b (X - C c) (X - C c') := by
  intro k
  rcases k with _ | _ | k
  · rw [← b.map_neg]
    convert h using 2
    simp [coeff_X_zero]
    ring
  · simp [coeff_X]
  · simp [coeff_X]

private theorem polynomialInProof_111 {d : Ω} (h : b d < 1) : InlConditionLamCondition b (1 - C d * X) (1 : Polynomial L) := by
  intro k
  simp only [coeff_sub, coeff_one, coeff_C_mul_X]
  rcases k with _ | _ | k
  · simp
  · simpa using h
  · simp

private theorem mulIdentity_1256 (hK : ValuationCoeffGenIdentityOffDiagData L b) {p u q : Polynomial Ω} {p' u' : Polynomial L} (hpu : p = u * q)
    (hp : InlConditionLamCondition b p p') (hp0 : p' ≠ 0) (hu : InlConditionLamCondition b u u') (hu0 : u' ≠ 0) :
    ∃ q' : Polynomial L, InlConditionLamCondition b q q' ∧ p' = u' * q' ∧ q' ≠ 0 := by
  have h1 : genIdentity b u = 1 := le_antisymm (hK.size u u' hu).1 (not_lt.1 fun h => hu0 ((hK.size u u' hu).2.2 h))
  have h2 : genIdentity b q ≤ 1 := by
    have := (hK.size p p' hp).1
    rwa [hpu, hK.mul, h1, one_mul] at this
  obtain ⟨q', hq⟩ := hK.red q h2
  have h3 : p' = u' * q' := hK.uniq p _ _ hp (hpu ▸ hK.polynomialIdentityIdentity u q u' q' hu hq)
  exact ⟨q', hq, h3, fun h => hp0 (by simp [h3, h])⟩

private theorem pNeZero (hK : ValuationCoeffGenIdentityOffDiagData L b) {p : Polynomial Ω} {p' : Polynomial L} (hp : InlConditionLamCondition b p p')
    (hp0 : p' ≠ 0) : p ≠ 0 := by
  rintro rfl
  exact hp0 ((hK.size 0 p' hp).2.2 (by simp [(hK.zero 0).2]))

private theorem rootMultiplicityIdentity_3 (hb : ValuationCharCharZeroOffDiagData L b) (hK : ValuationCoeffGenIdentityOffDiagData L b) (l : L) {p : Polynomial Ω} {p' : Polynomial L}
    (hd : p.natDegree = 0) (hp : InlConditionLamCondition b p p') :
    algebraMapRootMultiplicity b l p = p'.rootMultiplicity l := by
  have hle : b (p.coeff 0) ≤ 1 := by
    have := (hK.size p p' hp).1
    exact (hK.coeff p 0).trans this
  obtain ⟨a', ha'⟩ := hb.residue _ hle
  have hC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hd
  have : p' = C a' := hK.uniq p _ _ hp (hC ▸ eqZeroOrPosCoeffC ha')
  rw [hC, valueEqZero_975, this, rootMultiplicity_C]
  rfl

private theorem rootMultiplicityDistinct (hb : ValuationCharCharZeroOffDiagData L b) (hK : ValuationCoeffGenIdentityOffDiagData L b) (l : L) (n : ℕ) :
    ∀ (p : Polynomial Ω) (p' : Polynomial L), p.natDegree = n → InlConditionLamCondition b p p' → p' ≠ 0 →
      algebraMapRootMultiplicity b l p = p'.rootMultiplicity l := by
  have := hb.closed
  induction n with
  | zero => exact fun p p' hd hp hp0 => rootMultiplicityIdentity_3 hb hK l hd hp
  | succ n ih =>
    intro p p' hd hp hp0
    have hpne := pNeZero hK hp hp0
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p (by
      rw [degree_eq_natDegree hpne, hd]; exact_mod_cast Nat.succ_ne_zero n)
    set q := p /ₘ (X - C c) with rangePolynomial_2
    have hpq : p = (X - C c) * q := ((mul_divByMonic_eq_iff_isRoot).2 hc).symm
    have hNatDegreeStrictBound : q.natDegree = n := by
      rw [rangePolynomial_2, natDegree_divByMonic _ (monic_X_sub_C c), hd, natDegree_X_sub_C]; rfl
    have hPolynomialDistinct_2 : q ≠ 0 := fun h => hpne (by rw [hpq, h, mul_zero])
    have hFinsuppDistinct_2 : (X - C c : Polynomial Ω) ≠ 0 := X_sub_C_ne_zero c
    by_cases hcb : b c ≤ 1
    · obtain ⟨c', hc'⟩ := hb.residue c hcb
      have hSupportCard : (X - C c' : Polynomial L) ≠ 0 := X_sub_C_ne_zero c'
      obtain ⟨q', hq, hpq', hq0Impl⟩ := mulIdentity_1256 hK hpq hp hp0 (mapNegCoeffXZero hc') hSupportCard
      rw [hpq, mulEqAdd_174 l hFinsuppDistinct_2 hPolynomialDistinct_2, subEqAlgebraMap_2, ih q q' hNatDegreeStrictBound hq hq0Impl, hpq',
        rootMultiplicity_mul (mul_ne_zero hSupportCard hq0Impl), rootMultiplicity_X_sub_C]
      have key : b (c - algebraMap L Ω l) < 1 ↔ l = c' :=
        ⟨fun h => hb.xEqY_2 h hc', fun h => h ▸ hc'⟩
      by_cases hl : l = c'
      · subst hl
        simp [hc']
      · simp [hl, key]
    · have hc0 : c ≠ 0 := by rintro rfl; simp at hcb
      have hd1Impl : b c⁻¹ < 1 := by
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ (not_le.1 hcb)
      set u : Polynomial Ω := 1 - C c⁻¹ * X
      set q₂ : Polynomial Ω := C (-c) * q
      have hlinImpl : X - C c = C (-c) * u := by
        simp only [u, mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ hc0, C_neg, C_1]
        ring
      have hpu : p = u * q₂ := by rw [hpq, hlinImpl]; simp only [q₂]; ring
      have hUNeDivNeZero : u ≠ 0 := fun h => hFinsuppDistinct_2 (by rw [hlinImpl, h, mul_zero])
      have hMulNeZeroDistinct_5 : q₂ ≠ 0 := mul_ne_zero (by simpa using hc0) hPolynomialDistinct_2
      have hNatDegreeEqNatDegreeCMul : q₂.natDegree = n := by rw [natDegree_C_mul (neg_ne_zero.2 hc0), hNatDegreeStrictBound]
      obtain ⟨q', hq, hpq', hq0Impl⟩ := mulIdentity_1256 hK hpu hp hp0 (polynomialInProof_111 hd1Impl) one_ne_zero
      have hfarImpl : ¬b (c - algebraMap L Ω l) < 1 := fun h => hcb (hb.eRealLeDeg h)
      have hu : algebraMapRootMultiplicity b     l u = 0 := by
        have h1 : algebraMapRootMultiplicity     b l (X - C c) = algebraMapRootMultiplicity b l (C (-c)) + algebraMapRootMultiplicity b l u := by
          rw [hlinImpl, mulEqAdd_174 l (by simpa using hc0) hUNeDivNeZero]
        have h2 : (if b (c - algebraMap L Ω l) < 1 then (1 : ℤ) else 0) = 0 := by simp [hfarImpl]
        rw [subEqAlgebraMap_2, h2,      valueEqZero_975, zero_add] at h1
        exact h1.symm
      rw [hpu, mulEqAdd_174        l hUNeDivNeZero hMulNeZeroDistinct_5, hu, zero_add, ih q₂ q' hNatDegreeEqNatDegreeCMul hq hq0Impl, hpq', one_mul]

theorem arithmeticInProof_142 : ValuationConditionCondition_21 := by
  intro hPL L Ω _ _ _ b hb p p' l hp hp0
  exact rootMultiplicityDistinct hb (hPL L Ω b hb) l _ p p' rfl hp hp0

end Arithmetic.FunctionFieldCurves.NodalReduction
