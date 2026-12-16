import P.CurvesOverFunctionFields.FieldOfModuli.TrdegFrame
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli.EquivDerivationTheory

open Arithmetic.FunctionFieldCurves

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

private theorem powIdentity_476 (a : Derivation ℤ F F) (z : F) (m : ℕ) :
    a (z ^ m) * z = (m : F) * z ^ m * a z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination z * ih

theorem evalIdentityAevalIff_2 (hL : CardInjectiveSupportMonomialPrimes) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (hl : RedAlgebraMapMapAlgebraMapOnFunData d a) (Q : PlaceImpl k F) (hQ : Q.oneLeFinrank 0 (a Q.aevalIff_4)) {f : F} (hf : Q.oneLeFinrank 0 f) :
    Q.oneLeFinrank 0 (a f) := by
  have hz := Q.evalIdentity_6 hL.ratFunc_3
  have h1 := (hL.ratFunc_11 k F Q Q.aevalIff_4 a d hz hl).1
  have hmem : a Q.aevalIff_4 ∈ Q.R := (hL.placeCondition_2 k F Q _).mpr hQ
  exact (hL.placeCondition_2 k F Q _).mp (h1.mpr hmem f ((hL.placeCondition_2 k F Q f).mpr hf))

theorem aevalIffIdentity_20 (hL : CardInjectiveSupportMonomialPrimes) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (hl : RedAlgebraMapMapAlgebraMapOnFunData d a) (P : PlaceImpl k F) (hP : P.oneLeFinrank 0 (a P.aevalIff_4)) {f : F} (hf : f ≠ 0) {m : ℕ}
    (hm : P.valuationIdentity f = -m) :
    ∃ r : F, P.oneLeFinrank 0 r ∧ a f = f * (r - (m : F) * (a P.aevalIff_4 / P.aevalIff_4)) := by
  have hz1Impl := P.evalIdentity_6 hL.ratFunc_3
  have hz0Impl : P.aevalIff_4 ≠ 0 := P.aevalIffNeZero hL.ratFunc_3
  have hzmImpl : P.aevalIff_4 ^ m ≠ 0 := pow_ne_zero m hz0Impl
  have hu0 : f * P.aevalIff_4 ^ m ≠ 0 := mul_ne_zero hf hzmImpl
  have hordImpl : P.valuationIdentity (f * P.aevalIff_4 ^ m) = 0 := by
    rw [hL.unfoldVAdd k F P _ _ hf hzmImpl, P.orderIdentity_3 hL.unfoldVAdd hz0Impl, hz1Impl, hm]
    ring
  have hgeImpl : P.oneLeFinrank 0 (f * P.aevalIff_4 ^ m) := Or.inr hordImpl.ge
  have hgi : P.oneLeFinrank 0 (f * P.aevalIff_4 ^ m)⁻¹ := by
    refine Or.inr ?_
    rw [P.orderIdentity hL.unfoldVAdd hu0, hordImpl, neg_zero]
  refine ⟨a (f * P.aevalIff_4 ^ m) / (f * P.aevalIff_4 ^ m), ?_, ?_⟩
  · rw [div_eq_mul_inv]
    have := P.algebraMapInProof_3 hL.unfoldVAdd (evalIdentityAevalIff_2 hL hl P hP hgeImpl) hgi
    simpa using this
  · have hu : a (f * P.aevalIff_4 ^ m) = f * a (P.aevalIff_4 ^ m) + P.aevalIff_4 ^ m * a f := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hpowImpl := powIdentity_476 a P.aevalIff_4 m
    have hkeyImpl : a (f * P.aevalIff_4 ^ m) / (f * P.aevalIff_4 ^ m) =
        (a f * P.aevalIff_4 + f * ((m : F) * a P.aevalIff_4)) / (f * P.aevalIff_4) := by
      rw [div_eq_div_iff hu0 (mul_ne_zero hf hz0Impl)]
      linear_combination (f * P.aevalIff_4) * hu + f ^ 2 * hpowImpl
    rw [hkeyImpl]
    field_simp
    ring

theorem valuationIdentityExistsLe (hL : CardInjectiveSupportMonomialPrimes) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (hl : RedAlgebraMapMapAlgebraMapOnFunData d a) (P : PlaceImpl k F) (hP : P.oneLeFinrank 0 (a P.aevalIff_4)) {f : F} (hf : f ≠ 0) {m : ℕ}
    (hm : P.valuationIdentity f = -m) : P.oneLeFinrank (-m - 1) (a f) := by
  obtain ⟨r, hr, he⟩ := aevalIffIdentity_20 hL hl P hP hf hm
  have hz0Impl : P.aevalIff_4 ≠ 0 := P.aevalIffNeZero hL.ratFunc_3
  have hf' : P.oneLeFinrank (-m) f := Or.inr hm.ge
  have hzi : P.oneLeFinrank (-1) P.aevalIff_4⁻¹ := by
    refine Or.inr ?_
    rw [P.orderIdentity hL.unfoldVAdd hz0Impl, P.evalIdentity_6 hL.ratFunc_3]
  have hm' : P.oneLeFinrank 0 (m : F) := by
    have := P.algebraMapInProof_4 hL.ratFunc (m : k)
    simpa using this
  have hl' : P.oneLeFinrank (-1) ((m : F) * (a P.aevalIff_4 / P.aevalIff_4)) := by
    rw [div_eq_mul_inv]
    have := P.algebraMapInProof_3 hL.unfoldVAdd hm' (P.algebraMapInProof_3 hL.unfoldVAdd hP hzi)
    simpa using this
  have hb : P.oneLeFinrank (-1) (r - (m : F) * (a P.aevalIff_4 / P.aevalIff_4)) :=
    P.subEqAddNeg hL.unfoldVAdd hL.addValuationWithTop (P.leTransInProof (by norm_num) hr) hl'
  rw [he]
  have := P.algebraMapInProof_3 hL.unfoldVAdd hf' hb
  simpa [sub_eq_add_neg] using this

theorem inrInProof_19 (hL : CardInjectiveSupportMonomialPrimes) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (hl : RedAlgebraMapMapAlgebraMapOnFunData d a) (P : PlaceImpl k F) (hP : P.oneLeFinrank 0 (a P.aevalIff_4)) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) {m n : ℕ} (hxm : P.valuationIdentity x = -m) (hynImpl : P.valuationIdentity y = -n) :
    P.oneLeFinrank (-(m + n : ℤ)) ((n : F) * y * a x - (m : F) * x * a y) := by
  obtain ⟨r1, hr1, he1⟩ := aevalIffIdentity_20 hL hl P hP hx hxm
  obtain ⟨r2, hr2Impl, he2Impl⟩ := aevalIffIdentity_20 hL hl P hP hy hynImpl
  have hidImpl : (n : F) * y * a x - (m : F) * x * a y = x * y * ((n : F) * r1 - (m : F) * r2) := by
    rw [he1, he2Impl]
    ring
  have hxy : P.oneLeFinrank (-(m + n : ℤ)) (x * y) := by
    refine Or.inr ?_
    rw [hL.unfoldVAdd k F P _ _ hx hy, hxm, hynImpl]
    omega
  have hn' : P.oneLeFinrank 0 (n : F) := by simpa using P.algebraMapInProof_4 hL.ratFunc (n : k)
  have hm' : P.oneLeFinrank 0 (m : F) := by simpa using P.algebraMapInProof_4 hL.ratFunc (m : k)
  have hs : P.oneLeFinrank 0 ((n : F) * r1 - (m : F) * r2) :=
    P.subEqAddNeg hL.unfoldVAdd hL.addValuationWithTop (by simpa using P.algebraMapInProof_3 hL.unfoldVAdd hn' hr1)
      (by simpa using P.algebraMapInProof_3 hL.unfoldVAdd hm' hr2Impl)
  rw [hidImpl]
  simpa using P.algebraMapInProof_3 hL.unfoldVAdd hxy hs

end Arithmetic.FunctionFieldCurves.FieldOfModuli.EquivDerivationTheory
