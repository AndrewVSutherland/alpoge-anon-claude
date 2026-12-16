import P.CurvesOverFunctionFields.LieDerivativeTraces.Model
import P.CurvesOverFunctionFields.LieDerivativeTraces.DerivationFrame
import P.CurvesOverFunctionFields.LieDerivativeTraces.ToFunProdGt
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis

noncomputable section

namespace Arithmetic.ModuliHeights.ArithmeticActionCondition

open FunctionFieldCurves LieDerivativeTraces
open scoped Classical NNReal

section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {X : Frame k F}

theorem ptsIdentity_7 (T : Finset (PlaceImpl k F)) (y : PlaceImpl k F) : pts T y = if y ∈ T then 1 else 0 :=
  finsuppIdentity_20 T 1 y

theorem finsuppEqMul (y : PlaceImpl k F) (n : ℤ) : EqnLocallyOpensToBaseData.asIdealEqP (Finsupp.single y n) = n := Finsupp.sum_single_index rfl

theorem ptsIdentity_2 {T : Finset (PlaceImpl k F)} {y : PlaceImpl k F} (h : y ∉ T) :
    pts (insert y T) = Finsupp.single y 1 + pts T := Finset.sum_insert h

variable [IrreducibleSubmoduleCondition k F]

theorem ptsEqCard_2 (T : Finset (PlaceImpl k F)) : (pts T).asIdealEqP = T.card := by
  induction T using Finset.induction_on with
  | empty => simp [pts, EqnLocallyOpensToBaseData.asIdealEqP]
  | insert y T h ih =>
    rw [ptsIdentity_2 h, EqnLocallyOpensToBaseData.mLeAdd, ih, finsuppEqMul, Finset.card_insert_of_notMem h]; push_cast; ring

theorem supportIdentitySumLeSumLe {E E' : EqnLocallyOpensToBaseData k F} (h : E ≤ E') : E.asIdealEqP ≤ E'.asIdealEqP := by
  have : 0 ≤ (E' - E).asIdealEqP := Finset.sum_nonneg fun y _ => by simpa using h y
  rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree] at this
  omega

theorem placeIff_8 (cl : CardInjectiveSupportMonomialPrimes) {n : ℤ} {q : F} : q ∈ X.R n 0 ↔ ∀ y : PlaceImpl k F, y.oneLeFinrank (-(n * X.K y)) q := by
  simp [coeffIff_2 cl]

theorem ptsIff (cl : CardInjectiveSupportMonomialPrimes) {n : ℤ} {q : F} {T : Finset (PlaceImpl k F)} :
    q ∈ X.R n (-pts T) ↔ q ∈ X.R n 0 ∧ ∀ y ∈ T, AevalNormCondition X n y q := by
  rw [coeffIff_2 cl, placeIff_8 cl]
  simp only [Finsupp.neg_apply, neg_neg, ptsIdentity_7]
  refine ⟨fun h => ⟨fun y => y.leTransInProof ?_ (h y), fun y hy => by simpa [hy, AevalNormCondition] using h y⟩, fun h y => ?_⟩
  · split_ifs <;> omega
  · split_ifs with hy
    · exact h.2 y hy
    · simpa using h.1 y

theorem qMembership_3 (cl : CardInjectiveSupportMonomialPrimes) {S : Set (PlaceImpl k F)} {q : F} (h : q ∈ normLePadicAlgCl X S) : q ∈ X.R 3 0 := by
  obtain ⟨-, T, -, hT⟩ := h
  exact ((ptsIff cl).1 (hT ▸ Submodule.mem_span_singleton_self q)).1

theorem qNeValuationIdentity (cl : CardInjectiveSupportMonomialPrimes) {n : ℤ} {q : F} {y : PlaceImpl k F} (hq : q ∈ X.R n 0) (h : ¬AevalNormCondition X n y q) :
    q ≠ 0 ∧ y.valuationIdentity q = -(n * X.K y) := by
  have h0 : q ≠ 0 := fun e => h (Or.inl e)
  have h1 := (y.valuationIdentityIff h0).1 ((placeIff_8 cl).1 hq y)
  rw [AevalNormCondition, y.valuationIdentityIff h0] at h
  exact ⟨h0, by omega⟩

theorem unfoldMapMul (cl : CardInjectiveSupportMonomialPrimes) {n : ℤ} {q q' : F} {y : PlaceImpl k F} (hq : q ∈ X.R n 0) (hq' : q' ∈ X.R n 0)
    (h : ¬AevalNormCondition X n y q') : y.oneLeFinrank 0 (q / q') := by
  obtain ⟨h0, h1⟩ := qNeValuationIdentity cl hq' h
  rcases (placeIff_8 cl).1 hq y with rfl | h2
  · exact Or.inl (zero_div _)
  by_cases h3 : q = 0
  · exact Or.inl (by rw [h3, zero_div])
  · exact Or.inr (by rw [y.valuationIdentityIdentity_2 cl.unfoldVAdd h3 h0]; omega)

theorem unfoldAeval (cl : CardInjectiveSupportMonomialPrimes) {n : ℤ} {q : F} {y : PlaceImpl k F} {c : k} (hc : c ≠ 0) :
    AevalNormCondition X n y (c • q) ↔ AevalNormCondition X n y q :=
  ⟨fun h => by simpa [hc, AevalNormCondition] using algebraMapInProof_22 cl c⁻¹ h, algebraMapInProof_22 cl c⟩

theorem algebraMapIdentity_12 (cl : CardInjectiveSupportMonomialPrimes) {y : PlaceImpl k F} (c : k) {f : F} (hf : y.oneLeFinrank 0 f) : y.val (c • f) = c * y.val f := by
  rw [Algebra.smul_def, y.algebraMapInProof_2 cl.unfoldVAdd cl.addValuationWithTop cl.ratFunc cl.ratFunc_2 (y.algebraMapInProof_4 cl.ratFunc c) hf,
    y.algebraMapEqC cl.unfoldVAdd cl.addValuationWithTop cl.ratFunc cl.ratFunc_2]

theorem iffAlgebraMapUnfoldVAdd (cl : CardInjectiveSupportMonomialPrimes) {y : PlaceImpl k F} {f : F} (hf : y.oneLeFinrank 0 f) : y.val f = 0 ↔ y.oneLeFinrank 1 f :=
  ⟨fun h => by simpa [h] using y.algebraMapInProof_8 cl.ratFunc_2 hf,
    fun h => y.aevalEqC cl.unfoldVAdd cl.addValuationWithTop cl.ratFunc cl.ratFunc_2 (by simpa using h)⟩

theorem aevalIff_9 (H : NodeCondition) {n : ℤ} {q : F} (hq : q ∈ X.R n 0) (y : PlaceImpl k F) :
    AevalNormCondition X n y q ↔ prodGt X n y.aevalIff_4 y 0 q = 0 := by
  have hz := y.evalIdentity_6 H.aevalEqAlgebraMap.ratFunc_3
  have h0 := (mulIffProdGt X H.trace.heightInProof_7 hz n 0 q).1 (by simpa using (placeIff_8 H.aevalEqAlgebraMap).1 hq y)
  rw [AevalNormCondition, mulIffProdGt X H.trace.heightInProof_7 hz]
  refine ⟨fun h => h 0 one_pos, fun h l hl => ?_⟩
  rcases (Int.lt_add_one_iff.1 (by simpa using hl) : l ≤ 0).lt_or_eq with h1 | rfl
  exacts [h0 l h1, h]

theorem degreeLeFinrank (cl : CardInjectiveSupportMonomialPrimes) {n : ℤ} {q : F} (hq : q ∈ X.R n 0) (h0 : q ≠ 0) : ∃ E : EqnLocallyOpensToBaseData k F,
    E = evalLePow k q + n • X.K ∧ 0 ≤ E ∧ E.asIdealEqP = n * (2 * genusImpl k F - 2) ∧ (∀ y, E y = y.valuationIdentity q + n * X.K y) ∧
      ∀ y, y ∈ E.support ↔ AevalNormCondition X n y q := by
  have h1 : ∀ y, (evalLePow k q + n • X.K) y = y.valuationIdentity q + n * X.K y := fun y => by simp [valuationIdentityIdentity_4 cl.ratFunc_4 h0]
  have h2 := fun y : PlaceImpl k F => (y.valuationIdentityIff h0).1 ((placeIff_8 cl).1 hq y)
  refine ⟨_, rfl, fun y => ?_, ?_, h1, fun y => ?_⟩
  · have := h2 y
    rw [h1, Finsupp.zero_apply]; omega
  · rw [EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree, cl.arithmeticCondition_2 k F q h0, cl.ratFunc_7 k F X, zero_add]
  · have := h2 y
    rw [Finsupp.mem_support_iff, h1, AevalNormCondition, y.valuationIdentityIff h0]; omega

theorem supportLeTotalDegree {E : EqnLocallyOpensToBaseData k F} (h : 0 ≤ E) : (E.support.card : ℤ) ≤ E.asIdealEqP := by
  rw [← ptsEqCard_2]
  refine supportIdentitySumLeSumLe fun y => ?_
  have := h y
  rw [ptsIdentity_7]
  split_ifs with hy
  · have := Finsupp.mem_support_iff.1 hy
    simp only [Finsupp.zero_apply] at *; omega
  · exact this

theorem existsHaveIFiniteDimensional (cl : CardInjectiveSupportMonomialPrimes) (n : ℤ) (E : EqnLocallyOpensToBaseData k F) : ∃ (r : ℕ) (e : Fin r → F), LinearIndependentSubmoduleCondition k e (X.R n E) :=
  haveI : FiniteDimensional k (X.R n E) := cl.ratFunc_5 k F _
  ⟨_, _, linearIndependentEqW _⟩

end

theorem PeriodPairMatrixPrimData.lamNeZero {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
    {W : Submodule Ω V} (h : PeriodPairMatrixPrimData b ν W) {v : V} (hvImpl : v ∈ W) (h0 : v ≠ 0) : ν v ≠ 0 := by
  obtain ⟨r, e, rfl, appendInProof_8⟩ := h
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hvImpl
  rw [appendInProof_8 a]
  intro h
  refine h0 (Finset.sum_eq_zero fun i _ => ?_)
  have : b (a i) ≤ 0 := h ▸ Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  rw [(map_eq_zero b).1 (nonpos_iff_eq_zero.1 this), zero_smul]

theorem valueNonneg_417 (H : NodeCondition) {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]
    {t : Ω} (ht : ElimInrCondition L t) (hg : 2 ≤ genusImpl Ω F) (C : MvPolynomialDenCondition L F t) {n : ℤ} (hn : 2 ≤ n) :
    0 ≤ integralIdentity_2 (C.ν n) (C.X.R n 0) := by
  obtain ⟨h1, h2, -⟩ := H.positivity L Ω F t ht hg C
  rw [(H.heightInProof_2 L Ω F t ht hg C).2.2 n hn]
  have h3 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : 0 ≤ C.la := by unfold MvPolynomialDenCondition.isNonarchimedeanFactorial at h1; linarith
  have h5 : (0 : ℝ) ≤ n * (n - 1) / 2 := by nlinarith
  positivity

end Arithmetic.ModuliHeights.ArithmeticActionCondition
