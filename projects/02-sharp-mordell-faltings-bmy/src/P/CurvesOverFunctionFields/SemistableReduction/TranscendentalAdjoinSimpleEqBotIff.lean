import P.CurvesOverFunctionFields.SemistableReduction.Subring
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

section FilterCondition

variable {k E : Type} [Field k] [Field E] [Algebra k E] [IrreducibleSubmoduleCondition k E]

private theorem maxEqZero_5 {α : Type} (D : α →₀ ℤ)
    (h : (D.sum fun _ n => max 0 (-n)) = 1) :
    ∃ P, max 0 (-D P) = 1 ∧ ∀ Q, Q ≠ P → max 0 (-D Q) = 0 := by
  unfold Finsupp.sum at h
  have hnn : ∀ x, 0 ≤ max 0 (-D x) := fun x => le_max_left _ _
  obtain ⟨P, hP, hP0⟩ : ∃ P ∈ D.support, max 0 (-D P) ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [Finset.sum_eq_zero hc] at h
    exact zero_ne_one h
  have hle : max 0 (-D P) ≤ 1 := h ▸ Finset.single_le_sum (fun x _ => hnn x) hP
  refine ⟨P, le_antisymm hle (by have := hnn P; omega), fun Q hQ => ?_⟩
  by_cases hQs : Q ∈ D.support
  · have hsub : ({Q, P} : Finset α) ⊆ D.support := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hnn x)
    rw [Finset.sum_pair hQ, h] at h2
    have := hnn Q
    have := hnn P
    omega
  · rw [Finsupp.notMem_support_iff.1 hQs]
    simp

private theorem qEqP_3 (hC : CardInjectiveSupportMonomialPrimes) {t : E} (ht : ∀ c : k, t⁻¹ ≠ algebraMap k E c)
    (hgen : k⟮t⁻¹⟯ = ⊤) : ∃ P : PlaceImpl k E, P.valuationIdentity t = 1 ∧ ∀ Q : PlaceImpl k E, 0 < Q.valuationIdentity t → Q = P := by
  have ht0Impl : t ≠ 0 := by
    intro h
    apply ht 0
    simp [h]
  obtain ⟨_, hdegImpl⟩ := hC.sumMax k E t⁻¹ ht
  rw [hgen, IntermediateField.finrank_top, Nat.cast_one] at hdegImpl
  obtain ⟨P, hP, hQ⟩ := maxEqZero_5 _ hdegImpl
  have hvalImpl : ∀ Q : PlaceImpl k E, FunctionFieldCurves.evalLePow k t⁻¹ Q = -Q.valuationIdentity t := fun Q => by
    rw [Arithmetic.FunctionFieldCurves.valuationIdentityIdentity_4 hC.ratFunc_4 (inv_ne_zero ht0Impl), Q.orderIdentity hC.unfoldVAdd ht0Impl]
  refine ⟨P, ?_, fun Q hAevalGtElim => ?_⟩
  · rw [hvalImpl, neg_neg] at hP
    omega
  · by_contra hNeInProof
    have := hQ Q hNeInProof
    rw [hvalImpl, neg_neg] at this
    omega

private theorem valuationIdentityIff_15 (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k E) {y : E} (hy : y ≠ 0) :
    0 < P.valuationIdentity y ↔ y ∈ P.R ∧ y⁻¹ ∉ P.R := by
  rw [hC.placeCondition_2 k E P, hC.placeCondition_2 k E P, P.valuationIdentityIff hy, P.valuationIdentityIff (inv_ne_zero hy),
    P.orderIdentity hC.unfoldVAdd hy]
  omega

omit [IrreducibleSubmoduleCondition k E] in
private theorem aevalMembership_22 (P : PlaceImpl k E) {g : E} (hg : g ∈ P.R) (r : k[X]) :
    aeval g r ∈ P.R := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial]
    exact mul_mem (P.hAlgebraMapMemR a) (pow_mem hg n)

private theorem valuationIdentityEqRoot (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k E) {g : E} {c : k}
    (hg : P.valuationIdentity (g - algebraMap k E c) = 1) {r : k[X]} (hr : aeval g r ≠ 0) :
    P.valuationIdentity (aeval g r) = r.rootMultiplicity c := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
  obtain ⟨s, hs, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd r hr0 c
  have hContinuousAtIdentity_2 : g - algebraMap k E c ≠ 0 := by
    intro h
    rw [h, PlaceImpl.valuationEqWithZero] at hg
    exact zero_ne_one hg
  have logHeightLeFinrank : s.eval c ≠ 0 := fun h => hnd (dvd_iff_isRoot.2 h)
  obtain ⟨u, hu⟩ := X_sub_C_dvd_sub_C_eval (p := s) (a := c)
  have hMulBound_24 : g ∈ P.R := by
    have h1 : g - algebraMap k E c ∈ P.R := (hC.placeCondition_2 k E P _).2 (Or.inr (by rw [hg]; norm_num))
    simpa using add_mem h1 (P.hAlgebraMapMemR c)
  have hsplit : aeval g s = algebraMap k E (s.eval c) + (g - algebraMap k E c) * aeval g u := by
    have := congrArg (aeval g) hu
    simp only [map_sub, aeval_C, map_mul, aeval_X] at this
    rw [← this]
    ring
  have hFilterGtMvPolynomial : aeval g r = (g - algebraMap k E c) ^ r.rootMultiplicity c * aeval g s := by
    conv_lhs => rw [hs]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
  have hs0 : aeval g s ≠ 0 := by
    intro h
    apply hr
    rw [hFilterGtMvPolynomial, h, mul_zero]
  have hValuationIdentityIdentity_31 : P.valuationIdentity (aeval g s) = 0 := by
    have hy : P.oneLeFinrank 1 ((g - algebraMap k E c) * aeval g u) := by
      have := P.algebraMapInProof_3 hC.unfoldVAdd (Or.inr hg.ge : P.oneLeFinrank 1 (g - algebraMap k E c))
        ((hC.placeCondition_2 k E P _).1 (aevalMembership_22 P hMulBound_24 u))
      simpa using this
    have h0 : P.oneLeFinrank 0 (aeval g s) := by
      rw [hsplit]
      exact hC.addValuationWithTop k E P 0 _ _ (P.algebraMapInProof_4 hC.ratFunc _) (P.leTransInProof (by norm_num) hy)
    rw [P.valuationIdentityIff hs0] at h0
    by_contra hNeInProof
    have h1 : P.oneLeFinrank 1 (aeval g s) := (P.valuationIdentityIff hs0).2 (by omega)
    have h2 := P.subEqAddNeg hC.unfoldVAdd hC.addValuationWithTop h1 hy
    rw [hsplit, add_sub_cancel_right] at h2
    exact logHeightLeFinrank (P.cEqZero_2 hC.ratFunc h2)
  rw [hFilterGtMvPolynomial, hC.unfoldVAdd k E P _ _ (pow_ne_zero _ hContinuousAtIdentity_2) hs0, P.orderIdentity_3 hC.unfoldVAdd hContinuousAtIdentity_2, hg, hValuationIdentityIdentity_31]
  ring

private theorem valuationIdentityIff_19 (hC : CardInjectiveSupportMonomialPrimes) {f : E} (c : k) (x : PlaceImpl k E)
    (hfc : f - algebraMap k E c ≠ 0) :
    (x.oneLeFinrank 0 f ∧ x.val f = c) ↔ 0 < x.valuationIdentity (f - algebraMap k E c) := by
  constructor
  · rintro ⟨h0, rfl⟩
    have := x.algebraMapInProof_8 hC.ratFunc_2 h0
    rw [x.valuationIdentityIff hfc] at this
    omega
  · intro h
    have h1 : x.oneLeFinrank 1 (f - algebraMap k E c) := Or.inr (by omega)
    refine ⟨?_, x.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 h1⟩
    have := hC.addValuationWithTop k E x 0 _ _ (x.leTransInProof (by norm_num) h1) (x.algebraMapInProof_4 hC.ratFunc c)
    simpa using this

omit [IrreducibleSubmoduleCondition k E] in
private theorem adjoinSimpleEqTop_2 (f : E) : k⟮AdjoinSimple.gen k f⟯ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have h := IntermediateField.adjoin_map k {AdjoinSimple.gen k f} (k⟮f⟯).val
  have hvImpl : (k⟮f⟯).val (AdjoinSimple.gen k f) = f := AdjoinSimple.coe_gen k f
  rw [Set.image_singleton, hvImpl] at h
  have hx : (x : E) ∈ IntermediateField.map (k⟮f⟯).val k⟮AdjoinSimple.gen k f⟯ := by
    rw [h]
    exact x.2
  obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map _).1 hx
  rwa [show y = x from Subtype.ext hyx] at hy

end FilterCondition

theorem transcendentalAdjoinSimpleEqBotIff : ArithmeticCondition_221 := by
  intro hC k F _ _ _ _ f a p q hf ha hq hpq
  have htrImpl : Transcendental k f := transcendentalInProof_4 hf
  have hbot : k⟮f⟯ ≠ ⊥ := by
    intro h
    rw [adjoin_simple_eq_bot_iff, IntermediateField.mem_bot] at h
    obtain ⟨c, hc⟩ := h
    exact hf c hc.symm
  obtain ⟨hKc, hfin⟩ := hC.ratFunc_19 k F k⟮f⟯ hbot
  have := hKc
  have := hfin
  set g := AdjoinSimple.gen k f with finitePlaceLog_9
  have hgf : algebraMap k⟮f⟯ F g = f := AdjoinSimple.algebraMap_gen k f
  have hmapImpl : ∀ r : k[X], algebraMap k⟮f⟯ F (aeval g r) = aeval f r := fun r => by
    rw [← aeval_algebraMap_apply, hgf]
  have hFilterGtMvPolynomial : ∀ r : k[X], r ≠ 0 → aeval g r ≠ 0 := fun r hr h =>
    htrImpl ⟨r, hr, by rw [← hmapImpl, h, map_zero]⟩
  set N := Algebra.norm k⟮f⟯ a with denInProof_14
  have inlInr : N ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hK : N * aeval g q = aeval g p := by
    apply (algebraMap k⟮f⟯ F).injective
    rw [map_mul, hmapImpl, hmapImpl]
    exact hpq
  have hp : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at hK
    exact mul_ne_zero inlInr (hFilterGtMvPolynomial q hq) hK
  refine ⟨hp, fun c => ?_⟩
  set t : k⟮f⟯ := g - algebraMap k k⟮f⟯ c with adicAbvAddLeMax_2
  have htF : algebraMap k⟮f⟯ F t = f - algebraMap k F c := by
    rw [adicAbvAddLeMax_2, map_sub, hgf, ← IsScalarTower.algebraMap_apply]
  have ht0Impl : t ≠ 0 := by
    intro h
    apply hf c
    have := congrArg (algebraMap k⟮f⟯ F) h
    rw [htF, map_zero] at this
    exact sub_eq_zero.1 this
  have hAlgOfSizeIdentity : ∀ e : k, t⁻¹ ≠ algebraMap k k⟮f⟯ e := by
    intro e he
    apply hf (e⁻¹ + c)
    have h1 : t = algebraMap k k⟮f⟯ e⁻¹ := by rw [map_inv₀, ← he, inv_inv]
    have := congrArg (algebraMap k⟮f⟯ F) h1
    rw [htF, ← IsScalarTower.algebraMap_apply] at this
    rw [map_add, ← this]
    ring
  have hgen : k⟮t⁻¹⟯ = ⊤ := by
    rw [eq_top_iff, ← adjoinSimpleEqTop_2 f, adjoin_simple_le_iff]
    have hg' : AdjoinSimple.gen k f = (t⁻¹)⁻¹ + algebraMap k k⟮f⟯ c := by
      rw [inv_inv, adicAbvAddLeMax_2, sub_add_cancel]
    rw [hg']
    exact add_mem (inv_mem (mem_adjoin_simple_self k _)) (IntermediateField.algebraMap_mem _ c)
  obtain ⟨P, hP1, hAsIdealIff⟩ := qEqP_3 hC hAlgOfSizeIdentity hgen
  have hfc : f - algebraMap k F c ≠ 0 := by
    rw [← htF]
    exact (_root_.map_ne_zero _).2 ht0Impl
  have hcondImpl : ∀ x : PlaceImpl k F, (x.oneLeFinrank 0 f ∧ x.val f = c) ↔ x.finitePlaceEqFinrank k⟮f⟯ = P := by
    intro x
    rw [valuationIdentityIff_19 hC c x hfc, valuationIdentityIff_15 hC x hfc, ← htF, ← map_inv₀]
    have hiff : 0 < (x.finitePlaceEqFinrank k⟮f⟯).valuationIdentity t ↔ x.finitePlaceEqFinrank k⟮f⟯ = P :=
      ⟨hAsIdealIff _, fun h => by rw [h, hP1]; norm_num⟩
    rw [← hiff, valuationIdentityIff_15 hC _ ht0Impl]
    exact Iff.rfl
  obtain ⟨S, hS, hNS⟩ := hC.ratFunc_42 k k⟮f⟯ F P a ha
  have hsum :=
    sumIdentity_37 (fun x : PlaceImpl k F => x.oneLeFinrank 0 f ∧ x.val f = c) (fun x => x.valuationIdentity a) S
      (fun x hx _ => (hS x).1 ((hcondImpl x).1 hx))
  have hfil : ∑ x ∈ S with (x.oneLeFinrank 0 f ∧ x.val f = c), x.valuationIdentity a = ∑ Q ∈ S, Q.valuationIdentity a :=
    Finset.sum_filter_of_ne fun x hx _ => (hcondImpl x).2 ((hS x).2 hx)
  rw [hsum]
  refine (?_ : _ = ∑ Q ∈ S, Q.valuationIdentity a).trans ?_
  · convert hfil using 2
    ext x
    simp only [Finset.mem_filter]
  rw [← hNS, ← denInProof_14]
  have hEvalGtElim : P.valuationIdentity (g - algebraMap k k⟮f⟯ c) = 1 := hP1
  have h1 := hC.unfoldVAdd k k⟮f⟯ P N (aeval g q) inlInr (hFilterGtMvPolynomial q hq)
  rw [hK, valuationIdentityEqRoot hC P hEvalGtElim (hFilterGtMvPolynomial p hp), valuationIdentityEqRoot hC P hEvalGtElim (hFilterGtMvPolynomial q hq)] at h1
  omega

end Arithmetic.FunctionFieldCurves.NodalReduction
