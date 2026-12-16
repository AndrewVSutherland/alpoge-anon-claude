import P.CanonicalClassInequality.LatticeChernInequality.FixedDegree
import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType
import P.CanonicalClassInequality.IntersectionPairing.RangeLow
import P.CanonicalClassInequality.IntersectionPairing.InterBoth

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

namespace LocalImpl

open Inter

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K] [Algebra Ω F]
  [Algebra F K] [IrreducibleSubmoduleCondition Ω F] {t : Ω}

def valuationLtOne_5 (b : Valuation Ω ℝ≥0) (P : PlaceImpl Ω F) (g : F) : ℝ≥0 := b (P.val (g / P.aevalIff_4 ^ P.valuationIdentity g))

variable (hC : CardInjectiveSupportMonomialPrimes) {b : Valuation Ω ℝ≥0} {P : PlaceImpl Ω F}
include hC

theorem valueNeZero_483 {g : F} (hg : g ≠ 0) : valuationLtOne_5 b P g ≠ 0 := (map_ne_zero b).2 (aevalIffNeValuationIdentity hC P hg).2.2

theorem mulIdentity_1298 {g g' : F} (hg : g ≠ 0) (hg' : g' ≠ 0) : valuationLtOne_5 b P (g * g') = valuationLtOne_5 b P g * valuationLtOne_5 b P g' := by
  unfold valuationLtOne_5
  rw [hC.unfoldVAdd Ω F P g g' hg hg', zpow_add₀ (P.aevalIffNeZero hC.ratFunc_3), mul_div_mul_comm,
    P.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (Or.inr (aevalIffNeValuationIdentity hC P hg).2.1.ge)
      (Or.inr (aevalIffNeValuationIdentity hC P hg').2.1.ge), map_mul]

theorem detLogGt_2 (hm : BothOffVData L t) {ι : Type} [Fintype ι] {s : ι → F} (hs : s ≠ 0) (P : PlaceImpl Ω F) :
    SubmoduleColIdentityCondition fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (detLog s P b.1) := by
  obtain ⟨i, hi, h⟩ := valuationIdentityDistinct_7 hs P
  simp only [detLog, univIdentity_50 _ fun i => P.val (s i / P.aevalIff_4 ^ low s P)]
  exact supGt_2 hm _ _ ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h ▸ (aevalIffNeValuationIdentity hC P hi).2.2⟩⟩
    fun j hj => (Finset.mem_filter.1 hj).2

variable {V : ValuationSubring K} (hV : ∀ a : F, algebraMap F K a ∈ V ↔ P.oneLeFinrank 0 a ∧ b (P.val a) ≤ 1)
include hV

theorem le {a g : F} (hg : g ≠ 0) (h : V.valuation (algebraMap F K a) ≤ V.valuation (algebraMap F K g)) :
    P.oneLeFinrank (P.valuationIdentity g) a ∧ b (P.val (a / P.aevalIff_4 ^ P.valuationIdentity g)) ≤ valuationLtOne_5 b P g := by
  obtain ⟨h1, h2⟩ := (hV (a / g)).1 ((V.valuation_le_one_iff _).1 (by
    rw [map_div₀, map_div₀]
    exact div_le_one_of_le₀ h zero_le'))
  refine ⟨by simpa [hg] using P.algebraMapInProof_3 hC.unfoldVAdd h1 (b := g) (Or.inr le_rfl), ?_⟩
  rw [← div_mul_div_cancel₀ hg, P.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 h1
    (Or.inr (aevalIffNeValuationIdentity hC P hg).2.1.ge), map_mul]
  exact mul_le_of_le_one_left' h2

theorem eq {g g' : F} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (h : V.valuation (algebraMap F K g) = V.valuation (algebraMap F K g')) :
    P.valuationIdentity g = P.valuationIdentity g' ∧ valuationLtOne_5 b P g = valuationLtOne_5 b P g' := by
  obtain ⟨a1, a2⟩ := le hC hV hg' h.le
  obtain ⟨b1Impl, b2Impl⟩ := le hC hV hg h.ge
  have e : P.valuationIdentity g = P.valuationIdentity g' := le_antisymm ((P.valuationIdentityIff hg').1 b1Impl) ((P.valuationIdentityIff hg).1 a1)
  exact ⟨e, le_antisymm (by rwa [← e] at a2) (by rwa [e] at b2Impl)⟩

theorem top [IsAlgClosed K] {S : Finset F} (hS : rootsInProof S) : ∃ g, g ≠ 0 ∧ V.valuation (algebraMap F K g) = logHeightLeFinrank_2 (isAlgClosedIsLocalRing K S) V ∧
    P.valuationIdentity g = -natDegreeBound Ω S P ∧ valuationLtOne_5 b P g = detLog (fun s : S => (s : F)) P b := by
  obtain ⟨g, hg, e⟩ := valuationIdentity_27 (K := K) hS V
  have h0 : g ≠ 0 := fun h => valueNeZero_25 (isAlgClosedIsLocalRing K S) V (by simp [← e, h])
  have h1 := fun s : S => le hC hV h0 (e ▸ valuationBound_27 hS V s.2)
  have h2 : P.valuationIdentity g = low (fun s : S => (s : F)) P := by
    obtain ⟨i, hi, h⟩ := valuationIdentityDistinct_7 hS.evalIffFilter P
    exact le_antisymm (h ▸ (P.valuationIdentityIff hi).1 (h1 i).1) (lowLeValuationIdentity (s := fun s : S => (s : F)) P (i := ⟨g, hg⟩) h0)
  refine ⟨g, h0, e, by rw [natDegreeBound, lowIdentity_15 hC hS.evalIffFilter, neg_neg, h2], ?_⟩
  rw [detLog, ← h2, valuationLtOne_5]
  exact le_antisymm (Finset.le_sup (f := fun s : S => b (P.val (s / P.aevalIff_4 ^ P.valuationIdentity g))) (Finset.mem_univ (⟨g, hg⟩ : S)))
    (Finset.sup_le fun s _ => (h1 s).2)

end LocalImpl

theorem letILarge : AbcStatementRelativeInequalityAt := by
  intro ⟨hC, hA⟩ hclInProof _ hK L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy
  have := hx.closed
  have hm := hA.mean L Ω t ht
  obtain ⟨b₀, -⟩ := hclInProof L Ω t ht ⊤ fun _ => trivial
  choose V v1 v2 using hK L Ω K t x ht hx F
  have hD : ∀ N : IsPrimeTrdegCondition K, submoduleInProof_43 L Ω F N → ∃ S T : Finset F, rootsInProof S ∧ rootsInProof T ∧ ReadCondition L Ω N (isAlgClosedIsLocalRing K S - isAlgClosedIsLocalRing K T) := fun _ h => h
  choose! S T hS hT hN using hD
  have ex : ∀ N, submoduleInProof_43 L Ω F N → ∀ P b, ∃ g, g ≠ 0 ∧ (V P b).valuation (algebraMap F K g) = logHeightLeFinrank_2 N (V P b) ∧
      P.valuationIdentity g = -(natDegreeBound Ω (S N) - natDegreeBound Ω (T N)) P ∧ LocalImpl.valuationLtOne_5 b.1 P g =
        detLog (fun s : S N => (s : F)) P b.1 / detLog (fun s : T N => (s : F)) P b.1 := fun N h P b => by
    obtain ⟨g, a0, a1, a2, a3⟩ := LocalImpl.top hC (v2 P b) (hS N h)
    obtain ⟨g', b0Impl, b1Impl, b2Impl, b3Impl⟩ := LocalImpl.top hC (v2 P b) (hT N h)
    refine ⟨g / g', div_ne_zero a0 b0Impl, by rw [hN N h _ (v1 P b).over, subIdentity_14, map_div₀, map_div₀, a1, b1Impl], ?_, ?_⟩
    · rw [P.valuationIdentityIdentity_2 hC.unfoldVAdd a0 b0Impl, a2, b2Impl, Finsupp.sub_apply]
      ring
    · rw [← a3, ← b3Impl, eq_div_iff (LocalImpl.valueNeZero_483 hC b0Impl), ← LocalImpl.mulIdentity_1298 hC (div_ne_zero a0 b0Impl) b0Impl, div_mul_cancel₀ _ b0Impl]
  refine ⟨fun N => natDegreeBound Ω (S N) - natDegreeBound Ω (T N),
    fun N P b => detLog (fun s : S N => (s : F)) P b.1 / detLog (fun s : T N => (s : F)) P b.1, fun N N' N'' h h' e => ?_,
    fun R hR => ?_, fun N h P => ⟨fun b => ?_, ?_⟩, fun N h => ?_, fun N h b a ha => ?_⟩
  · suffices key : ∀ P b, _ ∧ _ from
      ⟨Finsupp.ext fun P => (key P b₀).1, funext fun P => funext fun b => (key P b).2⟩
    intro P b
    obtain ⟨g, a0, a1, a2, a3⟩ := ex N h P b
    obtain ⟨g', b0Impl, b1Impl, b2Impl, b3Impl⟩ := ex N' h' P b
    obtain ⟨g'', c0, c1, c2, c3Impl⟩ := ex N'' ((h.add h').congr e) P b
    have := LocalImpl.eq hC (v2 P b) c0 (mul_ne_zero a0 b0Impl) (by
      rw [c1, e _ (v1 P b).over, addBound_14, map_mul, map_mul, a1, b1Impl])
    rw [hC.unfoldVAdd Ω F P _ _ a0 b0Impl, LocalImpl.mulIdentity_1298 hC a0 b0Impl, a2, a3, b2Impl, b3Impl, c2, c3Impl, ← neg_add, neg_inj] at this
    exact this
  · suffices key : ∀ P b, _ ∧ _ from
      ⟨Finsupp.ext fun P => (key P b₀).1, fun P b => (key P b).2⟩
    intro P b
    obtain ⟨g, a0, a1, a2, a3⟩ := LocalImpl.top hC (v2 P b) hR
    obtain ⟨g', b0Impl, b1Impl, b2Impl, b3Impl⟩ := ex _ (submoduleInProof_139 hR) P b
    have := LocalImpl.eq hC (v2 P b) b0Impl a0 (b1Impl.trans a1.symm)
    rw [a2, a3, b2Impl, b3Impl, neg_inj] at this
    exact this
  · obtain ⟨g, a0, -, -, a3⟩ := ex N h P b
    exact ⟨_, (Inter.aevalIffNeValuationIdentity hC P a0).2.2, a3⟩
  · have := hm.map₂ (· - ·) _ _ (by simp) (LocalImpl.detLogGt_2 hC hm (hS N h).evalIffFilter P) (LocalImpl.detLogGt_2 hC hm (hT N h).evalIffFilter P)
    refine (congrArg SubmoduleColIdentityCondition (funext fun b => ?_)).mp this
    beta_reduce
    rw [div_eq_mul_inv, mulBoundInProof_5 (Inter.detLogNeZero_2 hC (hS N h).evalIffFilter P _)
      (inv_ne_zero (Inter.detLogNeZero_2 hC (hT N h).evalIffFilter P _)), logInvEq, sub_eq_add_neg]
  · rw [inlIdentity_2, ProjectiveVarietiesCondition_3.right hB (hN N h).natDegreeNeEval, map_sub, mul_sub, EqnLocallyOpensToBaseData.aevalLeTotalDegree, Int.cast_sub]
    exact congrArg₂ _ (hB.aevalEqAlgebraMap F y hy _ _ (hS N h).evalIffFilter).fibre (hB.aevalEqAlgebraMap F y hy _ _ (hT N h).evalIffFilter).fibre
  · suffices key : ∀ P, _ ∧ _ from
      ⟨(hC.placeCondition Ω F _ _).2 fun P => (key P).1, fun P => (key P).2⟩
    intro P
    obtain ⟨g, a0, a1, a2, a3⟩ := ex N h P b
    have := LocalImpl.le hC (v2 P b) a0 (le_of_le_of_eq (ha _ (v1 P b)) a1.symm)
    rw [a3, a2, zpow_neg, div_inv_eq_mul] at this
    exact this

end Arithmetic.Parshin.LatticeChernInequality
