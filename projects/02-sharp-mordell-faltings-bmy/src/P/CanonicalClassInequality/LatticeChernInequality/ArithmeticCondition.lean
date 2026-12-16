import P.CanonicalClassInequality.LatticeChernInequality.DisjointUnion
import P.CanonicalClassInequality.LatticeChernInequality.Frames

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section goodInProof

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def intermediateFieldAdjoin_50 (hb : ElimInrCondition L t) (a : Ω) : GenElimCondition L t :=
  ⟨IntermediateField.adjoin L⟮t⟯ {a},
    IntermediateField.adjoin.finiteDimensional (hb.alg.isAlgebraic a).isIntegral⟩

theorem aMembership_51 (hb : ElimInrCondition L t) (a : Ω) : a ∈ (intermediateFieldAdjoin_50 hb a).1 :=
  IntermediateField.mem_adjoin_simple_self _ a

theorem intermediateFieldAdjoinSimpleLeIffLe (hb : ElimInrCondition L t) {a : Ω} {N : GenElimCondition L t} (ha : a ∈ N.1) :
    (intermediateFieldAdjoin_50 hb a).1 ≤ N.1 :=
  IntermediateField.adjoin_simple_le_iff.mpr ha

theorem tMembership_18 (N : GenElimCondition L t) : t ∈ N.1 :=
  N.1.algebraMap_mem (⟨t, IntermediateField.mem_adjoin_simple_self L t⟩ : L⟮t⟯)

theorem algebraMapMembership_44 (N : GenElimCondition L t) (c : L) : algebraMap L Ω c ∈ N.1 :=
  N.1.algebraMap_mem (algebraMap L L⟮t⟯ c)

theorem placeIffReadCondition (hc : CardInjectiveSupportMonomialPrimes) (hm : BothOffVData L t) (N : GenElimCondition L t) :
    ∃ π : FieldPointAbsoluteValueStrictData L t → PlaceImpl L N.1, Function.Surjective π ∧
      (∀ b b', π b = π b' ↔ FieldPointAbsoluteValueStrictData.ReadCondition N b b') ∧ IrreducibleSubmoduleCondition L N.1 ∧
      ∀ b (a : N.1), (a ∈ (π b).R ↔ b.1 a ≤ 1) := by
  obtain ⟨hInjBound, π, hs, hValuationIff, hordImpl, -⟩ := hm.maximalIdealEqLog N
  refine ⟨π, hs, hValuationIff, hInjBound, fun b a => ?_⟩
  rw [hc.placeCondition_2 L N.1 (π b) a]
  by_cases ha : a = 0
  · subst ha
    simp [PlaceImpl.oneLeFinrank]
  · rw [PlaceImpl.valuationIdentityIff (π b) ha]
    have hu := (hm.valuationIdentity_2 N b).1
    have h := hordImpl b a
    have e1 : (0 : ℤ) ≤ (π b).valuationIdentity a ↔ 0 ≤ logLeNatAbs (b.1 a) := by
      rw [h, mul_nonneg_iff_of_pos_right hu]
      exact Int.cast_nonneg_iff.symm
    rw [e1, logLeNatAbs, neg_nonneg, Real.log_nonpos_iff (NNReal.coe_nonneg _)]
    exact NNReal.coe_le_one

def ArithmeticCondition_622 (V : ValuationSubring Ω) (N : GenElimCondition L t) (b : FieldPointAbsoluteValueStrictData L t) : Prop :=
  ∀ a ∈ N.1, (b.1 a ≤ 1 ↔ a ∈ V)

theorem existsValuationSubringComap (hb : ElimInrCondition L t) (hc : CardInjectiveSupportMonomialPrimes) (hm : BothOffVData L t)
    (V : ValuationSubring Ω) (hV : ∀ c : L, algebraMap L Ω c ∈ V) (hNeInProof : V ≠ ⊤)
    (N : GenElimCondition L t) : ∃ b, ArithmeticCondition_622 V N b := by
  obtain ⟨π, hs, -, hInjBound, hr⟩ := placeIffReadCondition hc hm N
  have := hInjBound
  let R : ValuationSubring N.1 := V.comap (algebraMap N.1 Ω)
  have hAlgebraMapIdentity_168 : ∀ c : L, algebraMap L N.1 c ∈ R := fun c =>
    ValuationSubring.mem_comap.mpr (hV c)
  have hWNeTop_2 : R ≠ ⊤ := by
    intro h
    apply hNeInProof
    have hF : ∀ a : N.1, algebraMap N.1 Ω a ∈ V := fun a => by
      have : a ∈ R := by rw [h]; exact ValuationSubring.mem_top a
      exact ValuationSubring.mem_comap.mp this
    let _ : Algebra N.1 V := ((algebraMap N.1 Ω).codRestrict V hF).toAlgebra
    have : IsScalarTower N.1 V Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have := hb.alg
    have : Algebra.IsAlgebraic N.1 Ω := Algebra.IsAlgebraic.tower_top (K := L⟮t⟯) N.1
    rw [eq_top_iff]
    intro e _
    have hi : IsIntegral N.1 e := (Algebra.IsAlgebraic.isAlgebraic e).isIntegral
    have hi' : IsIntegral V e := hi.tower_top
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi'
    rw [← hy]
    exact y.2
  obtain ⟨b, hb'⟩ := hs ⟨R, hAlgebraMapIdentity_168, hWNeTop_2⟩
  refine ⟨b, fun a ha => ?_⟩
  rw [← hr b ⟨a, ha⟩, hb']
  exact ValuationSubring.mem_comap

theorem placeMem_2 (hc : CardInjectiveSupportMonomialPrimes) (hm : BothOffVData L t) {V : ValuationSubring Ω}
    {N : GenElimCondition L t} {b b' : FieldPointAbsoluteValueStrictData L t} (h : ArithmeticCondition_622 V N b) (h' : ArithmeticCondition_622 V N b') :
    ∀ a ∈ N.1, b.1 a = b'.1 a := by
  obtain ⟨π, -, hValuationIff, hInjBound, hr⟩ := placeIffReadCondition hc hm N
  have := hInjBound
  have e : π b = π b' := by
    apply PlaceImpl.pEqQ
    ext x
    rw [hr b x, hr b' x, h x x.2, h' x x.2]
  exact (hValuationIff b b').1 e

theorem existsValuation_4 (hb : ElimInrCondition L t) (hc : CardInjectiveSupportMonomialPrimes) (hm : BothOffVData L t)
    (V : ValuationSubring Ω) (hV : ∀ c : L, algebraMap L Ω c ∈ V) (hNeInProof : V ≠ ⊤) :
    ∃ v : Valuation Ω ℝ≥0, ∀ (N : GenElimCondition L t) (b : FieldPointAbsoluteValueStrictData L t), ArithmeticCondition_622 V N b →
      ∀ a ∈ N.1, v a = b.1 a := by
  have good := existsValuationSubringComap hb hc hm V hV hNeInProof
  choose bN isIntegralAdjoin_72 using good
  let f : Ω → ℝ≥0 := fun a => (bN (intermediateFieldAdjoin_50 hb a)).1 a
  have key : ∀ (N : GenElimCondition L t) (b : FieldPointAbsoluteValueStrictData L t), ArithmeticCondition_622 V N b → ∀ a ∈ N.1, f a = b.1 a := by
    intro N b h a ha
    exact placeMem_2 hc hm (isIntegralAdjoin_72 (intermediateFieldAdjoin_50 hb a))
      (fun x hx => h x (intermediateFieldAdjoinSimpleLeIffLe hb ha hx)) a (aMembership_51 hb a)
  have two : ∀ a a' : Ω, ∃ N : GenElimCondition L t, a ∈ N.1 ∧ a' ∈ N.1 := by
    intro a a'
    obtain ⟨N', hle, hs, -⟩ := hm.level (intermediateFieldAdjoin_50 hb a) {a'}
    exact ⟨N', hle (aMembership_51 hb a), hs a' (Finset.mem_singleton_self a')⟩
  refine ⟨{
      toFun := f
      map_zero' := ?_
      map_one' := ?_
      map_mul' := ?_
      map_add_le_max' := ?_ }, ?_⟩
  · rw [key _ _ (isIntegralAdjoin_72 (intermediateFieldAdjoin_50 hb 0)) 0 (aMembership_51 hb 0)]
    exact map_zero _
  · rw [key _ _ (isIntegralAdjoin_72 (intermediateFieldAdjoin_50 hb 1)) 1 (aMembership_51 hb 1)]
    exact map_one _
  · intro a a'
    obtain ⟨N, ha, ha'⟩ := two a a'
    have hG := isIntegralAdjoin_72 N
    rw [key N _ hG _ (N.1.mul_mem ha ha'), key N _ hG a ha, key N _ hG a' ha']
    exact map_mul _ _ _
  · intro a a'
    obtain ⟨N, ha, ha'⟩ := two a a'
    have hG := isIntegralAdjoin_72 N
    rw [key N _ hG _ (N.1.add_mem ha ha'), key N _ hG a ha, key N _ hG a' ha']
    exact Valuation.map_add _ _ _
  · exact key

end goodInProof

theorem meanPlace : BaseSubCondition_5 := by
  rintro ⟨hc, hA⟩ L Ω _ _ _ t hb V hV
  have hm := hA.mean L Ω t hb
  by_cases hNeInProof : V = ⊤
  · obtain ⟨π, hs, -, hInjBound, -⟩ := placeIffReadCondition hc hm (intermediateFieldAdjoin_50 hb t)
    have := hInjBound
    have := hc.ratFunc_8 L (intermediateFieldAdjoin_50 hb t).1
    obtain ⟨P⟩ := (inferInstance : Nonempty (PlaceImpl L (intermediateFieldAdjoin_50 hb t).1))
    obtain ⟨b, -⟩ := hs P
    exact ⟨b, fun a _ => hNeInProof ▸ ValuationSubring.mem_top a⟩
  obtain ⟨v, hvImpl⟩ := existsValuation_4 hb hc hm V hV hNeInProof
  have good := existsValuationSubringComap hb hc hm V hV hNeInProof
  obtain ⟨b₀, h₀⟩ := good (intermediateFieldAdjoin_50 hb t)
  have e₀ := hvImpl _ _ h₀
  refine ⟨⟨v, fun c hc0 => ?_, ?_⟩, fun a ha => ?_⟩
  · rw [e₀ _ (algebraMapMembership_44 _ c)]
    exact b₀.2.1 c hc0
  · rcases b₀.2.2 with h | ⟨c, h⟩
    · left
      rw [e₀ _ (tMembership_18 _)]
      exact h
    · right
      refine ⟨c, ?_⟩
      rw [e₀ _ (IntermediateField.sub_mem _ (tMembership_18 _) (algebraMapMembership_44 _ c))]
      exact h
  · obtain ⟨b, hG⟩ := good (intermediateFieldAdjoin_50 hb a)
    have e := hvImpl _ _ hG a (aMembership_51 hb a)
    exact (hG a (aMembership_51 hb a)).1 (e ▸ ha)

end Arithmetic.Parshin.LatticeChernInequality
