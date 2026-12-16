import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType
import P.CanonicalClassInequality.LatticeChernInequality.FixedDegree

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace unfoldAlgebraMap

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]

theorem valueEqZero_2 (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl Ω F) : P.val (0 : F) = 0 := by
  simpa using P.algebraMapEqC hL.unfoldVAdd hL.addValuationWithTop hL.ratFunc hL.ratFunc_2 (0 : Ω)

theorem oneBound_402 (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl Ω F) (b : Valuation Ω ℝ≥0) {a : F}
    (ha : a ≠ 0) (h : ¬P.oneLeFinrank 0 a⁻¹) : P.oneLeFinrank 0 a ∧ b (P.val a) ≤ 1 := by
  have hi : a⁻¹ ≠ 0 := inv_ne_zero ha
  rw [P.valuationIdentityIff hi, P.orderIdentity hL.unfoldVAdd ha] at h
  have h1 : P.oneLeFinrank 1 a := (P.valuationIdentityIff ha).2 (by omega)
  have hvImpl : P.val a = 0 :=
    P.aevalEqC hL.unfoldVAdd hL.addValuationWithTop hL.ratFunc hL.ratFunc_2 (c := 0) (by simpa using h1)
  exact ⟨P.leTransInProof (by norm_num) h1, by simp [hvImpl]⟩

def ring (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl Ω F) (b : Valuation Ω ℝ≥0) : ValuationSubring F where
  carrier := {a | P.oneLeFinrank 0 a ∧ b (P.val a) ≤ 1}
  zero_mem' := ⟨P.inlInProof_5 0, by simp [valueEqZero_2 hL P]⟩
  one_mem' := by
    refine ⟨by simpa using P.algebraMapInProof_4 hL.ratFunc (1 : Ω), ?_⟩
    have := P.algebraMapEqC hL.unfoldVAdd hL.addValuationWithTop hL.ratFunc hL.ratFunc_2 (1 : Ω)
    rw [map_one] at this
    simp [this]
  add_mem' := by
    rintro a c ⟨ha, ha'⟩ ⟨hc, hc'⟩
    refine ⟨hL.addValuationWithTop Ω F P 0 a c ha hc, ?_⟩
    rw [P.addNePadicValRat hL.unfoldVAdd hL.addValuationWithTop hL.ratFunc hL.ratFunc_2 ha hc]
    exact (b.map_add _ _).trans (max_le ha' hc')
  mul_mem' := by
    rintro a c ⟨ha, ha'⟩ ⟨hc, hc'⟩
    refine ⟨by simpa using P.algebraMapInProof_3 hL.unfoldVAdd ha hc, ?_⟩
    rw [P.algebraMapInProof_2 hL.unfoldVAdd hL.addValuationWithTop hL.ratFunc hL.ratFunc_2 ha hc, map_mul]
    exact mul_le_one' ha' hc'
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨P.unfoldMapNeg hL.unfoldVAdd ha, ?_⟩
    have hvImpl : P.val (-a) = -P.val a := by
      apply P.aevalEqC hL.unfoldVAdd hL.addValuationWithTop hL.ratFunc hL.ratFunc_2
      have h := P.unfoldMapNeg hL.unfoldVAdd (P.algebraMapInProof_8 hL.ratFunc_2 ha)
      convert h using 1
      rw [map_neg]; ring
    rw [hvImpl, Valuation.map_neg]
    exact ha'
  mem_or_inv_mem' := by
    intro a
    by_cases h0 : a = 0
    · left
      subst h0
      exact ⟨P.inlInProof_5 0, by simp [valueEqZero_2 hL P]⟩
    by_cases h1 : P.oneLeFinrank 0 a⁻¹
    · by_cases h2 : P.oneLeFinrank 0 a
      · have hvImpl : P.val a * P.val a⁻¹ = 1 := by
          rw [← P.algebraMapInProof_2 hL.unfoldVAdd hL.addValuationWithTop hL.ratFunc hL.ratFunc_2 h2 h1, mul_inv_cancel₀ h0]
          simpa using P.algebraMapEqC hL.unfoldVAdd hL.addValuationWithTop hL.ratFunc hL.ratFunc_2 (1 : Ω)
        have hb : b (P.val a) * b (P.val a⁻¹) = 1 := by rw [← map_mul, hvImpl, map_one]
        rcases le_total (b (P.val a)) 1 with h | h
        · exact Or.inl ⟨h2, h⟩
        · refine Or.inr ⟨h1, ?_⟩
          calc b (P.val a⁻¹) = 1 * b (P.val a⁻¹) := (one_mul _).symm
            _ ≤ b (P.val a) * b (P.val a⁻¹) := mul_le_mul_of_nonneg_right h zero_le
            _ = 1 := hb
      · right
        refine oneBound_402 hL P b (inv_ne_zero h0) ?_
        rwa [inv_inv]
    · exact Or.inl (oneBound_402 hL P b h0 h1)

end unfoldAlgebraMap

theorem unfoldAlgebraMap : BaseLocalCondition_2 := by
  unfold BaseLocalCondition_2 PlaceValuationSubringCondition ArithmeticConditionCondition_85 ArithmeticCondition_27
  intro hB L Ω K _ _ _ _ _ t x ht hx F _ _ _ _ _ P b
  obtain ⟨hL, -⟩ := hB
  let A := unfoldAlgebraMap.ring hL P b.1
  let f := algebraMap F K
  obtain ⟨V, hV⟩ := (LocalSubring.map f A.toLocalSubring).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := hV
  have hmapImpl : ∀ a ∈ A, f a ∈ V := fun a ha => hle (Subring.mem_map.2 ⟨a, ha, rfl⟩)
  refine ⟨V, ?_, ?_⟩
  · intro c hc
    have hCNotMemAdjoin : algebraMap Ω F c ∈ A := by
      refine ⟨P.algebraMapInProof_4 hL.ratFunc c, ?_⟩
      rw [P.algebraMapEqC hL.unfoldVAdd hL.addValuationWithTop hL.ratFunc hL.ratFunc_2]
      exact hc
    rw [IsScalarTower.algebraMap_apply Ω F K]
    exact hmapImpl _ hCNotMemAdjoin
  · intro a
    constructor
    · intro ha
      by_contra hna
      change a ∉ A at hna
      have a0 : a ≠ 0 := fun h => hna (h ▸ A.zero_mem)
      have hi : a⁻¹ ∈ A := (A.mem_or_inv_mem a).resolve_left hna
      let y : (LocalSubring.map f A.toLocalSubring).toSubring :=
        ⟨f a⁻¹, Subring.mem_map.2 ⟨_, hi, rfl⟩⟩
      have hfaImpl : f a ≠ 0 := (map_ne_zero f).2 a0
      have hu : IsUnit (Subring.inclusion hle y) := by
        refine IsUnit.of_mul_eq_one ⟨f a, ha⟩ (Subtype.ext ?_)
        change f a⁻¹ * f a = 1
        rw [map_inv₀, inv_mul_cancel₀ hfaImpl]
      obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 (hloc.map_nonunit y hu)
      obtain ⟨c, hc, algebraMapInProof_149⟩ := Subring.mem_map.1 w.2
      have h1 : f (a⁻¹ * c) = f 1 := by
        rw [map_mul, algebraMapInProof_149, map_one]
        exact congrArg Subtype.val hw
      have h2 : a⁻¹ * c = 1 := f.injective h1
      have h3 : c = a := by
        rw [← mul_right_inj' (inv_ne_zero a0), h2, inv_mul_cancel₀ a0]
      exact hna (h3 ▸ hc)
    · intro ha
      exact hmapImpl a ha

end Arithmetic.Parshin.LatticeChernInequality
