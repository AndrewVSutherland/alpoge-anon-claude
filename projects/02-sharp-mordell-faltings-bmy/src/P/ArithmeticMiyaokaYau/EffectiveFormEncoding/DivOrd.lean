import P.ArithmeticMiyaokaYau.EffectiveFormEncoding.ProjEncode

noncomputable section
namespace Arithmetic.EffectiveFormImpl.DivOrdTheory
open FunctionFieldCurves
open scoped NNReal Classical IntermediateField

section Ord
variable (IsDomainHenselianLocalRingCondition : CardInjectiveSupportMonomialPrimes) {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (P : PlaceImpl k F)
include IsDomainHenselianLocalRingCondition

theorem valuationIdentityIffExp : P.valuationIdentity 1 = 0 := by
  have := IsDomainHenselianLocalRingCondition.ratFunc k F P 1 one_ne_zero
  rwa [map_one] at this

theorem orderIdentity_2 {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : P.valuationIdentity (a * b) = P.valuationIdentity a + P.valuationIdentity b :=
  IsDomainHenselianLocalRingCondition.unfoldVAdd k F P a b ha hb

theorem orderIdentity_3 {a : F} (ha : a ≠ 0) (n : ℕ) : P.valuationIdentity (a ^ n) = n * P.valuationIdentity a := by
  induction n with
  | zero => rw [pow_zero, valuationIdentityIffExp IsDomainHenselianLocalRingCondition P]; simp
  | succ n ih =>
    rw [pow_succ, orderIdentity_2 IsDomainHenselianLocalRingCondition P (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem orderIdentity {a : F} (ha : a ≠ 0) : P.valuationIdentity a⁻¹ = -P.valuationIdentity a := by
  have := orderIdentity_2 IsDomainHenselianLocalRingCondition P ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, valuationIdentityIffExp IsDomainHenselianLocalRingCondition P] at this
  linarith

theorem valuationIdentityIdentity_2 {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : P.valuationIdentity (a / b) = P.valuationIdentity a - P.valuationIdentity b := by
  rw [div_eq_mul_inv, orderIdentity_2 IsDomainHenselianLocalRingCondition P ha (inv_ne_zero hb), orderIdentity IsDomainHenselianLocalRingCondition P hb]
  ring

end Ord

section Div
variable {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ}

def nz (a : Fin r → F) : Finset (Fin r) :=
  @Finset.filter _ (fun i => a i ≠ 0) (fun _ => Classical.propDecidable _) Finset.univ

theorem iffMemFilterMemUniv {a : Fin r → F} {i : Fin r} : i ∈ nz a ↔ a i ≠ 0 := by
  simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and]

def supValuationIdentity (a : Fin r → F) (h : ∃ i, a i ≠ 0) (P : PlaceImpl k F) : ℤ :=
  (nz a).sup' (let ⟨i, hi⟩ := h; ⟨i, iffMemFilterMemUniv.2 hi⟩) fun i => -P.valuationIdentity (a i)

theorem valuationIdentityBound_9 (a : Fin r → F) (h) (P : PlaceImpl k F) {i : Fin r} (hi : a i ≠ 0) :
    -P.valuationIdentity (a i) ≤ supValuationIdentity a h P :=
  Finset.le_sup' (fun i => -P.valuationIdentity (a i)) (iffMemFilterMemUniv.2 hi)

theorem mBound_15 (a : Fin r → F) (h) (P : PlaceImpl k F) {m : ℤ} (hm : ∀ i, a i ≠ 0 → -P.valuationIdentity (a i) ≤ m) :
    supValuationIdentity a h P ≤ m :=
  Finset.sup'_le _ _ fun i hi => hm i (iffMemFilterMemUniv.1 hi)

theorem supportInProof_3 (IsDomainHenselianLocalRingCondition : CardInjectiveSupportMonomialPrimes) [IrreducibleSubmoduleCondition k F] (a : Fin r → F) (h) :
    (Function.support (supValuationIdentity (k := k) a h)).Finite := by
  have hfin : ∀ i : Fin r, {P : PlaceImpl k F | a i ≠ 0 ∧ P.valuationIdentity (a i) ≠ 0}.Finite := fun i => by
    by_cases hi : a i = 0
    · exact Set.finite_empty.subset fun P hP => absurd hi hP.1
    · exact (IsDomainHenselianLocalRingCondition.ratFunc_4 k F (a i) hi).subset fun P hP => hP.2
  refine (Set.finite_iUnion hfin).subset fun P hP => ?_
  rw [Set.mem_iUnion]
  by_contra hno
  have hz : ∀ i, a i ≠ 0 → P.valuationIdentity (a i) = 0 := fun i hi => by
    by_contra h'
    exact hno ⟨i, show a i ≠ 0 ∧ P.valuationIdentity (a i) ≠ 0 from ⟨hi, h'⟩⟩
  apply hP
  obtain ⟨i0, hMvPolynomialIdentity_9⟩ := id h
  apply le_antisymm
  · exact mBound_15 a h P fun i hi => by rw [hz i hi]; simp
  · have := valuationIdentityBound_9 a h P hMvPolynomialIdentity_9
    rw [hz i0 hMvPolynomialIdentity_9] at this
    simpa using this

theorem supportIdentity_6 {α : Type} (D : α →₀ ℤ) {S : Finset α} (h : D.support ⊆ S) :
    (D.sum fun _ n => n) = ∑ P ∈ S, D P :=
  Finsupp.sum_of_support_subset D h _ fun _ _ => rfl

theorem sumIdentity_267 {α : Type} (D : α →₀ ℤ) :
    ∃ ψ : α →₀ ℝ, (∀ P, ψ P = (D P : ℝ)) ∧ ψ.sum (fun _ x => x) = ((D.sum fun _ n => n : ℤ) : ℝ) :=
  ⟨Finsupp.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero D, fun P => Finsupp.mapRange_apply ..,
    by rw [Finsupp.sum_mapRange_index (fun _ => rfl)]; simp only [Finsupp.sum, Int.cast_sum]⟩

end Div

theorem factorizationStrictBound {Ω : Type} [Field Ω] (b : Valuation Ω ℝ≥0) {a : Ω} (h : a ≠ 0) : 0 < (b a : ℝ) :=
  NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff b).2 h))

section Height
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def arithmeticEffectiveForm_14 : GenElimCondition L t := ⟨⊥, inferInstance⟩

theorem logEqMul (ExpSpanBoundCondition : BothOffVData L t) (N : GenElimCondition L t) (π : FieldPointAbsoluteValueStrictData L t → PlaceImpl L N.1)
    (hordImpl : ∀ b (a : N.1), logLeNatAbs (b.1 a) = (π b).valuationIdentity a * b.mvPolynomialIdentity N) {r : ℕ} (a : Fin r → N.1)
    (h : ∃ i, a i ≠ 0) (b : FieldPointAbsoluteValueStrictData L t) :
    Real.log (⨆ i, (b.1 (a i : Ω) : ℝ)) = (supValuationIdentity a h (π b) : ℝ) * b.mvPolynomialIdentity N := by
  obtain ⟨hu, -, -⟩ := ExpSpanBoundCondition.valuationIdentity_2 N b
  obtain ⟨j0Impl, hToNatEqToNatOfNonneg⟩ := id h
  haveI : Nonempty (Fin r) := ⟨j0Impl⟩
  obtain ⟨i, hi⟩ : ∃ i, (b.1 (a i : Ω) : ℝ) = ⨆ i, (b.1 (a i : Ω) : ℝ) := exists_eq_ciSup_of_finite
  have hNeInProof : ∀ j, a j ≠ 0 → (a j : Ω) ≠ 0 := fun j hj h0 => hj (Subtype.ext h0)
  have hpos : ∀ j, a j ≠ 0 → 0 < (b.1 (a j : Ω) : ℝ) := fun j hj => factorizationStrictBound b.1 (hNeInProof j hj)
  have hmax : ∀ j, (b.1 (a j : Ω) : ℝ) ≤ b.1 (a i : Ω) := fun j => by
    rw [hi]
    exact le_ciSup (f := fun j => (b.1 (a j : Ω) : ℝ)) (Set.finite_range _).bddAbove j
  have hai : a i ≠ 0 := by
    intro h0
    have := (hpos j0Impl hToNatEqToNatOfNonneg).trans_le (hmax j0Impl)
    rw [h0] at this
    simp at this
  have differentiableOnEqExp : ∀ j, a j ≠ 0 → Real.log (b.1 (a j : Ω) : ℝ) = -((π b).valuationIdentity (a j) : ℝ) * b.mvPolynomialIdentity N :=
    fun j _ => by
      have := hordImpl b (a j)
      unfold logLeNatAbs at this
      linarith
  rw [← hi, differentiableOnEqExp i hai]
  have hD : supValuationIdentity a h (π b) = -(π b).valuationIdentity (a i) := by
    apply le_antisymm
    · apply mBound_15
      intro j hj
      have h1 := Real.log_le_log (hpos j hj) (hmax j)
      rw [differentiableOnEqExp j hj, differentiableOnEqExp i hai] at h1
      have h2 : -((π b).valuationIdentity (a j) : ℝ) ≤ -((π b).valuationIdentity (a i) : ℝ) := le_of_mul_le_mul_right h1 hu
      exact_mod_cast h2
    · exact valuationIdentityBound_9 a h (π b) hai
  rw [hD]
  push_cast
  ring

end Height

end DivOrdTheory
end Arithmetic.EffectiveFormImpl
