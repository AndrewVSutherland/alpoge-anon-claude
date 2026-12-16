module
public import P.ThetaNullHeights.SizedThetaPresentations.HcompCardFun
public import P.ThetaNullHeights.SizedThetaPresentations.MvPolynomialIdealIdentity
public import Mathlib.Data.Fintype.Option
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Fintype
open scoped Nat

private theorem totalDegreeBound_29 {σ : Type} (p : MvPolynomial σ ℤ) : (mvPolynomialInProof_39 ℚ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

private theorem htermInProof {g M : ℕ} {η : Type} [DecidablePred (ArithmeticAbelianHeightsCondition_9 (g := g) (M := M))]
    (n : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ) (hn : ∀ σ, n σ ≠ 0 → ArithmeticAbelianHeightsCondition_9 σ) :
    mvPolynomialInProof_39 ℚ (mvPolynomialInProof_234 (η := η) n) =
      ∑ i : {σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M // ArithmeticAbelianHeightsCondition_9 σ},
        n i.1 • mvPolynomialInProof_39 ℚ (mvPolynomialInProof_216 (η := η) i.1) := by
  have htermImpl : ∀ σ, mvPolynomialInProof_39 ℚ (C (n σ) * mvPolynomialInProof_216 (η := η) σ) = n σ • mvPolynomialInProof_39 ℚ (mvPolynomialInProof_216 (η := η) σ) := by
    intro σ
    rw [map_mul, mvPolynomialInProof_39, map_C, zsmul_eq_mul]
    congr 1
  rw [mvPolynomialInProof_234, map_sum]
  simp_rw [htermImpl]
  rw [← Fintype.sum_subtype_add_sum_subtype (ArithmeticAbelianHeightsCondition_9 (g := g) (M := M))]
  have hzeroImpl : ∑ i : {σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M // ¬ ArithmeticAbelianHeightsCondition_9 σ},
      n i.1 • mvPolynomialInProof_39 ℚ (mvPolynomialInProof_216 (η := η) i.1) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have : n i.1 = 0 := by
      by_contra h
      exact i.2 (hn i.1 h)
    rw [this, zero_smul]
  rw [hzeroImpl, add_zero]

theorem rootSharpMordellConjecture_2 : LiftPairCondition_4 := by
  classical
  intro G G' hL hT g M s P hg hP
  have filterInProof_55 : ValuationCondition G := hL.1
  obtain ⟨σ₀, n₂, pairInProof_27⟩ := hg.2.2.2.2.2.2.2.2 P
  obtain ⟨f, hf, hgen⟩ := hP.mvPolynomialMemIdealIdentity hT
  have hspanImpl : ∀ F ∈ P.idealIdentity_3, ∃ n : ℕ, 0 < n ∧ n • F ∈ Ideal.span (Set.range f) := fun F hF => by
    obtain ⟨a, ha⟩ := hgen F hF
    exact ⟨(G s)! ^ a, pow_pos (Nat.factorial_pos _) _, ha⟩
  have hfP : ∀ j, f j ∈ P.idealIdentity_3 := fun j => (hf j).1
  obtain ⟨hValuationGt, hn₂, h₀, -, hreg⟩ := (iffMvPolynomialCardCarrier f hfP hspanImpl σ₀ n₂).1 pairInProof_27
  have hidx : card P.CardCarrier ≤ s := by
    obtain ⟨τ, _, y, hy, hfam⟩ := hP.sized
    exact le_trans (Fintype.card_le_of_injective Sum.inl Sum.inl_injective) hfam.2.1
  let ν := {σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M // ArithmeticAbelianHeightsCondition_9 σ}
  have hν : card ν ≤ G^[2] s := (Fintype.card_subtype_le _).trans (cardInProof_80 filterInProof_55 (hP.level))
  have h4 : 4 ^ g ≤ G s := cardBound_59 filterInProof_55 (by have := hP.level; omega)
  have hs1 : s ≤ G^[2] s := filterInProof_55.bLePow 2 s
  have hs2Impl : G s + 1 ≤ G^[2] s := by
    have := filterInProof_55.addBound_4 (G s)
    simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
    omega
  have hsum : card P.CardCarrier + card (Option (Fin (G s))) + card ν ≤ G^[4] s := by
    rw [Fintype.card_option, Fintype.card_fin]
    have h3 : card P.CardCarrier + (G s + 1) ≤ G^[3] s := filterInProof_55.add_memInProof (hidx.trans hs1) hs2Impl
    have h3Impl : card ν ≤ G^[3] s := filterInProof_55.up hν (by norm_num)
    exact filterInProof_55.add_memInProof h3 h3Impl
  have hMvPolynomialEqZero : G s ≤ G^[4] s := filterInProof_55.up (x := G s) (i := 1) (by simp) (by norm_num)
  let mvPolynomialEval_2 : Option (Fin (G s)) → MvPolynomial P.CardCarrier ℚ := fun o =>
    o.elim (mvPolynomialInProof_39 ℚ (mvPolynomialInProof_216 (η := P.η) σ₀)) fun j => mvPolynomialInProof_39 ℚ (f j)
  let h : ν → MvPolynomial P.CardCarrier ℚ := fun i => mvPolynomialInProof_39 ℚ (mvPolynomialInProof_216 (η := P.η) i.1)
  have hfdegImpl : ∀ o, (mvPolynomialEval_2 o).totalDegree ≤ G^[4] s := by
    rintro (_ | j)
    · exact (totalDegreeBound_29 _).trans ((mvPolynomialInProof_488 σ₀).trans (h4.trans hMvPolynomialEqZero))
    · exact (totalDegreeBound_29 _).trans (((hf j).2.1).trans hMvPolynomialEqZero)
  have hTotalDegreeIdentity : ∀ i, (h i).totalDegree ≤ G^[4] s := fun i =>
    (totalDegreeBound_29 _).trans ((mvPolynomialInProof_488 i.1).trans (h4.trans hMvPolynomialEqZero))
  have hIdealEqBy_3 : ∀ x, (∑ i, n₂ i.1 • h i) * x ∈ Ideal.span (Set.range mvPolynomialEval_2) → x ∈ Ideal.span (Set.range mvPolynomialEval_2) := by
    intro x hx
    rw [← htermInProof n₂ hn₂] at hx
    exact hreg x hx
  obtain ⟨n', absNormInProof_4, hn'⟩ := hT.2.1.2.2.2.2.2.2.2.1 (G^[4] s) P.CardCarrier (Option (Fin (G s))) ν mvPolynomialEval_2 h
    (fun i => n₂ i.1) hsum hfdegImpl hTotalDegreeIdentity hIdealEqBy_3
  let n₃ : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ := fun σ =>
    if hσ : ArithmeticAbelianHeightsCondition_9 σ then n' ⟨σ, hσ⟩ else 0
  have hn₃ : ∀ σ, n₃ σ ≠ 0 → ArithmeticAbelianHeightsCondition_9 σ := fun σ hNeInProof => by
    by_contra hσ
    simp only [n₃, dite_eq_right_of_eq_false (eq_false hσ)] at hNeInProof
    exact hNeInProof rfl
  have hMvPolynomialEqSum : mvPolynomialInProof_39 ℚ (mvPolynomialInProof_234 (η := P.η) n₃) = ∑ i, n' i • h i := by
    rw [htermInProof n₃ hn₃]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show n₃ i.1 = n' i from dite_eq_left_of_eq_true (eq_true i.2)]
  have hByIdentity_772 : ∀ x, mvPolynomialInProof_39 ℚ (mvPolynomialInProof_234 (η := P.η) n₃) * x ∈ idealMvPolynomial_21 P f σ₀ → x ∈ idealMvPolynomial_21 P f σ₀ := by
    intro x hx
    rw [hMvPolynomialEqSum] at hx
    exact hn' x hx
  refine ⟨σ₀, n₃, (iffMvPolynomialCardCarrier f hfP hspanImpl σ₀ n₃).2 ⟨hValuationGt, hn₃, h₀,
    mvPolynomialIdealIdentity f hfP hspanImpl σ₀ n₃ hByIdentity_772, hByIdentity_772⟩, fun σ => ?_⟩
  have hb : (n₃ σ).natAbs ≤ G (G^[4] s) := by
    by_cases hσ : ArithmeticAbelianHeightsCondition_9 σ
    · simp only [n₃, dite_eq_left_of_eq_true (eq_true hσ)]
      exact absNormInProof_4 _
    · simp only [n₃, dite_eq_right_of_eq_false (eq_false hσ), Int.natAbs_zero]
      exact Nat.zero_le _
  exact hL.le (i := 5) (hb.trans (le_of_eq (Function.iterate_succ_apply' G 4 s).symm)) (by norm_num)

end Arithmetic.AbelianHeights.SizedThetaPresentations
