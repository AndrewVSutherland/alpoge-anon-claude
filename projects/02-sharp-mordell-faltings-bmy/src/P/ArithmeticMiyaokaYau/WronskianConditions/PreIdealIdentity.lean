import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

namespace LiftConditionCondition_16

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k K)
include hC

theorem aevalIff_81 (e : ℕ) {y : K} (hy : P.oneLeFinrank e y) : P.oneLeFinrank 0 (y / P.aevalIff_4 ^ e) := by
  have p0 := P.aevalIffNeZero hC.ratFunc_3
  by_cases y0Impl : y = 0
  · subst y0Impl
    simpa using P.inlInProof_5 0
  · have h := (P.valuationIdentityIff y0Impl).mp hy
    refine Or.inr ?_
    rw [P.valuationIdentityIdentity_2 hC.unfoldVAdd y0Impl (pow_ne_zero _ p0), P.orderIdentity_3 hC.unfoldVAdd p0, P.evalIdentity_6 hC.ratFunc_3]
    linarith

theorem valuationIdentityIffAevalIff (e : ℕ) {y : K} (hy : P.oneLeFinrank e y) :
    (y ≠ 0 ∧ P.valuationIdentity y = e) ↔ P.val (y / P.aevalIff_4 ^ e) ≠ 0 := by
  have p0 := P.aevalIffNeZero hC.ratFunc_3
  by_cases y0Impl : y = 0
  · subst y0Impl
    simp only [ne_eq, not_true_eq_false, false_and, zero_div, false_iff, not_not]
    exact (P.iffAlgebraMap hC (P.inlInProof_5 0)).mpr (P.inlInProof_5 1)
  · have z0 : y / P.aevalIff_4 ^ e ≠ 0 := div_ne_zero y0Impl (pow_ne_zero _ p0)
    rw [P.valuationIdentityIff_2 hC z0 (aevalIff_81 hC P e hy), P.valuationIdentityIdentity_2 hC.unfoldVAdd y0Impl (pow_ne_zero _ p0),
      P.orderIdentity_3 hC.unfoldVAdd p0, P.evalIdentity_6 hC.ratFunc_3]
    constructor
    · rintro ⟨-, h⟩
      rw [h]
      ring
    · intro h
      exact ⟨y0Impl, by linarith⟩

theorem algebraMapEqSum {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, P.oneLeFinrank 0 (f i)) :
    P.val (∑ i ∈ s, f i) = ∑ i ∈ s, P.val (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (P.iffAlgebraMap hC (P.inlInProof_5 0)).mpr (P.inlInProof_5 1)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      P.addNePadicValRat hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (h j (Finset.mem_insert_self j s))
        (P.sumMembership hC.addValuationWithTop s 0 f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem algebraMapInProof_43 (n : ℤ) (c : k) {y : K} (hy : P.oneLeFinrank n y) : P.oneLeFinrank n (algebraMap k K c * y) := by
  simpa using P.algebraMapInProof_3 hC.unfoldVAdd (P.algebraMapInProof_4 hC.ratFunc c) hy

theorem algebraMapEqMul_4 (c : k) {y : K} (hy : P.oneLeFinrank 0 y) : P.val (algebraMap k K c * y) = c * P.val y := by
  rw [P.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (P.algebraMapInProof_4 hC.ratFunc c) hy,
    P.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2]

end LiftConditionCondition_16

open LiftConditionCondition_16 in
theorem preIdealIdentity : LiftConditionCondition_16 := by
  intro T hAv hb _ hW hL L Ω F _ _ _ _ _ _ t hB hg X b S M hM hS Z hZImpl
  have hC := T.evalEqPow.aevalEqAlgebraMap
  have := hB.infiniteInProof
  have wr := hW L Ω F t hB X b S M hM.pre
  have li := hL L Ω F t hB hg X b S M hM hS 7
  have ex : ∀ γ : Z, ∃ w ∈ tailGt_2 X b.1, CosSinDistCondition γ.1 (idealIdentity_6 X M 15 γ.1 w) ∧
      ∀ β ∈ S.rangeBound, β ≠ γ.1 → β.2.oneLeFinrank 2 (idealIdentity_6 X M 15 β w) := by
    rintro ⟨γ, hγ⟩
    obtain ⟨a, ha, hvImpl⟩ := li.1 (by norm_num) γ
    obtain ⟨a', ha', h1, h2⟩ := li.2.2 (by norm_num) γ (hZImpl γ hγ)
    exact ⟨_, ⟨a, ha, a', ha', rfl⟩, (wr.2 a ha a' ha' γ).1 hvImpl h1,
      fun β hβ hNeInProof => (wr.2 a ha a' ha' β).2 hβ (h2 β hβ hNeInProof)⟩
  choose w hw hs hn using ex
  have zMemO_2 : ∀ i β, w i * M.gen X β ^ 15 ∈ M.idealMvPowerSeries β := fun i β =>
    ((hb L Ω F t hB X b S M hM.pre 15).1 (w i)).mp (wr.1 _ (aMembership_8 (hw i))).1 β
  let e : S.endInProof → ℕ := fun j => if j ∈ S.rangeBound then 1 else 0
  have hIdealIdentityEqBy : ∀ i j : Z, j.1.2.oneLeFinrank (e j.1) (idealIdentity_6 X M 15 j.1 (w i)) := by
    intro i j
    by_cases hj : j.1 ∈ S.rangeBound
    · simp only [e, hj, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        have h := (hs i).2
        simp only [hj, ↓reduceIte] at h
        exact Or.inr (by rw [h]; rfl)
      · exact PlaceImpl.leTransInProof _ (by norm_num) (hn i j.1 hj fun h => hij (Subtype.ext h.symm))
    · simp only [e, hj, ↓reduceIte]
      exact (hM.value j.1 _ (zMemO_2 i j.1)).1
  have sh : ∀ (j : Z) (y : S.K j.1.1), j.1.2.oneLeFinrank (e j.1) y →
      (CosSinDistCondition j.1 y ↔ j.1.2.val (y / j.1.2.aevalIff_4 ^ e j.1) ≠ 0) := by
    intro j y hy
    rw [← valuationIdentityIffAevalIff hC _ _ hy]
    unfold CosSinDistCondition
    by_cases hj : j.1 ∈ S.rangeBound <;> simp [e, hj]
  let m : Z → Z → L := fun i j => j.1.2.val (idealIdentity_6 X M 15 j.1 (w i) / j.1.2.aevalIff_4 ^ e j.1)
  obtain ⟨l, hl⟩ := hAv L Z m fun i => (sh i _ (hIdealIdentityEqBy i i)).mp (hs i)
  have valuationLtIsAlgebraic : ∀ β : S.endInProof, idealIdentity_6 X M 15 β (∑ i, algebraMap L Ω (l i) • w i) =
      ∑ i, algebraMap L (S.K β.1) (l i) * idealIdentity_6 X M 15 β (w i) := by
    intro β
    have hvImpl : ∀ i, M.v β.1 (w i * M.gen X β ^ 15) ≤ 1 := fun i => (zMemO_2 i β).2.1
    unfold idealIdentity_6
    rw [Finset.sum_mul, (hM.polynomialIdentityEqIsLocalRing _ _ fun i _ => ?_).1]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, hM.redEqAlgebraMap_2 (b.algebraMapLeOne_2 _) (hvImpl i)]
    · rw [smul_mul_assoc, hM.mulIdentity_27]
      exact mul_le_one' (b.algebraMapLeOne_2 _) (hvImpl i)
  refine ⟨∑ i, algebraMap L Ω (l i) • w i,
    sumIdentity_53 _ _ fun i _ => spanIdentityEq (b.algebraMapLeOne_2 _) (aMembership_8 (hw i)), fun γ hγ => ?_, fun β hβ hIsIntegralEqBy => ?_⟩
  · let j : Z := ⟨γ, hγ⟩
    have hy : ∀ i, γ.2.oneLeFinrank (e γ) (algebraMap L (S.K γ.1) (l i) * idealIdentity_6 X M 15 γ (w i)) := fun i =>
      algebraMapInProof_43 hC _ _ _ (hIdealIdentityEqBy i j)
    rw [valuationLtIsAlgebraic]
    refine (sh j _ (γ.2.sumMembership hC.addValuationWithTop _ _ _ fun i _ => hy i)).mpr ?_
    rw [Finset.sum_div, algebraMapEqSum hC _ _ _ fun i _ => aevalIff_81 hC _ _ (hy i)]
    simp_rw [mul_div_assoc]
    rw [Finset.sum_congr rfl fun i _ => algebraMapEqMul_4 hC _ (l i) (aevalIff_81 hC _ _ (hIdealIdentityEqBy i j))]
    exact hl j
  · rw [valuationLtIsAlgebraic]
    refine β.2.sumMembership hC.addValuationWithTop _ _ _ fun i _ => algebraMapInProof_43 hC _ _ _ (hn i β hβ fun h => hIsIntegralEqBy ?_)
    rw [h]
    exact i.2

end Arithmetic.Parshin.Loc
