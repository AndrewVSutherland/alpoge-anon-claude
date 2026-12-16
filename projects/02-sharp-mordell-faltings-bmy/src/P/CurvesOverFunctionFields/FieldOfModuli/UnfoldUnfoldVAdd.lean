import P.CurvesOverFunctionFields.RepartitionDuality.AlgebraMapIdentity
import P.CurvesOverFunctionFields.RepartitionDuality.LamIdentity
import P.CurvesOverFunctionFields.FieldOfModuli.AddSubmonoidIffCoeff

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli

open Arithmetic.FunctionFieldCurves CoprimePoleTheory

theorem CoprimePoleTheory.linearIndependentInProof_47 {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
    (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {ι : Type} [Fintype ι] (w : ι → F) (hw : ∀ i, w i ≠ 0)
    (hinj : Function.Injective fun i => P.valuationIdentity (w i)) : LinearIndependent k w := by
  classical
  have hM := hL.unfoldVAdd
  have hC := hL.ratFunc
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hNeInProof
  push Not at hNeInProof
  obtain ⟨i1Impl, hi1⟩ := hNeInProof
  have hs : (Finset.univ.filter fun i => g i ≠ 0).Nonempty := ⟨i1Impl, by simpa using hi1⟩
  obtain ⟨i0, hi0Impl, hminImpl⟩ := (Finset.univ.filter fun i => g i ≠ 0).exists_min_image
    (fun i => P.valuationIdentity (w i)) hs
  have hg0 : g i0 ≠ 0 := by simpa using hi0Impl
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => g i • w i) (Finset.mem_univ i0)
  rw [hg] at hsplit
  have hrestImpl : P.oneLeFinrank (P.valuationIdentity (w i0) + 1) (∑ i ∈ Finset.univ.erase i0, g i • w i) := by
    refine P.sumMembership hL.addValuationWithTop _ _ _ fun i hi => ?_
    by_cases hgi : g i = 0
    · exact Or.inl (by simp [hgi])
    · right
      rw [Algebra.smul_def, P.valuationIdentityIdentity_7 hM hC hgi]
      have h1 := hminImpl i (by simpa using hgi)
      have h2 : P.valuationIdentity (w i) ≠ P.valuationIdentity (w i0) := fun h => (Finset.mem_erase.mp hi).1 (hinj h)
      omega
  have e : g i0 • w i0 = -(∑ i ∈ Finset.univ.erase i0, g i • w i) :=
    eq_neg_of_add_eq_zero_left hsplit
  have hneg := P.unfoldMapNeg hM hrestImpl
  rw [← e] at hneg
  rcases hneg with h | h
  · exact smul_ne_zero hg0 (hw i0) h
  · rw [Algebra.smul_def, P.valuationIdentityIdentity_7 hM hC hg0] at h
    omega

theorem unfoldUnfoldVAdd : ArithmeticSubringConditionCondition_16 := by
  unfold ArithmeticSubringConditionCondition_16 PlaceCoprimeCondition
  intro hL k F _ _ _ _ a b c x y P ha hb hab hIs Z hZImpl
  classical
  have hM := hL.unfoldVAdd
  have hA := hL.addValuationWithTop
  have hC := hL.ratFunc
  have hxa : P.valuationIdentity x < 0 := by rw [hIs.pole.1]; omega
  have hyb : P.valuationIdentity y < 0 := by rw [hIs.pole.2]; omega
  have hx0 : x ≠ 0 := fun h => by rw [h, P.valuationEqWithZero] at hxa; exact lt_irrefl _ hxa
  have hy0 : y ≠ 0 := fun h => by rw [h, P.valuationEqWithZero] at hyb; exact lt_irrefl _ hyb
  have hnPImpl : ∀ (p : Fin 2 → k) (Q : PlaceImpl k F), (∀ i, Q.oneLeFinrank 1 (![x, y] i - algebraMap k F (p i))) →
      Q ≠ P := by
    rintro p Q hQ rfl
    exact notLtIrreflAbsurd Q hxa (algebraMapLeTrans hL Q zero_le_one (by simpa using hQ 0))
  have hValuationIff : ∀ (p q : Fin 2 → k) (Q : PlaceImpl k F),
      (∀ i, Q.oneLeFinrank 1 (![x, y] i - algebraMap k F (p i))) →
      (∀ i, Q.oneLeFinrank 1 (![x, y] i - algebraMap k F (q i))) → p = q := by
    intro p q Q hp hq
    funext i
    have h := Q.subEqAddNeg hM hA (hq i) (hp i)
    have e : ![x, y] i - algebraMap k F (q i) - (![x, y] i - algebraMap k F (p i)) =
        algebraMap k F (p i - q i) := by rw [map_sub]; ring
    rw [e] at h
    exact sub_eq_zero.mp (Q.cEqZero_2 hC h)
  have hloc := fun p (hp : p ∈ Z) => lamIdentity_44 hL P ![x, y] p
    (algebraMapIdentity_194 hL ha hb hab hIs p (hZImpl p hp)) (fun Q hQ => hnPImpl p Q hQ)
  choose! S τ valuationAlgebraMap_5 hτ hlam using hloc
  set univBiUnion_4 := Z.biUnion S with hCardEqBy_38
  have errInProof_14 : P ∉ univBiUnion_4 := by
    intro h
    obtain ⟨p, hp, hPp⟩ := Finset.mem_biUnion.mp h
    exact hnPImpl p P (valuationAlgebraMap_5 p hp P hPp) rfl
  have happ := fun p => hL.placeCondition_3 k F univBiUnion_4 P
    (fun Q => if Q ∈ S p then τ p Q else 0) (fun _ => 2) errInProof_14
  choose hf hf1 hf2 using happ
  have hdisj : ∀ p ∈ Z, ∀ q ∈ Z, ∀ Q ∈ S p, Q ∈ S q → p = q := fun p hp q hq Q hQp hQq =>
    hValuationIff p q Q (valuationAlgebraMap_5 p hp Q hQp) (valuationAlgebraMap_5 q hq Q hQq)
  have hfreg : ∀ p ∈ Z, ∀ Q : PlaceImpl k F, Q ≠ P → Q.oneLeFinrank 0 (hf p) := by
    intro p hp Q hQ
    by_cases hAddLeS : Q ∈ univBiUnion_4
    · have h1 := hf1 p Q hAddLeS
      have ht : Q.oneLeFinrank 0 (if Q ∈ S p then τ p Q else 0) := by
        split_ifs with h
        · exact hτ p hp Q h
        · exact Or.inl rfl
      have e : hf p = (hf p - if Q ∈ S p then τ p Q else 0) + if Q ∈ S p then τ p Q else 0 := by
        ring
      rw [e]
      exact hA k F Q 0 _ _ (Q.leTransInProof (by norm_num) h1) ht
    · exact hf2 p Q hAddLeS hQ
  set t := b + 2 * genusImpl k F + ∑ p ∈ Z, (P.valuationIdentity (hf p)).natAbs with ht
  set E : EqnLocallyOpensToBaseData k F := Finsupp.single P ((a * t : ℕ) : ℤ) with hBallIdentity_2
  have hE : ∀ Q, Q ≠ P → E Q = 0 := fun Q hQ => by
    simp [hBallIdentity_2, Ne.symm hQ]
  have numInProof_6 : E P = ((a * t : ℕ) : ℤ) := by rw [hBallIdentity_2, Finsupp.single_eq_same]
  have hdegImpl : E.asIdealEqP = ((a * t : ℕ) : ℤ) := by
    rw [hBallIdentity_2, EqnLocallyOpensToBaseData.asIdealEqP, Finsupp.sum_single_index rfl]
  have hByIdentity_423 : ∀ h : F, (∀ Q, Q ≠ P → Q.oneLeFinrank 0 h) → P.oneLeFinrank (-((a * t : ℕ) : ℤ)) h → h ∈ pImpl k E := by
    intro h h1 h2
    rw [hL.placeCondition k F E h]
    intro Q
    by_cases hQ : Q = P
    · rw [hQ, numInProof_6]; exact h2
    · rw [hE Q hQ, neg_zero]; exact h1 Q hQ
  have addBoundCls : t ≤ a * t := Nat.le_mul_of_pos_left t (by omega)
  have hValuationIdentityEqAdd_3 : ∀ i j : ℕ, P.valuationIdentity (x ^ i * y ^ j) = -((a * i + b * j : ℕ) : ℤ) := by
    intro i j
    rw [hM k F P _ _ (pow_ne_zero _ hx0) (pow_ne_zero _ hy0), P.orderIdentity_3 hM hx0,
      P.orderIdentity_3 hM hy0, hIs.pole.1, hIs.pole.2]
    push_cast
    ring
  have hPowEqBy_649 : ∀ m ∈ addSubmonoidIffCoeff a b t, x ^ m.1 * y ^ m.2 ∈ pImpl k E := by
    intro m hm
    have hm' := (Finset.mem_filter.mp hm).2
    refine hByIdentity_423 _ (fun Q hQ => ?_) (Or.inr ?_)
    · have e : x ^ m.1 * y ^ m.2 = MvPolynomial.aeval ![x, y]
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ m.1 * MvPolynomial.X 1 ^ m.2) := by simp
      rw [e]
      refine mvPolynomialAeval_22 hL Q ![x, y] (fun i => ?_) _
      fin_cases i
      · exact (hIs.reg Q hQ).1
      · exact (hIs.reg Q hQ).2
    · rw [hValuationIdentityEqAdd_3]
      have : a * m.1 + b * m.2 ≤ a * t := hm'
      omega
  have hByIdentity_138 : ∀ p ∈ Z, hf p ∈ pImpl k E := by
    intro p hp
    refine hByIdentity_423 _ (hfreg p hp) ?_
    by_cases h0 : hf p = 0
    · exact Or.inl h0
    · right
      have h1 : (P.valuationIdentity (hf p)).natAbs ≤ t := by
        rw [ht]
        have := Finset.single_le_sum (f := fun p => (P.valuationIdentity (hf p)).natAbs)
          (fun _ _ => Nat.zero_le _) hp
        omega
      omega
  let w : (addSubmonoidIffCoeff a b t) ⊕ Z → pImpl k E := fun i => match i with
    | Sum.inl m => ⟨x ^ m.1.1 * y ^ m.1.2, hPowEqBy_649 m.1 m.2⟩
    | Sum.inr p => ⟨hf p.1, hByIdentity_138 p.1 p.2⟩
  have hLinearIndependentEqBy_16 : LinearIndependent k fun m : addSubmonoidIffCoeff a b t => x ^ m.1.1 * y ^ m.1.2 := by
    refine linearIndependentInProof_47 hL P _ (fun m => mul_ne_zero (pow_ne_zero _ hx0)
      (pow_ne_zero _ hy0)) ?_
    rintro ⟨⟨i, j⟩, hm⟩ ⟨⟨i', j'⟩, hm'⟩ h
    simp only [hValuationIdentityEqAdd_3, neg_inj, Nat.cast_inj] at h
    have hj := (Finset.mem_product.mp (Finset.mem_filter.mp hm).1).2
    have hj' := (Finset.mem_product.mp (Finset.mem_filter.mp hm').1).2
    obtain ⟨h1, h2⟩ := iIdentity_12 hab (Finset.mem_range.mp hj) (Finset.mem_range.mp hj') h
    subst h1 h2
    rfl
  have hind : LinearIndependent k w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    have hβ : ∀ q : Z, g (Sum.inr q) = 0 := by
      intro q
      obtain ⟨lam, hk, hz, ho⟩ := hlam q.1 q.2 E hE
      have h := congrArg lam hg
      rw [map_add, map_sum, map_sum, map_zero] at h
      have h1 : ∑ m : addSubmonoidIffCoeff a b t, lam (g (Sum.inl m) • w (Sum.inl m)) = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [map_smul, hk _ ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ m.1.1 * MvPolynomial.X 1 ^ m.1.2,
          by simp [w]⟩,
          smul_zero]
      have h2 : ∑ p : Z, lam (g (Sum.inr p) • w (Sum.inr p)) = g (Sum.inr q) := by
        rw [Finset.sum_eq_single q]
        · rw [map_smul, ho _ fun Q hQ => ?_, smul_eq_mul, mul_one]
          have := hf1 q.1 Q (Finset.mem_biUnion.mpr ⟨q.1, q.2, hQ⟩)
          simpa [w, hQ] using this
        · intro p _ hpq
          rw [map_smul, hz _ fun Q hQ => ?_, smul_zero]
          have hQp : Q ∉ S p.1 := fun h' => hpq (Subtype.ext (hdisj p.1 p.2 q.1 q.2 Q h' hQ))
          have := hf1 p.1 Q (Finset.mem_biUnion.mpr ⟨q.1, q.2, hQ⟩)
          simpa [w, hQp] using this
        · simp
      rw [h1, h2, zero_add] at h
      exact h
    have hα : ∀ m : addSubmonoidIffCoeff a b t, g (Sum.inl m) = 0 := by
      have h0 : ∑ m : addSubmonoidIffCoeff a b t, g (Sum.inl m) • (x ^ m.1.1 * y ^ m.1.2) = 0 := by
        have h := congrArg (fun u : pImpl k E => (u : F)) hg
        simpa [hβ, w] using h
      exact Fintype.linearIndependent_iff.mp hLinearIndependentEqBy_16 _ h0
    rintro (m | q)
    · exact hα m
    · exact hβ q
  have := hL.ratFunc_5 k F E
  have hcard := hind.fintype_card_le_finrank
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at hcard
  have hrrImpl := hL.ratFunc_10 k F E (by rw [hdegImpl]; push_cast; omega)
  rw [hdegImpl] at hrrImpl
  have hcountImpl := cardEqAdd_7 (a := a) (b := b) (t := t) (by omega) (by omega) hab (by omega)
  generalize (a - 1) * (b - 1) = D at hcountImpl ⊢
  generalize a * t = n at hcountImpl hrrImpl hcard ⊢
  omega

end Arithmetic.FunctionFieldCurves.FieldOfModuli
