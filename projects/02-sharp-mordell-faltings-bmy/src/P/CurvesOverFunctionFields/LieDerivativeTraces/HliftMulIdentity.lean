import P.CurvesOverFunctionFields.LieDerivativeTraces.ArithmeticConditionCondition

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open scoped Classical

namespace ZpowTwoZpowNegOneTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

theorem isLocalRingIffValuation_3 (hR : FramePlaceCondition_3) (X : Frame k F) (P : PlaceImpl k F) : X.finrankBound P 0 = 0 := by
  have h := (hR k F X P 0 0 0).1
  simpa using h

theorem insertGtAevalIff (hP : PlaceValuationIdentityCondition_5) {a : Derivation ℤ F F} {D : Finset (PlaceImpl k F)} {N : ℕ}
    (h : ValuationConditionCondition a D (fun P => P.aevalIff_4) N) (y : PlaceImpl k F) :
    ValuationConditionCondition a (insert y D) (fun P => P.aevalIff_4) (N + 1) := by
  refine ⟨fun P errInProof_14 => ⟨P.evalIdentity_6 hP, ?_⟩, fun P errInProof_14 => h.2 P fun hm => errInProof_14 (Finset.mem_insert_of_mem hm)⟩
  by_cases hD : P ∈ D
  · exact P.leTransInProof (by push_cast; omega) (h.1 P hD).2
  · exact P.leTransInProof (by push_cast; omega) (h.2 P hD)

end ZpowTwoZpowNegOneTheory

theorem hliftMulIdentity_2 : DerivationConditionCondition_3 := by
  intro hL xRepInProof_4 derivationInProof_138 hOrdNonneg hclosedInProof k F _ _ _ _ X d a y c hlift mulIdentity_8
  obtain ⟨⟨D, N, skelInProof_11⟩, -⟩ := hOrdNonneg k F X d a hlift
  have hpreimageSub := hL.ratFunc_3
  have hM := hL.unfoldVAdd
  have hA := hL.addValuationWithTop
  have hDz : ∀ P : PlaceImpl k F, X.D P.aevalIff_4 ≠ 0 ∧ X.K P = -(P.valuationIdentity (X.D P.aevalIff_4)) := fun P =>
    X.valuationIdentityDistinct hL.ratFunc hL.frameCondition hL.derivationCondition hL.ratFunc_9 P (P.evalIdentity_6 hpreimageSub)
  have errInProof_14 := ZpowTwoZpowNegOneTheory.insertGtAevalIff hpreimageSub skelInProof_11 y
  let u : PlaceImpl k F → F := fun P => if P = y then algebraMap k F c * P.aevalIff_4⁻¹ else 0
  let h : PlaceImpl k F → F := fun P => (u P - a P.aevalIff_4) / X.D P.aevalIff_4
  have hSpanGtWithLp := (hL.dualInProof_7 k F X (-X.K) (insert y D) h).2 ?_
  swap
  · intro q hq
    have hq2Impl : q ∈ X.R 2 0 := by
      have he : (1 : ℤ) • X.K + -(-X.K) = (2 : ℤ) • X.K + 0 := by
        rw [neg_neg, one_smul, two_smul, add_zero]
      unfold Frame.R at hq ⊢
      rwa [he] at hq
    have hsplit : ∀ P, X.finrankBound P (h P * q) =
        X.finrankBound P (u P * q / X.D P.aevalIff_4) - X.finrankBound P (q * a P.aevalIff_4 / X.D P.aevalIff_4) := by
      intro P
      have e : h P * q = u P * q / X.D P.aevalIff_4 + algebraMap k F (-1) * (q * a P.aevalIff_4 / X.D P.aevalIff_4) := by
        simp only [h, map_neg, map_one]
        ring
      rw [e, (hL.ratFunc_13 k F X P _ _ 0).1, (hL.ratFunc_13 k F X P _ 0 (-1)).2]
      ring
    rw [Finset.sum_congr rfl (fun P _ => hsplit P), Finset.sum_sub_distrib]
    have h1 : ∑ P ∈ insert y D, X.finrankBound P (u P * q / X.D P.aevalIff_4) = c * prodGt X 2 y.aevalIff_4 y 0 q := by
      rw [Finset.sum_eq_single_of_mem y (Finset.mem_insert_self y D)]
      · simp only [u, ↓reduceIte]
        rw [show algebraMap k F c * y.aevalIff_4⁻¹ * q / X.D y.aevalIff_4 =
            algebraMap k F c * (y.aevalIff_4⁻¹ * q / X.D y.aevalIff_4) by ring,
          (hL.ratFunc_13 k F X y _ 0 c).2]
        congr 1
        unfold Frame.finrankBound prodGt
        rw [show y.aevalIff_4⁻¹ * q / X.D y.aevalIff_4 / X.D y.aevalIff_4 =
            y.aevalIff_4 ^ (-1 : ℤ) * (q / X.D y.aevalIff_4 ^ (2 : ℤ)) by rw [zpow_neg_one, zpow_two]; ring,
          (xRepInProof_4 k F X y y.aevalIff_4 (y.evalIdentity_6 hpreimageSub)).2.2.1]
        norm_num
      · intro P _ hAlgebraicNumbersDivisibility
        simp only [u, hAlgebraicNumbersDivisibility, ↓reduceIte, zero_mul, zero_div]
        exact ZpowTwoZpowNegOneTheory.isLocalRingIffValuation_3 hL.ratFunc_13 X P
    have h2 : ∑ P ∈ insert y D, X.finrankBound P (q * a P.aevalIff_4 / X.D P.aevalIff_4) = flipCondition X a q := by
      rw [hclosedInProof k F X d a (insert y D) (fun P => P.aevalIff_4) (N + 1) hlift errInProof_14 q hq2Impl]
      refine Finset.sum_congr rfl fun P _ => ?_
      unfold Frame.finrankBound
      congr 1
      ring
    rw [h1, h2, mulIdentity_8 q hq2Impl, sub_self]
  obtain ⟨f, hfSImpl, hfN⟩ := hSpanGtWithLp
  have hallImpl : ∀ P : PlaceImpl k F, P.oneLeFinrank 0 (a P.aevalIff_4 + f * X.D P.aevalIff_4 - u P) := by
    intro P
    obtain ⟨hD0, hK⟩ := hDz P
    have hfh : P.oneLeFinrank (X.K P) (f - h P) := by
      by_cases hP : P ∈ insert y D
      · simpa [Finsupp.neg_apply] using hfSImpl P hP
      · have hf := hfN P hP
        simp only [Finsupp.neg_apply, neg_neg] at hf
        have hAlgebraicNumbersDivisibility : P ≠ y := fun e => hP (e ▸ Finset.mem_insert_self y D)
        have ha : P.oneLeFinrank 0 (a P.aevalIff_4) := skelInProof_11.2 P fun e => hP (Finset.mem_insert_of_mem e)
        have hi : P.oneLeFinrank (X.K P) (X.D P.aevalIff_4)⁻¹ := Or.inr (by rw [P.orderIdentity hM hD0, hK])
        have hh : P.oneLeFinrank (X.K P) (h P) := by
          have e : h P = -a P.aevalIff_4 * (X.D P.aevalIff_4)⁻¹ := by
            simp only [h, u, hAlgebraicNumbersDivisibility, ↓reduceIte]
            ring
          rw [e]
          simpa using P.algebraMapInProof_3 hM (P.unfoldMapNeg hM ha) hi
        exact P.subEqAddNeg hM hA hf hh
    have e : a P.aevalIff_4 + f * X.D P.aevalIff_4 - u P = (f - h P) * X.D P.aevalIff_4 := by
      simp only [h]
      rw [sub_mul, div_mul_cancel₀ _ hD0]
      ring
    rw [e]
    have hm := P.algebraMapInProof_3 hM hfh (show P.oneLeFinrank (P.valuationIdentity (X.D P.aevalIff_4)) (X.D P.aevalIff_4) from Or.inr le_rfl)
    rw [hK] at hm
    simpa using hm
  have hvImpl := ((derivationInProof_138 k F X).2.1 f)
  refine ⟨a + valuationIdentity_11 X f, fun c' => ?_, ?_, fun P hAlgebraicNumbersDivisibility => ?_⟩
  · rw [Derivation.add_apply, hlift c', hvImpl.1 c']
    simp
  · have e : (a + valuationIdentity_11 X f) y.aevalIff_4 - c • y.aevalIff_4⁻¹ = a y.aevalIff_4 + f * X.D y.aevalIff_4 - u y := by
      rw [Derivation.add_apply, hvImpl.2, Algebra.smul_def]
      simp [u]
    rw [e]
    exact hallImpl y
  · have e : (a + valuationIdentity_11 X f) P.aevalIff_4 = a P.aevalIff_4 + f * X.D P.aevalIff_4 - u P := by
      rw [Derivation.add_apply, hvImpl.2]
      simp [u, hAlgebraicNumbersDivisibility]
    rw [e]
    exact hallImpl P

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
