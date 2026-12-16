import P.CanonicalClassInequality.LatticeChernInequality.ValuationConditionElim

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

theorem arithmeticInProof_116 : ValIsCMConditionCondition := by
  intro ⟨hC, hA⟩ hLe L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy E l hL N u hN hu
  have := hx.closed
  have hm := hA.mean L Ω t ht
  obtain ⟨S, T, hS, hT, hST⟩ := hN.1
  have hu' : ∀ c, u ≠ algebraMap Ω F c := hu u (by simp)
  have h1 : (1 : F) ≠ u := fun h => hu' 1 (by simp [← h])
  have h0 : u ≠ 0 := by simpa using hu' 0
  obtain ⟨Q, q1Impl, q2Impl⟩ := (hB.aevalEqAlgebraMap F y hy _ _ (oneNeZeroInProof_2 u).evalIffFilter).rootIff_2 _ _ hS.evalIffFilter
  obtain ⟨Q', hIdealSpanIdentity, hMulIdentity_31⟩ := (hB.aevalEqAlgebraMap F y hy _ _ (oneNeZeroInProof_2 u).evalIffFilter).rootIff_2 _ _ hT.evalIffFilter
  let i₀ : ({1, u} : Finset F) := ⟨1, by simp⟩
  let i₁ : ({1, u} : Finset F) := ⟨u, by simp⟩
  have hi : (Finset.univ : Finset ({1, u} : Finset F)) = {i₀, i₁} := by
    ext ⟨s, hs⟩
    simpa only [i₀, i₁, Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq] using hs
  have hNeInProof : i₀ ≠ i₁ := fun h => h1 (congrArg Subtype.val h)
  refine ((((Q ∪ Q').image fun z => z i₁ / z i₀).finite_toSet).union
    (((hLe Ω F).2.2 u hu).1.preimage (algebraMap L Ω).injective.injOn)).subset fun c hc => by_contra fun hn => hc ?_
  rw [Set.mem_union, not_or] at hn
  let w : ({1, u} : Finset F) → L := fun s => if s = i₀ then -c else 1
  have hw : ∀ z ∈ Q ∪ Q', w ⬝ᵥ z ≠ 0 := fun z hz h => by
    rw [dotProduct, hi, Finset.sum_pair hNeInProof] at h
    simp only [w, if_pos, if_neg hNeInProof.symm] at h
    refine hn.1 (Finset.mem_image.2 ⟨z, hz, div_eq_of_eq_mul (fun h' => ?_) (by linear_combination h)⟩)
    have : z = 0 := funext fun s => by
      rcases Finset.mem_insert.1 (hi ▸ Finset.mem_univ s) with rfl | hs
      · exact h'
      · rw [Finset.mem_singleton.1 hs]
        simpa [h'] using h
    simp [this, q1Impl, hIdealSpanIdentity] at hz
  have e : u - coeffEqSupport Ω c = ∑ s : ({1, u} : Finset F), coeffEqSupport Ω (w s) * (s : F) := by
    rw [hi, Finset.sum_pair hNeInProof]
    simp only [w, if_pos, if_neg hNeInProof.symm, i₀, i₁, coeffEqSupport, map_neg, map_one]
    ring
  obtain ⟨a0, a1, a2⟩ := q2Impl w (fun z hz => hw z (Finset.mem_union_left _ hz)) _ e
  obtain ⟨-, -, a3⟩ := hMulIdentity_31 w (fun z hz => hw z (Finset.mem_union_right _ hz)) _ e
  obtain ⟨s1, -, s2⟩ := (hLe Ω F).1 _ (oneNeZeroInProof_2 u)
  have key : ∀ P ∈ (evalLePow Ω (u - coeffEqSupport Ω c) + natDegreeBound Ω {1, u}).support, P.valuationIdentity (u - coeffEqSupport Ω c) = 1 ∧ natDegreeBound Ω {1, u} P = 0 := by
    intro P hP
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, valuationIdentityIdentity_4 hC.ratFunc_4 a0] at hP
    have oneMemPow := (P.valuationIdentityIff one_ne_zero).1 ((hC.placeCondition Ω F _ _).1 (s1 1 (by simp)) P)
    have powBoundInProof := (P.valuationIdentityIff h0).1 ((hC.placeCondition Ω F _ _).1 (s1 u (by simp)) P)
    have oneBound : natDegreeBound Ω {1, u} P = 0 ∨ P.valuationIdentity u = -natDegreeBound Ω {1, u} P := by
      obtain ⟨s, hs, -, h⟩ := (s2 P).2
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact Or.inl (by simpa [P.valuationIdentityIffExp hC.unfoldVAdd] using h)
      · exact Or.inr (Finset.mem_singleton.1 hs ▸ h)
    have mulBoundInProof_4 : ¬2 ≤ P.valuationIdentity (u - coeffEqSupport Ω c) := fun h => hn.2 ⟨P, h⟩
    rw [P.valuationIdentityIffExp hC.unfoldVAdd] at oneMemPow
    rcases lt_or_ge (P.valuationIdentity u) 0 with h | h
    · have : P.valuationIdentity (u - coeffEqSupport Ω c) = P.valuationIdentity u := by
        rcases eq_or_ne (algebraMap L Ω c) 0 with h' | h'
        · simp [coeffEqSupport, h']
        · rw [sub_eq_add_neg, P.valuationIdentityIdentity_9 hC h0 (by rwa [P.valuationIdentityIdentity_6 hC.unfoldVAdd, hC.ratFunc Ω F P _ h'])]
      omega
    · have := (P.valuationIdentityIff a0).1 (P.subEqAddNeg hC.unfoldVAdd hC.addValuationWithTop (Or.inr h) (P.algebraMapInProof_4 hC.ratFunc _))
      omega
  have e1 : evalLePow Ω (u - coeffEqSupport Ω c) + natDegreeBound Ω {1, u} = ∑ P ∈ (evalLePow Ω (u - coeffEqSupport Ω c) + natDegreeBound Ω {1, u}).support, Finsupp.single P 1 :=
    (Finsupp.sum_single _).symm.trans (Finset.sum_congr rfl fun P hP => by
      simp [valuationIdentityIdentity_4 hC.ratFunc_4 a0, key P hP])
  generalize (evalLePow Ω (u - coeffEqSupport Ω c) + natDegreeBound Ω {1, u}).support = Z at key e1
  refine ⟨Z, ⟨a0, ⟨w, e⟩, e1⟩, fun P hP => ⟨(key P hP).1, (key P hP).2, fun b => ?_⟩, ?_⟩
  · have oneMemPow := (s2 P).1
    rw [(key P hP).2, eq_comm, neg_eq_zero] at oneMemPow
    rw [(hL.cl _ (oneNeZeroInProof_2 u)).2, detLog, hi, oneMemPow]
    simpa [i₀, i₁, P.valuationEqOne hC, P.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (Or.inr (key P hP).1.ge)]
      using b.algebraMapLeOne_2 c
  rw [show aMemB Ω (fun s : ({1, u} : Finset F) => (s : F)) = natDegreeBound Ω {1, u} from rfl, e1, ToLinearMapSmulEqZModAddRightData.finsuppEqSum_21] at a2 a3
  obtain ⟨d1, d2⟩ := hL.add _ _ (isAlgClosedIsLocalRing K S) hN.1 (submoduleInProof_139 hT) fun V hV => by
    rw [addBound_14, hST V hV, subIdentity_14, div_mul_cancel₀ _ (valueNeZero_25 _ _)]
  have hvImpl := (Inter.InterCondition_2.aevalIff hm).le hm ⟨a1, rfl⟩ fun b => by
    rcases eq_or_ne (sInfValuationSubring (fun s : ({1, u} : Finset F) => (s : F)) 1 b.1 (u - coeffEqSupport Ω c)) 0 with h | h
    · rw [h, valueEqZero_57]
    · exact valueEqZero_15 ▸ negLeNegIffLogLeLogLe (pos_iff_ne_zero.2 h)
        (csInf_le (OrderBot.bddBelow _) (e ▸ ToLinearMapSmulEqZModAddRightData.pullMembership b (oneNeZeroInProof_2 u).evalIffFilter w))
  have d3 : (0 : ℝ) ≤ (natDegreeBound Ω S).asIdealEqP - (natDegreeBound Ω T).asIdealEqP := by
    have := hN.2
    rw [hL.deg N hN.1] at this
    rw [← (hL.cl S hS).1, d1, (hL.cl T hT).1, EqnLocallyOpensToBaseData.mLeAdd]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (genusImpl Ω F)]
  have mulLePow : ∀ P, affineHeightImpl L (fun s : S => (s : F)) t P =
      affineHeightImpl L (fun s : T => (s : F)) t P - eNNRealLeBall fun b => logLeNatAbs (l N P b) := fun P => by
    have z := hL.size _ hN.1 P
    have z' := hL.size _ (submoduleInProof_139 hT) P
    simp only [affineHeightImpl, ← (hL.cl S hS).2, ← (hL.cl T hT).2, d2]
    rw [← neg_add', add_comm, ← hm.vInProof.add _ _ z.2 z'.2]
    exact congrArg (fun φ => -eNNRealLeBall φ) (funext fun b => mulBoundInProof_5 (z.aIdentity b).ne' (z'.aIdentity b).ne')
  simp only [mulLePow, Finset.sum_sub_distrib] at a2
  have := mul_nonneg hvImpl d3
  rw [ProjectiveVarietiesCondition_3.inlIdentity_2 hB hST.natDegreeNeEval ProjectiveVarietiesCondition_3.rfl, inlIdentity_2, map_sub, LinearMap.sub_apply, mul_sub, isAlgClosedIsLocalRing, isAlgClosedIsLocalRing, isAlgClosedIsLocalRing, a2, a3]
  unfold arithmeticInProof_9 natDegreeBound at *
  linarith

end Arithmetic.Parshin.LatticeChernInequality
