import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

theorem hcuspSkel : InterConditionCondition_2 := by
  intro cl hm hJImpl L _ S n m t hsum
  obtain ⟨hRangeNotMem, hcusp, hgen, -, -, hsecImpl, -⟩ := hm.skel L S
  let E : ∀ v, EqnLocallyOpensToBaseData L (S.K v) := fun v => n • (S.X v).K + (n - 1) • S.wittVectorRangeBound v
  let T : ∀ v, Finset (PlaceImpl L (S.K v)) := fun v =>
    (S.topIdentity.filter fun β => β.1 = v).preimage (fun P : PlaceImpl L (S.K v) => (⟨v, P⟩ : S.endInProof))
      (fun a _ b _ h => by simpa using h)
  have hT : ∀ v P, P ∈ T v ↔ (⟨v, P⟩ : S.endInProof) ∈ S.topIdentity := by
    intro v P
    exact ⟨fun h => (Finset.mem_filter.1 (Finset.mem_preimage.1 h)).1,
      fun h => Finset.mem_preimage.2 (Finset.mem_filter.2 ⟨h, rfl⟩)⟩
  have hExpEqBy_33 : ∀ v P, P ∈ T v → (⟨v, P⟩ : S.endInProof) ∈ S.rangeBound := fun v P h =>
    (Finset.mem_filter.1 ((hT v P).1 h)).1
  have hE : ∀ v (P : PlaceImpl L (S.K v)), (⟨v, P⟩ : S.endInProof) ∈ S.rangeBound → E v P + 1 = n * ((S.X v).K P + 1) := by
    intro v P hP
    simp only [E, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hcusp, if_pos hP]
    ring
  have hValuationIdentityEqAdd_2 : ∀ β : S.endInProof, β ∈ S.rangeBound → β.2.valuationIdentity (S.gen β ^ n) = n * ((S.X β.1).K β.2 + 1) := by
    intro β hβ
    rw [β.2.valuationIdentityIdentity cl.unfoldVAdd (hgen β).1, (hgen β).2, hcusp, if_pos hβ]
  have hJvImpl : ∀ v, 0 < S.d v → ∃ f ∈ pImpl L (E v), ∀ P ∈ T v, ∀ N ∈ Finset.Icc 1 (m ⟨v, P⟩),
      P.aevalEqZero_4 P.aevalIff_4 N (f * S.gen ⟨v, P⟩ ^ n) = t ⟨v, P⟩ N := by
    intro v hvImpl
    refine hJImpl L (S.K v) (S.X v) (E v) (T v) (fun P => m ⟨v, P⟩) (fun P => S.gen ⟨v, P⟩ ^ n)
      (fun P N => t ⟨v, P⟩ N) ?_ ?_
    · intro P hP
      have elimNode := hExpEqBy_33 v P hP
      refine ⟨zpow_ne_zero _ (hgen ⟨v, P⟩).1, ?_⟩
      show P.valuationIdentity (S.gen ⟨v, P⟩ ^ n) = E v P + 1
      rw [hValuationIdentityEqAdd_2 ⟨v, P⟩ elimNode, hE v P elimNode]
    · have hdegImpl : (E v).asIdealEqP = 2 * (genusImpl L (S.K v) : ℤ) - 2 + (n - 1) * S.d v := by
        have hd : S.d v = ((S.X v).K + S.wittVectorRangeBound v).asIdealEqP := rfl
        rw [mLeAdd, cl.ratFunc_7] at hd
        show (n • (S.X v).K + (n - 1) • S.wittVectorRangeBound v).asIdealEqP = _
        rw [mLeAdd, mulIdentity_59, mulIdentity_59, cl.ratFunc_7, hd]
        ring
      have hs : ∑ P ∈ T v, (m ⟨v, P⟩ : ℤ) = ∑ β ∈ S.topIdentity with β.1 = v, (m β : ℤ) := by
        refine Finset.sum_preimage (fun P : PlaceImpl L (S.K v) => (⟨v, P⟩ : S.endInProof)) _ _ (fun β => (m β : ℤ)) fun β hβ hr => absurd ?_ hr
        obtain ⟨w, P⟩ := β
        have hw : w = v := (Finset.mem_filter.1 hβ).2
        subst hw
        exact ⟨P, rfl⟩
      have key : 2 * (genusImpl L (S.K v) : ℤ) - 2 < (E v).asIdealEqP - ∑ P ∈ T v, (m ⟨v, P⟩ : ℤ) := by
        rw [hdegImpl, hs]
        linarith [hsum v hvImpl]
      exact_mod_cast key
  choose f hByIdentity_54 hfc using hJvImpl
  let y : ∀ i, S.K i := fun v => if h : 0 < S.d v then f v h else 0
  have hDetDistinct : ∀ β ∈ S.rangeBound, β.2.val (y β.1 * S.gen β ^ n) = 0 := by
    intro β hβ
    apply β.2.aevalEqC cl.unfoldVAdd cl.addValuationWithTop cl.ratFunc cl.ratFunc_2
    rw [map_zero, sub_zero]
    by_cases h : 0 < S.d β.1
    · have hy : y β.1 = f β.1 h := dif_pos h
      rw [hy]
      have hf := hByIdentity_54 β.1 h
      rw [cl.placeCondition] at hf
      have hg : β.2.oneLeFinrank (n * ((S.X β.1).K β.2 + 1)) (S.gen β ^ n) := Or.inr (hValuationIdentityEqAdd_2 β hβ).ge
      have h1 := β.2.algebraMapInProof_3 cl.unfoldVAdd (hf β.2) hg
      refine β.2.leTransInProof (le_of_eq ?_) h1
      have := hE β.1 β.2 hβ
      linarith
    · have hy : y β.1 = 0 := dif_neg h
      rw [hy, zero_mul]
      exact β.2.inlInProof_5 1
  refine ⟨y, (hsecImpl n 0 y (fun β _ => by simp)).2 ⟨fun v => ?_, fun β hβ => ?_⟩, fun β hβ N hN => ?_⟩
  · by_cases h : 0 < S.d v
    · have hy : y v = f v h := dif_pos h
      rw [hy]
      have hle : E v ≤ n • (S.X v).K + (n • S.wittVectorRangeBound v + (0 : ∀ i, EqnLocallyOpensToBaseData L (S.K i)) v) := fun P => by
        simp only [E, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hcusp, Pi.zero_apply,
          add_zero]
        split_ifs <;> linarith
      exact withZeroExpLeExpLe cl.placeCondition hle (hByIdentity_54 v h)
    · have hy : y v = 0 := dif_neg h
      rw [hy]
      exact Submodule.zero_mem _
  · rw [hDetDistinct β hβ, hDetDistinct (S.topInProof β) (S.topMemRangeBound.2 hβ), mul_zero]
  · obtain ⟨v, P⟩ := β
    have hvImpl : 0 < S.d v := (Finset.mem_filter.1 hβ).2
    have hPdimT : P ∈ T v := (hT v P).2 hβ
    have hy : y v = f v hvImpl := dif_pos hvImpl
    show P.aevalEqZero_4 P.aevalIff_4 N (y v * S.gen ⟨v, P⟩ ^ n) = t ⟨v, P⟩ N
    rw [hy]
    exact hfc v hvImpl P hPdimT N hN

end Arithmetic.FunctionFieldCurves.SlopeInequality
