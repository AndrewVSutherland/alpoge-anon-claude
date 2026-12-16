import P.CanonicalClassInequality.NodalReduction.ScaleFrame
import P.CanonicalClassInequality.NodalReduction.UnderRingsCentreRedData

noncomputable section

namespace Arithmetic.Parshin.NodalReduction

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

namespace submoduleMembershipTop

variable {L : Type} [Field L] {S : FintFieldAlgRedData L}

def mvPolynomialEqAeval (β : S.endInProof) (i : S.ι) : EqnLocallyOpensToBaseData L (S.K i) :=
  EqnLocallyOpensToBaseData.wittVector_11 fun P => if (⟨i, P⟩ : S.endInProof) = β then 1 else 0

theorem singleIdentity_31 (β : S.endInProof) (i : S.ι) (P : PlaceImpl L (S.K i)) :
    mvPolynomialEqAeval β i P = if (⟨i, P⟩ : S.endInProof) = β then 1 else 0 := by
  unfold mvPolynomialEqAeval
  rw [EqnLocallyOpensToBaseData.wittVectorIdentity_3]
  refine Set.Subsingleton.finite ?_
  intro P hP Q hQ
  have hP' : (⟨i, P⟩ : S.endInProof) = β := by
    by_contra h
    exact hP (if_neg h)
  have hQ' : (⟨i, Q⟩ : S.endInProof) = β := by
    by_contra h
    exact hQ (if_neg h)
  exact eq_of_heq (Sigma.mk.inj (hP'.trans hQ'.symm)).2

theorem oneIdentity_344 (β : S.endInProof) : mvPolynomialEqAeval β β.1 β.2 = 1 := by
  rw [singleIdentity_31]
  exact if_pos rfl

theorem valueNonneg_441 (β : S.endInProof) (i : S.ι) : 0 ≤ mvPolynomialEqAeval β i := by
  intro P
  rw [singleIdentity_31]
  split_ifs <;> simp

theorem oneBound_387 (β : S.endInProof) (i : S.ι) : (mvPolynomialEqAeval β i).asIdealEqP ≤ 1 := by
  obtain ⟨j, Q⟩ := β
  by_cases h : i = j
  · subst h
    have e : mvPolynomialEqAeval ⟨i, Q⟩ i = Finsupp.single Q 1 := by
      ext P
      rw [singleIdentity_31, Finsupp.single_apply]
      by_cases hP : P = Q
      · subst hP
        simp
      · have h1 : ¬((⟨i, P⟩ : S.endInProof) = ⟨i, Q⟩) :=
          fun h' => hP (eq_of_heq (Sigma.mk.inj h').2)
        have h2 : ¬(Q = P) := fun h' => hP h'.symm
        rw [if_neg h1, if_neg h2]
    rw [e, EqnLocallyOpensToBaseData.asIdealEqP, Finsupp.sum_single_index rfl]
  · have e : mvPolynomialEqAeval ⟨j, Q⟩ i = 0 := by
      ext P
      have h1 : ¬((⟨i, P⟩ : S.endInProof) = ⟨j, Q⟩) := fun h' => h (congrArg Sigma.fst h')
      rw [singleIdentity_31, if_neg h1]
      rfl
    rw [e, EqnLocallyOpensToBaseData.asIdealEqP, Finsupp.sum_zero_index]
    norm_num

theorem valueNonneg_277 (i : S.ι) (P : PlaceImpl L (S.K i)) : 0 ≤ S.wittVectorRangeBound i P := by
  unfold FintFieldAlgRedData.wittVectorRangeBound
  by_cases h : (Function.support fun P : PlaceImpl L (S.K i) =>
      (if (⟨i, P⟩ : S.endInProof) ∈ S.rangeBound then (1 : ℤ) else 0)).Finite
  · rw [EqnLocallyOpensToBaseData.wittVectorIdentity_3 _ h]
    split_ifs <;> simp
  · unfold EqnLocallyOpensToBaseData.wittVector_11
    rw [dif_neg h]
    simp

theorem oneIdentity_473 {β : S.endInProof} (hβ : β ∈ S.rangeBound) : S.wittVectorRangeBound β.1 β.2 = 1 := by
  unfold FintFieldAlgRedData.wittVectorRangeBound
  rw [EqnLocallyOpensToBaseData.wittVectorIdentity_3]
  · exact if_pos hβ
  · refine (Set.Finite.preimage sigma_mk_injective.injOn S.rangeBound.finite_toSet).subset ?_
    intro Q hQ
    by_contra h
    exact hQ (if_neg h)

end submoduleMembershipTop

theorem submoduleMembershipTop : ArithmeticCondition_289 := by
  intro k hR hO hJImpl L Ω F _ _ _ _ _ _ t hB X b S M hM G hG β
  have hC : CardInjectiveSupportMonomialPrimes := k.aevalEqAlgebraMap
  have hMod : IdealMvPolynomialCutMoveData X b.1 M := k.submoduleMembership_2 hB X hM
  have hV := hM.toValuationAlgebraMapInjRedData
  have hAevalEqBy_2 := hG.ne β
  have hMapRingHomIdentity := hG.ne (S.topInProof β)
  have hTopEqBy_19 : G β / G (S.topInProof β) ∈ M.idealMvPowerSeries (S.topInProof β) := by
    have h := hG.topInProof (S.topInProof β)
    rwa [S.hTopIdentity] at h
  have hA : ∀ c ∈ M.idealMvPowerSeries β, ∀ γ : S.endInProof,
      (if γ = β ∨ γ = S.topInProof β then c * G β else 0) / G γ ∈ M.idealMvPowerSeries γ ∧
      (if S.topInProof γ = β ∨ S.topInProof γ = S.topInProof β then c * G β else 0) =
        (if γ = β ∨ γ = S.topInProof β then c * G β else 0) := by
    intro c hc γ
    have hsym : (S.topInProof γ = β ∨ S.topInProof γ = S.topInProof β) ↔ (γ = β ∨ γ = S.topInProof β) := by
      constructor
      · rintro (h | h)
        · right
          rw [← h, S.hTopIdentity]
        · left
          exact S.injectiveTop h
      · rintro (h | h)
        · right
          rw [h]
        · left
          rw [h, S.hTopIdentity]
    by_cases h : γ = β ∨ γ = S.topInProof β
    · rw [if_pos h, if_pos (hsym.mpr h)]
      refine ⟨?_, rfl⟩
      rcases h with rfl | rfl
      · rw [mul_div_assoc, div_self hAevalEqBy_2, mul_one]
        exact hc
      · rw [mul_div_assoc]
        exact (M.ring hC (S.topInProof β)).mul_mem
          (show c ∈ M.idealMvPowerSeries (S.topInProof β) by rw [M.topIdentity_4]; exact hc) hTopEqBy_19
    · rw [if_neg h, if_neg (mt hsym.mp h), zero_div]
      exact ⟨(M.ring hC γ).zero_mem, rfl⟩
  constructor
  · intro hd
    obtain ⟨φ, hφ, hRightNeZeroOfMulDistinct_4⟩ := hJImpl L Ω F t hB X b S M hM G (submoduleMembershipTop.mvPolynomialEqAeval β)
      (fun γ => if γ = β ∨ γ = S.topInProof β then 1 * G β else 0) hG
      (fun i => ⟨submoduleMembershipTop.valueNonneg_441 β i, by
        have h1 := submoduleMembershipTop.oneBound_387 β i
        have h2 := hd i
        omega⟩)
      (hA 1 ((M.ring hC β).one_mem))
    refine ⟨φ, hφ, ?_⟩
    have h1 := hRightNeZeroOfMulDistinct_4 β
    simp only [true_or, if_true, one_mul] at h1
    rw [sub_div, div_self hAevalEqBy_2] at h1
    have hi : (1 : ℤ) ≤ submoduleMembershipTop.mvPolynomialEqAeval β β.1 β.2 + S.wittVectorRangeBound β.1 β.2 := by
      have := submoduleMembershipTop.valueNonneg_277 β.1 β.2
      rw [submoduleMembershipTop.oneIdentity_344]
      omega
    show β.2.val (M.red β.1 (φ / G β)) = 1
    apply β.2.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2
    rw [map_one, ← hV.redEqOne β.1, ← hV.redIdentity (hφ β).2.1 (by simp)]
    exact β.2.leTransInProof hi h1
  · intro hd
    have hparImpl := hM.par β
    obtain ⟨φ, hφ, hRightNeZeroOfMulDistinct_4⟩ := hJImpl L Ω F t hB X b S M hM G
      (fun i => submoduleMembershipTop.mvPolynomialEqAeval β i + submoduleMembershipTop.mvPolynomialEqAeval (S.topInProof β) i)
      (fun γ => if γ = β ∨ γ = S.topInProof β then M.par β * G β else 0) hG
      (fun i => ⟨add_nonneg (submoduleMembershipTop.valueNonneg_441 β i) (submoduleMembershipTop.valueNonneg_441 _ i), by
        have h1 := submoduleMembershipTop.oneBound_387 β i
        have h2 := submoduleMembershipTop.oneBound_387 (S.topInProof β) i
        have h3 := hd i
        show S.d i + (submoduleMembershipTop.mvPolynomialEqAeval β i + submoduleMembershipTop.mvPolynomialEqAeval (S.topInProof β) i).asIdealEqP < arithmeticInProof_19 M G i
        rw [EqnLocallyOpensToBaseData.mLeAdd]
        omega⟩)
      (hA _ hparImpl.1)
    refine ⟨φ, hφ, ?_, ?_⟩
    · have h1 := hRightNeZeroOfMulDistinct_4 β
      simp only [true_or, if_true, Finsupp.coe_add, Pi.add_apply] at h1
      have hi : (2 : ℤ) ≤
          submoduleMembershipTop.mvPolynomialEqAeval β β.1 β.2 + submoduleMembershipTop.mvPolynomialEqAeval (S.topInProof β) β.1 β.2 + S.wittVectorRangeBound β.1 β.2 := by
        have e1 := submoduleMembershipTop.oneIdentity_344 β
        have e2 := submoduleMembershipTop.valueNonneg_441 (S.topInProof β) β.1 β.2
        have e3Impl := submoduleMembershipTop.valueNonneg_277 β.1 β.2
        by_cases hn : β ∈ S.rangeBound
        · have e4 := submoduleMembershipTop.oneIdentity_473 hn
          simp only [Finsupp.coe_zero, Pi.zero_apply] at e2
          omega
        · have ho : S.topInProof β = β := S.rangeBoundIffTop.mp hn
          rw [ho, e1]
          omega
      rw [sub_div, mul_div_assoc, div_self hAevalEqBy_2, mul_one,
        hV.redIdentity (hφ β).2.1 hparImpl.1.2.1] at h1
      have hr2Impl := β.2.leTransInProof hi h1
      have hp1 : β.2.oneLeFinrank 1 (M.red β.1 (M.par β)) := Or.inr hparImpl.2.1.ge
      have hs1 : β.2.oneLeFinrank 1 (M.red β.1 (φ / G β)) := by
        have h := hC.addValuationWithTop _ _ β.2 1 _ _ (β.2.leTransInProof (by norm_num) hr2Impl) hp1
        rwa [sub_add_cancel] at h
      have hp0 : M.red β.1 (M.par β) ≠ 0 := by
        intro h
        have h' := hparImpl.2.1
        rw [h, PlaceImpl.valuationEqWithZero] at h'
        norm_num at h'
      by_contra hNeInProof
      have hs2Impl : β.2.oneLeFinrank 2 (M.red β.1 (φ / G β)) := by
        rcases hs1 with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      have h := β.2.subEqAddNeg hC.unfoldVAdd hC.addValuationWithTop hs2Impl hr2Impl
      rw [sub_sub_cancel] at h
      rcases h with h | h
      · exact hp0 h
      · have h' := hparImpl.2.1
        omega
    · intro hn
      obtain ⟨c, hc0, hcb, hcmImpl⟩ := hparImpl.2.2 hn
      have hpo := hM.par (S.topInProof β)
      have hvo : M.v (S.topInProof β).1 (M.par (S.topInProof β)) = 1 := by
        have hle := hpo.1.2.1
        rcases hle.lt_or_eq with h | h
        · exfalso
          have h0 := (hV.polynomialIdentityEqZero _ _ hle).mpr h
          have h' := hpo.2.1
          rw [h0, PlaceImpl.valuationEqWithZero] at h'
          norm_num at h'
        · exact h
      have hvp : M.v (S.topInProof β).1 (M.par β) < 1 := by
        have h := congrArg (M.v (S.topInProof β).1) hcmImpl
        rw [Valuation.map_mul, hvo, mul_one, hV.ext] at h
        rw [h]
        exact hcb
      have h2 := hRightNeZeroOfMulDistinct_4 (S.topInProof β)
      simp only [or_true, if_true, Finsupp.coe_add, Pi.add_apply] at h2
      have hi : (2 : ℤ) ≤ submoduleMembershipTop.mvPolynomialEqAeval β (S.topInProof β).1 (S.topInProof β).2 +
          submoduleMembershipTop.mvPolynomialEqAeval (S.topInProof β) (S.topInProof β).1 (S.topInProof β).2 + S.wittVectorRangeBound (S.topInProof β).1 (S.topInProof β).2 := by
        have e1 := submoduleMembershipTop.oneIdentity_344 (S.topInProof β)
        have e2 := submoduleMembershipTop.valueNonneg_441 β (S.topInProof β).1 (S.topInProof β).2
        have e4 := submoduleMembershipTop.oneIdentity_473 (S.topMemRangeBound.mpr hn)
        simp only [Finsupp.coe_zero, Pi.zero_apply] at e2
        omega
      have hq : M.v (S.topInProof β).1 ((φ - M.par β * G β) / G (S.topInProof β)) ≤ 1 := by
        rw [sub_div, mul_div_assoc]
        exact hV.subLeOne (hφ (S.topInProof β)).2.1 (hV.mulLeOne hparImpl.1.2.2 hTopEqBy_19.2.1)
      have hu : M.v (S.topInProof β).1 (G (S.topInProof β) / G β) ≤ 1 := (hG.topInProof β).2.2
      have hUMemO : G (S.topInProof β) / G β ∈ M.idealMvPowerSeries (S.topInProof β) := by
        rw [M.topIdentity_4]
        exact hG.topInProof β
      have heq : φ / G β =
          M.par β + (φ - M.par β * G β) / G (S.topInProof β) * (G (S.topInProof β) / G β) := by
        field_simp
        ring
      rw [heq, hV.polynomialIdentityIdentity_2 _ _ _ hparImpl.1.2.2 (hV.mulLeOne hq hu), hV.polynomialIdentityIdentity _ _ _ hq hu,
        (hV.polynomialIdentityEqZero _ _ hvp.le).mpr hvp, zero_add]
      have h := (S.topInProof β).2.algebraMapInProof_3 hC.unfoldVAdd ((S.topInProof β).2.leTransInProof hi h2)
        (hMod.value (S.topInProof β) _ hUMemO).1
      rwa [add_zero] at h

end Arithmetic.Parshin.NodalReduction
