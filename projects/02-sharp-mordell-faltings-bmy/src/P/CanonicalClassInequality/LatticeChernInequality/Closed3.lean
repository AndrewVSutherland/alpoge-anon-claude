import P.CanonicalClassInequality.LatticeChernInequality.MapIdMulLeft
import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem finsuppEqSum_23 {J : Type} [Fintype J] (α : J →₀ ℕ) (j : J) :
    ∑ i, ((α + Finsupp.single j 1 : J →₀ ℕ) i : ℝ) = ∑ i, (α i : ℝ) + 1 := by
  simp [Finset.sum_add_distrib, Finsupp.single_apply]

theorem closedInProof_16 : BaseLocalCondition := by
  intro _ hInter ihInProof_3 iSupConstZero_2 hNatural dualInProof_79 optionEquivLeftInProof_7 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy J _ ⟨j₀⟩ S₀ S R hW
  have := hx.closed
  obtain ⟨E, l, hL⟩ := iSupConstZero_2 L Ω K t x ht hx B hB F y hy
  choose w1Impl w2Impl q q1Impl q2Impl using hW
  have n0 := (w1Impl j₀).1
  obtain ⟨T, hT⟩ : ∃ T : J ⊕ J → Finset F, T = Sum.elim S R := ⟨_, rfl⟩
  have hW : ∀ j, SubringOrderExponentTestData Ω S₀ (T j) := by rintro (j | j) <;> simp [hT, w1Impl, w2Impl]
  have tNotMem : ∀ j, rootsInProof (T j) := fun j => (hW j).2.1
  obtain ⟨C, hClosureMembership⟩ := hNatural L Ω K t x ht hx B hB F y hy _ S₀ T hW
  have up : ∀ β a, SrcCompatAevalIffTgtData L t y B (aevalNeIdeal F (subMembership K S₀ T β)) (fun _ : Unit => subMembership K S₀ T β) a → ∀ γ,
      SrcCompatAevalIffTgtData L t y B (aevalNeIdeal F (subMembership K S₀ T (β + γ))) (fun _ : Unit => subMembership K S₀ T (β + γ)) (a + C * ∑ i, (γ i : ℝ)) := by
    intro β a h γ
    induction γ using finsuppAddSingle with
    | h0 => simpa using h
    | h γ j ih =>
      obtain ⟨ν, U, h1, h2, h3⟩ := ih
      obtain ⟨c, s, hs, k⟩ := hClosureMembership j
      rw [← add_assoc]
      obtain ⟨ν', U', a1, a2, a3, a4Impl⟩ := hInter L Ω t ht F ν U (LinearMap.mulLeft Ω s)
        (prodsImpl S₀ T (β + γ + Finsupp.single j 1)) h1.1
      have hI : ValuationBoundUltrafilterCarrier (aevalNeIdeal F (subMembership K S₀ T (β + γ + Finsupp.single j 1))) ν' U' := ⟨a1, fun b V hV ψ hψ hn => by
        obtain ⟨φ, m1, prodEqMul, e, maxLeMaxRightMap, rfl⟩ := a4Impl b ψ hψ hn
        refine (closedInProof_12 (Ω := Ω) _ V).2.1 _ ?_ _
          ((closedInProof_12 _).mprInProof hV maxLeMaxRightMap fun s hs => sMemSubMembership n0 tNotMem _ hV.over hs)
        have modelInProof : V.valuation (algebraMap F K φ) ≤ logHeightLeFinrank_2 (subMembership K S₀ T (β + γ)) V := h1.2 b V hV φ m1 prodEqMul
        have sizeInProof : V.valuation (algebraMap F K s) ≤ logHeightLeFinrank_2 (isAlgClosedIsLocalRing K (T j)) V := by
          rw [hs, map_sum]
          refine V.valuation.map_sum_le fun r _ => ?_
          rw [map_mul, map_mul, coeffEqSupport, ← IsScalarTower.algebraMap_apply]
          exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr (hV.over _))).trans (valuationBound_27 (tNotMem j) V r.2)
        change V.valuation (algebraMap F K (s * φ)) ≤ logHeightLeFinrank_2 _ V
        rw [subMembershipIdentity_3, addBound_14, map_mul, map_mul, mul_comm]
        exact mul_le_mul' modelInProof sizeInProof⟩
      simp only [Finset.univ_unique, Finset.sum_singleton] at h2 h3
      obtain ⟨k1Impl, k2Impl⟩ := k _ _ rfl ν ν' U U' h1 h2 hI a2 a3
      refine ⟨ν', U', hI, by simpa using k1Impl, ?_⟩
      rw [finsuppEqSum_23]
      simp only [Finset.univ_unique, Finset.sum_singleton]
      linarith
  obtain ⟨n, hn⟩ := (Set.finite_range fun j => ((q j).length : ℝ)).bddAbove
  have ex : ∀ α : J →₀ ℕ, ∃ (β γ : J ⊕ J →₀ ℕ) (z : List F), subMembership K S₀ T β = subMembership K S₀ S α ∧
      ∑ i, (γ i : ℝ) = ∑ i, (α i : ℝ) ∧ AlgebraMapCondition_6 Ω z ∧ (z.length : ℝ) ≤ n * ∑ i, (α i : ℝ) ∧
      ReadCondition L Ω (subMembership K S₀ T (β + γ)) (isAlgClosedIsLocalRing K S₀ + (0 + sumInProof_7 K z)) := fun α => by
    induction α using finsuppAddSingle with
    | h0 => exact ⟨0, 0, [], by simp [subMembership, mono], by simp, by simp [AlgebraMapCondition_6], by simp, fun V _ => by
        simp [subMembership, mono, sumEqZero_5]⟩
    | h α j ih =>
      obtain ⟨β, γ, z, e1, e2, e3Impl, e4, e5⟩ := ih
      refine ⟨β + Finsupp.single (.inl j) 1, γ + Finsupp.single (.inr j) 1, z ++ q j, ?_, ?_, fun u hu => ?_, ?_,
        fun V hV => ?_⟩
      · rw [subMembershipIdentity_3, subMembershipIdentity_3, e1, hT]; rfl
      · rw [finsuppEqSum_23, finsuppEqSum_23, e2]
      · exact (List.mem_append.mp hu).elim (e3Impl u) (q1Impl j u)
      · rw [finsuppEqSum_23, List.length_append]
        push_cast
        linarith [hn ⟨j, rfl⟩]
      · rw [← add_assoc, add_right_comm β, subMembershipIdentity_3, subMembershipIdentity_3, add_assoc, addBound_14, e5 V hV, sumIdentity_101, hT,
          Sum.elim_inl, Sum.elim_inr, ← q2Impl j V hV, ← addBound_14]
        congr 1; abel
  have hP : ElimInrCondition_2 L t y B (isAlgClosedIsLocalRing K S₀ + 0) := by simpa [subMembership, mono] using subMembership_16 ihInProof_3 hL hW (.inl j₀) 0
  obtain ⟨C', hC'⟩ := optionEquivLeftInProof_7 L Ω K t x ht hx B hB F y hy _ y hP (memSingletonAlgebraMapApply hx hy)
  refine ⟨max (C + n) (C' - inlIdentity_2 Ω y B (isAlgClosedIsLocalRing K S₀) (isAlgClosedIsLocalRing K S₀) / 2), fun α ν U hI hr => ?_⟩
  obtain ⟨β, γ, z, e1, e2, e3Impl, e4, e5⟩ := ex α
  obtain ⟨ν₁, U₁, h1, h2, h3⟩ := up β (inlIdentity_2 Ω y B (subMembership K S₀ S α) (subMembership K S₀ S α) / 2 - integralIdentity_2 ν U)
    ⟨ν, U, e1 ▸ hI, by simpa [e1] using hr, by simp [e1]⟩ γ
  obtain ⟨ν₂, U₂, k1Impl, k2Impl, k3⟩ := dualInProof_79 L Ω K t x ht hx B hB F y hy F Unit _ _ (addGtN (isAlgClosedIsLocalRing K S₀)) z 0 _ trivial e3Impl
    (fun _ => hP) ⟨ν₁, U₁, h1.statement_eq_proof_type e5, by simpa only [e5.natDegreeNeEval.rangeInclusion hB] using h2, by
      simpa only [e5.natDegreeNeEval.inlIdentity_2 hB e5.natDegreeNeEval] using h3⟩
  have k4 := hC' 0 ν₂ U₂ (by simpa using k1Impl) (by simpa using k2Impl)
  simp only [Finset.univ_unique, Finset.sum_singleton, add_zero, e2, Nat.cast_zero, zero_mul, zero_add] at k3 k4
  have s0 : 0 ≤ ∑ i, (α i : ℝ) := by positivity
  nlinarith [le_max_right (C + n) (C' - inlIdentity_2 Ω y B (isAlgClosedIsLocalRing K S₀) (isAlgClosedIsLocalRing K S₀) / 2),
    mul_le_mul_of_nonneg_right (le_max_left (C + n) (C' - inlIdentity_2 Ω y B (isAlgClosedIsLocalRing K S₀) (isAlgClosedIsLocalRing K S₀) / 2)) s0]

end Arithmetic.Parshin.LatticeChernInequality
