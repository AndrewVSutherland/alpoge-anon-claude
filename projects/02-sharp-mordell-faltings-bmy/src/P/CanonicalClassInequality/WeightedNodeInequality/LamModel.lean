import P.CanonicalClassInequality.WeightedNodeInequality.PreImp

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

open LamFramesCondition (idealIdentity_3)

private theorem vanishingIdealIff {F : Type} [Field F] {x y q ε σ l g : F} (hε : ε = 1 ∨ ε = -1) (hx : x ≠ 0) (hy : y ≠ 0) (hq : q ≠ 0)
    (e : q = x + ε * y) : σ * (l + g / (x * y)) + σ * ε * -g / (y * (y + ε * x)) * 1 = σ * l + σ * ε * g / (x * q) * 1 := by
  rw [show y + ε * x = ε * q by rcases hε with rfl | rfl <;> rw [e] <;> ring]
  rcases hε with rfl | rfl <;> field_simp <;> rw [e] <;> ring

theorem lamModel_4 : LiftConeConditionCondition := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam G k hF hR
  have hM := hP.model.pre
  have hC := o.k.aevalEqAlgebraMap
  have integerInProof_3 := (o.prodEqZero.integerInProof_3 L Ω F t hB E.X b S M hM).1
  have g0Impl : ∀ β, M.gen E.X β ≠ 0 := fun β => by simpa using integerInProof_3.1.ne β
  have x0 := SubmoduleLiftCondition.matrixLogNeZero (P := P) hM
  obtain ⟨J, j1Impl, j2Impl⟩ := SubmoduleLiftCondition.evalEqZero (P := P) o hB hM (fun β => G β / M.gen E.X β) k fun ε hε => by
    obtain ⟨g1, g2⟩ := hR.2.2 ε hε (idealIdentity_3 M P ε) fun _ => rfl
    obtain ⟨m1, -, prodEqMul⟩ := ((o.prodEqZero.mul L Ω F t hB E.X b S M hM).2 _ g1).2.1 _ integerInProof_3.1
    rw [show (fun β => G β / M.gen E.X β * idealIdentity_3 M P ε β ^ k β) =
      (fun β => G β * idealIdentity_3 M P ε β ^ k β) * (M.gen E.X)⁻¹ from funext fun β => by simp [div_eq_mul_inv, mul_right_comm]]
    refine ⟨m1, fun i => ?_⟩
    have := (o.twist L Ω F t hB hg E.X b S M hP.model P hP).1 i
    have := (prodEqMul i).2.1
    have := (integerInProof_3.2.2 i).1
    have := g2 i
    omega
  have key : ∀ σ ∈ J, ∃ W : Fin ρ → F, ∀ β V, ContainsNodeRingAndRatio M P β V → (W, σ) - σ • (lam β, 1) ∈ aevalIdentity_2 V (G β * matrixLog M P β ^ k β)
      (insert ((matrixLog M P β ^ 2)⁻¹ • up F (natDegreeNeEval_2 P io (1 : Fin ρ → Ω) β)) (analyticAtIdentity F (1 : Fin ρ → Ω))) := fun σ hσ => by
    obtain ⟨ε, hε, hs⟩ := j1Impl σ hσ
    have subIffIdeal := SubmoduleLiftCondition.idealIdentityEqOne_2 hM hP.sub hε
    have q0 : ∀ β, idealIdentity_3 M P ε β ≠ 0 := fun β h => by simpa [h] using subIffIdeal β
    have ite : ∀ β j, algebraMap Ω F (natDegreeNeEval_2 P io 1 β j) = if (β ∈ P ∨ S.topInProof β ∈ P) ∧ j = io β then 1 else 0 := fun β j => by
      by_cases h : β ∈ P ∨ S.topInProof β ∈ P <;> by_cases h' : j = io β <;> simp [natDegreeNeEval_2, h, h']
    choose W hW using fun j => SubmoduleLiftCondition.matrixLogMemV o hB hM hP.sub hR hε (fun β => σ * lam β j +
      σ * ε * M.gen E.X β / (matrixLog M P β * idealIdentity_3 M P ε β) * algebraMap Ω F (natDegreeNeEval_2 P io 1 β j)) (σ * f j) (fun β => by
        rw [hF.jumpImpl, ite, ite, hA.topInProof]
        simp only [RangeBoundTopCondition.topIff_3]
        split_ifs with h
        · have a1 := x0 β
          have a2 := x0 (S.topInProof β)
          have a3 := q0 β
          rw [(o.k.loc.parInProof L Ω F t hB E.X b S M hM β (RangeBoundTopCondition.rangeBoundMembership_2 hP.sub h.1)).1]
          simp only [matrixLog, idealIdentity_3, S.hTopIdentity, h.1, h.1.symm, if_true] at a1 a2 a3 ⊢
          exact vanishingIdealIff hε a1 a2 a3 rfl
        · simp) (fun β => by
        have a1 := (hs β).2.1
        have a2 := g0Impl β
        have a3 := hR.1.ne β
        have a4Impl := q0 β
        have e : σ * lam β j + σ * ε * M.gen E.X β / (matrixLog M P β * idealIdentity_3 M P ε β) * algebraMap Ω F (natDegreeNeEval_2 P io 1 β j) -
            σ * f j = G β * (idealIdentity_3 M P ε β ^ k β * (σ / (G β / M.gen E.X β * idealIdentity_3 M P ε β ^ k β) *
              ((lam β j - f j) / M.gen E.X β + ε / (matrixLog M P β * idealIdentity_3 M P ε β) * algebraMap Ω F (natDegreeNeEval_2 P io 1 β j)))) := by
          field_simp
          ring
        rw [e, map_mul, map_mul, map_mul, map_pow, subIffIdeal, one_pow, one_mul]
        refine mul_le_of_le_one_right' (mul_le_one' a1 ((M.v _).map_add_le (hF.isOpenMemTarget β j) ?_))
        rw [ite]
        split_ifs <;> simp [subIffIdeal, SubmoduleLiftCondition.matrixLogEqOne hM, RangeBoundTopCondition.valuationEqOne_27 _ hε])
      (((S.rangeBound.finite_toSet.biUnion fun β _ => SubmoduleLiftCondition.rangeMemNonunits o.k (σ * lam β j + σ * ε * M.gen E.X β /
        (matrixLog M P β * idealIdentity_3 M P ε β) * algebraMap Ω F (natDegreeNeEval_2 P io 1 β j))).union ((SubmoduleLiftCondition.rangeMemNonunits o.k σ).union
        ((SubmoduleLiftCondition.rangeMemNonunits o.k (E.h j)).union E.X.K.hasFiniteSupport))).subset fun x hx => by
        by_cases hn : M.sp x ∈ S.rangeBound
        · exact .inl (Set.mem_biUnion hn hx)
        by_contra c
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Function.mem_support, ← hC.placeCondition_2 Ω F] at c hx
        have a1 := (hC.placeCondition_2 Ω F x _).2 (hF.reg _ x (.inl rfl) j)
        have a2 := (hC.placeCondition_2 Ω F x _).2 (.inr (((o.k.loc.rangeEqTop L Ω F t hB E.X b S M hM _).1 x (.inl rfl)).trans c.2.2.2).ge)
        have a3 : E.prodMemF x.R j ∈ x.R := by
          unfold Ext.prodMemF
          split_ifs
          exacts [x.R.zero_mem, c.2.2.1]
        have a4Impl := sub_mem a3 (mul_mem a1 a2)
        rw [div_mul_cancel₀ _ (g0Impl _), sub_sub_cancel] at a4Impl
        rw [ite, if_neg fun h => hn (RangeBoundTopCondition.rangeBoundMembership_2 hP.sub h.1), mul_zero, add_zero] at hx
        exact hx (mul_mem c.2.1 a4Impl))
    refine ⟨W, fun β V hV => ?_⟩
    have a0 := mul_ne_zero (hR.1.ne β) (pow_ne_zero (k β) (x0 β))
    have m1 := Submodule.sum_mem (aevalIdentity_2 V (G β * matrixLog M P β ^ k β) (insert ((matrixLog M P β ^ 2)⁻¹ • up F (natDegreeNeEval_2 P io (1 : Fin ρ → Ω) β))
      (analyticAtIdentity F (1 : Fin ρ → Ω)))) (t := Finset.univ) fun j _ => aevalIdentityMembership_2 a0 (hW j β V hV) (.inr ⟨j, rfl⟩)
    have prodEqMul : σ * ε * M.gen E.X β / (matrixLog M P β * idealIdentity_3 M P ε β) * matrixLog M P β ^ 2 / (G β * matrixLog M P β ^ k β) ∈ V := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (hR.2.1 β)
      have := mul_mem (mul_mem (hV.1 _ (hs β)) (hV.1 _ (RangeBoundTopCondition.placeOneMemMem M β hε))) (pow_mem (SubmoduleLiftCondition.idealIdentityMemV hM hε hV) n)
      have a1 := x0 β
      have a2 := g0Impl β
      have a3 := hR.1.ne β
      have a4Impl := q0 β
      convert this using 1
      simp only [hn, div_pow]
      field_simp
      ring
    convert add_mem m1 (aevalIdentityMembership_2 a0 prodEqMul (Set.mem_insert _ _)) using 1
    rw [smul_smul, mul_inv_cancel_right₀ (pow_ne_zero _ (x0 β))]
    ext j
    · simp [up, Prod.fst_sum, Finset.sum_apply, Pi.single_apply, apply_ite (algebraMap Ω F)]
      ring
    · simp [up, Prod.snd_sum]
  choose! W hW using key
  refine ⟨J.image fun σ => (W σ, σ), fun β V hV => ⟨?_, fun g hg => ?_⟩⟩
  · rw [Finset.sup_image, ← div_mul_eq_mul_div, ← j2Impl β V hV]
    rfl
  · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hg
    exact hW σ hσ β V hV

end Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData
