import P.EffectiveAbelianVarieties.LangSilvermanBound.LogIdentity
import P.EffectiveAbelianVarieties.LangSilvermanBound.NumberFieldDimCondition
import P.EffectiveAbelianVarieties.LangSilvermanBound.LeSupMemRangeSuccIffNe

namespace ExplicitAbelianVarieties

open BotLtDvdMulTheory NumberField Module AlgebraicNumberSetting ThetaConstants ThetaConstants.repEqZero subgroupInProof_3

theorem factorialRange_11 (h : Arithmetic.AbelianHeights.MatrixSiegelCondition_4) : NumberFieldDimCondition_9 := fun g ε hε => by
  obtain ⟨M, hM, h8Impl, C, hC⟩ := numberFieldLeLog h g hε
  obtain ⟨Φ, hΦ⟩ := logIdentity_86
  refine ⟨M, hM, h8Impl, fun d m hm => ⟨factorialInProof_4 (g + M + d + m), (g + ε) * Φ (factorialInProof_4 (g + M + d + m)) +
    ((Finset.range (factorialInProof_4 (g + M + d + m) + 1)).sup C : ℕ), ?_⟩⟩
  rintro K _ A S σ U t u Ω N hK rfl good x mvPowerSeriesPderiv hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ := inlInrDet (A := comapIffValuation A) (g := GaloisIsCommMonObjOfIsProperOfTheory.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ mvPowerSeriesPderiv hN hm ker exp
  obtain ⟨L, _, y, e, deg, le, existsMvPolynomialTotalDegree⟩ := liftNumberField_2 (n := GaloisIsCommMonObjOfIsProperOfTheory.dim A + M + d + m)
    (hK.trans (by omega)) (by omega) hM (by omega) h8Impl good (b.detNeAlgebraMap hm q) (by omega) hm (by omega) fun _ => b.natDegreeEqQ hm q
  refine ⟨L, inferInstance, y, e, deg, ?_⟩
  rw [← mul_div_assoc, ← add_assoc, ← mul_add]
  refine (div_le_div_of_nonneg_right (hC L y) (Nat.cast_nonneg _)).trans ?_
  rw [add_div, mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (hΦ K L _ S le deg existsMvPolynomialTotalDegree) (by positivity))
    ((div_le_self (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)).trans
      (Nat.cast_le.2 (Finset.le_sup (Finset.mem_range_succ_iff.2 deg))))

end ExplicitAbelianVarieties
