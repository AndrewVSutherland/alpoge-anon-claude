import P.ArithmeticMiyaokaYau.BranchFrames.AuxNatCast
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

theorem evalIdentityMatrixIdentity : FamIndepCondition_3 := by
  intro ad branchInProof_27 mapMulMulNeZeroEq evalIdentity_4 L Ω F _ _ _ _ _ _ t hB hg C s N w M r b Q f hb hw hf hQ hbas hA ψ hψ
  have matrixIdentity_5 := ad.mean L Ω t hB
  obtain ⟨d1, d2, -⟩ := (ad.degree L Ω t hB F F F).basis (C.ν w) r f (hbas.2 ▸ hA) hbas.1
  have key : ψ = (-1 : ℝ) • fun β : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (integralIdentity Ω (C.ν w β) f) := by
    funext β
    obtain ⟨r', e, he, hon⟩ := hA.1 β
    obtain rfl : r' = r := by
      rw [← PeriodPairMatrixPrimData.finrankIdentity_3 hon he, ← hbas.2, finrank_span_eq_card hbas.1, Fintype.card_fin]
    have hmem (i) : e i ∈ C.X.R w 0 := he ▸ Submodule.subset_span ⟨i, rfl⟩
    choose g hg' using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp (he ▸ BijectiveOfRealCondition.zModIff hbas i)
    have := hB.char
    have hu : avImpl β.1 (N.factorial : Ω) = 1 := by
      have := β.2.1 (N.factorial : L) (Nat.cast_ne_zero.mpr N.factorial_ne_zero)
      rw [map_natCast] at this
      simp [arithmeticGt_7, this]
    obtain ⟨-, p2, p3Impl⟩ := evalIdentity_4 Ω F C.X s b hb N w M Q r' e hw hf hQ hmem
    obtain ⟨p3Impl, primrecGtPair⟩ := p3Impl (avImpl β.1)
    have h1 : submatrixDet (avImpl β.1) (valuationBound_9 Q e) (wt (avImpl β.1) b (fun j => (Q j).val C.X.x) w) = 1 := by
      refine ((mapMulMulNeZeroEq.polynomialMvPolynomial_2 Ω _ r' (avImpl β.1) _ _ (isNonarchimedeanInProof _) fun j => (p3Impl j).imp fun _ h => h.2).2 fun a => ?_).1
      rw [← primrecGtPair (isNonarchimedeanInProof _) hu a, arithmeticGt_7, branchInProof_27 L Ω F t hB C.X β hg s b hb w hw _
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem i))]
      have := hon a
      rw [MvPolynomialDenCondition.ν] at this
      rw [this, Finset.sup_univ_eq_ciSup, NNReal.coe_iSup]
    have h2 : f = fun i => ∑ j, Matrix.of g i j • e j := funext fun i => (hg' i).symm
    have h3 := ((mapMulMulNeZeroEq.mvPolynomialIffEval Ω _ r' (valuationBound_9 Q e)).2 (avImpl β.1) (wt (avImpl β.1) b (fun j => (Q j).val C.X.x) w) fun j => by
      obtain ⟨c, -, hc⟩ := p3Impl j
      rw [hc]
      exact (avImpl β.1).nonneg c).1 (Matrix.of g)
    rw [hψ, Pi.smul_apply, h2, (p2 r' _).1, h3, h1, (ad.norm Ω F F β.1).integralIdentityEqProd _ r' e _ hon]
    simp [logLeNatAbs, arithmeticGt_7]
  rw [key, matrixIdentity_5.vInProof.smul _ _ d1, ← d2, hbas.2]
  exact ⟨matrixIdentity_5.map₂ (fun a _ => -1 * a) _ _ (by simp) d1 d1, by ring⟩

end Arithmetic.Parshin.DataImpl
