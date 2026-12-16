import P.CurvesOverFunctionFields.LocalNodalReduction.Ground
import P.CurvesOverFunctionFields.LocalNodalReduction.RedHa
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves.LocalImpl

open Module
open scoped NNReal Classical

theorem matrixIdentityArrGt_2 : GroundRedConditionCondition := by
  intro G hG
  constructor
  · intro L Ω F _ _ _ _ _ _ t hB X b S M hM i
    have hV := hM.toValuationAlgebraMapInjRedData
    obtain ⟨h1, h2⟩ := hG L Ω F t hB X b
    obtain ⟨hz, le⟩ := h1 _ _ (h2 S _ hV i).1
    choose up hupImpl hred using hV.hRedEqY i
    have key : ∀ f, M.v i f ≤ 1 → M.red i (X.D (up (M.red i f)) / X.D (M.z i)) = M.red i (X.D f / X.D (M.z i)) :=
      fun f hf => by
        rw [hV.polynomialIdentityIffCoeff ((le _).trans (hupImpl _)) ((le _).trans hf), ← sub_div, ← map_sub]
        exact (le _).trans_lt ((hV.polynomialIdentityIffCoeff (hupImpl _) hf).1 (hred _))
    have int : ∀ y, M.v i (X.D (up y) / X.D (M.z i)) ≤ 1 := fun y => (le _).trans (hupImpl y)
    let δ : Derivation L (S.K i) (S.K i) := Derivation.mk'
      { toFun := fun y => M.red i (X.D (up y) / X.D (M.z i))
        map_add' := fun y y' => by
          have := key _ (hV.addLeOne (hupImpl y) (hupImpl y'))
          rwa [hV.polynomialIdentityIdentity_2 _ _ _ (hupImpl y) (hupImpl y'), hred, hred, map_add, add_div,
            hV.polynomialIdentityIdentity_2 _ _ _ (int y) (int y')] at this
        map_smul' := fun c y => by
          have := key (algebraMap L Ω c • up y) (by rw [hV.mulIdentity_27]; exact mul_le_one' (b.algebraMapLeOne_2 c) (hupImpl y))
          rwa [hV.redEqAlgebraMap_2 (b.algebraMapLeOne_2 c) (hupImpl y), hred, Derivation.map_smul, smul_div_assoc,
            hV.redEqAlgebraMap_2 (b.algebraMapLeOne_2 c) (int y), ← Algebra.smul_def, ← Algebra.smul_def] at this }
      fun y y' => by
        have := key _ (hV.mulLeOne (hupImpl y) (hupImpl y'))
        rwa [hV.polynomialIdentityIdentity _ _ _ (hupImpl y) (hupImpl y'), hred, hred, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_div,
          mul_div_assoc, mul_div_assoc, hV.polynomialIdentityIdentity_2 _ _ _ (hV.mulLeOne (hupImpl y) (int y')) (hV.mulLeOne (hupImpl y') (int y)),
          hV.polynomialIdentityIdentity _ _ _ (hupImpl y) (int y'), hV.polynomialIdentityIdentity _ _ _ (hupImpl y') (int y), hred, hred] at this
    have hx : δ (S.X i).x = 1 := by
      have := key _ (hV.frame i).1
      rwa [(hV.frame i).2, div_self hz, hV.redEqOne] at this
    have e := G.aevalEqAlgebraMap.derivationCondition L _ (S.X i).D δ _ (S.X i).hD
    rw [hx, one_smul] at e
    intro f hf
    rw [← e, EtaleCoordinates.ratFuncEqTop, zpow_one]
    exact (key f hf).symm
  · intro L Ω F _ _ _ _ _ _ t hB X b S M hM i
    obtain ⟨h1, h2⟩ := hG L Ω F t hB X b
    obtain ⟨g, -, analyticAtEqEval⟩ := h2 S _ hM.toValuationAlgebraMapInjRedData i
    refine ⟨fun f hf hn => ⟨analyticAtEqEval f hf hn, ?_⟩, g, (h1 _ _ g).1⟩
    have le : ∀ z f, ContinuousOnPtsCondition b.1 (M.v i) z → M.v i f ≤ 1 → M.v i (X.D f) ≤ M.v i (X.D z) := fun z f hz hf => by
      have := ((h1 _ _ hz).2 f).trans hf
      rwa [map_div₀, div_le_one₀ (by simpa [pos_iff_ne_zero] using (h1 _ _ hz).1)] at this
    exact le_antisymm (le _ _ g hf) (le _ _ (analyticAtEqEval f hf hn) g.oneIdentity_21.le)

end Arithmetic.FunctionFieldCurves.LocalImpl
