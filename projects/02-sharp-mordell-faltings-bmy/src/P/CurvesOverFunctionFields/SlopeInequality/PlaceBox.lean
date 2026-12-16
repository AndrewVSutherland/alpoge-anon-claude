import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

theorem placeBox : InterCondition_11 := by
  intro cl hK hMem_2 hL k F _ _ _ _ X i s hs
  have hM := cl.unfoldVAdd
  have hloc := (hK k F X).1
  have first : ∀ (P : PlaceImpl k F) (e e' : ℤ), s ∈ box (detLog P e) (detLog P e') →
      P.oneLeFinrank (e + e' - i * X.K P) (idealIdentity X.D i s) := by
    intro P e e' prodMulDistribHprod
    obtain ⟨z, hz⟩ := cl.ratFunc_3 k F P
    have hz0Impl : z ≠ 0 := fun h => by
      rw [h, PlaceImpl.valuationEqWithZero] at hz
      exact zero_ne_one hz
    obtain ⟨hDz, hKP⟩ := X.valuationIdentityDistinct cl.ratFunc cl.frameCondition cl.derivationCondition cl.ratFunc_9 P hz
    obtain ⟨hvImpl, heq⟩ := hL k F X.D (X.D z)⁻¹ (z ^ (-e)) (z ^ (-e')) i s hs
    have hpowImpl : ∀ n : ℤ, P.oneLeFinrank (-n) (z ^ (-n)) := fun n => Or.inr (by rw [P.valuationIdentityIdentity hM hz0Impl, hz]; simp)
    have hBoxEqBy : ((z ^ (-e)) ⊗ₜ[k] (z ^ (-e'))) * s ∈ box (detLog P 0) (detLog P 0) := by
      refine mulMemBox (fun f hf => ?_) (fun f hf => ?_) prodMulDistribHprod
      · rw [hloc] at hf ⊢
        simpa using P.algebraMapInProof_3 hM (hpowImpl e) hf
      · rw [hloc] at hf ⊢
        simpa using P.algebraMapInProof_3 hM (hpowImpl e') hf
    have hreg : P.oneLeFinrank 0 (idealIdentity ((X.D z)⁻¹ • X.D) i (((z ^ (-e)) ⊗ₜ[k] (z ^ (-e'))) * s)) := by
      refine submoduleISupInduction (p := fun t => P.oneLeFinrank 0 (idealIdentity ((X.D z)⁻¹ • X.D) i t)) (fun f hf g hg => ?_)
        (fun a b ha hb => ?_) hBoxEqBy
      · rw [idealIdentityEqPow]
        rw [hloc] at hf hg
        simpa using P.algebraMapInProof_3 hM hf (((hMem_2 k F X P z hz).2 g hg).1 i)
      · rw [map_add]
        exact cl.addValuationWithTop k F P 0 _ _ ha hb
    rw [heq] at hreg
    by_cases hg0 : idealIdentity X.D i s = 0
    · rw [hg0]
      exact P.inlInProof_5 _
    · refine Or.inr ?_
      have hw0 : (X.D z)⁻¹ ≠ 0 := inv_ne_zero hDz
      have h2 : z ^ (-e) * z ^ (-e') ≠ 0 := mul_ne_zero (zpow_ne_zero _ hz0Impl) (zpow_ne_zero _ hz0Impl)
      have h3 : z ^ (-e) * z ^ (-e') * (X.D z)⁻¹ ^ i ≠ 0 := mul_ne_zero h2 (pow_ne_zero _ hw0)
      have hprodImpl := (P.valuationIdentityIff (mul_ne_zero h3 hg0)).1 hreg
      rw [hM k F P _ _ h3 hg0, hM k F P _ _ h2 (pow_ne_zero _ hw0),
        hM k F P _ _ (zpow_ne_zero _ hz0Impl) (zpow_ne_zero _ hz0Impl), P.valuationIdentityIdentity hM hz0Impl, P.valuationIdentityIdentity hM hz0Impl,
        P.orderIdentity_3 hM hw0, P.orderIdentity hM hDz, hz] at hprodImpl
      rw [hKP]
      linarith
  refine ⟨first, fun E E' prodMulDistribHprod => ?_⟩
  rw [cl.placeCondition]
  intro P
  have hLE := ((hK k F X).2 E).1
  have hLocEqHE := ((hK k F X).2 E').1
  have hb : s ∈ box (detLog P (-E P)) (detLog P (-E' P)) :=
    boxInclusion (by rw [hLE]; exact iInf_le _ P) (by rw [hLocEqHE]; exact iInf_le _ P) prodMulDistribHprod
  refine P.leTransInProof (le_of_eq ?_) (first P _ _ hb)
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  ring

end Arithmetic.FunctionFieldCurves.SlopeInequality
