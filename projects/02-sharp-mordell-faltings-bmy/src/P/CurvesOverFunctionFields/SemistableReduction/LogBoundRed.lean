import P.CurvesOverFunctionFields.SemistableReduction.Subring
import P.CurvesOverFunctionFields.SemistableReduction.AlgebraMapIff
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem logBoundRed_2 : ValuationConditionCondition_11 := by
  intro hC hP hG hOneLeMul_4 L Ω F _ _ _ _ _ _ b S V hb hV
  have cl : ∀ i (l : L), V.v i (coeffEqSupport Ω l : F) ≤ 1 := fun i l => by rw [hV.ext]; exact hb.logBound_5 l
  have algebraicIndependentIdentity : ∀ i f, ContinuousOnPtsCondition b (V.v i) f ↔ V.v i f ≤ 1 ∧ ∀ l : L, V.red i f ≠ algebraMap L (S.K i) l := fun i f => by
    rw [(hG L Ω F b hb _ f).1 (hV.ext i)]
    refine and_congr_right fun hf => forall_congr' fun l => not_congr ?_
    rw [← hV.polynomialIdentityEqZero _ _ (hV.subLeOne hf (cl i l)), hV.redIdentity hf (cl i l), hV.polynomialIdentityEqAlgebraMap, sub_eq_zero]
  have existsIsUnitFactorial : ∀ i, ContinuousOnPtsCondition b (V.v i) (V.z i) := fun i => (algebraicIndependentIdentity i _).2 ⟨(hV.frame i).1, fun l h => by
    have := (S.X i).hD
    rw [← (hV.frame i).2, h] at this
    simp at this⟩
  have ex : ∀ i, StrictDerivationCondition b (V.v i) := fun i => by
    have := (hC.sumMax Ω F _ ((hG L Ω F b hb _ _).2 (existsIsUnitFactorial i)).2.2.1).1
    exact (hOneLeMul_4 L Ω F b hb _ _ (existsIsUnitFactorial i)).2.2 inferInstance
  have scale : ∀ i a, a ≠ 0 → ∃ c : Ω, V.v i (c • a) = 1 := fun i a ha => by
    obtain ⟨c, hc⟩ := (ex i).2 a
    exact ⟨c⁻¹, by rw [hV.mulIdentity_27, map_inv₀, ← hc, inv_mul_cancel₀ (by simpa using ha)]⟩
  have const : ∀ i (c : Ω) (l : L), b (c - algebraMap L Ω l) < 1 →
      V.red i (algebraMap Ω F c) = algebraMap L (S.K i) l := fun i c l h => hV.redEqAlgebraMap (hb.logBound_5 l) h
  have submoduleInProof_2 : ∀ i (c : Ω) (l : L) a, b (c - algebraMap L Ω l) < 1 → V.v i a ≤ 1 → V.red i (c • a) = l • V.red i a :=
    fun i c l a h ha => by
      rw [Algebra.smul_def, hV.polynomialIdentityIdentity _ _ _ (by rw [hV.ext]; exact hb.eRealLeDeg h) ha, const i c l h,
        Algebra.smul_def]
  have sl : ∀ (β : S.endInProof) a (c : Ω), V.v β.1 (c • a) = 1 → V.idealInProof Ω β a = β.2.valuationIdentity (V.red β.1 (c • a)) := fun β a c h => by
    have h' := Classical.epsilon_spec (p := fun c : Ω => V.v β.1 (c • a) = 1) ⟨c, h⟩
    unfold ValuationRedRedData.idealInProof
    generalize Classical.epsilon (α := Ω) _ = e at h' ⊢
    have c0 : c ≠ 0 := by rintro rfl; simp at h
    have e1 : e • a = (e / c) • c • a := by rw [smul_smul, div_mul_cancel₀ _ c0]
    have h1 : b (e / c) = 1 := by rwa [e1, hV.mulIdentity_27, h, mul_one] at h'
    obtain ⟨l, hl⟩ := hb.residue _ h1.le
    rw [e1, submoduleInProof_2 _ _ l _ hl h.le, Algebra.smul_def, β.2.valuationIdentityIdentity_7 hC.unfoldVAdd hC.ratFunc ((hb.iffMapAddEqOfLtRightAlgebraMap hl).1 h1)]
  refine ⟨ex, hV.mulIdentity_27, scale, hV.redEqZero, hV.redEqOne, fun i a => hV.redIdentity_7, fun i a a' => hV.redIdentity,
    fun i a n h => hV.redIdentity_4 h n, fun i a => hV.redIdentity_2, fun i J s a h => (hV.polynomialIdentityEqIsLocalRing s a h).1,
    fun i J s a h => (hV.redIdentity_10 s a h).1, const, submoduleInProof_2, fun i f p p' hf h => ?_, algebraicIndependentIdentity, existsIsUnitFactorial, sl, fun β a a' ha ha' => ?_,
    fun β c hc => ?_⟩
  · have hp : ∀ n : ℕ, V.v i (f ^ n) ≤ 1 := fun n => by rw [map_pow]; exact pow_le_one₀ zero_le hf
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (le_max_left p.natDegree p'.natDegree)),
      aeval_eq_sum_range' (Nat.lt_succ_of_le (le_max_right p.natDegree p'.natDegree)), (hV.polynomialIdentityEqIsLocalRing _ _ fun n _ => by
        rw [hV.mulIdentity_27]; exact mul_le_one' (hb.eRealLeDeg   (h n)) (hp n)).1]
    exact Finset.sum_congr rfl fun n _ => by rw [submoduleInProof_2 _ _ _ _ (h n) (hp n), hV.redIdentity_4 hf]
  · obtain ⟨c, h⟩ := scale β.1 a ha
    obtain ⟨c', h'⟩ := scale β.1 a' ha'
    have e : (c * c') • (a * a') = c • a * c' • a' := (smul_mul_smul_comm c a c' a').symm
    rw [sl β _ (c * c') (by rw [e, map_mul, h, h', one_mul]), e, sl β a c h, sl β a' c' h', hV.polynomialIdentityIdentity _ _ _ h.le h'.le,
      hC.unfoldVAdd _ _ _ _ _ ((hV.redIff h.le).1 h) ((hV.redIff h'.le).1 h')]
  · have e : c⁻¹ • algebraMap Ω F c = 1 := by rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hc, map_one]
    rw [sl β _ c⁻¹ (by simp [e]), e, hV.redEqOne, β.2.valuationIdentityIffExp hC.unfoldVAdd]

end Arithmetic.FunctionFieldCurves.NodalReduction
