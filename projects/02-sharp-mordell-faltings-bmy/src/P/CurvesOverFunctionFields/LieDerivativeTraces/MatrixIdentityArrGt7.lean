import P.CurvesOverFunctionFields.LieDerivativeTraces.ToFunProdGt
import P.CurvesOverFunctionFields.LieDerivativeTraces.FinrankEqGenus
import P.CurvesOverFunctionFields.PluriformReduction.Isomorphic

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open Module
open scoped Classical NNReal

theorem matrixIdentityArrGt_3 : RedConditionCondition_3 := by
  intro cl matrixIdentity_5 arrGt rr co pderivGt rc L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB n hn x hx
  obtain ⟨z1Impl, -, -, -, -, isOpenMemTarget⟩ := rc L Ω F t ht hg X b S M hM x hx
  have hE : ∀ (j : ℤ) y, Finsupp.single x j y ≠ 0 → M.sp y ∉ S.rangeBound := fun j y hy => by
    rwa [(Finsupp.single_apply_ne_zero.1 hy).1]
  have finrankEqProd : ∀ (j : ℤ), ∀ q ∈ X.R n (Finsupp.single x j), (∀ i, M.mvPolynomialEqEval_2 X n i q ≤ 1) → ∀ i, _ := fun j q hq hvImpl =>
    isOpenMemTarget n q (hvImpl _) fun y hy _ => by simpa [Finsupp.single_eq_of_ne hy] using (coeffIff_2 cl).1 hq y
  have g2 : (2 : ℤ) ≤ genusImpl Ω F := by exact_mod_cast hg
  have natDegreeEqQ := fun (j : ℤ) (hj : 0 ≤ j) =>
    have h0 : ∀ i, 0 ≤ (M.push (Finsupp.single x j) i).asIdealEqP := fun i => by
      rw [pushEqSum, Finsupp.sum_single_index (by simp)]
      split_ifs <;> omega
    finrankEqGenus cl matrixIdentity_5 arrGt rr ht hg hM n (Finsupp.single x j) {i | S.d i = 0} (hE j) (fun i hi => ⟨hi, (hB.1 i).2 hi, h0 i⟩)
      (fun β hβ h => ((hB.2 β hβ).1 h).ne')
      (fun i hi => add_pos_of_pos_of_nonneg (mul_pos (by omega) ((hB.1 i).1.lt_of_ne' hi)) (h0 i))
      (add_pos_of_pos_of_nonneg (mul_pos (by omega) (by omega)) (by simpa [EqnLocallyOpensToBaseData.asIdealEqP] using hj))
  have top : ∀ j : ℕ, ∃ q ∈ X.R n (Finsupp.single x ((j : ℤ) + 1)), (∀ i, M.mvPolynomialEqEval_2 X n i q ≤ 1) ∧
      prodGt X n (cenImpl M x) x (valuationSubringInProof_2 j) q = 1 := fun j => by
    obtain ⟨d0, -⟩ := natDegreeEqQ j (by omega)
    obtain ⟨d1, on⟩ := natDegreeEqQ (j + 1) (by omega)
    simp only [EqnLocallyOpensToBaseData.asIdealEqP, Finsupp.sum_single_index] at d0 d1
    have : Module.Finite L (S.mvPowerSeries_2 n (M.push (Finsupp.single x j))) := finite_of_finrank_pos (by
      have := mul_pos (show 0 < 2 * n - 1 by omega) (show (0 : ℤ) < genusImpl Ω F - 1 by omega)
      omega)
    obtain ⟨y, hy, hy'⟩ := SetLike.not_le_iff_exists.1 fun h : S.mvPowerSeries_2 n (M.push (Finsupp.single x ((j : ℤ) + 1))) ≤
        S.mvPowerSeries_2 n (M.push (Finsupp.single x j)) => by
      have := Submodule.finrank_mono h
      omega
    obtain ⟨q, hq, hvImpl, rfl⟩ := on y hy
    have c1 := (finrankEqProd _ q hq hvImpl (valuationSubringInProof_2 j)).cEqOne fun h0 => hy' (by
      obtain ⟨s1, s2⟩ := ((matrixIdentity_5.skel L S).2.2.2.2.2.1 n _ _ fun β hβ => pushEqZero_2 M (hE _) hβ).1 hy
      refine Submodule.subset_span ⟨fun i => (coeffIff_2 cl).2 fun P => ?_, s2⟩
      have s3Impl := (coeffIff_2 cl).1 (s1 i) P
      rw [Finsupp.add_apply, pushEqSingle, singleIdentity_31 _ ⟨i, P⟩] at s3Impl ⊢
      split_ifs at s3Impl ⊢ with e
      · have z2Impl := (hM.par (M.sp x)).2.1
        rw [e] at z2Impl h0 hx
        rw [Finsupp.smul_apply, (matrixIdentity_5.skel L S).2.1, if_neg hx, smul_zero, zero_add, mulIffProdGt _ co z2Impl] at s3Impl ⊢
        intro l hl
        exact (lt_or_eq_of_le (show l ≤ valuationSubringInProof_2 j by rw [valuationSubringInProof_2]; omega)).elim (s3Impl l) fun h => h ▸ h0
      · exact s3Impl)
    refine ⟨(prodGt X n (cenImpl M x) x (valuationSubringInProof_2 j) q)⁻¹ • q, Submodule.smul_mem _ _ hq, fun i => ?_, ?_⟩
    · simpa [mulIdentity_170 hM, c1] using hvImpl i
    · rw [← prodGtIdentity X co z1Impl n _ (_ • q), map_smul, prodGtIdentity, smul_eq_mul, inv_mul_cancel₀ fun h => by simp [h] at c1]
  have ex : ∀ j : ℕ, ∃ q, q ∈ X.R n (Finsupp.single x ((j : ℤ) + 1)) ∧ (∀ i, M.mvPolynomialEqEval_2 X n i q ≤ 1) ∧
      ∀ i, prodGt X n (cenImpl M x) x (valuationSubringInProof_2 i) q = if i = j then 1 else 0 := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    choose! e e1 e2 e3Impl using ih
    obtain ⟨q, hq, hvImpl, h1⟩ := top j
    refine ⟨q - ∑ l ∈ Finset.range j, prodGt X n (cenImpl M x) x (valuationSubringInProof_2 l) q • e l, sub_mem hq (Submodule.sum_mem _
      fun l hl => Submodule.smul_mem _ _ (addLeAddRightLe X cl n (Finsupp.single_le_single.2 ?_) (e1 l (by simpa using hl)))),
      fun i => (subIdentity_79 hM (hvImpl i) (sumIdentity_92 hM _ fun l hl =>
        etaleCoordinatesSmulDivAssocLe hM (finrankEqProd _ q hq hvImpl _) (e2 l (by simpa using hl) i)).1).1, fun i => ?_⟩
    · have := Finset.mem_range.1 hl
      omega
    · rw [← prodGtIdentity X co z1Impl, map_sub, map_sum, Finset.sum_congr rfl fun l hl => by
        rw [map_smul, prodGtIdentity, e3Impl l (by simpa using hl)], prodGtIdentity]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, h.ne]
      · simp [h1]
      · rw [if_neg h.not_gt, if_neg h.ne', sub_zero]
        exact (mulIffProdGt X co z1Impl n _ q).1 ((coeffIff_2 cl).1 hq x) _ (by rw [Finsupp.single_eq_same, valuationSubringInProof_2]; omega)
  choose e e1 e2 e3Impl using ex
  refine ⟨e, fun j => ⟨e1 j, e3Impl j⟩, e2, fun j => ⟨?_, fun i => (finrankEqProd _ _ (e1 j) (e2 j) _).isomorphicImpl ?_⟩⟩
  · rw [← pushEqSingle]
    exact ((arrGt L Ω F t ht hg X b S M hM).2.2.2.2 n _ (hE _)).1 _ (e1 j) (e2 j)
  · rw [e3Impl]
    split_ifs <;> simp [CondSuccCondition]

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
