import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

theorem submoduleMemInf_3 : ArithmeticValuationCondition_7 := by
  intro hC interCondition_5 hN hL hK extInProof_4 k F _ _ _ _ X hg Q E i hE s hs hs0 P' P hP
  obtain ⟨hs1, hs2Impl⟩ := Submodule.mem_inf.1 hs
  obtain ⟨r, u, q, hu, hq, algebraMapRatFunc_6, hCoeffEqPolynomial, rfl⟩ := hN k F F (pImpl k E) (pImpl k E) _ hs1
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; simp at hs0
    · exact h
  have hq0Impl : ∀ l, q l ≠ 0 := fun l => hq.ne_zero l
  obtain ⟨l₀, -, hl₀⟩ :=
    Finset.exists_min_image Finset.univ (fun l => P.valuationIdentity (q l)) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  set e := P.valuationIdentity (q l₀) with he
  have hminImpl : ∀ l, e ≤ P.valuationIdentity (q l) := fun l => hl₀ l (Finset.mem_univ _)
  obtain ⟨-, -, hPInProof_17⟩ := (hK k F X hg Q).1 P' P hP
  have hM := hC.unfoldVAdd
  have hByIdentity_263 : ∀ f, P.oneLeFinrank 0 f → P'.oneLeFinrank 0 (Q.j f) := by
    intro f hf
    by_cases h0 : f = 0
    · left; rw [h0, map_zero]
    · right; rw [hP f]; exact (P.valuationIdentityIff h0).1 hf
  have hjne : ∀ f, f ≠ 0 → Q.j f ≠ 0 := fun f h0 h => h0 (Q.j.toRingHom.injective (by simpa using h))
  set t := P.aevalIff_4 with htdef
  have ht : P.valuationIdentity t = 1 := P.evalIdentity_6 hC.ratFunc_3
  have ht0Impl : t ≠ 0 := P.aevalIffNeZero hC.ratFunc_3
  set q' : Fin r → F := fun l => q l * t ^ (-e) with hcuspInProof
  have hCastPosIdentity_2 : ∀ l, q' l ≠ 0 := fun l => mul_ne_zero (hq0Impl l) (zpow_ne_zero _ ht0Impl)
  have hValuationIdentityIdentity_43 : ∀ l, P.valuationIdentity (q' l) = P.valuationIdentity (q l) - e := fun l => by
    show P.valuationIdentity (q l * t ^ (-e)) = _
    rw [hM k F P _ _ (hq0Impl l) (zpow_ne_zero _ ht0Impl), P.valuationIdentityIdentity hM ht0Impl, ht]; ring
  have hPInProof_2 : ∀ l, P.oneLeFinrank 0 (q' l) := fun l => (P.valuationIdentityIff (hCastPosIdentity_2 l)).2 (by rw [hValuationIdentityIdentity_43]; linarith [hminImpl l])
  have hqqImpl : ∀ l, q l = q' l * t ^ e := fun l => by
    rw [hcuspInProof, mul_assoc, ← zpow_add₀ ht0Impl, neg_add_cancel, zpow_zero, mul_one]
  set c : Fin r → k := fun l => P.val (q' l) with hCEqAdd
  have hc0 : c l₀ ≠ 0 := by
    intro h
    have := P.algebraMapInProof_8 hC.ratFunc_2 (hPInProof_2 l₀)
    rw [show P.val (q' l₀) = 0 from h, map_zero, sub_zero, P.valuationIdentityIff (hCastPosIdentity_2 l₀), hValuationIdentityIdentity_43] at this
    omega
  set w : Q.G := ∑ l, algebraMap Q.Φ Q.G (Q.i (u l)) * Q.j (q' l) with starInProof_8
  have hIsUnitEqMapNeZeroIff : Q.ι (∑ l, u l ⊗ₜ[k] q l) = Q.j t ^ e * w := by
    rw [starInProof_8, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [FrameDerivationCondition_2.algebraMapIdentity_38, hqqImpl l, map_mul, map_zpow₀]
    ring
  have hExpEqLeCeil_2 : P'.oneLeFinrank 0 w := P'.sumMembership hC.addValuationWithTop _ 0 _ fun l _ => by
    simpa using P'.algebraMapInProof_3 hM (P'.algebraMapInProof_4 hC.ratFunc _) (hByIdentity_263 _ (hPInProof_2 l))
  have hValuationIdentity_26 : P'.val w = Q.i (∑ l, c l • u l) := by
    rw [map_sum]
    apply P'.aevalEqC hM hC.addValuationWithTop hC.ratFunc hC.ratFunc_2
    have e1 : w - algebraMap Q.Φ Q.G (∑ l, Q.i (c l • u l)) = ∑ l, algebraMap Q.Φ Q.G (Q.i (u l)) *
        (Q.j (q' l) - algebraMap Q.Φ Q.G (P'.val (Q.j (q' l)))) := by
      rw [starInProof_8, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hPInProof_17 _ (hPInProof_2 l), map_smul, Algebra.smul_def, hCEqAdd]
      simp only [map_mul, mul_sub]
      ring
    rw [e1]
    refine P'.sumMembership hC.addValuationWithTop _ 1 _ fun l _ => ?_
    simpa using P'.algebraMapInProof_3 hM (P'.algebraMapInProof_4 hC.ratFunc _) (P'.algebraMapInProof_8 hC.ratFunc_2 (hByIdentity_263 _ (hPInProof_2 l)))
  have hv0Impl : P'.val w ≠ 0 := by
    rw [hValuationIdentity_26]
    intro h
    have h2 : ∑ l, c l • u l = 0 := Q.i.toRingHom.injective (by simpa using h)
    exact hc0 (Fintype.linearIndependent_iff.1 hu c h2 l₀)
  have hw0 : w ≠ 0 := fun h => hv0Impl (by
    rw [h]; exact P'.aevalEqC hM hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (c := 0) (Or.inl (by simp)))
  have injectiveWord : P'.valuationIdentity w = 0 := by
    have h0 := (P'.valuationIdentityIff hw0).1 hExpEqLeCeil_2
    by_contra hNeInProof
    apply hv0Impl
    exact P'.aevalEqC hM hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (c := 0) (Or.inr (by rw [map_zero, sub_zero]; omega))
  have hPowNeZpowNeZero_2 : Q.j t ^ e ≠ 0 := zpow_ne_zero _ (hjne t ht0Impl)
  have hValuationIdentityIdentity_46 : P'.valuationIdentity (Q.ι (∑ l, u l ⊗ₜ[k] q l)) = e := by
    rw [hIsUnitEqMapNeZeroIff, hM Q.Φ Q.G P' _ _ hPowNeZpowNeZero_2 hw0, P'.valuationIdentityIdentity hM (hjne t ht0Impl), hP t, ht, injectiveWord]
    ring
  have hAlgebraMapNeRoot : Q.ι (∑ l, u l ⊗ₜ[k] q l) ≠ 0 := by rw [hIsUnitEqMapNeZeroIff]; exact mul_ne_zero hPowNeZpowNeZero_2 hw0
  have numInProof_6 : -E P ≤ e := (P.valuationIdentityIff (hq0Impl l₀)).1 ((hC.placeCondition k F _ _).1 (hCoeffEqPolynomial l₀) P)
  set E₁ : EqnLocallyOpensToBaseData k F := E + Finsupp.single P (-e - E P) with hCoeffMemExpBound
  have hByIdentity_411 : ∀ l, q l ∈ pImpl k E₁ := by
    intro l
    refine (hC.placeCondition k F _ _).2 fun P'' => ?_
    by_cases logHeightInProof_11 : P'' = P
    · rw [logHeightInProof_11, hCoeffMemExpBound, Finsupp.add_apply, Finsupp.single_eq_same]
      exact (P.valuationIdentityIff (hq0Impl l)).2 (by have := hminImpl l; omega)
    · rw [hCoeffMemExpBound, Finsupp.add_apply, Finsupp.single_eq_of_ne logHeightInProof_11, add_zero]
      exact (hC.placeCondition k F _ _).1 (hCoeffEqPolynomial l) P''
  set D₀ : EqnLocallyOpensToBaseData k F := (12 : ℤ) • X.K - E with hFactorialIdentity
  set D₁ : EqnLocallyOpensToBaseData k F := (12 : ℤ) • X.K - E₁ with hPowBound_73
  have hgzImpl : (2 : ℤ) ≤ genusImpl k F := by exact_mod_cast hg
  have hFinrankLeFactorial := hC.ratFunc_7 k F X
  have hDegreeOfIdentity : D₀.asIdealEqP = 12 * (2 * genusImpl k F - 2) - E.asIdealEqP := by rw [hFactorialIdentity, aevalLeTotalDegree, mulIdentity_59, hFinrankLeFactorial]
  have hMinpolyIdentity_2 : D₁.asIdealEqP = 12 * (2 * genusImpl k F - 2) - (E.asIdealEqP - e - E P) := by
    rw [hPowBound_73, hCoeffMemExpBound, aevalLeTotalDegree, mulIdentity_59, hFinrankLeFactorial, mLeAdd, finsuppEqMul]; ring
  obtain ⟨-, -, -, hGalEqBy, -, -, -⟩ := (interCondition_5 k F X).2 D₀
  obtain ⟨η, hη, hValueNonneg_21⟩ := hGalEqBy (by rw [hDegreeOfIdentity]; linarith)
  obtain ⟨-, -, -, -, hExpEqOneLeExp, -, -⟩ := (interCondition_5 k F X).2 D₁
  obtain ⟨η', existsCongr, hLtMinIdentity_2, hExistsCongr_3⟩ := hExpEqOneLeExp (by rw [hMinpolyIdentity_2]; linarith) P
  have hAddIdentity_361 : D₁ P = 12 * X.K P + e := by
    rw [hPowBound_73, hCoeffMemExpBound]
    simp [Finsupp.single_eq_same]
  refine ⟨η ⊗ₜ[k] η' * ∑ l, u l ⊗ₜ[k] q l, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    refine boxMembership ?_ ?_
    · have := ((interCondition_5 k F X).2 D₀).2.1 E η hη (u l) (algebraMapRatFunc_6 l)
      rwa [hFactorialIdentity, sub_add_cancel, ← add_zero ((12 : ℤ) • X.K)] at this
    · have := ((interCondition_5 k F X).2 D₁).2.1 E₁ η' existsCongr (q l) (hByIdentity_411 l)
      rwa [hPowBound_73, sub_add_cancel, ← add_zero ((12 : ℤ) • X.K)] at this
  · have := (hL k F X.D 1 η η' i _ hs2Impl).1
    rwa [one_smul] at this
  · have hToRingHomDistinct : algebraMap Q.Φ Q.G (Q.i η) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap Q.Φ Q.G).injective]
      exact fun h => hValueNonneg_21 (Q.i.toRingHom.injective (by simpa using h))
    intro h
    have := congrArg Q.ι h
    rw [map_mul, FrameDerivationCondition_2.algebraMapIdentity_38, map_zero] at this
    exact mul_ne_zero (mul_ne_zero hToRingHomDistinct (hjne η' hLtMinIdentity_2)) hAlgebraMapNeRoot this
  · have hToRingHomDistinct : Q.i η ≠ 0 := fun h => hValueNonneg_21 (Q.i.toRingHom.injective (by simpa using h))
    have hc : algebraMap Q.Φ Q.G (Q.i η) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap Q.Φ Q.G).injective]; exact hToRingHomDistinct
    rw [map_mul, FrameDerivationCondition_2.algebraMapIdentity_38, hM Q.Φ Q.G P' _ _ (mul_ne_zero hc (hjne η' hLtMinIdentity_2)) hAlgebraMapNeRoot,
      hM Q.Φ Q.G P' _ _ hc (hjne η' hLtMinIdentity_2), hC.ratFunc Q.Φ Q.G P' _ hToRingHomDistinct, hP η', hValuationIdentityIdentity_46]
    rw [hAddIdentity_361] at hExistsCongr_3
    linarith

end Arithmetic.FunctionFieldCurves.SlopeInequality
