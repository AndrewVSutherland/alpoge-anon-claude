import P.CurvesOverFunctionFields.AdelicNormedSpaces.CommonInterLevelVData

noncomputable section

namespace Arithmetic.FunctionFieldCurves.FiniteOfFinrankEqSuccKerMkQTheory

open Arithmetic.FunctionFieldCurves IntermediateField Module
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}
  {V : Type} [AddCommGroup V] [Module Ω V]

theorem framePreMembership (W : Submodule Ω V) (i : Fin (finrank Ω W)) : algebraMapIdentity W i ∈ W := by
  unfold algebraMapIdentity
  split_ifs
  · exact (finBasis Ω W i).2
  · exact W.zero_mem

theorem integralIdentityIdentity_11 {ν ν' : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} {W : Submodule Ω V}
    (h : ∀ b, ∀ v ∈ W, ν b v = ν' b v) : integralIdentity_2 ν W = integralIdentity_2 ν' W := by
  unfold integralIdentity_2
  refine congrArg _ (funext fun b => congrArg logLeNatAbs ?_)
  unfold integralIdentity
  refine iInf_congr fun g => Finset.prod_congr rfl fun i _ => h b _ ?_
  exact W.sum_mem fun j _ => W.smul_mem _ (framePreMembership W j)

theorem finrankIdentity_130 {H U : Submodule Ω V} (hHUImpl : H ≤ U) [FiniteDimensional Ω U] :
    finrank Ω (U.map H.mkQ) + finrank Ω H = finrank Ω U := by
  have h := LinearMap.finrank_range_add_finrank_ker (H.mkQ.domRestrict U)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ] at h
  rw [← h, (Submodule.comapSubtypeEquivOfLe hHUImpl).finrank_eq]

theorem finrankEqM_3 (W : Submodule Ω V) {m : ℕ} (hW : finrank Ω W = m + 1) :
    ∃ H ≤ W, finrank Ω H = m := by
  have : FiniteDimensional Ω W := Module.finite_of_finrank_eq_succ hW
  let e := finBasisOfFinrankEq Ω W hW
  refine ⟨Submodule.span Ω (Set.range fun i : Fin m => (e i.castSucc : V)), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (e _).2
  · rw [finrank_span_eq_card, Fintype.card_fin]
    exact (e.linearIndependent.comp _ (Fin.castSucc_injective m)).map' W.subtype W.ker_subtype

theorem inlBound_2 (hB : ElimInrCondition L t) (hSub : VSubmoduleCondition) (isWeightedHomogeneous_33 : VSubmoduleCondition_2) (quotInProof_4 : VSubmoduleCondition_3) (factorialInProof_9 : VSubmoduleCondition_6)
    {ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} {H W : Submodule Ω V} (hW : SubmoduleSpanCondition_2 ν W) (hHW : H ≤ W) {m : ℕ}
    (hH : finrank Ω H = m) (hWr : finrank Ω W = m + 2) {η : ℝ} (hη : 0 < η) :
    ∃ G, H ≤ G ∧ G ≤ W ∧ finrank Ω G = m + 1 ∧ (integralIdentity_2 ν H + integralIdentity_2 ν W) / 2 - η ≤ integralIdentity_2 ν G := by
  have : FiniteDimensional Ω W := Module.finite_of_finrank_eq_succ hWr
  let f := H.mkQ
  have hkf : LinearMap.ker f = H := Submodule.ker_mkQ H
  obtain ⟨hQa, hQe⟩ := quotInProof_4 L Ω t hB V (V ⧸ H) V ν f W hW
  have hLinearMapEqInfEqRight : W ⊓ LinearMap.ker f = H := by rw [hkf]; exact inf_eq_right.mpr hHW
  rw [hLinearMapEqInfEqRight] at hQe
  have h2 : finrank Ω (W.map f) = 2 := by
    have h := finrankIdentity_130 hHW
    change finrank Ω (W.map f) + finrank Ω H = finrank Ω W at h
    omega
  obtain ⟨y, hy, hy0, distInProof_13⟩ :=
    factorialInProof_9 L Ω t hB (V ⧸ H) V V (fun b => adjoinRootMaximalIdeal (ν b) f W) (W.map f) η hQa h2 hη
  obtain ⟨-, uniformPoints_2⟩ := isWeightedHomogeneous_33 L Ω t hB (V ⧸ H) V V (fun b => adjoinRootMaximalIdeal (ν b) f W) (W.map f) y hQa hy hy0
  let G := W ⊓ (Ω ∙ y).comap f
  have hAevalNeZero_5 : G ≤ W := inf_le_left
  have hHG : H ≤ G := le_inf hHW fun x hx => by
    show f x ∈ Ω ∙ y
    rw [LinearMap.mem_ker.mp (hkf.symm ▸ hx : x ∈ LinearMap.ker f)]
    exact Submodule.zero_mem _
  have hPolynomialEqZero_2 : SubmoduleSpanCondition_2 ν G := hSub L Ω t hB V V V ν W G hW hAevalNeZero_5
  have hGEqMvPolynomial : G.map f = Ω ∙ y := by
    refine le_antisymm ((Submodule.map_mono inf_le_right).trans (Submodule.map_comap_le _ _)) ?_
    rw [Submodule.span_singleton_le_iff_mem]
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨x, ⟨hx, show f x ∈ Ω ∙ y by rw [hxy]; exact Submodule.mem_span_singleton_self y⟩, hxy⟩
  have hEBound_2 : G ⊓ LinearMap.ker f = H := by rw [hkf]; exact inf_eq_right.mpr hHG
  obtain ⟨-, logSc⟩ := quotInProof_4 L Ω t hB V (V ⧸ H) V ν f G hPolynomialEqZero_2
  rw [hEBound_2, hGEqMvPolynomial] at logSc
  have hcong : integralIdentity_2 (fun b => adjoinRootMaximalIdeal (ν b) f G) (Ω ∙ y) = integralIdentity_2 (fun b => adjoinRootMaximalIdeal (ν b) f W) (Ω ∙ y) := by
    refine integralIdentityIdentity_11 fun b z hz => ?_
    unfold adjoinRootMaximalIdeal
    congr 1
    ext s
    constructor
    · rintro ⟨v, hvImpl, hfv, hs⟩
      exact ⟨v, hAevalNeZero_5 hvImpl, hfv, hs⟩
    · rintro ⟨v, hvImpl, hfv, hs⟩
      exact ⟨v, ⟨hvImpl, show f v ∈ Ω ∙ y by rw [hfv]; exact hz⟩, hfv, hs⟩
  have : FiniteDimensional Ω G := Submodule.finiteDimensional_of_le hAevalNeZero_5
  have hOneLeMul_4 := finrankIdentity_130 hHG
  change finrank Ω (G.map f) + finrank Ω H = finrank Ω G at hOneLeMul_4
  rw [hGEqMvPolynomial, finrank_span_singleton hy0] at hOneLeMul_4
  refine ⟨G, hHG, hAevalNeZero_5, by omega, ?_⟩
  linarith

theorem finrankEqIntegralIdentity (hB : ElimInrCondition L t) (hSub : VSubmoduleCondition) (isWeightedHomogeneous_33 : VSubmoduleCondition_2) (quotInProof_4 : VSubmoduleCondition_3)
    (hBd : VSubmoduleCondition_4) (factorialInProof_9 : VSubmoduleCondition_6) (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (m : ℕ) :
    ∀ W : Submodule Ω V, SubmoduleSpanCondition_2 ν W → finrank Ω W = m + 2 → ∀ ε : ℝ, 0 < ε →
      ∃ H ≤ W, finrank Ω H = m + 1 ∧ ((m : ℝ) + 1) * integralIdentity_2 ν W ≤ ((m : ℝ) + 2) * integralIdentity_2 ν H + ε := by
  induction m with
  | zero =>
    intro W hW hWr ε hε
    obtain ⟨v, hvImpl, hv0Impl, hValuationPolynomial⟩ := factorialInProof_9 L Ω t hB V V V ν W (ε / 2) hW hWr (half_pos hε)
    obtain ⟨-, hvl⟩ := isWeightedHomogeneous_33 L Ω t hB V V V ν W v hW hvImpl hv0Impl
    refine ⟨Ω ∙ v, (Submodule.span_singleton_le_iff_mem _ _).mpr hvImpl, finrank_span_singleton hv0Impl, ?_⟩
    rw [hvl]
    push_cast
    linarith
  | succ m ih =>
    intro W hW hWr ε hε
    obtain ⟨a, ha⟩ := hBd L Ω t hB V V V ν W hW
    let S : Set ℝ := {x | ∃ U ≤ W, finrank Ω U = m + 2 ∧ integralIdentity_2 ν U = x}
    have hSneImpl : S.Nonempty := by
      obtain ⟨U, hU, unitInProof_4⟩ := finrankEqM_3 W (m := m + 2) (by rw [hWr])
      exact ⟨_, U, hU, unitInProof_4, rfl⟩
    have hBddAboveEqBy_2 : BddAbove S := by
      refine ⟨integralIdentity_2 ν W + a, ?_⟩
      rintro _ ⟨U, hU, unitInProof_4, rfl⟩
      have h1 := ha U hU
      have h2 : ((finrank Ω W : ℝ) - finrank Ω U) = 1 := by rw [unitInProof_4, hWr]; push_cast; ring
      rw [h2, mul_one] at h1
      linarith
    have hk : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    let δ : ℝ := ε / (8 * ((m : ℝ) + 2))
    have hδ : 0 < δ := by positivity
    have hUnivIdentity_4 : ((m : ℝ) + 2) * δ = ε / 8 := by
      simp only [δ]
      field_simp
    obtain ⟨_, ⟨F, hFW, hLinearIndependentGt, rfl⟩, hF⟩ := exists_lt_of_lt_csSup hSneImpl (sub_lt_self (sSup S) hδ)
    obtain ⟨H, hunitInProof_7, coeffCondition_100, differentiableOnBall_4⟩ :=
      ih F (hSub L Ω t hB V V V ν W F hW hFW) hLinearIndependentGt (ε / 2) (half_pos hε)
    obtain ⟨G, -, hAevalNeZero_5, hOneLeMul_4, differentiableAtInProof_33⟩ :=
      inlBound_2 hB hSub isWeightedHomogeneous_33 quotInProof_4 factorialInProof_9 hW (hunitInProof_7.trans hFW) coeffCondition_100 hWr hδ
    have hBallMembership_3 : integralIdentity_2 ν G ≤ sSup S := le_csSup hBddAboveEqBy_2 ⟨G, hAevalNeZero_5, hOneLeMul_4, rfl⟩
    refine ⟨F, hFW, hLinearIndependentGt, ?_⟩
    have h1 : integralIdentity_2 ν W ≤ 2 * integralIdentity_2 ν F + 4 * δ - integralIdentity_2 ν H := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hk.le
    push_cast
    linarith

theorem integralIdentityDistinct (hB : ElimInrCondition L t) (hSub : VSubmoduleCondition) (isWeightedHomogeneous_33 : VSubmoduleCondition_2) (quotInProof_4 : VSubmoduleCondition_3)
    (hBd : VSubmoduleCondition_4) (factorialInProof_9 : VSubmoduleCondition_6) (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (n : ℕ) :
    ∀ W : Submodule Ω V, SubmoduleSpanCondition_2 ν W → finrank Ω W = n + 1 → ∀ ε : ℝ, 0 < ε →
      ∃ v ∈ W, v ≠ 0 ∧ integralIdentity_2 ν W / ((n : ℝ) + 1) - ε ≤ arithmeticInProof_9 ν v := by
  induction n with
  | zero =>
    intro W hW hWr ε hε
    have hNeInProof : W ≠ ⊥ := by
      rintro rfl
      rw [finrank_bot] at hWr
      omega
    obtain ⟨v, hvImpl, hv0Impl⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNeInProof
    have : FiniteDimensional Ω W := Module.finite_of_finrank_eq_succ hWr
    have hvW : Ω ∙ v = W := Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hvImpl) (by rw [finrank_span_singleton hv0Impl, hWr])
    obtain ⟨-, hvl⟩ := isWeightedHomogeneous_33 L Ω t hB V V V ν W v hW hvImpl hv0Impl
    refine ⟨v, hvImpl, hv0Impl, ?_⟩
    rw [← hvl, hvW]
    simp only [Nat.cast_zero, zero_add, div_one]
    linarith
  | succ n ih =>
    intro W hW hWr ε hε
    obtain ⟨H, hHW, coeffCondition_100, differentiableOnBall_4⟩ :=
      finrankEqIntegralIdentity hB hSub isWeightedHomogeneous_33 quotInProof_4 hBd factorialInProof_9 ν n W hW hWr (ε / 2) (half_pos hε)
    obtain ⟨v, hvImpl, hv0Impl, hValuationPolynomial⟩ :=
      ih H (hSub L Ω t hB V V V ν W H hW hHW) coeffCondition_100 (ε / 2) (half_pos hε)
    refine ⟨v, hHW hvImpl, hv0Impl, ?_⟩
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hq : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
    have hpq : 1 ≤ ((n : ℝ) + 1 + 1) * ((n : ℝ) + 1) := by nlinarith
    have key : integralIdentity_2 ν W / ((n : ℝ) + 1 + 1) - integralIdentity_2 ν H / ((n : ℝ) + 1) ≤ ε / 2 := by
      rw [div_sub_div _ _ hq.ne' hp.ne', div_le_iff₀ (by positivity)]
      nlinarith
    push_cast
    linarith

end Arithmetic.FunctionFieldCurves.FiniteOfFinrankEqSuccKerMkQTheory

namespace Arithmetic.FunctionFieldCurves

open Module

theorem factorialHW : ValuationConditionVSubmodule_13 := by
  intro _ _ hSub _ isWeightedHomogeneous_33 quotInProof_4 hBd _ factorialInProof_9 L Ω _ _ _ t hB V _ _ _ _ _ _ _ _ ν W ε hW hPolynomialGtAlgebraMap hε
  have hW' := hW
  obtain ⟨-, N, r, e, he, -⟩ := hW'
  have : FiniteDimensional Ω W := he ▸ FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  have hpos : 0 < finrank Ω W := by
    rw [pos_iff_ne_zero]
    intro h
    exact hPolynomialGtAlgebraMap (Submodule.finrank_eq_zero.mp h)
  obtain ⟨n, hn⟩ : ∃ n, finrank Ω W = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  obtain ⟨v, hvImpl, hv0Impl, hValuationPolynomial⟩ :=
    FiniteOfFinrankEqSuccKerMkQTheory.integralIdentityDistinct hB hSub isWeightedHomogeneous_33 quotInProof_4 hBd factorialInProof_9 ν n W hW hn ε hε
  refine ⟨v, hvImpl, hv0Impl, ?_⟩
  rw [hn]
  push_cast
  exact hValuationPolynomial

end Arithmetic.FunctionFieldCurves
