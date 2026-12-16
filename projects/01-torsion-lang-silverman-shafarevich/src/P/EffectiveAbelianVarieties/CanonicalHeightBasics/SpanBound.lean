import P.EffectiveAbelianVarieties.CanonicalHeightBasics.CutOutInWeight
import P.EffectiveAbelianVarieties.CanonicalHeightBasics.ValuationBound
set_option autoImplicit false

noncomputable section
open MvPolynomial Matrix CanonicalHeights CanonicalHeights.P.MatrixIntermediateFieldCondition_6
open Fintype (card)

theorem CanonicalHeights.P.spanBound (canonicalHeights_6 : CanonicalHeights.FactorialAckCondition) (matrixInProof_125 : CanonicalHeights.MvPolynomialCardCondition_18) : CanonicalHeights.ValuationSubringVolumeCondition := by
  intro ι κ μ _ _ _ R δ β F G hR hz
  let s : κ ⊕ μ → MvPolynomial ι Q := Sum.elim (fun i => valuationBound_13 (F i)) fun i => valuationBound_13 (G i)
  obtain ⟨t, trdegBound_6, hm⟩ := matrixInProof_125 ι R (Set.range s) (by omega) (by
      rintro _ ⟨i | i, rfl⟩
      exacts [⟨δ, by omega, valuationBoundIsHomogeneous _⟩, ⟨β, by omega, valuationBoundIsHomogeneous _⟩]) fun y h =>
    hz y (funext fun i => (evalIdentity_242 y (G i)).symm.trans (h _ ⟨.inr i, rfl⟩))
      (funext fun i => (evalIdentity_242 y (F i)).symm.trans (h _ ⟨.inl i, rfl⟩))
  have x1 := canonicalHeights_6.2.1 1 R
  have x2Impl := canonicalHeights_6.2.2.1 1 R (mapDomainEqDegree 1 R) le_rfl
  rw [one_add_one_eq_two] at x2Impl
  generalize mapDomainEqDegree 1 R = x at trdegBound_6 x1 x2Impl
  generalize mapDomainEqDegree 2 R = Y at x2Impl ⊢
  have submoduleInProof_41 : 4 ≤ x ∧ card ι ≤ x ∧ δ ≤ x ∧ β ≤ x := by
    clear x2Impl
    omega
  have x0 : 0 < x := lt_of_lt_of_le four_pos submoduleInProof_41.1
  obtain ⟨W, _, _, c, γ, j, M, cW, c1, c2, c3Impl, hM, d0⟩ := sMemEval t s hm
  obtain ⟨n1, n2Impl⟩ := ackBound x t (card ι) (card W) submoduleInProof_41.1 trdegBound_6 submoduleInProof_41.2.1 cW
  replace n1 := n1.trans x2Impl
  replace n2Impl := n2Impl.trans x2Impl
  clear x2Impl
  refine ⟨M.det, d0, fun k hk => ?_, fun v => ?_⟩
  · rw [det_apply']
    refine sum_mem fun σ _ => mul_mem (intCast_mem k _) (prod_mem fun i _ => ?_)
    rw [hM]
    generalize j (σ i) = q
    rcases q with l | l
    exacts [monomialMemK k _ (fun w => hk (some (.inl (l, w)))) _ _, monomialMemK k _ (fun w => hk (some (.inr (l, w)))) _ _]
  have submoduleMatrix : 1 ≤ dNotMemAdjoin v (co F G) := (map_one v).ge.trans (leCiSupFiniteRangeLe v (co F G) none)
  have inlInr_2 := zero_le_one.trans submoduleMatrix
  have finrankEqSubmodule : ∀ e ≤ x, wt v (card ι ^ e) * dNotMemAdjoin v (co F G) ≤ wt v (x ^ x) * dNotMemAdjoin v (co F G) := fun e h =>
    mul_le_mul_of_nonneg_right (prodLeProdPowLePowLeftLe v ((Nat.pow_le_pow_left submoduleInProof_41.2.1 e).trans (Nat.pow_le_pow_right x0 h))) inlInr_2
  have en : ∀ a b, v (M a b) ≤ wt v (x ^ x) * dNotMemAdjoin v (co F G) := fun a b => by
    rw [hM]
    generalize j a = q
    rcases q with l | l
    · exact (monomialLeCard v (F l) _ inlInr_2 (fun w => leCiSupFiniteRangeLe v (co F G) (some (.inl (l, w)))) _ _).trans (finrankEqSubmodule δ submoduleInProof_41.2.2.1)
    · exact (monomialLeCard v (G l) _ inlInr_2 (fun w => leCiSupFiniteRangeLe v (co F G) (some (.inr (l, w)))) _ _).trans (finrankEqSubmodule β submoduleInProof_41.2.2.2)
  have E1Impl : 1 ≤ wt v (x ^ x) * dNotMemAdjoin v (co F G) := submoduleMatrix.trans (le_mul_of_one_le_left inlInr_2 (oneBound_78 v (pow_pos x0 x)))
  have tot : wt v (card W).factorial * (wt v (x ^ x) * dNotMemAdjoin v (co F G)) ^ card W ≤ wt v Y * dNotMemAdjoin v (co F G) ^ Y := by
    rw [mul_pow, ← mul_assoc, ← powIdentity_298]
    exact mul_le_mul (prodLeProdPowLePowLeftLe v n2Impl) (pow_le_pow_right₀ submoduleMatrix n1) (pow_nonneg inlInr_2 _) (valueNonneg_26 v _)
  generalize wt v (x ^ x) * dNotMemAdjoin v (co F G) = E at en E1Impl tot
  generalize wt v Y * dNotMemAdjoin v (co F G) ^ Y = K at tot ⊢
  refine ⟨(valuationBound_19 v M (fun _ => E) en).trans (by rw [Finset.prod_const, Finset.card_univ]; exact tot), fun y y0Impl hG => ?_⟩
  obtain ⟨i0, hi0Impl⟩ := Function.ne_iff.1 y0Impl
  have : Nonempty ι := ⟨i0⟩
  obtain ⟨i, hi⟩ : ∃ i, v (y i) = dNotMemAdjoin v y := exists_eq_ciSup_of_finite (f := fun i => v (y i))
  have m0 : 0 < dNotMemAdjoin v y := (v.pos hi0Impl).trans_le (leCiSupFiniteRangeLe v y i0)
  obtain ⟨w, hw⟩ := c2 (Finsupp.single i t) (Finsupp.degree_single _ _)
  obtain ⟨z, hz⟩ : ∃ z : W → Q, ∀ b, z b = eval y (monomial (c b) 1) := ⟨_, fun _ => rfl⟩
  have inrEqPow : v (z w) = dNotMemAdjoin v y ^ t := by rw [hz, hw, ← X_pow_eq_monomial, map_pow, eval_X, map_pow, hi]
  have hom : ∀ (P : MvPolynomial ι Q) d, P.IsHomogeneous d → ∑ b, z b • P.coeff (c b) = if d = t then eval y P else 0 := fun P d hP => by
    split_ifs with q
    · rw [q] at hP
      refine Eq.trans ?_ (congrArg (eval y) (c3Impl P hP)).symm
      rw [map_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [hz, eval_monomial, eval_monomial, one_mul, smul_eq_mul, mul_comm]
    · exact Finset.sum_eq_zero fun b _ => by rw [hP.coeff_eq_zero fun e => q (e.symm.trans (c1 b)), smul_zero]
  have constantZeroImpl : 0 ≤ dNotMemAdjoin v y ^ t * dNotMemAdjoin v (F *ᵥ optionEquivLeftEqZero δ y) / dNotMemAdjoin v y ^ δ :=
    div_nonneg (mul_nonneg (pow_pos m0 t).le (valueNonneg_110 v _)) (pow_pos m0 δ).le
  have hb : ∀ a, v (∑ b, z b • M a b) ≤ dNotMemAdjoin v y ^ t * dNotMemAdjoin v (F *ᵥ optionEquivLeftEqZero δ y) / dNotMemAdjoin v y ^ δ := fun a => by
    simp only [hM]
    generalize j a = q
    rcases q with l | l
    · change v (∑ b, z b • (monomial (γ a) 1 * valuationBound_13 (F l)).coeff (c b)) ≤ _
      rw [hom _ _ ((isHomogeneous_monomial 1 rfl).mul (valuationBoundIsHomogeneous (F l)))]
      split_ifs with q
      · rw [map_mul, map_mul, evalIdentity_242, le_div_iff₀ (pow_pos m0 δ), ← q, pow_add, mul_right_comm]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (localResolutionDataMatrix v y _) (pow_pos m0 δ).le) (leCiSupFiniteRangeLe v (F *ᵥ optionEquivLeftEqZero δ y) l) (v.nonneg _)
          (mul_nonneg (pow_pos m0 _).le (pow_pos m0 δ).le)
      · exact (map_zero v).trans_le constantZeroImpl
    · change v (∑ b, z b • (monomial (γ a) 1 * valuationBound_13 (G l)).coeff (c b)) ≤ _
      rw [hom _ _ ((isHomogeneous_monomial 1 rfl).mul (valuationBoundIsHomogeneous (G l)))]
      have g0Impl : G l ⬝ᵥ optionEquivLeftEqZero β y = 0 := congrFun hG l
      rw [map_mul, evalIdentity_242, g0Impl, mul_zero, ite_self]
      exact (map_zero v).trans_le constantZeroImpl
  have dl := valuationBound_19 v (M.updateCol w fun a => ∑ b, z b • M a b)
    (fun b => E * if b = w then dNotMemAdjoin v y ^ t * dNotMemAdjoin v (F *ᵥ optionEquivLeftEqZero δ y) / dNotMemAdjoin v y ^ δ else 1) fun a b => by
      rw [updateCol_apply]
      split_ifs
      · exact (hb a).trans (le_mul_of_one_le_left constantZeroImpl E1Impl)
      · exact (en a b).trans_eq (mul_one E).symm
  rw [det_updateCol_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_ite_eq', if_pos (Finset.mem_univ _),
    smul_eq_mul, map_mul, inrEqPow, ← mul_assoc] at dl
  have d2 := dl.trans (mul_le_mul_of_nonneg_right tot constantZeroImpl)
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos m0 δ), mul_assoc, mul_left_comm K] at d2
  exact le_of_mul_le_mul_left d2 (pow_pos m0 t)
