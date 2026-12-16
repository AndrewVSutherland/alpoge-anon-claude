module
public import P.SmallPlaneModels.BranchClasses.ValuationSubring3
public import P.SmallPlaneModels.BranchClasses.InjectiveInjectiveMvPolynomialEta
public import P.SmallPlaneModels.DifferentialsAndResidues.WithZeroBound
public import P.SmallPlaneModels.ChartEquations.ResultantDerivativeNeMonic

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [submoduleInProof_4 k K]

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem iEqJ_16 {t : K} {ι : Type} {a : ι → k} (ha : Function.Injective a) (P : valuationSubringInProof k K)
    {i j : ι} (hi : P.1 (t - algebraMap k K (a i)) < 1) (hj : P.1 (t - algebraMap k K (a j)) < 1) : i = j := by
  refine ha (sub_eq_zero.mp (by_contra fun hij => ?_))
  have h2 : algebraMap k K (a i - a j) = (t - algebraMap k K (a j)) - (t - algebraMap k K (a i)) := by
    rw [map_sub]; ring
  have h3 := lt_of_le_of_lt (Valuation.map_sub P.1 _ _) (max_lt hj hi)
  rw [← h2, P.2.2 _ hij] at h3
  exact lt_irrefl _ h3

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem aevalLeMax (P : valuationSubringInProof k K) {t : K} {n : ℤ} (hn : 0 ≤ n) (ht : P.1 t ≤ WithZero.exp n)
    {E : k[X]} {p : ℕ} (hE : E.natDegree ≤ p) : P.1 (aeval t E) ≤ WithZero.exp (p * n) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hE)]
  refine P.1.map_sum_le fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  refine (mul_le_of_le_one_left' (algebraMapLeOne P _)).trans ((pow_le_pow_left₀ zero_le ht i).trans ?_)
  rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul]
  have hip : (i : ℤ) ≤ p := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  exact mul_le_mul_of_nonneg_right hip hn

theorem DPosEtaTopIrredData.InjectiveInjectiveMvPolynomialEta.valuationSubringEqZero_9 {σ : DepTauCardDepData} {β : DPosEtaTopIrredData σ} {ξ : K} {sec : σ.mvPowerSeries_2 → K}
    {π : k[X]} {a : Fin β.r → k} (h : β.InjectiveInjectiveMvPolynomialEta ξ sec π a) (hξ : CoeffSubfieldCondition k ξ) (hd : (β.d : k) ≠ 0) {p : ℕ}
    {f : K} (hf : f ∈ submoduleInProof_62 k ξ (p + 1)) {E : k[X]} (hE : E.natDegree ≤ p) :
    ∑ i, valuationSubringInProof_13 k (aeval ξ π) (valuationSubringInProof_30 (aeval ξ π) (a i)
      (f / derivationRatFunc k ξ (aeval ξ π) ^ (p + 1) * aeval (aeval ξ π) E)) = 0 := by
  classical
  set t := aeval ξ π with adicAbvAddLeMax_2
  have ht : CoeffSubfieldCondition k t := h.mvPolynomialInProof_17
  have hD : derivationRatFunc k ξ t ≠ 0 := (iffMulIdentityOneIdentity hξ).1 ht
  have ht0Impl : ∀ c : k, t - algebraMap k K c ≠ 0 := fun c e =>
    ht.1 (by rw [sub_eq_zero.1 e]; exact isAlgebraic_algebraMap c)
  have hWt : ∀ P : valuationSubringInProof k K, supportValuationSubring k t P = supportValuationSubring k ξ P + P.valuationIdentity (derivationRatFunc k ξ t) := fun P => by
    have := congrArg (fun D : Dv k K => D P) (addIdentity_43 hξ ht)
    simpa only [Finsupp.add_apply, valuationIdentityIdentity_3] using this
  have hf' : f ∈ pImpl (((p + 1 : ℕ) : ℤ) • supportValuationSubring k ξ) := hf
  have hq : ∀ P : valuationSubringInProof k K, P.1 (f / derivationRatFunc k ξ t ^ (p + 1)) ≤ WithZero.exp (((p : ℤ) + 1) * supportValuationSubring k t P) := by
    intro P
    rcases eq_or_ne f 0 with rfl | rEqZero
    · simp
    have hpowImpl : (derivationRatFunc k ξ t ^ (p + 1))⁻¹ = derivationRatFunc k ξ t ^ (-((p + 1 : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
    have hNeInProof : (derivationRatFunc k ξ t ^ (p + 1))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hD)
    have hordImpl : P.valuationIdentity (f / derivationRatFunc k ξ t ^ (p + 1)) = P.valuationIdentity f - ((p : ℤ) + 1) * P.valuationIdentity (derivationRatFunc k ξ t) := by
      rw [div_eq_mul_inv, P.orderIdentity_2 rEqZero hNeInProof, hpowImpl, P.valuationIdentityIdentity]; push_cast; ring
    have hfP := (valuationIdentityIff_3 rEqZero).1 hf' P
    simp only [Finsupp.smul_apply, smul_eq_mul] at hfP
    push_cast at hfP
    rw [P.subtypeIdentity (div_ne_zero rEqZero (pow_ne_zero _ hD)), WithZero.exp_le_exp, hordImpl, hWt P]
    nlinarith [hfP]
  set g := f / derivationRatFunc k ξ t ^ (p + 1) * aeval t E with finitePlaceLog_9
  have hAlgebraMapStrictBound_4 : ∀ P : valuationSubringInProof k K, (∀ i, ¬P.1 (t - algebraMap k K (a i)) < 1) →
      P.1 g ≤ WithZero.exp (supportValuationSubring k t P) := by
    intro P hP
    rw [finitePlaceLog_9, map_mul]
    by_cases hSpecialisesEqBy_2 : P.1 ξ ≤ 1
    · have h0 : supportValuationSubring k t P = 0 := by rw [supportValuationSubringEq ht]; exact h.formallyUnramifiedLocalization P hSpecialisesEqBy_2 hP
      have hE1 : P.1 (aeval t E) ≤ 1 := aevalLeOne P (aevalLeOne P hSpecialisesEqBy_2 π) E
      have hqPImpl := hq P
      rw [h0, mul_zero, WithZero.exp_zero] at hqPImpl
      rw [h0, WithZero.exp_zero]
      exact mul_le_one' hqPImpl hE1
    · obtain ⟨-, hdegImpl⟩ := h.infinity P hSpecialisesEqBy_2
      have htne : t ≠ 0 := fun e => ht.1 (e ▸ isAlgebraic_zero)
      have hn : ((P.valuationIdentity t : ℤ) : k) ≠ 0 := by rw [hdegImpl]; push_cast; exact neg_ne_zero.2 hd
      have hW : supportValuationSubring k t P = -(β.d : ℤ) - 1 := by
        rw [supportValuationSubringEq ht, valuationIdentity_12, (valuationIdentityDistinct_2 P htne hn).2, hdegImpl]
      have hVolumeBound : P.1 (aeval t E) ≤ WithZero.exp (p * (β.d : ℤ)) :=
        aevalLeMax P (Int.natCast_nonneg _) (by rw [P.subtypeIdentity htne, hdegImpl, neg_neg]) hE
      refine (mul_le_mul' (hq P) hVolumeBound).trans ?_
      rw [← WithZero.exp_add, WithZero.exp_le_exp, hW]
      nlinarith [Int.natCast_nonneg p]
  have hmem : ∀ i, valuationSubringInProof_30 t (a i) g ∈ submoduleValuationSubring k K := fun i =>
    finsuppOnFinsetMem ((rangeStep_2 (ht0Impl (a i))).subset fun P hP => by
      simp only [Set.mem_ofPred_eq] at hP ⊢
      intro h1
      apply hP
      simp only [valuationSubringInProof_30, h1, lt_irrefl, ↓reduceIte, map_zero, zero_le])
  have hsum : (∑ i, valuationSubringInProof_30 t (a i) g) ∈ submoduleValuationSubring k K := Submodule.sum_mem _ fun i _ => hmem i
  have hrestImpl : ((fun _ => g) - ∑ i, valuationSubringInProof_30 t (a i) g) ∈ AdImpl (supportValuationSubring k t) := by
    show ∀ P, _
    intro P
    simp only [Pi.sub_apply, Finset.sum_apply]
    by_cases hP : ∃ i, P.1 (t - algebraMap k K (a i)) < 1
    · obtain ⟨i, hi⟩ := hP
      rw [Finset.sum_eq_single i (fun j _ hji => by
          simp only [valuationSubringInProof_30, show ¬P.1 (t - algebraMap k K (a j)) < 1 from
            fun hj => hji (iEqJ_16 h.injective P hj hi), ↓reduceIte])
        (fun hi' => absurd (Finset.mem_univ i) hi')]
      simp only [valuationSubringInProof_30, hi, ↓reduceIte, sub_self, map_zero, zero_le]
    · rw [not_exists] at hP
      rw [Finset.sum_eq_zero fun i _ => by simp only [valuationSubringInProof_30, hP i, ↓reduceIte], sub_zero]
      exact hAlgebraMapStrictBound_4 P hP
  have key := valuationSubringIdentity_6 ht (smulDefSmulMemMem g) hsum
  rw [valuationSubringEqZero_2 ht hrestImpl, valuationSubringEqZero ht] at key
  rw [← valuationSubringIdentity_11 ht _ fun i _ => hmem i]
  linear_combination key

end Arithmetic.CurveReduction
