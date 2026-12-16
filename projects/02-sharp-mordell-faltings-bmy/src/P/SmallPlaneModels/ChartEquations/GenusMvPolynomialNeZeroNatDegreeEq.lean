module
public import P.SmallPlaneModels.ChartEquations.Congr
public import P.SmallPlaneModels.ChartEquations.ResultantDerivativeNeMonic
public import P.SmallPlaneModels.DifferentialsAndResidues.FinrankEqGenus

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [submoduleInProof_4 k K]

structure GenusMvPolynomialNeZeroNatDegreeEq (ξ s : K) (π : k[X]) (d : ℕ) {r : ℕ} (a : Fin r → k) : Prop where
  genusBound : 2 ≤ genusImpl k K
  mvPolynomialInProof_17 : CoeffSubfieldCondition k ξ
  ne_zero : s ≠ 0
  zeroAddEq : (natDegreeBound k ξ)⁻ = natDegreeBound k s + ((4 : ℕ) : ℤ) • supportValuationSubring k ξ
  formallyUnramifiedLocalization : ∀ P : valuationSubringInProof k K, -1 ≤ P.valuationIdentity ξ
  monic : π.Monic
  natDegree_eq : π.natDegree = d
  pos : 0 < d
  injective : Function.Injective a
  branch : ∀ P : valuationSubringInProof k K, P.1 ξ ≤ 1 → (∀ i, P.ev (aeval ξ π) ≠ a i) →
    P.valuationIdentity (aeval ξ π - algebraMap k K (P.ev (aeval ξ π))) = 1

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem valuationIdentityIdentity_124 (P : valuationSubringInProof k K) {ι : Type} (u : Finset ι) (f : ι → K) :
    (∀ i ∈ u, f i ≠ 0) → P.valuationIdentity (∏ i ∈ u, f i) = ∑ i ∈ u, P.valuationIdentity (f i) := by
  classical
  refine Finset.induction_on u (fun _ => by simp [valuationSubringInProof.valuationIdentity]) ?_
  intro j u hj ih hf
  have hj0 := hf j (Finset.mem_insert_self j u)
  have hu : ∀ i ∈ u, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
  rw [Finset.prod_insert hj, Finset.sum_insert hj, P.orderIdentity_2 hj0 (Finset.prod_ne_zero_iff.2 hu), ih hu]

private theorem maxIdentity_34 (f : K) (P : valuationSubringInProof k K) : (natDegreeBound k f)⁻ P = max (-P.valuationIdentity f) 0 := by
  simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply, valuationIdentityIdentity_3]

private theorem maxIdentity_91 (f : K) (P : valuationSubringInProof k K) : (natDegreeBound k f)⁺ P = max (P.valuationIdentity f) 0 := by
  simp only [posPart_def, Finsupp.sup_apply, Finsupp.zero_apply, valuationIdentityIdentity_3]

omit [submoduleInProof_4 k K] in
private theorem transcendentalAlgebraMap_7 {t : K} (ht : Transcendental k t) (b : k) :
    Transcendental k (t - algebraMap k K b) := by
  rw [transcendentalIffRange] at ht ⊢
  rintro ⟨c, hc⟩
  exact ht ⟨c + b, by rw [map_add, hc, sub_add_cancel]⟩

private theorem valuationIdentityEqNatDegree_2 {x : K} {π : k[X]}
    (hπ : 0 < π.natDegree) (P : valuationSubringInProof k K) (hP : P.valuationIdentity x = -1) (b : k) :
    P.valuationIdentity (aeval x π - algebraMap k K b) = -π.natDegree := by
  have e := congrArg (fun D : Dv k K => D P) (aevalEqNatDegree (π := π - C b) x (by rwa [natDegree_sub_C]))
  simp only [maxIdentity_34, Finsupp.smul_apply, smul_eq_mul, map_sub, aeval_C, natDegree_sub_C, hP] at e
  have hd : (0 : ℤ) < π.natDegree := by exact_mod_cast hπ
  rw [neg_neg, max_eq_left zero_le_one, mul_one] at e
  omega

variable [CharZero k] {ξ s η : K} {π : k[X]} {r d m w : ℕ} {a : Fin r → k}

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem GenusMvPolynomialNeZeroNatDegreeEq.derivativeNeZero (h : GenusMvPolynomialNeZeroNatDegreeEq ξ s π d a) : aeval ξ (derivative π) ≠ 0 := by
  have hd : derivative π ≠ 0 := fun e => by
    have := Polynomial.derivative_eq_zero.1 e
    have := h.pos
    rw [h.natDegree_eq] at *
    omega
  exact fun e => h.mvPolynomialInProof_17.1 ⟨_, hd, e⟩

theorem GenusMvPolynomialNeZeroNatDegreeEq.valuationSubringDistinct (h : GenusMvPolynomialNeZeroNatDegreeEq ξ s π d a) (hm : r * d ≤ m) (hw : w + 1 = 4 * m)
    (hη : η * aeval ξ (derivative π) = (∏ i, (aeval ξ π - algebraMap k K (a i))) * s ^ m) :
    η ≠ 0 ∧ η ∈ submoduleInProof_62 k ξ w ∧ ∀ (P : valuationSubringInProof k K) (i : Fin r), P.1 (aeval ξ π - algebraMap k K (a i)) < 1 →
      P.valuationIdentity η + w * supportValuationSubring k ξ P = 1 := by
  have hξ := h.mvPolynomialInProof_17
  have hπ : 0 < π.natDegree := h.natDegree_eq ▸ h.pos
  set t := aeval ξ π with adicAbvAddLeMax_2
  have htrImpl : Transcendental k t := (transcendentalEqNatDegree hξ.1 hπ).1
  have hdt : derivationRatFunc k ξ t = aeval ξ (derivative π) := by
    rw [adicAbvAddLeMax_2, Derivation.map_aeval, oneIdentity_3 hξ, smul_eq_mul, mul_one]
  have htsImpl : CoeffSubfieldCondition k t := (iffMulIdentityOneIdentity hξ).2 (hdt ▸ h.derivativeNeZero)
  have hsub : ∀ c : k, t - algebraMap k K c ≠ 0 := fun c e =>
    transcendentalIffRange.1 htrImpl ⟨c, (sub_eq_zero.1 e).symm⟩
  have hprodImpl : ∏ i, (t - algebraMap k K (a i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hsub _
  have hValueNonneg_21 : η ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hη
    exact mul_ne_zero hprodImpl (pow_ne_zero _ h.ne_zero) hη.symm
  have key : ∀ P : valuationSubringInProof k K, P.valuationIdentity η + w * supportValuationSubring k ξ P =
      ∑ i, P.valuationIdentity (t - algebraMap k K (a i)) + m * max (-P.valuationIdentity ξ) 0 - valuationIdentity_12 k t P := by
    intro P
    have e1 := congrArg P.valuationIdentity hη
    rw [P.orderIdentity_2 hValueNonneg_21 h.derivativeNeZero, P.orderIdentity_2 hprodImpl (pow_ne_zero _ h.ne_zero),
      valuationIdentityIdentity_124 P _ _ fun i _ => hsub _, ← zpow_natCast, P.valuationIdentityIdentity] at e1
    have e2 := congrArg (fun D : Dv k K => D P) (addIdentity_43 hξ htsImpl)
    simp only [Finsupp.add_apply, valuationIdentityIdentity_3, supportValuationSubringEq htsImpl, hdt] at e2
    have e3Impl := congrArg (fun D : Dv k K => D P) h.zeroAddEq
    simp only [maxIdentity_34, Finsupp.add_apply, Finsupp.smul_apply, valuationIdentityIdentity_3, smul_eq_mul] at e3Impl
    have hw' : (w : ℤ) + 1 = 4 * m := by exact_mod_cast hw
    linear_combination e1 + e2 - (m : ℤ) * e3Impl + supportValuationSubring k ξ P * hw'
  have main : ∀ P : valuationSubringInProof k K, 0 ≤ P.valuationIdentity η + w * supportValuationSubring k ξ P ∧
      ∀ i, P.1 (t - algebraMap k K (a i)) < 1 → P.valuationIdentity η + w * supportValuationSubring k ξ P = 1 := by
    intro P
    rw [key P]
    rcases le_or_gt (P.1 ξ) 1 with hx1 | hx1
    · have hN : max (-P.valuationIdentity ξ) 0 = 0 := by
        have := (P.vAddIffValuation ξ).2 hx1
        omega
      have ht1Impl : P.1 t ≤ 1 := aevalLeOne P hx1 π
      set c := P.ev t with submoduleInProof_696
      have hc := P.specMapIdentity ht1Impl
      have he := (P.valuationIdentityPos (hsub c)).2 hc
      have hD : valuationIdentity_12 k t P = P.valuationIdentity (t - algebraMap k K c) - 1 := by
        have := (valuationIdentityDistinct_2 P (hsub c) (by exact_mod_cast he.ne')).2
        rwa [map_sub, Derivation.map_algebraMap, sub_zero] at this
      have hreg : ∀ i, 0 ≤ P.valuationIdentity (t - algebraMap k K (a i)) := fun i =>
        (P.vAddIffValuation _).2 ((P.1.map_sub _ _).trans (max_le ht1Impl (algebraMapLeOne P _)))
      have hat : ∀ j, c = a j →
          ∑ i, P.valuationIdentity (t - algebraMap k K (a i)) = P.valuationIdentity (t - algebraMap k K c) := by
        intro j hj
        rw [Finset.sum_eq_single j, hj]
        · intro i _ hij
          have hNeInProof : a j - a i ≠ 0 := sub_ne_zero.2 fun e => hij (h.injective e).symm
          have e : t - algebraMap k K (a i) = algebraMap k K (a j - a i) + (t - algebraMap k K c) := by
            rw [hj, map_sub]
            ring
          have hvImpl : P.1 (t - algebraMap k K (a i)) = 1 := by
            rw [e, P.1.map_add_eq_of_lt_left (by rw [P.2.2 _ hNeInProof]; exact hc), P.2.2 _ hNeInProof]
          simp [valuationSubringInProof.valuationIdentity, hvImpl]
        · simp
      refine ⟨?_, fun i hi => ?_⟩
      · by_cases hc' : ∃ j, c = a j
        · obtain ⟨j, hj⟩ := hc'
          rw [hat j hj, hN, hD]
          omega
        · simp only [not_exists] at hc'
          have h1 := h.branch P hx1 hc'
          rw [hD, h1, hN]
          simpa using Finset.sum_nonneg fun i _ => hreg i
      · rw [hat i (P.optionEquivLeftEqAeval hi), hN, hD]
        omega
    · have hneg : P.valuationIdentity ξ < 0 := by
        by_contra hc
        exact (not_le.2 hx1) ((P.vAddIffValuation ξ).1 (not_lt.1 hc))
      have hx := h.formallyUnramifiedLocalization P
      have hxe : P.valuationIdentity ξ = -1 := by omega
      have hp : ∀ b : k, P.valuationIdentity (t - algebraMap k K b) = -d := fun b => by
        rw [valuationIdentityEqNatDegree_2 hπ P hxe b, h.natDegree_eq]
      have hD : valuationIdentity_12 k t P = -d - 1 := by
        have ht0Impl : t ≠ 0 := by simpa using hsub 0
        have hSubmoduleGtSubmoduleCard : P.valuationIdentity t = -d := by simpa using hp 0
        have := (valuationIdentityDistinct_2 P ht0Impl (by rw [hSubmoduleGtSubmoduleCard]; push_cast; exact neg_ne_zero.2 (Nat.cast_ne_zero.2 h.pos.ne'))).2
        rw [valuationIdentity_12, this, hSubmoduleGtSubmoduleCard]
      have hm' : (r : ℤ) * d ≤ m := by exact_mod_cast hm
      simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hD, hxe]
      refine ⟨by norm_num; nlinarith, fun i hi => ?_⟩
      have := (P.valuationIdentityPos (hsub _)).2 hi
      rw [hp] at this
      omega
  refine ⟨hValueNonneg_21, ?_, fun P i hi => (main P).2 i hi⟩
  rw [submoduleInProof_62, valuationIdentityIff_3 hValueNonneg_21]
  intro P
  have := (main P).1
  simp only [Finsupp.smul_apply, smul_eq_mul]
  linarith

omit [CharZero k] in
theorem GenusMvPolynomialNeZeroNatDegreeEq.detLogIff (h : GenusMvPolynomialNeZeroNatDegreeEq ξ s π d a) (b : k) :
    aeval ξ π - algebraMap k K b ≠ 0 ∧
      (natDegreeBound k (aeval ξ π - algebraMap k K b))⁺.degree = ((8 * genusImpl k K - 8) * d : ℕ) ∧
      (∀ P : valuationSubringInProof k K, P.valuationIdentity (aeval ξ π - algebraMap k K b) ≤ ((8 * genusImpl k K - 8) * d : ℕ)) ∧
      Finite {P : valuationSubringInProof k K // P.1 (aeval ξ π - algebraMap k K b) < 1} ∧
      Nat.card {P : valuationSubringInProof k K // P.1 (aeval ξ π - algebraMap k K b) < 1} ≤ (8 * genusImpl k K - 8) * d := by
  have hξ := h.mvPolynomialInProof_17
  have hπ : 0 < π.natDegree := h.natDegree_eq ▸ h.pos
  obtain ⟨htrImpl, hfin⟩ := transcendentalEqNatDegree hξ.1 hπ
  have hs := transcendentalAlgebraMap_7 htrImpl b
  have rEqZero : aeval ξ π - algebraMap k K b ≠ 0 := fun e => hs (e ▸ isAlgebraic_zero)
  have hdegImpl : (finrank k⟮ξ⟯ K : ℤ) = 8 * genusImpl k K - 8 := by
    rw [← degreeEqFinrank hξ.1, h.zeroAddEq, map_add, pderivLeTotalDegree, zero_add, map_zsmul, (degreeEqGenus hξ).1, smul_eq_mul]
    push_cast
    ring
  have hg := h.genusBound
  have hrank : finrank k⟮aeval ξ π⟯ K = (8 * genusImpl k K - 8) * d := by
    have : finrank k⟮ξ⟯ K = 8 * genusImpl k K - 8 := by omega
    rw [hfin, h.natDegree_eq, this, mul_comm]
  have hFinrankEqGenus_2 : finrank k⟮aeval ξ π - algebraMap k K b⟯ K = (8 * genusImpl k K - 8) * d := by
    have e : k⟮aeval ξ π - algebraMap k K b⟯ = k⟮aeval ξ π⟯ := by
      rw [sub_eq_add_neg, ← map_neg, adjoin_simple_add_algebraMap]
    rw [e, hrank]
  set f := aeval ξ π - algebraMap k K b with eNNReal_17
  have hsupp : {P : valuationSubringInProof k K | P.1 f < 1} ⊆ ((natDegreeBound k f)⁺.support : Set (valuationSubringInProof k K)) := by
    intro P hP
    rw [Finset.mem_coe, Finsupp.mem_support_iff, maxIdentity_91]
    have := (P.valuationIdentityPos rEqZero).2 hP
    omega
  have hcard : ((natDegreeBound k f)⁺.support.card : ℤ) ≤ (natDegreeBound k f)⁺.degree := by
    rw [Finsupp.degree_apply, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun P hP => ?_
    have := Finsupp.mem_support_iff.1 hP
    rw [maxIdentity_91] at this ⊢
    push_cast
    omega
  refine ⟨rEqZero, by rw [degreeEqFinrank_2 hs, hFinrankEqGenus_2], fun P => hrank ▸ valuationIdentityLeFinrank htrImpl P b,
    ((natDegreeBound k f)⁺.support.finite_toSet.subset hsupp).to_subtype, ?_⟩
  have hmono : Nat.card {P : valuationSubringInProof k K // P.1 f < 1} ≤ (natDegreeBound k f)⁺.support.card := by
    have := Nat.card_mono (natDegreeBound k f)⁺.support.finite_toSet hsupp
    rw [Nat.card_coe_set_eq (s := ((natDegreeBound k f)⁺.support : Set (valuationSubringInProof k K))), Set.ncard_coe_finset] at this
    exact this
  have hd : (natDegreeBound k f)⁺.degree = (((8 * genusImpl k K - 8) * d : ℕ) : ℤ) := by rw [degreeEqFinrank_2 hs, hFinrankEqGenus_2]
  have : ((natDegreeBound k f)⁺.support.card : ℤ) ≤ (((8 * genusImpl k K - 8) * d : ℕ) : ℤ) := hd ▸ hcard
  exact hmono.trans (by exact_mod_cast this)

end Arithmetic.CurveReduction
