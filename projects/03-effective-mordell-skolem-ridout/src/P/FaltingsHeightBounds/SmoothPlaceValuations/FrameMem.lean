module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ArithmeticAbelianHeightsCondition

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces.IsAlgClosedValuationCondition
open Dual Polynomial
open scoped NNReal

private lemma isUnitIff_7 {K : Type*} [Field K] (w : Valuation K ℝ≥0)
    (a : w.valuationSubring) : IsUnit a ↔ w a = 1 := by
  have ha : w a ≤ 1 := a.2
  constructor
  · rintro ha'
    obtain ⟨b, hb⟩ := ha'.exists_right_inv
    have hK : (a : K) * (b : K) = 1 := by
      have := congrArg (fun x : w.valuationSubring => (x : K)) hb
      simpa using this
    have hb1 : w b ≤ 1 := b.2
    by_contra hNeInProof
    have hlt := mul_lt_one_of_nonneg_of_lt_one_left zero_le (lt_of_le_of_ne ha hNeInProof) hb1
    rw [← map_mul, hK, map_one] at hlt
    exact lt_irrefl _ hlt
  · intro h
    have hNeInProof : (a : K) ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact zero_ne_one h
    let b : w.valuationSubring := ⟨(a : K)⁻¹, by
      show w (a : K)⁻¹ ≤ 1
      rw [map_inv₀, h, inv_one]⟩
    have hab : a * b = 1 := Subtype.ext (by simp [b, mul_inv_cancel₀ hNeInProof])
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, rfl⟩

private lemma isLocalRingIff_3 {K : Type*} [Field K] (w : Valuation K ℝ≥0) (a : w.valuationSubring) :
    IsLocalRing.residue _ a = 0 ↔ w a < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnitIff_7]
  exact ⟨fun h => lt_of_le_of_ne a.2 h, ne_of_lt⟩

private lemma isLocalRingIff {K : Type*} [Field K] (w : Valuation K ℝ≥0) (a : w.valuationSubring) :
    IsLocalRing.residue _ a ≠ 0 ↔ w a = 1 := by
  rw [Ne, isLocalRingIff_3]
  exact ⟨fun h => le_antisymm a.2 (not_lt.1 h), fun h => by rw [h]; exact lt_irrefl 1⟩

private lemma qEqProd {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K)
    (q : A[X]) (hq : q.Monic) : ∃ s : Multiset A, q = (s.map fun a => X - C a).prod := by
  classical
  set p := q.map (algebraMap A K) with hp
  have pm : p.Monic := hq.map _
  have hroots : ∀ α ∈ p.roots, ∃ a : A, algebraMap A K a = α := by
    intro α hα
    have hint : IsIntegral A α :=
      ⟨q, hq, by rw [← Polynomial.eval_map]; exact (Polynomial.mem_roots pm.ne_zero).1 hα⟩
    exact IsIntegrallyClosed.isIntegral_iff.1 hint
  let lift : K → A := fun α => if h : ∃ a : A, algebraMap A K a = α then h.choose else 0
  obtain ⟨sAImpl, hs⟩ : ∃ sAImpl : Multiset A, sAImpl.map (algebraMap A K) = p.roots := by
    refine ⟨p.roots.map lift, ?_⟩
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id p.roots]
    refine Multiset.map_congr rfl fun α hα => ?_
    simp only [Function.comp_apply, lift, dif_pos (hroots α hα), id]
    exact (hroots α hα).choose_spec
  refine ⟨sAImpl, Polynomial.map_injective (algebraMap A K) (fun a b h => Subtype.ext h) ?_⟩
  calc q.map (algebraMap A K) = (p.roots.map fun a => X - C a).prod :=
        (prod_multiset_X_sub_C_of_monic_of_roots_card_eq pm IsAlgClosed.card_roots_eq_natDegree).symm
    _ = _ := by
        rw [← hs, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
        congr 1
        refine Multiset.map_congr rfl fun a _ => ?_
        simp

private lemma evalEqIsLocalRing {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K)
    (q : A[X]) (hq : IsUnit q.leadingCoeff) (e : A) (he : IsLocalRing.residue A (q.eval e) = 0) :
    ∃ z, q.eval z = 0 ∧ IsLocalRing.residue A z = IsLocalRing.residue A e := by
  obtain ⟨u, hu⟩ := hq
  have hm : (C ((u⁻¹ : Aˣ) : A) * q).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  obtain ⟨s, hs⟩ := qEqProd A _ hm
  have key : ∀ x, (C ((u⁻¹ : Aˣ) : A) * q).eval x = (s.map fun a => x - a).prod := by
    intro x
    rw [hs, eval_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp
  have h0 : IsLocalRing.residue A ((s.map fun a => e - a).prod) = 0 := by
    rw [← key, eval_mul, eval_C, map_mul, he, mul_zero]
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map, Multiset.mem_map] at h0
  obtain ⟨a, ha, hae⟩ := h0
  refine ⟨a, ?_, ?_⟩
  · have h := key a
    rw [eval_mul, eval_C, Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨a, ha, sub_self a⟩)] at h
    exact (mul_eq_zero.1 h).resolve_left (Units.ne_zero _)
  · simp only [Function.comp_apply, map_sub] at hae
    exact (sub_eq_zero.1 hae).symm

variable {F Ω : Type} [Field F] [Field Ω] [Algebra AlgebraicClosureCarrier F] [Algebra AlgebraicClosureCarrier Ω] {g : ℕ} {s : FieldPointAbsoluteValueStrictData}
  {v : Valuation F ℝ≥0} {w : Valuation Ω ℝ≥0} {ι : v.valuationSubring →+* IsLocalRing.ResidueField w.valuationSubring}
  {T : Fin g → F} {t : Fin g → Ω}

private structure ValuationValuationSubringIsLocalData (s : FieldPointAbsoluteValueStrictData) (v : Valuation F ℝ≥0) (w : Valuation Ω ℝ≥0)
    (ι : v.valuationSubring →+* IsLocalRing.ResidueField w.valuationSubring) (T : Fin g → F) (t : Fin g → Ω) :
    Prop where
  hAlgebraMapIdentity_6 : ∀ c, v (algebraMap AlgebraicClosureCarrier F c) = s.v c
  hAlgebraMapIdentity_7 : ∀ c, w (algebraMap AlgebraicClosureCarrier Ω c) = s.v c
  hOneBound_21 : ∀ i, v (T i) ≤ 1
  hOneBound_20 : ∀ i, w (t i) ≤ 1
  res_const : ∀ c h h', ι ⟨algebraMap AlgebraicClosureCarrier F c, h⟩ = IsLocalRing.residue _ ⟨algebraMap AlgebraicClosureCarrier Ω c, h'⟩
  hIsLocalRingIdentity : ∀ i h h', ι ⟨T i, h⟩ = IsLocalRing.residue _ ⟨t i, h'⟩
  zero_iff : ∀ x, ι x = 0 ↔ v x < 1
  algebraicIndependentIdentity : ContinuousOnPtsCondition s.v v T

private lemma exists_liftImpl (P : MvPolynomial (Fin g) AlgebraicClosureCarrier) (hP : ∀ d, s.v (P.coeff d) ≤ 1) :
    ∃ P' : MvPolynomial (Fin g) s.v.valuationSubring, MvPolynomial.map s.v.valuationSubring.subtype P' = P := by
  classical
  refine ⟨∑ d ∈ P.support, MvPolynomial.monomial d ⟨P.coeff d, (Valuation.mem_valuationSubring_iff _ _).2 (hP d)⟩,
    ?_⟩
  rw [map_sum]
  conv_rhs => rw [P.as_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.map_monomial]
  rfl

private lemma ValuationValuationSubringIsLocalData.valuationLeMul (D : ValuationValuationSubringIsLocalData s v w ι T t) (P : MvPolynomial (Fin g) AlgebraicClosureCarrier)
    (hP : ∀ d, s.v (P.coeff d) ≤ 1) :
    ∃ h h', ι ⟨MvPolynomial.aeval T P, h⟩ = IsLocalRing.residue _ ⟨MvPolynomial.aeval t P, h'⟩ := by
  obtain ⟨P', rfl⟩ := exists_liftImpl P hP
  let φv : s.v.valuationSubring →+* v.valuationSubring := (algebraMap AlgebraicClosureCarrier F).restrict _ _ fun c hc => by
    rw [Valuation.mem_valuationSubring_iff] at hc ⊢; rw [D.hAlgebraMapIdentity_6]; exact hc
  let valuationSubringAlgebraMap_8 : s.v.valuationSubring →+* w.valuationSubring := (algebraMap AlgebraicClosureCarrier Ω).restrict _ _ fun c hc => by
    rw [Valuation.mem_valuationSubring_iff] at hc ⊢; rw [D.hAlgebraMapIdentity_7]; exact hc
  let artinLSeriesFilter : Fin g → v.valuationSubring := fun i => ⟨T i, D.hOneBound_21 i⟩
  let mapDomainEqDegree : Fin g → w.valuationSubring := fun i => ⟨t i, D.hOneBound_20 i⟩
  have eT : ((MvPolynomial.eval₂ φv artinLSeriesFilter P' : v.valuationSubring) : F) =
      MvPolynomial.aeval T (MvPolynomial.map s.v.valuationSubring.subtype P') := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left v.valuationSubring.subtype φv artinLSeriesFilter P'
  have etaleLam : ((MvPolynomial.eval₂ valuationSubringAlgebraMap_8 mapDomainEqDegree P' : w.valuationSubring) : Ω) =
      MvPolynomial.aeval t (MvPolynomial.map s.v.valuationSubring.subtype P') := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left w.valuationSubring.subtype valuationSubringAlgebraMap_8 mapDomainEqDegree P'
  have hvImpl : MvPolynomial.aeval T (MvPolynomial.map s.v.valuationSubring.subtype P') ∈ v.valuationSubring :=
    eT ▸ (MvPolynomial.eval₂ φv artinLSeriesFilter P').2
  have hw : MvPolynomial.aeval t (MvPolynomial.map s.v.valuationSubring.subtype P') ∈ w.valuationSubring :=
    etaleLam ▸ (MvPolynomial.eval₂ valuationSubringAlgebraMap_8 mapDomainEqDegree P').2
  refine ⟨hvImpl, hw, ?_⟩
  have submatrixEqMul : (⟨_, hvImpl⟩ : v.valuationSubring) = MvPolynomial.eval₂ φv artinLSeriesFilter P' := Subtype.ext eT.symm
  have kw : (⟨_, hw⟩ : w.valuationSubring) = MvPolynomial.eval₂ valuationSubringAlgebraMap_8 mapDomainEqDegree P' := Subtype.ext etaleLam.symm
  rw [submatrixEqMul, kw, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext fun c => D.res_const c.1 _ _
  · funext i
    exact D.hIsLocalRingIdentity i _ _

private lemma ValuationValuationSubringIsLocalData.mvPolynomialIdentity (D : ValuationValuationSubringIsLocalData s v w ι T t) (P : MvPolynomial (Fin g) AlgebraicClosureCarrier)
    (hP : ∀ d, s.v (P.coeff d) ≤ 1) (h1 : v (MvPolynomial.aeval T P) = 1) :
    w (MvPolynomial.aeval t P) = 1 ∧
      ∃ h h', ι ⟨MvPolynomial.aeval T P, h⟩ = IsLocalRing.residue _ ⟨MvPolynomial.aeval t P, h'⟩ := by
  obtain ⟨h, h', e⟩ := D.valuationLeMul P hP
  refine ⟨?_, h, h', e⟩
  have hNeInProof : ι ⟨_, h⟩ ≠ 0 := fun h0 => (ne_of_lt ((D.zero_iff _).1 h0)) h1
  rw [e] at hNeInProof
  exact (isLocalRingIff w _).1 hNeInProof

private lemma evalIff (hG : ContinuousOnPtsCondition s.v v T) (P : MvPolynomial (Fin g) AlgebraicClosureCarrier) (hP : P ≠ 0) :
    ∃ c : AlgebraicClosureCarrier, c ≠ 0 ∧ (∀ d, s.v ((MvPolynomial.C c⁻¹ * P).coeff d) ≤ 1) ∧
      v (MvPolynomial.aeval T (MvPolynomial.C c⁻¹ * P)) = 1 := by
  classical
  obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_max_image P.support (fun d => s.v (P.coeff d))
    (MvPolynomial.support_nonempty.2 hP)
  have hc : P.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
  have hscImpl : s.v (P.coeff d₀) ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have hcoImpl : ∀ d, s.v ((MvPolynomial.C (P.coeff d₀)⁻¹ * P).coeff d) ≤ 1 := by
    intro d
    rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    by_cases hd : d ∈ P.support
    · rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 hscImpl), mul_one]
      exact hmax d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero, mul_zero]
      exact zero_le_one
  refine ⟨P.coeff d₀, hc, hcoImpl, ?_⟩
  rw [hG]
  refine le_antisymm (Finset.sup_le fun d _ => hcoImpl d) ?_
  have h1 : (MvPolynomial.C (P.coeff d₀)⁻¹ * P).coeff d₀ = 1 := by
    rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc]
  have hm : d₀ ∈ (MvPolynomial.C (P.coeff d₀)⁻¹ * P).support := by
    rw [MvPolynomial.mem_support_iff, h1]
    exact one_ne_zero
  calc (1 : ℝ≥0) = s.v ((MvPolynomial.C (P.coeff d₀)⁻¹ * P).coeff d₀) := by rw [h1, map_one]
    _ ≤ _ := Finset.le_sup (f := fun d => s.v ((MvPolynomial.C (P.coeff d₀)⁻¹ * P).coeff d)) hm

private lemma aevalIdentityLeMax (hG : ContinuousOnPtsCondition s.v v T) (P : MvPolynomial (Fin g) AlgebraicClosureCarrier) (hP : v (MvPolynomial.aeval T P) ≤ 1)
    (d) : s.v (P.coeff d) ≤ 1 := by
  classical
  by_cases hd : d ∈ P.support
  · rw [hG] at hP
    exact le_trans (Finset.le_sup (f := fun d => s.v (P.coeff d)) hd) hP
  · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
    exact zero_le_one

private lemma ValuationValuationSubringIsLocalData.mvPolynomialEqEval (D : ValuationValuationSubringIsLocalData s v w ι T t) (p q : MvPolynomial (Fin g) AlgebraicClosureCarrier) (hq : q ≠ 0) {x : F} {z : Ω}
    (hx : x * MvPolynomial.aeval T q = MvPolynomial.aeval T p) (hxv : v x ≤ 1)
    (hz : z * MvPolynomial.aeval t q = MvPolynomial.aeval t p) :
    w z ≤ 1 ∧ ∀ h h', ι ⟨x, h⟩ = IsLocalRing.residue _ ⟨z, h'⟩ := by
  obtain ⟨c, -, hq1Impl, hv1⟩ := evalIff D.algebraicIndependentIdentity q hq
  have hx1 : x * MvPolynomial.aeval T (MvPolynomial.C c⁻¹ * q) =
      MvPolynomial.aeval T (MvPolynomial.C c⁻¹ * p) := by
    rw [map_mul, map_mul, MvPolynomial.aeval_C, ← hx]
    ring
  have hz1Impl : z * MvPolynomial.aeval t (MvPolynomial.C c⁻¹ * q) =
      MvPolynomial.aeval t (MvPolynomial.C c⁻¹ * p) := by
    rw [map_mul, map_mul, MvPolynomial.aeval_C, ← hz]
    ring
  have hp1 : ∀ d, s.v ((MvPolynomial.C c⁻¹ * p).coeff d) ≤ 1 :=
    aevalIdentityLeMax D.algebraicIndependentIdentity _ (by rw [← hx1, map_mul, hv1, mul_one]; exact hxv)
  obtain ⟨hw1, hqv, hqw, eq⟩ := D.mvPolynomialIdentity _ hq1Impl hv1
  obtain ⟨hpvImpl, hAevalEqPow, epImpl⟩ := D.valuationLeMul _ hp1
  have hzw : w z ≤ 1 := by
    have h := congrArg w hz1Impl
    rw [map_mul, hw1, mul_one] at h
    rw [h]
    exact (Valuation.mem_valuationSubring_iff _ _).1 hAevalEqPow
  refine ⟨hzw, fun h h' => ?_⟩
  have ev : (⟨x, h⟩ : v.valuationSubring) * ⟨_, hqv⟩ = ⟨_, hpvImpl⟩ := Subtype.ext hx1
  have vAddRingChar : (⟨z, h'⟩ : w.valuationSubring) * ⟨_, hqw⟩ = ⟨_, hAevalEqPow⟩ := Subtype.ext hz1Impl
  have hNeInProof : IsLocalRing.residue _ (⟨_, hqw⟩ : w.valuationSubring) ≠ 0 := (isLocalRingIff w _).2 hw1
  apply mul_right_cancel₀ hNeInProof
  calc ι ⟨x, h⟩ * IsLocalRing.residue _ ⟨_, hqw⟩ = ι (⟨x, h⟩ * ⟨_, hqv⟩) := by rw [map_mul ι, eq]
    _ = IsLocalRing.residue _ (⟨z, h'⟩ * ⟨_, hqw⟩) := by rw [ev, epImpl, vAddRingChar]
    _ = _ := map_mul _ _ _

end Arithmetic.AbelianHeights.SmoothPlaces.IsAlgClosedValuationCondition

namespace Arithmetic.AbelianHeights.SmoothPlaces
open Dual Polynomial IsAlgClosedValuationCondition
open scoped NNReal

public theorem frameMem : FilterConditionFreeRingCondition_3 := by
  intro _ hAlgebraMapMembership subfieldInvFun F _ _ s v g Ω _ _ _ w ι ⟨T, hch⟩ hw hAlgebraMapNeRoot hAlgebraMapEqAeval_4
  have hT : ∀ i, v (T i) ≤ 1 := hch.frame.mem
  have hind : AlgebraicIndependent AlgebraicClosureCarrier T := hch.frame.basis.1
  have hvw : AlgebraMapCondition_9 s v := (subfieldInvFun F s v).1 hch.place
  choose t' ht' using fun i => IsLocalRing.residue_surjective (ι ⟨T i, hT i⟩)
  let t : Fin g → Ω := fun i => (t' i : Ω)
  have D : ValuationValuationSubringIsLocalData s v w ι T t :=
    { hAlgebraMapIdentity_6 := hch.place.const
      hAlgebraMapIdentity_7 := hw.1
      hOneBound_21 := hT
      hOneBound_20 := fun i => (t' i).2
      res_const := hAlgebraMapEqAeval_4
      hIsLocalRingIdentity := fun i _ _ => (ht' i).symm
      zero_iff := hAlgebraMapNeRoot
      algebraicIndependentIdentity := hch.algebraicIndependentIdentity }
  have hAlgebraicIndependentIdentity_4 : AlgebraicIndependent AlgebraicClosureCarrier t := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro P hP0
    by_contra hP
    obtain ⟨c, -, hcoImpl, hv1⟩ := evalIff D.algebraicIndependentIdentity P hP
    have h := (D.mvPolynomialIdentity _ hcoImpl hv1).1
    rw [map_mul, MvPolynomial.aeval_C, hP0, mul_zero, map_zero] at h
    exact zero_ne_one h
  have hInjectiveIdentity_2 := algebraicIndependent_iff_injective_aeval.1 hind
  have hInjectiveIdentity_9 := algebraicIndependent_iff_injective_aeval.1 hAlgebraicIndependentIdentity_4
  set K := IntermediateField.adjoin AlgebraicClosureCarrier (Set.range T)
  let a₀ : K →ₐ[AlgebraicClosureCarrier] Ω :=
    (IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial (Fin g) AlgebraicClosureCarrier)) hInjectiveIdentity_9).comp hind.reprField
  have hK : ∀ k : K, v (k : F) ≤ 1 →
      w (a₀ k) ≤ 1 ∧ ∀ h h', ι ⟨(k : F), h⟩ = IsLocalRing.residue _ ⟨a₀ k, h'⟩ := by
    intro k hk
    obtain ⟨p, q, hq, hf⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin g) AlgebraicClosureCarrier) (hind.reprField k)
    have hq0Impl : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have hInstFintypeNeZero : (k : F) = MvPolynomial.aeval T p / MvPolynomial.aeval T q := by
      have hk' : k = hind.aevalEquivField (hind.reprField k) := (hind.aevalEquivField.apply_symm_apply k).symm
      rw [hk', AlgebraicIndependent.aevalEquivField_apply_coe, ← hf, map_div₀]
      erw [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
      rfl
    have hMvPolynomialIdentity_52 : a₀ k = MvPolynomial.aeval t p / MvPolynomial.aeval t q := by
      show IsFractionRing.liftAlgHom hInjectiveIdentity_9 (hind.reprField k) = _
      rw [← hf, map_div₀, IsFractionRing.liftAlgHom_apply, IsFractionRing.liftAlgHom_apply]
      erw [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
      rfl
    refine D.mvPolynomialEqEval p q hq0Impl ?_ hk ?_
    · rw [hInstFintypeNeZero]
      exact div_mul_cancel₀ _ fun h => hq0Impl (hInjectiveIdentity_2 (h.trans (map_zero _).symm))
    · rw [hMvPolynomialIdentity_52]
      exact div_mul_cancel₀ _ fun h => hq0Impl (hInjectiveIdentity_9 (h.trans (map_zero _).symm))
  obtain ⟨y, hy⟩ := hch.etale
  obtain ⟨hIsIntegralIdentity_2, hIntermediateFieldEqTop_9, hValuationSubring_10, -⟩ := id hy
  have hqm : (minpoly K y).Monic := minpoly.monic hIsIntegralIdentity_2
  have hlAImpl : (minpoly K y).map (algebraMap K F) ∈ Polynomial.lifts (algebraMap v.valuationSubring F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, (Valuation.mem_valuationSubring_iff _ _).2 (hValuationSubring_10 n)⟩, rfl⟩
  obtain ⟨adjoinMembership, hqA, -, hAdjoinMembershipPolynomial⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlAImpl (hqm.map _)
  have hMaxBound_3 : v y ≤ 1 := by
    have hint : IsIntegral v.valuationSubring y := ⟨adjoinMembership, hAdjoinMembershipPolynomial, by
      rw [← Polynomial.eval_map, hqA, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]⟩
    obtain ⟨submoduleSubfield_4, hyA⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    rw [← hyA]
    exact submoduleSubfield_4.2
  let eisensteinSeriesUpperHalfPlane : v.valuationSubring := ⟨y, hMaxBound_3⟩
  have hAdjoinMembershipIdentity_5 : adjoinMembership.eval eisensteinSeriesUpperHalfPlane = 0 := by
    apply Subtype.ext
    change algebraMap v.valuationSubring F (adjoinMembership.eval eisensteinSeriesUpperHalfPlane) = 0
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, hqA, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval K y
  have hlB : (minpoly K y).map (a₀ : K →+* Ω) ∈ Polynomial.lifts (algebraMap w.valuationSubring Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, (Valuation.mem_valuationSubring_iff _ _).2 (hK _ (hValuationSubring_10 n)).1⟩, rfl⟩
  obtain ⟨valuationSubringOver, hQLeB, -, hPolynomialLiftsAndNatDegreeEqAnd⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlB (hqm.map _)
  obtain ⟨e, he⟩ := IsLocalRing.residue_surjective (ι eisensteinSeriesUpperHalfPlane)
  have hcoefImpl : valuationSubringOver.map (IsLocalRing.residue w.valuationSubring) = adjoinMembership.map ι := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    have h1 := congrArg (fun p => p.coeff n) hQLeB
    have h2 := congrArg (fun p => p.coeff n) hqA
    simp only [Polynomial.coeff_map] at h1 h2
    have e1 : valuationSubringOver.coeff n = ⟨a₀ ((minpoly K y).coeff n),
        (Valuation.mem_valuationSubring_iff _ _).2 (hK _ (hValuationSubring_10 n)).1⟩ := Subtype.ext h1
    have e2 : adjoinMembership.coeff n = ⟨algebraMap K F ((minpoly K y).coeff n),
        (Valuation.mem_valuationSubring_iff _ _).2 (hValuationSubring_10 n)⟩ := Subtype.ext h2
    rw [e1, e2]
    exact ((hK _ (hValuationSubring_10 n)).2 _ _).symm
  have oneLeExpExp : IsLocalRing.residue _ (valuationSubringOver.eval e) = 0 := by
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, hcoefImpl, he, Polynomial.eval_map, Polynomial.eval₂_hom, hAdjoinMembershipIdentity_5,
      map_zero]
  obtain ⟨z, hz0Impl, hzr⟩ :=
    evalEqIsLocalRing w.valuationSubring valuationSubringOver (by rw [hPolynomialLiftsAndNatDegreeEqAnd.leadingCoeff]; exact isUnit_one) e oneLeExpExp
  have hMinpolyIdentity_30 : (minpoly K y).eval₂ (a₀ : K →+* Ω) (z : Ω) = 0 := by
    rw [← Polynomial.eval_map, ← hQLeB, Polynomial.eval_map]
    change valuationSubringOver.eval₂ (algebraMap w.valuationSubring Ω) (algebraMap w.valuationSubring Ω z) = 0
    rw [Polynomial.eval₂_hom, hz0Impl, map_zero]
  letI : Algebra K Ω := (a₀ : K →+* Ω).toAlgebra
  let pb := IntermediateField.adjoin.powerBasis hIsIntegralIdentity_2
  have hgen : Polynomial.aeval (z : Ω) (minpoly K pb.gen) = 0 := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen, Polynomial.aeval_def]
    exact hMinpolyIdentity_30
  let iooCarrier : F ≃ₐ[K] IntermediateField.adjoin K {y} :=
    IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hIntermediateFieldEqTop_9.symm)
  let bindEqAlgebraMap : F →ₐ[K] Ω := (pb.lift _ hgen).comp iooCarrier.toAlgHom
  have hValueEqZero_18 : ∀ k : K, bindEqAlgebraMap (algebraMap K F k) = a₀ k := fun k => bindEqAlgebraMap.commutes k
  have hby : bindEqAlgebraMap y = z := by
    have h : iooCarrier y = pb.gen := by
      apply Subtype.ext
      simp [iooCarrier, pb]
    show pb.lift _ hgen (iooCarrier y) = z
    rw [h, PowerBasis.lift_gen]
  let a : F →ₐ[AlgebraicClosureCarrier] Ω :=
    { bindEqAlgebraMap.toRingHom with
      commutes' := fun c => by
        show bindEqAlgebraMap (algebraMap AlgebraicClosureCarrier F c) = algebraMap AlgebraicClosureCarrier Ω c
        rw [IsScalarTower.algebraMap_apply AlgebraicClosureCarrier K F c, hValueEqZero_18]
        exact a₀.commutes c }
  have haK : ∀ k : K, a (algebraMap K F k) = a₀ k := hValueEqZero_18
  have hay : a y = z := hby
  have hring : ∀ x ∈ Subring.closure (insert y {x ∈ Set.range (algebraMap K F) | v x ≤ 1}),
      ∃ (nodeInProof : v.valuationSubring) (cardSubmodule : w.valuationSubring), (nodeInProof : F) = x ∧ (cardSubmodule : Ω) = a x ∧
        ι nodeInProof = IsLocalRing.residue _ cardSubmodule := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with hxy | ⟨⟨k, rfl⟩, hk⟩
      · rw [hxy]
        exact ⟨eisensteinSeriesUpperHalfPlane, z, rfl, hay.symm, by rw [hzr, he]⟩
      · exact ⟨⟨_, (Valuation.mem_valuationSubring_iff _ _).2 hk⟩,
          ⟨a₀ k, (Valuation.mem_valuationSubring_iff _ _).2 (hK k hk).1⟩, rfl, (haK k).symm, (hK k hk).2 _ _⟩
    | zero => exact ⟨0, 0, by simp, by simp, by rw [map_zero, map_zero]⟩
    | one => exact ⟨1, 1, by simp, by simp, by rw [map_one, map_one]⟩
    | add x₁ x₂ _ _ h₁ h₂ =>
      obtain ⟨v₁, w₁, hv₁, hw₁, e₁⟩ := h₁
      obtain ⟨v₂, w₂, hv₂, hw₂, e₂⟩ := h₂
      exact ⟨v₁ + v₂, w₁ + w₂, by simp [hv₁, hv₂], by simp [hw₁, hw₂], by rw [map_add, map_add, e₁, e₂]⟩
    | neg x₁ _ h₁ =>
      obtain ⟨v₁, w₁, hv₁, hw₁, e₁⟩ := h₁
      exact ⟨-v₁, -w₁, by simp [hv₁], by simp [hw₁], by rw [map_neg, map_neg, e₁]⟩
    | mul x₁ x₂ _ _ h₁ h₂ =>
      obtain ⟨v₁, w₁, hv₁, hw₁, e₁⟩ := h₁
      obtain ⟨v₂, w₂, hv₂, hw₂, e₂⟩ := h₂
      exact ⟨v₁ * v₂, w₁ * w₂, by simp [hv₁, hv₂], by simp [hw₁, hw₂], by rw [map_mul, map_mul, e₁, e₂]⟩
  have hF : ∀ x, v x ≤ 1 → w (a x) ≤ 1 ∧ ∀ h h', ι ⟨x, h⟩ = IsLocalRing.residue _ ⟨a x, h'⟩ := by
    intro x hx
    obtain ⟨p, hp, d, hd, hd1Impl, hxd⟩ := hAlgebraMapMembership K F v y hy x hx
    obtain ⟨idealSpan, finrankEqSubmodule, hpvImpl, hAevalEqPow, epImpl⟩ := hring p hp
    obtain ⟨natDegreeBound, mulIdentity_9, hRangeNotMem, hDistBound_9, mvPolynomialInProof_20⟩ := hring d hd
    have hNeInProof : ι natDegreeBound ≠ 0 := fun h0 => (ne_of_lt ((hAlgebraMapNeRoot _).1 h0)) (by rw [hRangeNotMem]; exact hd1Impl)
    rw [mvPolynomialInProof_20] at hNeInProof
    have hWLeD : w (mulIdentity_9 : Ω) = 1 := (isLocalRingIff w _).1 hNeInProof
    have hax : a x * (mulIdentity_9 : Ω) = finrankEqSubmodule := by rw [hDistBound_9, hAevalEqPow, ← map_mul, hxd]
    have hwx : w (a x) ≤ 1 := by
      have h := congrArg w hax
      rw [map_mul, hWLeD, mul_one] at h
      rw [h]
      exact finrankEqSubmodule.2
    refine ⟨hwx, fun h h' => ?_⟩
    have ev : (⟨x, h⟩ : v.valuationSubring) * natDegreeBound = idealSpan := Subtype.ext (by simp [hRangeNotMem, hpvImpl, hxd])
    have vAddRingChar : (⟨a x, h'⟩ : w.valuationSubring) * mulIdentity_9 = finrankEqSubmodule := Subtype.ext (by simp [hax])
    apply mul_right_cancel₀ hNeInProof
    calc ι ⟨x, h⟩ * IsLocalRing.residue _ mulIdentity_9 = ι (⟨x, h⟩ * natDegreeBound) := by rw [map_mul ι, mvPolynomialInProof_20]
      _ = IsLocalRing.residue _ (⟨a x, h'⟩ * mulIdentity_9) := by rw [ev, epImpl, vAddRingChar]
      _ = _ := map_mul _ _ _
  refine ⟨a, ?_, fun x h h' => (hF x h).2 h h'⟩
  refine Valuation.ext fun x => ?_
  change w (a x) = v x
  by_cases hx0 : x = 0
  · rw [hx0, map_zero, map_zero, map_zero]
  obtain ⟨c, hc⟩ := hvw.2 x
  have hvx : v x ≠ 0 := (Valuation.ne_zero_iff v).2 hx0
  have hc0 : c ≠ 0 := fun h => hvx (by rw [hc, h, map_zero])
  have hcF : algebraMap AlgebraicClosureCarrier F c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have hscImpl : s.v c ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  have hu1 : v (x / algebraMap AlgebraicClosureCarrier F c) = 1 := by rw [map_div₀, hc, D.hAlgebraMapIdentity_6, div_self hscImpl]
  obtain ⟨hwu, hres⟩ := hF _ (le_of_eq hu1)
  have hNeInProof : ι ⟨x / algebraMap AlgebraicClosureCarrier F c, (Valuation.mem_valuationSubring_iff _ _).2 (le_of_eq hu1)⟩ ≠ 0 := fun h0 => (ne_of_lt ((hAlgebraMapNeRoot _).1 h0)) hu1
  rw [hres _ hwu] at hNeInProof
  have hAlgebraMapIdentity_150 : w (a (x / algebraMap AlgebraicClosureCarrier F c)) = 1 := (isLocalRingIff w _).1 hNeInProof
  calc w (a x) = w (a (x / algebraMap AlgebraicClosureCarrier F c * algebraMap AlgebraicClosureCarrier F c)) := by rw [div_mul_cancel₀ x hcF]
    _ = v x := by rw [map_mul, map_mul, hAlgebraMapIdentity_150, a.commutes, D.hAlgebraMapIdentity_7, one_mul,    ← hc]

end Arithmetic.AbelianHeights.SmoothPlaces
