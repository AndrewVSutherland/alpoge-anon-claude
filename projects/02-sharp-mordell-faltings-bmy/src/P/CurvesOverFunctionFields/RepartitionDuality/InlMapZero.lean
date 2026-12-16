import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves

open scoped Classical
open Polynomial

variable {k : Type} [Field k]

private theorem algebraMapEqRatFunc_6 (a : k) :
    algebraMap k[X] (RatFunc k) (X - C a) = RatFunc.X - algebraMap k (RatFunc k) a := by
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

private theorem algebraMapNeZero_10 {p : k[X]} (hp : p ≠ 0) : algebraMap k[X] (RatFunc k) p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr hp

private theorem ratFuncNeZero_4 (a : k) : RatFunc.X - algebraMap k (RatFunc k) a ≠ 0 := by
  rw [← algebraMapEqRatFunc_6]
  exact algebraMapNeZero_10 (X_sub_C_ne_zero a)

private theorem valuationIdentityEqZero_21 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) {F : Type} [Field F]
    [Algebra k F] [IrreducibleSubmoduleCondition k F] (P : PlaceImpl k F) {c : k} (hc : c ≠ 0) {v : F} (hvImpl : P.oneLeFinrank 1 v) :
    P.valuationIdentity (algebraMap k F c + v) = 0 := by
  have h0 : P.oneLeFinrank 0 (algebraMap k F c + v) :=
    hA k F P 0 _ _ (P.algebraMapInProof_4 hC c) (P.leTransInProof (by norm_num) hvImpl)
  have hNeInProof : algebraMap k F c + v ≠ 0 := by
    intro h
    have hcvImpl : algebraMap k F c = -v := eq_neg_of_add_eq_zero_left h
    apply hc
    apply P.cEqZero_2 hC
    rw [hcvImpl]
    exact P.unfoldMapNeg hM hvImpl
  rcases h0 with h | h
  · exact absurd h hNeInProof
  by_contra h1
  have hgeImpl : P.oneLeFinrank 1 (algebraMap k F c + v) := Or.inr (by omega)
  have hsub := P.subEqAddNeg hM hA hgeImpl hvImpl
  rw [add_sub_cancel_right] at hsub
  exact hc (P.cEqZero_2 hC hsub)

private theorem valuationIdentityEqOne_3 (hD : PlaceIsDiscreteValuationRing) {F : Type} [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
    (P : PlaceImpl k F) : ∃ z : F, P.valuationIdentity z = 1 := by
  have := hD k F P
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.R
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  refine ⟨(ϖ : F), ?_⟩
  have hmem : (ϖ : F) ∈ P.R := ϖ.2
  unfold PlaceImpl.valuationIdentity
  simp only [hmem, ↓reduceIte]
  unfold PlaceImpl.sSupIsLocalRing
  have hS : {n : ℕ | ∃ h : (ϖ : F) ∈ P.R, (⟨ϖ, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n}
      ⊆ {n | n ≤ 1} := by
    rintro n ⟨_, hn⟩
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_le] at hlt
    have h2 : ϖ ∈ (IsLocalRing.maximalIdeal P.R) ^ 2 := Ideal.pow_le_pow_right hlt hn
    rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2
    obtain ⟨r, hr⟩ := h2
    have honeImpl : ϖ * (ϖ * r) = ϖ * 1 := by rw [mul_one, ← mul_assoc, ← pow_two]; exact hr.symm
    exact hϖ.not_isUnit (IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hϖ.ne_zero honeImpl))
  have h1 : 1 ∈ {n : ℕ | ∃ h : (ϖ : F) ∈ P.R,
      (⟨ϖ, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} :=
    ⟨hmem, by rw [pow_one, hmax]; exact Ideal.mem_span_singleton_self ϖ⟩
  have hsup : sSup {n : ℕ | ∃ h : (ϖ : F) ∈ P.R,
      (⟨ϖ, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = 1 :=
    le_antisymm (csSup_le ⟨1, h1⟩ fun n hn => hS hn) (le_csSup ⟨1, fun n hn => hS hn⟩ h1)
  rw [hsup]
  rfl

section Rat

variable [IrreducibleSubmoduleCondition k (RatFunc k)]

private theorem valuationIdentityIdentity_133 (hM : PlaceValuationIdentityCondition_2) (P : PlaceImpl k (RatFunc k)) (s : Multiset k) :
    P.valuationIdentity (algebraMap k[X] (RatFunc k) ((s.map fun a => X - C a).prod)) =
      (s.map fun a => P.valuationIdentity (RatFunc.X - algebraMap k (RatFunc k) a)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [P.valuationIdentityIffExp hM]
  | cons a s ih =>
    have hs : (s.map fun a => X - C a).prod ≠ 0 :=
      Multiset.prod_ne_zero (by simp [X_sub_C_ne_zero])
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul,
      hM k _ P _ _ (algebraMapNeZero_10 (X_sub_C_ne_zero a)) (algebraMapNeZero_10 hs),
      algebraMapEqRatFunc_6, ih, Multiset.map_cons, Multiset.sum_cons]

private theorem valuationIdentityIdentity_101 (hM : PlaceValuationIdentityCondition_2) (P : PlaceImpl k (RatFunc k)) {f : RatFunc k}
    (hf : f ≠ 0) : P.valuationIdentity f = P.valuationIdentity (algebraMap k[X] (RatFunc k) f.num) -
      P.valuationIdentity (algebraMap k[X] (RatFunc k) f.denom) := by
  conv_lhs => rw [← RatFunc.num_div_denom f]
  exact P.valuationIdentityIdentity_2 hM (algebraMapNeZero_10 (RatFunc.num_ne_zero hf))
    (algebraMapNeZero_10 (RatFunc.denom_ne_zero f))

variable [IsAlgClosed k]

private theorem valuationIdentityEqRoots (hM : PlaceValuationIdentityCondition_2) (hC : PlaceValuationIdentityCondition_3) (P : PlaceImpl k (RatFunc k)) {p : k[X]}
    (hp : p ≠ 0) : P.valuationIdentity (algebraMap k[X] (RatFunc k) p) =
      (p.roots.map fun a => P.valuationIdentity (RatFunc.X - algebraMap k (RatFunc k) a)).sum := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := p))]
  have hs : (p.roots.map fun a => X - C a).prod ≠ 0 :=
    Multiset.prod_ne_zero (by simp [X_sub_C_ne_zero])
  have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  rw [map_mul, hM k _ P _ _ (algebraMapNeZero_10 (C_ne_zero.mpr hl)) (algebraMapNeZero_10 hs),
    RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, hC k _ P _ hl, zero_add,
    valuationIdentityIdentity_133 hM P]

private theorem dDvdValuationIdentity (hM : PlaceValuationIdentityCondition_2) (hC : PlaceValuationIdentityCondition_3) (P : PlaceImpl k (RatFunc k)) (d : ℤ)
    (hd : ∀ a : k, d ∣ P.valuationIdentity (RatFunc.X - algebraMap k (RatFunc k) a)) {f : RatFunc k}
    (hf : f ≠ 0) : d ∣ P.valuationIdentity f := by
  have hsum : ∀ s : Multiset k,
      d ∣ (s.map fun a => P.valuationIdentity (RatFunc.X - algebraMap k (RatFunc k) a)).sum := fun s =>
    Multiset.dvd_sum fun x hx => by
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hx
      exact hd a
  rw [valuationIdentityIdentity_101 hM P hf, valuationIdentityEqRoots hM hC P (RatFunc.num_ne_zero hf),
    valuationIdentityEqRoots hM hC P (RatFunc.denom_ne_zero f)]
  exact dvd_sub (hsum _) (hsum _)

private theorem pEqQ_19 (hM : PlaceValuationIdentityCondition_2) (hC : PlaceValuationIdentityCondition_3) (hR : PlaceCondition_3)
    (P Q : PlaceImpl k (RatFunc k))
    (h : ∀ a : k, P.valuationIdentity (RatFunc.X - algebraMap k (RatFunc k) a) =
      Q.valuationIdentity (RatFunc.X - algebraMap k (RatFunc k) a)) : P = Q := by
  have hordImpl : ∀ f : RatFunc k, f ≠ 0 → P.valuationIdentity f = Q.valuationIdentity f := by
    intro f hf
    rw [valuationIdentityIdentity_101 hM P hf, valuationIdentityIdentity_101 hM Q hf,
      valuationIdentityEqRoots hM hC P (RatFunc.num_ne_zero hf),
      valuationIdentityEqRoots hM hC P (RatFunc.denom_ne_zero f),
      valuationIdentityEqRoots hM hC Q (RatFunc.num_ne_zero hf),
      valuationIdentityEqRoots hM hC Q (RatFunc.denom_ne_zero f)]
    simp only [h]
  apply PlaceImpl.pEqQ
  ext f
  rw [hR k _ P, hR k _ Q]
  by_cases hf : f = 0
  · exact ⟨fun _ => Or.inl hf, fun _ => Or.inl hf⟩
  rw [P.valuationIdentityIff hf, Q.valuationIdentityIff hf, hordImpl f hf]

private theorem valuationIdentityIdentity_111 (hD : PlaceIsDiscreteValuationRing) (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3)
    (hR : PlaceCondition_3) (P : PlaceImpl k (RatFunc k)) :
    (∃ a : k, ∀ b : k, P.valuationIdentity (RatFunc.X - algebraMap k (RatFunc k) b) = if b = a then 1 else 0) ∨
      ∀ b : k, P.valuationIdentity (RatFunc.X - algebraMap k (RatFunc k) b) = -1 := by
  obtain ⟨z, hz⟩ := valuationIdentityEqOne_3 hD P
  have hz0Impl : z ≠ 0 := by
    rintro rfl
    rw [P.valuationEqWithZero] at hz
    exact absurd hz (by norm_num)
  by_cases hX : P.oneLeFinrank 0 (RatFunc.X : RatFunc k)
  · left
    have hnn : ∀ b : k, 0 ≤ P.valuationIdentity (RatFunc.X - algebraMap k (RatFunc k) b) := fun b => by
      rcases P.subEqAddNeg hM hA hX (P.algebraMapInProof_4 hC b) with h | h
      · exact absurd h (ratFuncNeZero_4 b)
      · exact h
    have hex : ∃ a : k, P.valuationIdentity (RatFunc.X - algebraMap k (RatFunc k) a) ≠ 0 := by
      by_contra hallImpl
      push Not at hallImpl
      apply P.ne_top
      rw [eq_top_iff]
      intro f _
      rw [hR k _ P]
      by_cases hf : f = 0
      · exact Or.inl hf
      have h0 := dDvdValuationIdentity hM hC P 0 (fun a => by rw [hallImpl a]) hf
      rw [zero_dvd_iff] at h0
      exact Or.inr h0.ge
    obtain ⟨a, ha⟩ := hex
    have hpos : 1 ≤ P.valuationIdentity (RatFunc.X - algebraMap k (RatFunc k) a) := by
      have := hnn a
      omega
    have hValuationIdentityIdentity_8 : ∀ b : k, b ≠ a → P.valuationIdentity (RatFunc.X - algebraMap k (RatFunc k) b) = 0 := by
      intro b hb
      have heq : RatFunc.X - algebraMap k (RatFunc k) b =
          algebraMap k (RatFunc k) (a - b) + (RatFunc.X - algebraMap k (RatFunc k) a) := by
        rw [map_sub]
        ring
      rw [heq]
      exact valuationIdentityEqZero_21 hM hA hC P (sub_ne_zero.mpr (Ne.symm hb)) (Or.inr hpos)
    have hdvd : P.valuationIdentity (RatFunc.X - algebraMap k (RatFunc k) a) ∣ P.valuationIdentity z := by
      refine dDvdValuationIdentity hM hC P _ (fun b => ?_) hz0Impl
      by_cases hb : b = a
      · rw [hb]
      · rw [hValuationIdentityIdentity_8 b hb]
        exact dvd_zero _
    rw [hz] at hdvd
    have h1 : P.valuationIdentity (RatFunc.X - algebraMap k (RatFunc k) a) = 1 :=
      le_antisymm (Int.le_of_dvd one_pos hdvd) hpos
    refine ⟨a, fun b => ?_⟩
    split_ifs with hb
    · rw [hb, h1]
    · exact hValuationIdentityIdentity_8 b hb
  · right
    have hClosedBallMembership : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
    have hneg : P.valuationIdentity (RatFunc.X : RatFunc k) < 0 := by
      rw [P.valuationIdentityIff hClosedBallMembership] at hX
      omega
    have hallImpl : ∀ b : k, P.valuationIdentity (RatFunc.X - algebraMap k (RatFunc k) b) =
        P.valuationIdentity (RatFunc.X : RatFunc k) := by
      intro b
      have hinv : P.oneLeFinrank 1 (algebraMap k (RatFunc k) (-b) * RatFunc.X⁻¹) := by
        have hi : P.oneLeFinrank 1 (RatFunc.X⁻¹ : RatFunc k) :=
          Or.inr (by rw [P.orderIdentity hM hClosedBallMembership]; omega)
        simpa using P.algebraMapInProof_3 hM (P.algebraMapInProof_4 hC (-b)) hi
      have heq : RatFunc.X - algebraMap k (RatFunc k) b = RatFunc.X *
          (algebraMap k (RatFunc k) 1 + algebraMap k (RatFunc k) (-b) * RatFunc.X⁻¹) := by
        rw [map_one, map_neg]
        field_simp
        ring
      have hNeInProof : algebraMap k (RatFunc k) 1 + algebraMap k (RatFunc k) (-b) * RatFunc.X⁻¹ ≠ 0 := by
        intro h
        rw [h, mul_zero] at heq
        exact ratFuncNeZero_4 b heq
      rw [heq, hM k _ P _ _ hClosedBallMembership hNeInProof, valuationIdentityEqZero_21 hM hA hC P one_ne_zero hinv, add_zero]
    have hdvd : P.valuationIdentity (RatFunc.X : RatFunc k) ∣ P.valuationIdentity z :=
      dDvdValuationIdentity hM hC P _ (fun b => by rw [hallImpl b]) hz0Impl
    rw [hz] at hdvd
    have hle : -P.valuationIdentity (RatFunc.X : RatFunc k) ≤ 1 := Int.le_of_dvd one_pos (neg_dvd.mpr hdvd)
    intro b
    rw [hallImpl b]
    omega

end Rat

private noncomputable def isDedekindDomainHeightOneSpectrum_7 (a : k) : IsDedekindDomain.HeightOneSpectrum k[X] where
  asIdeal := Ideal.span {X - C a}
  isPrime := (Ideal.span_singleton_prime (X_sub_C_ne_zero a)).mpr (prime_X_sub_C a)
  ne_bot := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact X_sub_C_ne_zero a

private theorem valuationLeOne_106 (a c : k) :
    (isDedekindDomainHeightOneSpectrum_7 a).valuation (RatFunc k) (algebraMap k (RatFunc k) c) ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply k k[X] (RatFunc k),
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _

private theorem valuationLtOne_205 (a : k) :
    (isDedekindDomainHeightOneSpectrum_7 a).valuation (RatFunc k) (RatFunc.X - algebraMap k (RatFunc k) a) < 1 := by
  rw [← algebraMapEqRatFunc_6, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact Ideal.mem_span_singleton_self _

private theorem valuationLeOne_68 (a : k) :
    ¬ (isDedekindDomainHeightOneSpectrum_7 a).valuation (RatFunc k) (RatFunc.X - algebraMap k (RatFunc k) a)⁻¹ ≤ 1 := by
  rw [not_le, Valuation.one_lt_val_iff _ (inv_ne_zero (ratFuncNeZero_4 a)), inv_inv]
  exact valuationLtOne_205 a

private noncomputable def placeRatFunc_2 (a : k) : PlaceImpl k (RatFunc k) where
  R := ((isDedekindDomainHeightOneSpectrum_7 a).valuation (RatFunc k)).valuationSubring
  hAlgebraMapMemR c := valuationLeOne_106 a c
  ne_top h := valuationLeOne_68 a (by
    have hm : (RatFunc.X - algebraMap k (RatFunc k) a)⁻¹ ∈
        ((isDedekindDomainHeightOneSpectrum_7 a).valuation (RatFunc k)).valuationSubring := by
      rw [h]
      exact ValuationSubring.mem_top _
    exact hm)

private noncomputable def placeRatFunc : PlaceImpl k (RatFunc k) where
  R := (RatFunc.inftyValuation k).valuationSubring
  hAlgebraMapMemR c := by
    show RatFunc.inftyValuation k (algebraMap k (RatFunc k) c) ≤ 1
    by_cases hc : c = 0
    · simp [hc]
    · rw [RatFunc.algebraMap_eq_C, RatFunc.inftyValuation.C k hc]
  ne_top h := by
    have hm : (RatFunc.X : RatFunc k) ∈ (RatFunc.inftyValuation k).valuationSubring := by
      rw [h]
      exact ValuationSubring.mem_top _
    change RatFunc.inftyValuation k RatFunc.X ≤ 1 at hm
    rw [RatFunc.inftyValuation.X, ← WithZero.exp_zero, WithZero.exp_le_exp] at hm
    omega

section ratFunc_106

variable [IrreducibleSubmoduleCondition k (RatFunc k)] [IsAlgClosed k]

private theorem valuationIdentityIdentity_105 (hD : PlaceIsDiscreteValuationRing) (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3)
    (hR : PlaceCondition_3) (P : PlaceImpl k (RatFunc k)) {a : k}
    (ha : P.valuationIdentity (RatFunc.X - algebraMap k (RatFunc k) a) = 1) (b : k) :
    P.valuationIdentity (RatFunc.X - algebraMap k (RatFunc k) b) = if b = a then 1 else 0 := by
  rcases valuationIdentityIdentity_111 hD hM hA hC hR P with ⟨a', h⟩ | h
  · have haaImpl : a = a' := by
      by_contra hNeInProof
      rw [h a] at ha
      simp [hNeInProof] at ha
    subst haaImpl
    exact h b
  · rw [h a] at ha
    exact absurd ha (by norm_num)

private theorem valuationIdentityIdentity_94 (hD : PlaceIsDiscreteValuationRing) (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3)
    (hR : PlaceCondition_3) (P : PlaceImpl k (RatFunc k)) (hX : P.valuationIdentity (RatFunc.X : RatFunc k) = -1) (b : k) :
    P.valuationIdentity (RatFunc.X - algebraMap k (RatFunc k) b) = -1 := by
  rcases valuationIdentityIdentity_111 hD hM hA hC hR P with ⟨a', h⟩ | h
  · have h0 := h 0
    rw [map_zero, sub_zero, hX] at h0
    have hnn : (0 : ℤ) ≤ if (0 : k) = a' then 1 else 0 := by split_ifs <;> norm_num
    omega
  · exact h b

private theorem valuationIdentityEqOne_14 (hD : PlaceIsDiscreteValuationRing) (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3)
    (hR : PlaceCondition_3) (a : k) :
    (placeRatFunc_2 a).valuationIdentity (RatFunc.X - algebraMap k (RatFunc k) a) = 1 := by
  have hmem : (placeRatFunc_2 a).oneLeFinrank 0 (RatFunc.X - algebraMap k (RatFunc k) a) :=
    (hR k _ (placeRatFunc_2 a) _).mp (valuationLtOne_205 a).le
  have hinv : ¬ (placeRatFunc_2 a).oneLeFinrank 0 (RatFunc.X - algebraMap k (RatFunc k) a)⁻¹ := fun h =>
    valuationLeOne_68 a ((hR k _ (placeRatFunc_2 a) _).mpr h)
  have hNeInProof := ratFuncNeZero_4 a
  rw [(placeRatFunc_2 a).valuationIdentityIff hNeInProof] at hmem
  rw [(placeRatFunc_2 a).valuationIdentityIff (inv_ne_zero hNeInProof), (placeRatFunc_2 a).orderIdentity hM hNeInProof] at hinv
  rcases valuationIdentityIdentity_111 hD hM hA hC hR (placeRatFunc_2 a) with ⟨a', h⟩ | h
  · rw [h a] at hinv ⊢
    split_ifs at hinv ⊢ <;> omega
  · rw [h a] at hmem
    omega

private theorem valuationIdentityRatFunc (hD : PlaceIsDiscreteValuationRing) (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3)
    (hR : PlaceCondition_3) : (placeRatFunc (k := k)).valuationIdentity RatFunc.X = -1 := by
  have hX : ¬ (placeRatFunc (k := k)).oneLeFinrank 0 RatFunc.X := fun h => by
    have hm := (hR k _ placeRatFunc _).mpr h
    change RatFunc.inftyValuation k RatFunc.X ≤ 1 at hm
    rw [RatFunc.inftyValuation.X, ← WithZero.exp_zero, WithZero.exp_le_exp] at hm
    omega
  rcases valuationIdentityIdentity_111 hD hM hA hC hR (placeRatFunc (k := k)) with ⟨a', h⟩ | h
  · refine absurd (Or.inr ?_) hX
    have h0 := h 0
    rw [map_zero, sub_zero] at h0
    rw [h0]
    split_ifs <;> norm_num
  · have h0 := h 0
    rwa [map_zero, sub_zero] at h0

end ratFunc_106

theorem inlMapZero_2 : PlaceConditionCondition_17 := by
  intro hX hD hM hA hC hR k _ _ _
  have := hX k
  refine ⟨fun P => ?_, fun a => ?_, ?_⟩
  · rcases valuationIdentityIdentity_111 hD hM hA hC hR P with ⟨a, ha⟩ | h
    · exact Or.inl ⟨a, by rw [ha a]; simp⟩
    · right
      have h0 := h 0
      rwa [map_zero, sub_zero] at h0
  · refine ⟨placeRatFunc_2 a, valuationIdentityEqOne_14 hD hM hA hC hR a, fun Q hQ => ?_⟩
    apply pEqQ_19 hM hC hR
    intro b
    rw [valuationIdentityIdentity_105 hD hM hA hC hR Q hQ b,
      valuationIdentityIdentity_105 hD hM hA hC hR (placeRatFunc_2 a) (valuationIdentityEqOne_14 hD hM hA hC hR a) b]
  · refine ⟨placeRatFunc, valuationIdentityRatFunc hD hM hA hC hR, fun Q hQ => ?_⟩
    apply pEqQ_19 hM hC hR
    intro b
    rw [valuationIdentityIdentity_94 hD hM hA hC hR Q hQ b,
      valuationIdentityIdentity_94 hD hM hA hC hR placeRatFunc (valuationIdentityRatFunc hD hM hA hC hR) b]

end Arithmetic.FunctionFieldCurves
