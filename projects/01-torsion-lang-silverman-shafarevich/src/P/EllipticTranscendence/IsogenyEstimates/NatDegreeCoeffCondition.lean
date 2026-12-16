import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.RatFuncToAffine

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.V.DegreeNeBotDegreeXSubCTheory

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

def NatDegreeCoeffCondition_19 (p : K[X]) (d : ℕ) (c : K) : Prop := p.natDegree ≤ d ∧ p.coeff d = c

theorem topIdentity_29 {p q : K[X]} {a b : ℕ} {α β : K} (hp : NatDegreeCoeffCondition_19 p a α) (hq : NatDegreeCoeffCondition_19 q b β) :
    NatDegreeCoeffCondition_19 (p * q) (a + b) (α * β) :=
  ⟨natDegree_mul_le_of_le hp.1 hq.1, by rw [coeff_mul_add_eq_of_natDegree_le hp.1 hq.1, hp.2, hq.2]⟩

theorem natDegreeAddLeMaxLe {p q : K[X]} {d : ℕ} {α β : K} (hp : NatDegreeCoeffCondition_19 p d α) (hq : NatDegreeCoeffCondition_19 q d β) :
    NatDegreeCoeffCondition_19 (p + q) d (α + β) :=
  ⟨(natDegree_add_le p q).trans (max_le hp.1 hq.1), by rw [coeff_add, hp.2, hq.2]⟩

theorem algebraMapEqTop {p q : K[X]} {d : ℕ} {α β : K} (hp : NatDegreeCoeffCondition_19 p d α) (hq : NatDegreeCoeffCondition_19 q d β) :
    NatDegreeCoeffCondition_19 (p - q) d (α - β) :=
  ⟨(natDegree_sub_le p q).trans (max_le hp.1 hq.1), by rw [coeff_sub, hp.2, hq.2]⟩

theorem coeffEqZeroOfNatDegreeLt {p : K[X]} {d : ℕ} (h : p.natDegree < d) : NatDegreeCoeffCondition_19 p d 0 :=
  ⟨h.le, coeff_eq_zero_of_natDegree_lt h⟩

theorem ltSuccOfLe_3 {p : K[X]} {d : ℕ} {α : K} (h : NatDegreeCoeffCondition_19 p d α) : NatDegreeCoeffCondition_19 p (d + 1) 0 :=
  coeffEqZeroOfNatDegreeLt (Nat.lt_succ_of_le h.1)

theorem ratFunc_77 {p : K[X]} {d d' : ℕ} {α α' : K} (h : NatDegreeCoeffCondition_19 p d α) (hd : d = d') (ha : α = α') :
    NatDegreeCoeffCondition_19 p d' α' := hd ▸ ha ▸ h

theorem natDegreeCCoeffCZero (a : K) : NatDegreeCoeffCondition_19 (C a) 0 a := ⟨(natDegree_C a).le, coeff_C_zero⟩

theorem natDegreeXLeCoeffXOne : NatDegreeCoeffCondition_19 (X : K[X]) 1 1 := ⟨natDegree_X_le, coeff_X_one⟩

theorem natDegreeInProof_27 {p : K[X]} (h : p.Monic) : NatDegreeCoeffCondition_19 p p.natDegree 1 := ⟨le_rfl, h⟩

theorem valueEqZero_996 {d : ℕ} {α : K} (h : NatDegreeCoeffCondition_19 (0 : K[X]) d α) : α = 0 := by
  rw [← h.2, coeff_zero]

theorem derivativeInProof_22 {p q : K[X]} {a b D : ℕ} {α β : K} (hp : NatDegreeCoeffCondition_19 p a α) (hq : NatDegreeCoeffCondition_19 q b β)
    (hD : D + 1 = a + b) : NatDegreeCoeffCondition_19 (derivative p * q) D ((a : K) * α * β) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have : derivative p = 0 := derivative_of_natDegree_zero (Nat.le_zero.1 hp.1)
    rw [this, zero_mul]; simp only [Nat.cast_zero, zero_mul]
    exact ⟨by simp, by simp⟩
  · have hd : NatDegreeCoeffCondition_19 (derivative p) (a - 1) ((a : K) * α) := by
      refine ⟨(natDegree_derivative_le p).trans (Nat.sub_le_sub_right hp.1 1), ?_⟩
      rw [coeff_derivative, Nat.sub_add_cancel ha, hp.2]
      rw [show ((a - 1 : ℕ) : K) + 1 = a by rw [Nat.cast_sub ha]; simp]
      ring
    exact ratFunc_77 (topIdentity_29 hd hq) (by omega) (by ring)

theorem derivativeInProof_32 {p q : K[X]} {a b D : ℕ} {α β : K} (hp : NatDegreeCoeffCondition_19 p a α) (hq : NatDegreeCoeffCondition_19 q b β)
    (hD : D + 1 = a + b) :
    NatDegreeCoeffCondition_19 (derivative p * q - p * derivative q) D (((a : K) - b) * α * β) := by
  have h1 := derivativeInProof_22 hp hq hD
  have h2 := derivativeInProof_22 hq hp (D := D) (by omega)
  rw [show p * derivative q = derivative q * p by ring]
  exact ratFunc_77 (algebraMapEqTop h1 h2) rfl (by ring)

theorem algebraMapIdentity_85 (p q : K[X]) (hq : q ≠ 0) :
    ratFuncSubmodule_3 (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      algebraMap K[X] (RatFunc K) (derivative p * q - p * derivative q) /
        (algebraMap K[X] (RatFunc K) q) ^ 2 := by
  set z := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q with ratFunc_83
  have hvImpl : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have hq' := RatFunc.algebraMap_ne_zero hq
  have hv' := RatFunc.algebraMap_ne_zero hvImpl
  have key : z.num * q = p * z.denom := by
    apply RatFunc.algebraMap_injective K
    have hz := RatFunc.num_div_denom z
    rw [ratFunc_83, div_eq_div_iff hv' hq'] at hz
    rw [map_mul, map_mul]; exact hz
  have keyImpl := congrArg derivative key
  simp only [derivative_mul] at keyImpl
  unfold ratFuncSubmodule_3
  rw [div_eq_div_iff (pow_ne_zero 2 hv') (pow_ne_zero 2 hq'), ← map_pow, ← map_pow, ← map_mul,
    ← map_mul]
  congr 1
  linear_combination (z.denom * q) * keyImpl - (derivative z.denom * q + derivative q * z.denom) * key

theorem subIdentity_236 (z w : RatFunc K) : ratFuncSubmodule_3 (z - w) = ratFuncSubmodule_3 z - ratFuncSubmodule_3 w := by
  obtain ⟨u, v, hvImpl, rfl⟩ : ∃ u v : K[X], v ≠ 0 ∧
      z = algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v :=
    ⟨_, _, RatFunc.denom_ne_zero z, (RatFunc.num_div_denom z).symm⟩
  obtain ⟨u', v', hv2Impl, rfl⟩ : ∃ u v : K[X], v ≠ 0 ∧
      w = algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v :=
    ⟨_, _, RatFunc.denom_ne_zero w, (RatFunc.num_div_denom w).symm⟩
  have h1 := RatFunc.algebraMap_ne_zero hvImpl
  have h2 := RatFunc.algebraMap_ne_zero hv2Impl
  have e : algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v -
      algebraMap K[X] (RatFunc K) u' / algebraMap K[X] (RatFunc K) v' =
      algebraMap K[X] (RatFunc K) (u * v' - v * u') / algebraMap K[X] (RatFunc K) (v * v') := by
    rw [div_sub_div _ _ h1 h2]; simp only [map_mul, map_sub]
  rw [e, algebraMapIdentity_85 _ _ (mul_ne_zero hvImpl hv2Impl), algebraMapIdentity_85 _ _ hvImpl, algebraMapIdentity_85 _ _ hv2Impl]
  simp only [derivative_mul, map_sub, map_mul, map_add]
  field_simp
  ring

theorem monicEqAlgebraMap_5 {ι : Type*} (s : Finset ι) (h : ι → RatFunc K)
    (hh : ∀ i ∈ s, ∃ u v : K[X], v.Monic ∧ u.degree < v.degree ∧
      h i = algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v) :
    ∃ U B : K[X], B.Monic ∧ U.degree < B.degree ∧
      ∑ i ∈ s, h i = algebraMap K[X] (RatFunc K) U / algebraMap K[X] (RatFunc K) B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, monic_one, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨U, B, hB, hPolynomialIdentity_2, hs⟩ := ih (fun i hi => hh i (Finset.mem_insert_of_mem hi))
    obtain ⟨u, v, hvImpl, huv, hi⟩ := hh a (Finset.mem_insert_self a s)
    refine ⟨u * B + U * v, v * B, hvImpl.mul hB, ?_, ?_⟩
    · have hB0 : B.degree ≠ ⊥ := degree_ne_bot.2 hB.ne_zero
      have hv0Impl : v.degree ≠ ⊥ := degree_ne_bot.2 hvImpl.ne_zero
      refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul, degree_mul]; exact WithBot.add_lt_add_right hB0 huv
      · rw [degree_mul, degree_mul, add_comm v.degree]; exact WithBot.add_lt_add_right hv0Impl hPolynomialIdentity_2
    · rw [Finset.sum_insert ha, hs, hi, div_add_div _ _ (RatFunc.algebraMap_ne_zero hvImpl.ne_zero)
        (RatFunc.algebraMap_ne_zero hB.ne_zero)]
      simp only [map_mul, map_add]
      ring

theorem pEqQ_27 {P Q : K[X]} [CharZero K] (hP : P.Monic) (hQ : Q.Monic)
    (h : derivative P * Q = P * derivative Q) : P = Q := by
  have hdegImpl : P.natDegree = Q.natDegree := by
    rcases Nat.eq_zero_or_pos (P.natDegree + Q.natDegree) with h0 | h0
    · omega
    · have t := derivativeInProof_32 (natDegreeInProof_27 hP) (natDegreeInProof_27 hQ) (D := P.natDegree + Q.natDegree - 1) (by omega)
      rw [h, sub_self] at t
      have := valueEqZero_996 t
      simp only [mul_one, sub_eq_zero, Nat.cast_inj] at this
      exact this
  by_contra hNeInProof
  have hW : P - Q ≠ 0 := sub_ne_zero.2 hNeInProof
  have hlt : (P - Q).degree < P.degree :=
    degree_sub_lt_left (by rw [degree_eq_natDegree hP.ne_zero, degree_eq_natDegree hQ.ne_zero, hdegImpl])
      hP.ne_zero (by rw [hP.leadingCoeff, hQ.leadingCoeff])
  have hj : (P - Q).natDegree < Q.natDegree := by
    rw [← hdegImpl]; exact natDegree_lt_natDegree hW hlt
  have rangeIdentity_4 : NatDegreeCoeffCondition_19 (P - Q) (P - Q).natDegree (P - Q).leadingCoeff := ⟨le_rfl, rfl⟩
  have t := derivativeInProof_32 rangeIdentity_4 (natDegreeInProof_27 hQ) (D := (P - Q).natDegree + Q.natDegree - 1)
    (by omega)
  have e : derivative (P - Q) * Q - (P - Q) * derivative Q = 0 := by
    rw [derivative_sub]; linear_combination h
  rw [e] at t
  have := valueEqZero_996 t
  rw [mul_one, mul_eq_zero, sub_eq_zero, Nat.cast_inj] at this
  rcases this with h1 | h1
  · omega
  · exact hW (leadingCoeff_eq_zero.1 h1)


section MvPolynomialPolynomialConstBallData

variable {submoduleInProof : Type} [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof]

theorem subsetToFinite (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] :
    (toAffinePoint_12 l C).Finite :=
  Set.Finite.subset (@Set.toFinite _ (C : Set (weierstrassCurveSubmodule l).toAffine.Point) (inferInstanceAs (Finite C)))
    Set.sdiff_subset

theorem monicEqAlgebraMap_3 (a b c : submoduleInProof) : ∃ u v : submoduleInProof[X], v.Monic ∧ u.degree < v.degree ∧
    algebraMap submoduleInProof (RatFunc submoduleInProof) a / (RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) b) +
      2 * algebraMap submoduleInProof (RatFunc submoduleInProof) c / (RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) b) ^ 2 =
    algebraMap submoduleInProof[X] (RatFunc submoduleInProof) u / algebraMap submoduleInProof[X] (RatFunc submoduleInProof) v := by
  refine ⟨C a * (X - C b) + C (2 * c), (X - C b) ^ 2, (monic_X_sub_C b).pow 2, ?_, ?_⟩
  · have h1 : (C a * (X - C b) + C (2 * c)).degree ≤ 1 := by compute_degree
    refine h1.trans_lt ?_
    rw [degree_pow, degree_X_sub_C]
    decide
  · have hNeInProof : (RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) b) ≠ 0 := by
      rw [← RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ← map_sub]
      exact RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero b)
    simp only [map_add, map_mul, map_sub, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, map_ofNat]
    field_simp

theorem monicEqAlgebraMap_4 (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] :
    ∃ U B : submoduleInProof[X], B.Monic ∧ U.degree < B.degree ∧
      submoduleZMod_4 l C = algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (X * B + U) / algebraMap submoduleInProof[X] (RatFunc submoduleInProof) B := by
  obtain ⟨U, B, hB, hPolynomialIdentity_2, hs⟩ := monicEqAlgebraMap_5 (subsetToFinite l C).toFinset
    (fun T => algebraMap submoduleInProof (RatFunc submoduleInProof) ((derivative (f l)).eval (pointSubmodule T)) /
        (RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) (pointSubmodule T)) +
      2 * algebraMap submoduleInProof (RatFunc submoduleInProof) ((f l).eval (pointSubmodule T)) /
        (RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) (pointSubmodule T)) ^ 2) (fun T _ => monicEqAlgebraMap_3 _ _ _)
  refine ⟨U, B, hB, hPolynomialIdentity_2, ?_⟩
  rw [submoduleZMod_4, finsum_mem_eq_finite_toFinset_sum _ (subsetToFinite l C), hs, map_add, map_mul,
    RatFunc.algebraMap_X, add_div, mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero hB.ne_zero)]

theorem monicEqToFinset (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] : (MvPolynomialIsHomogeneousCondition_2 l C).Monic := by
  rw [MvPolynomialIsHomogeneousCondition_2, finprod_mem_eq_finite_toFinset_prod _ (subsetToFinite l C)]
  exact monic_prod_of_monic _ _ (fun T _ => monic_X_sub_C _)

theorem evalEqToFinset (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] (t : submoduleInProof) :
    (MvPolynomialIsHomogeneousCondition_2 l C).eval t = 0 ↔ ∃ T ∈ toAffinePoint_12 l C, t = pointSubmodule T := by
  rw [MvPolynomialIsHomogeneousCondition_2, finprod_mem_eq_finite_toFinset_prod _ (subsetToFinite l C), eval_prod,
    Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

theorem topIdentity_74 (l : submoduleInProof) : NatDegreeCoeffCondition_19 (f l) 3 1 := by
  have h1 : NatDegreeCoeffCondition_19 (X - 1 : submoduleInProof[X]) 1 1 :=
    ratFunc_77 (algebraMapEqTop natDegreeXLeCoeffXOne (coeffEqZeroOfNatDegreeLt (p := (1 : submoduleInProof[X])) (by simp))) rfl (by ring)
  have h2 : NatDegreeCoeffCondition_19 (X - C l) 1 1 := ratFunc_77 (algebraMapEqTop natDegreeXLeCoeffXOne (coeffEqZeroOfNatDegreeLt (by simp))) rfl (by ring)
  exact ratFunc_77 (topIdentity_29 (topIdentity_29 natDegreeXLeCoeffXOne h1) h2) rfl (by ring)

theorem squarefreeInProof_4 {l : submoduleInProof} (hAlgebraMapNeZero : l ≠ 0) (hl1Impl : l ≠ 1) : Squarefree (f l) := by
  have e : f l = (X - C 0) * (X - C 1) * (X - C l) := by simp [f]
  rw [e]
  refine Separable.squarefree ((separable_X_sub_C.mul separable_X_sub_C ?_).mul separable_X_sub_C ?_)
  · exact isCoprime_X_sub_C_of_isUnit_sub (by norm_num : (0 : submoduleInProof) - 1 ≠ 0).isUnit
  · exact IsCoprime.mul_left
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (Ne.symm hAlgebraMapNeZero)).isUnit)
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (Ne.symm hl1Impl)).isUnit)

theorem valueNeZero_150 (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] :
    (valuationIdentity l C : submoduleInProof) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.card_pos (α := C)).ne'

end MvPolynomialPolynomialConstBallData

theorem isUnitNatDegreeEqZeroOfIsUnit [CharZero K] {f A B : K[X]} (c : K) (hf : Squarefree f) (hcop : IsCoprime A B)
    (hA : 0 < A.natDegree)
    (h : f * (derivative A * B - A * derivative B) ^ 2 = A ^ 2 * (A + C c * B) * B) : False := by
  have hA0Impl : A ≠ 0 := by rintro rfl; simp at hA
  have hYMembership : ¬ IsUnit A := fun hu => by
    rw [natDegree_eq_zero_of_isUnit hu] at hA; exact lt_irrefl 0 hA
  obtain ⟨π, hπ, hAMembership_3⟩ := WfDvdMonoid.exists_irreducible_factor hYMembership hA0Impl
  obtain ⟨k, u, hu, hCoefEqSumNonneg⟩ := WfDvdMonoid.max_power_factor hA0Impl hπ
  have matrixInProof_956 : ¬ π ∣ B := fun hB => hπ.not_isUnit (hcop.isUnit_of_dvd' hAMembership_3 hB)
  have hp : Prime π := hπ.prime
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
    rcases k with _ | j
    · exfalso; rw [pow_zero, one_mul] at hCoefEqSumNonneg; exact hu (hCoefEqSumNonneg ▸ hAMembership_3)
    · exact ⟨j, rfl⟩
  set w := C ((j : K) + 1) * derivative π * u * B + π * (derivative u * B - u * derivative B)
    with hw
  have hW : derivative A * B - A * derivative B = π ^ j * w := by
    rw [hCoefEqSumNonneg, hw]
    simp only [derivative_mul, derivative_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have hDvdNegIdentity : ¬ π ∣ w := by
    intro hd
    have h1 : π ∣ C ((j : K) + 1) * derivative π * u * B := by
      have := dvd_sub hd (dvd_mul_right π (derivative u * B - u * derivative B))
      rwa [hw, add_sub_cancel_right] at this
    have hValueNeZero : 0 < π.natDegree := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hπ)
    rcases hp.dvd_or_dvd h1 with h1 | h1
    · rcases hp.dvd_or_dvd h1 with h1 | h1
      · rcases hp.dvd_or_dvd h1 with h1 | h1
        · have hu1 : IsUnit (C ((j : K) + 1)) := isUnit_C.2 (Ne.isUnit (Nat.cast_add_one_ne_zero j))
          exact hπ.not_isUnit (isUnit_of_dvd_unit h1 hu1)
        · have hd0Impl : derivative π ≠ 0 := fun h0 => by
            rw [derivative_eq_zero.1 h0] at hValueNeZero; exact lt_irrefl 0 hValueNeZero
          have := natDegree_le_of_dvd h1 hd0Impl
          have := natDegree_derivative_le π
          omega
      · exact hu h1
    · exact matrixInProof_956 h1
  rw [hW] at h
  have h' : π ^ (2 * j) * (f * w ^ 2) = π ^ (2 * j) * (π ^ 2 * (u ^ 2 * (A + C c * B) * B)) := by
    linear_combination h + (A + π ^ (j + 1) * u) * (A + C c * B) * B * hCoefEqSumNonneg
  have h2 := mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) h'
  have hcop2 : IsCoprime (π ^ 2) (w ^ 2) := ((hπ.coprime_iff_not_dvd).2 hDvdNegIdentity).pow
  have hf2 : π ^ 2 ∣ f := hcop2.dvd_of_dvd_mul_right ⟨_, h2⟩
  exact hπ.not_isUnit (hf π (by rw [← sq]; exact hf2))

theorem linearCombinationInProof (ratFunc_93 : SubmoduleCharZeroCondition_17) : ContainsSpecialLinearCardCondition_6 := by
  intro submoduleInProof _ _ _ l hAlgebraMapNeZero hl1Impl C _ hD
  have hQR : Q l C ^ 3 = R l C ^ 2 := by
    simp [HasDerivAtCondition_2, charpolyCarrier_4, charpolyCarrier_3, elimGt] at hD
    linear_combination hD
  have hn := valueNeZero_150 l C
  obtain ⟨r, hQ, hR⟩ : ∃ r : submoduleInProof, Q l C = r ^ 2 ∧ R l C = r ^ 3 := by
    by_cases hq : Q l C = 0
    · refine ⟨0, by simp [hq], ?_⟩
      have : R l C ^ 2 = 0 := by rw [← hQR, hq]; ring
      simpa using this
    · refine ⟨R l C / Q l C, ?_, ?_⟩
      · field_simp
        linear_combination hQR
      · field_simp
        linear_combination R l C * hQR
  obtain ⟨e, he⟩ : ∃ e : submoduleInProof, e = (valuationIdentity l C : submoduleInProof) * r - arrIdentity l / 3 := ⟨_, rfl⟩
  obtain ⟨e2, he2Impl⟩ : ∃ e2 : submoduleInProof, e2 = -(arrIdentity l / 3) - 2 * (valuationIdentity l C : submoduleInProof) * r := ⟨_, rfl⟩
  have hNatDegreeLeN_2 : 9 * (valuationIdentity l C : submoduleInProof) ^ 2 * Q l C = arrIdentity l ^ 2 - 3 * (l - 5 * linearIndependentIff l C) := by
    unfold Q; field_simp
  have hInsertNotMem : 2 * (valuationIdentity l C : submoduleInProof) ^ 3 * R l C =
      2 * arrIdentity l ^ 3 / 27 - arrIdentity l * (l - 5 * linearIndependentIff l C) / 3 + (-4 * arrIdentity l * linearIndependentIff l C - 7 * spanIff l C) := by
    unfold R; field_simp
  have c1 : l - 5 * linearIndependentIff l C = e ^ 2 + 2 * e * e2 := by
    rw [he, he2Impl]; linear_combination (1 / 3 : submoduleInProof) * hNatDegreeLeN_2 - 3 * (valuationIdentity l C : submoduleInProof) ^ 2 * hQ
  have c0 : -4 * arrIdentity l * linearIndependentIff l C - 7 * spanIff l C = -(e ^ 2 * e2) := by
    have := c1
    rw [he, he2Impl] at this ⊢
    linear_combination -hInsertNotMem + 2 * (valuationIdentity l C : submoduleInProof) ^ 3 * hR + (arrIdentity l / 3) * this
  have c2 : arrIdentity l = -(2 * e + e2) := by rw [he, he2Impl]; ring
  have hg : g l C = (X - Polynomial.C e) ^ 2 * (X - Polynomial.C e2) := by
    rw [g, c0, c1, c2]
    simp only [map_neg, map_add, map_mul, map_pow, map_ofNat]
    ring
  obtain ⟨U, B, hB, hPolynomialIdentity_2, hX⟩ := monicEqAlgebraMap_4 l C
  have h2 := ratFunc_93 submoduleInProof l hAlgebraMapNeZero hl1Impl C
  rw [hg] at h2
  simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C] at h2
  set A := X * B + U - Polynomial.C e * B with hA
  have hB0 := hB.ne_zero
  have hFinrankEqNatDegree_2 : A.natDegree = B.natDegree + 1 := by
    have hXB : (X * B).natDegree = B.natDegree + 1 := by
      exact natDegree_X_mul hB0
    have hlowImpl : (U - Polynomial.C e * B).natDegree < (X * B).natDegree := by
      rw [hXB]
      have := natDegree_le_natDegree hPolynomialIdentity_2.le
      have := natDegree_C_mul_le e B
      have := natDegree_sub_le U (Polynomial.C e * B)
      omega
    rw [show A = X * B + (U - Polynomial.C e * B) by rw [hA]; ring,
      natDegree_add_eq_left_of_natDegree_lt hlowImpl, hXB]
  have hA0Impl : A ≠ 0 := by intro h0; rw [h0] at hFinrankEqNatDegree_2; simp at hFinrankEqNatDegree_2
  obtain ⟨A1, hA1⟩ := gcd_dvd_left A B
  obtain ⟨B1Impl, hB1⟩ := gcd_dvd_right A B
  have hIsCoprimeDivGcdDivGcdIdentity := isCoprime_div_gcd_div_gcd (p := A) hB0
  have hG0Impl : gcd A B ≠ 0 := gcd_ne_zero_of_right hB0
  generalize gcd A B = G at hA1 hB1 hIsCoprimeDivGcdDivGcdIdentity hG0Impl
  have hcop : IsCoprime A1 B1Impl := by
    rw [hA1, hB1, mul_div_cancel_left₀ _ hG0Impl, mul_div_cancel_left₀ _ hG0Impl] at hIsCoprimeDivGcdDivGcdIdentity
    exact hIsCoprimeDivGcdDivGcdIdentity
  have hCoeffEqHu_2 : A1 ≠ 0 := by rintro rfl; rw [mul_zero] at hA1; exact hA0Impl hA1
  have hMulZeroDistinct_2 : B1Impl ≠ 0 := by rintro rfl; rw [mul_zero] at hB1; exact hB0 hB1
  have hMinpolyIdentity_2 : A1.natDegree = B1Impl.natDegree + 1 := by
    rw [hA1, natDegree_mul hG0Impl hCoeffEqHu_2] at hFinrankEqNatDegree_2
    rw [hB1, natDegree_mul hG0Impl hMulZeroDistinct_2] at hFinrankEqNatDegree_2
    omega
  have hAlgebraMapIdentity_10 : submoduleZMod_4 l C = algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (A1 + Polynomial.C e * B1Impl) /
      algebraMap submoduleInProof[X] (RatFunc submoduleInProof) B1Impl := by
    rw [hX, show X * B + U = G * (A1 + Polynomial.C e * B1Impl) by
        linear_combination hA1 - hA + Polynomial.C e * hB1,
      hB1, map_mul, map_mul, mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero hG0Impl)]
  rw [hAlgebraMapIdentity_10, algebraMapIdentity_85 _ _ hMulZeroDistinct_2] at h2
  have hB1' := RatFunc.algebraMap_ne_zero hMulZeroDistinct_2
  refine isUnitNatDegreeEqZeroOfIsUnit (e - e2) (squarefreeInProof_4 hAlgebraMapNeZero hl1Impl) hcop (by omega) ?_
  apply RatFunc.algebraMap_injective submoduleInProof
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add] at h2
  simp only [map_mul, map_pow, map_add, map_sub, RatFunc.algebraMap_C,
    ← RatFunc.algebraMap_eq_C] at h2 ⊢
  field_simp at h2
  linear_combination h2

theorem topIdentity_94 {p : K[X]} {a : ℕ} {α : K} (h : NatDegreeCoeffCondition_19 p a α) : NatDegreeCoeffCondition_19 (p ^ 2) (a + a) (α * α) := by
  rw [sq]; exact topIdentity_29 h h

theorem derivativeEqPow_12 (f N B N' B' : K[X]) (a c1 c0 : K)
    (E1Impl : f * (derivative N * B - N * derivative B) ^ 2 =
      (N ^ 3 + C a * N ^ 2 * B + C c1 * N * B ^ 2 + C c0 * B ^ 3) * B)
    (E2 : f * (derivative N' * B' - N' * derivative B') ^ 2 =
      (N' ^ 3 + C a * N' ^ 2 * B' + C c1 * N' * B' ^ 2 + C c0 * B' ^ 3) * B') :
    f * (derivative (N * B' - N' * B) * (B * B') - (N * B' - N' * B) * derivative (B * B')) *
        ((derivative N * B - N * derivative B) * B' ^ 2 +
          (derivative N' * B' - N' * derivative B') * B ^ 2) =
      (N * B' - N' * B) * (N ^ 2 * B' ^ 2 + N * N' * (B * B') + N' ^ 2 * B ^ 2 +
        C a * (N * B' + N' * B) * (B * B') + C c1 * (B * B') ^ 2) * (B * B') := by
  simp only [derivative_mul, derivative_sub]
  linear_combination B' ^ 4 * E1Impl - B ^ 4 * E2

section ContainsSpecialLinearCardCondition_9

variable {submoduleInProof : Type} [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof]

theorem derivativeEqPolynomial_3 (ratFunc_93 : SubmoduleCharZeroCondition_17) (l : submoduleInProof) (hAlgebraMapNeZero : l ≠ 0) (hl1Impl : l ≠ 1)
    (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] {U B : submoduleInProof[X]} (hB : B.Monic)
    (hX : submoduleZMod_4 l C = algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (X * B + U) / algebraMap submoduleInProof[X] (RatFunc submoduleInProof) B) :
    f l * (derivative (X * B + U) * B - (X * B + U) * derivative B) ^ 2 =
      ((X * B + U) ^ 3 + Polynomial.C (arrIdentity l) * (X * B + U) ^ 2 * B +
        Polynomial.C (l - 5 * linearIndependentIff l C) * (X * B + U) * B ^ 2 +
        Polynomial.C (-4 * arrIdentity l * linearIndependentIff l C - 7 * spanIff l C) * B ^ 3) * B := by
  have h := ratFunc_93 submoduleInProof l hAlgebraMapNeZero hl1Impl C
  rw [hX, algebraMapIdentity_85 _ _ hB.ne_zero, g] at h
  have hB' := RatFunc.algebraMap_ne_zero hB.ne_zero
  apply RatFunc.algebraMap_injective submoduleInProof
  simp only [map_add, map_mul, map_pow, map_sub, aeval_X, aeval_C] at h
  simp only [map_mul, map_pow, map_add, map_sub, RatFunc.algebraMap_C,
    ← RatFunc.algebraMap_eq_C] at h ⊢
  field_simp at h
  linear_combination h

theorem cBound_42 {l : submoduleInProof} (C C' : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] [Finite C']
    (h : MvPolynomialIsHomogeneousCondition_2 l C = MvPolynomialIsHomogeneousCondition_2 l C') : C ≤ C' := by
  intro T hT
  by_cases h0 : T = 0
  · rw [h0]; exact C'.zero_mem
  obtain ⟨T', ⟨hMaxContactReductionIdentity, hValueNeZero_25⟩, hx⟩ := (evalEqToFinset l C' (pointSubmodule T)).1
    (by rw [← h]; exact (evalEqToFinset l C (pointSubmodule T)).2 ⟨T, ⟨hT, h0⟩, rfl⟩)
  cases T with
  | zero => exact absurd rfl h0
  | some x y hxy =>
    cases T' with
    | zero => exact absurd (Set.mem_singleton_iff.2 rfl) hValueNeZero_25
    | some x' y' hxy' =>
      simp only [pointSubmodule] at hx
      subst hx
      rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hxy.1 hxy'.1 rfl with hy | hy
      · subst hy; exact hMaxContactReductionIdentity
      · subst hy
        have := C'.neg_mem hMaxContactReductionIdentity
        rwa [WeierstrassCurve.Affine.Point.neg_some] at this

theorem submoduleElimGt (ratFunc_88 : SubmoduleCharZeroCondition_16) (ratFunc_93 : SubmoduleCharZeroCondition_17) (ratFunc_87 : SubmoduleCharZeroCondition_18) : ContainsSpecialLinearCardCondition_9 := by
  intro submoduleInProof _ _ _ l hAlgebraMapNeZero hl1Impl C C' _ _ hn hvImpl
  have hP : P l C = P l C' := by simpa [elimGt] using congrFun hvImpl 2
  have hQ : Q l C = Q l C' := by simpa [elimGt] using congrFun hvImpl 3
  have hR : R l C = R l C' := by simpa [elimGt] using congrFun hvImpl 4
  have hn0Impl := valueNeZero_150 l C
  have hCoeffNeMapZero := valueNeZero_150 l C'
  have ht1Impl : linearIndependentIff l C = linearIndependentIff l C' := by
    unfold Q at hQ; rw [hn] at hQ
    have := (div_left_inj' (mul_ne_zero (by norm_num) (pow_ne_zero _ hCoeffNeMapZero))).1 hQ
    linear_combination this / 15
  have ht2Impl : spanIff l C = spanIff l C' := by
    unfold R at hR; rw [hn, ht1Impl] at hR
    have := (div_left_inj' (mul_ne_zero (by norm_num) (pow_ne_zero _ hCoeffNeMapZero))).1 hR
    linear_combination -this / 7
  have hp : p l C = p l C' := by unfold P at hP; linear_combination hP
  obtain ⟨U, B, hB, hPolynomialIdentity_2, hX⟩ := monicEqAlgebraMap_4 l C
  obtain ⟨U', B', hB', hStarRingEndIdentity_2, hX'⟩ := monicEqAlgebraMap_4 l C'
  have E1Impl := derivativeEqPolynomial_3 ratFunc_93 l hAlgebraMapNeZero hl1Impl C hB hX
  have E2 := derivativeEqPolynomial_3 ratFunc_93 l hAlgebraMapNeZero hl1Impl C' hB' hX'
  rw [← ht1Impl, ← ht2Impl] at E2
  have hidImpl := derivativeEqPow_12 _ _ _ _ _ _ _ _ E1Impl E2
  have ecInProof_2 : submoduleZMod_4 l C = submoduleZMod_4 l C' := by
    by_contra hNeInProof
    set W := (X * B + U) * B' - (X * B' + U') * B with hWdef
    have hPolynomialGtAlgebraMap : W ≠ 0 := by
      intro h0; apply hNeInProof
      rw [hX, hX', div_eq_div_iff (RatFunc.algebraMap_ne_zero hB.ne_zero)
        (RatFunc.algebraMap_ne_zero hB'.ne_zero), ← map_mul, ← map_mul]
      congr 1; linear_combination h0
    have htargetInProof : (B * B').natDegree = B.natDegree + B'.natDegree := hB.natDegree_mul hB'
    have hj : W.natDegree < B.natDegree + B'.natDegree := by
      rw [← htargetInProof]
      refine natDegree_lt_natDegree hPolynomialGtAlgebraMap ?_
      have hW : W = U * B' - U' * B := by rw [hWdef]; ring
      rw [hW]
      have hB0 : B.degree ≠ ⊥ := degree_ne_bot.2 hB.ne_zero
      have hB0' : B'.degree ≠ ⊥ := degree_ne_bot.2 hB'.ne_zero
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul, degree_mul]; exact WithBot.add_lt_add_right hB0' hPolynomialIdentity_2
      · rw [degree_mul, degree_mul, add_comm B.degree]; exact WithBot.add_lt_add_right hB0 hStarRingEndIdentity_2
    have hN : NatDegreeCoeffCondition_19 (X * B + U) (B.natDegree + 1) 1 := by
      have := natDegree_le_natDegree hPolynomialIdentity_2.le
      exact ratFunc_77 (natDegreeAddLeMaxLe (topIdentity_29 natDegreeXLeCoeffXOne (natDegreeInProof_27 hB)) (coeffEqZeroOfNatDegreeLt (by omega))) (by omega)
        (by ring)
    have hN' : NatDegreeCoeffCondition_19 (X * B' + U') (B'.natDegree + 1) 1 := by
      have := natDegree_le_natDegree hStarRingEndIdentity_2.le
      exact ratFunc_77 (natDegreeAddLeMaxLe (topIdentity_29 natDegreeXLeCoeffXOne (natDegreeInProof_27 hB')) (coeffEqZeroOfNatDegreeLt (by omega))) (by omega)
        (by ring)
    have gam_3 := derivativeInProof_32 hN (natDegreeInProof_27 hB) (D := B.natDegree + B.natDegree) (by omega)
    have hDerivativeIdentity_18 := derivativeInProof_32 hN' (natDegreeInProof_27 hB') (D := B'.natDegree + B'.natDegree) (by omega)
    have hS := natDegreeAddLeMaxLe (topIdentity_29 gam_3 (topIdentity_94 (natDegreeInProof_27 hB')))
      (ratFunc_77 (topIdentity_29 hDerivativeIdentity_18 (topIdentity_94 (natDegreeInProof_27 hB))) (add_comm _ _) rfl)
    have logHeightInProof_11 := topIdentity_29 (natDegreeInProof_27 hB) (natDegreeInProof_27 hB')
    have hWt : NatDegreeCoeffCondition_19 W W.natDegree W.leadingCoeff := ⟨le_rfl, rfl⟩
    have hWEqPolynomial := derivativeInProof_32 hWt logHeightInProof_11 (D := W.natDegree + (B.natDegree + B'.natDegree) - 1) (by omega)
    have hL := topIdentity_29 (topIdentity_29 (topIdentity_74 l) hWEqPolynomial) hS
    have hS1 := topIdentity_29 (topIdentity_94 hN) (topIdentity_94 (natDegreeInProof_27 hB'))
    have hS2 := topIdentity_29 (topIdentity_29 hN hN') logHeightInProof_11
    have frameInProof_2 := topIdentity_29 (topIdentity_94 hN') (topIdentity_94 (natDegreeInProof_27 hB))
    have mvPolynomialInProof_11 := ltSuccOfLe_3 (topIdentity_29 (topIdentity_29 (natDegreeCCoeffCZero (arrIdentity l))
      (natDegreeAddLeMaxLe (topIdentity_29 hN (natDegreeInProof_27 hB')) (ratFunc_77 (topIdentity_29 hN' (natDegreeInProof_27 hB)) (by omega) rfl)))
      logHeightInProof_11)
    have frameInProof_12 := ltSuccOfLe_3 (ltSuccOfLe_3 (topIdentity_29 (natDegreeCCoeffCZero (l - 5 * linearIndependentIff l C)) (topIdentity_94 logHeightInProof_11)))
    have hSig := natDegreeAddLeMaxLe (natDegreeAddLeMaxLe (natDegreeAddLeMaxLe (natDegreeAddLeMaxLe hS1 (ratFunc_77 hS2 (by omega) rfl))
      (ratFunc_77 frameInProof_2 (by omega) rfl)) (ratFunc_77 mvPolynomialInProof_11 (by omega) rfl)) (ratFunc_77 frameInProof_12 (by omega) rfl)
    have hValuationEqBy := topIdentity_29 (topIdentity_29 hWt hSig) logHeightInProof_11
    rw [← hidImpl] at hValuationEqBy
    have hc := hValuationEqBy.2.symm.trans (ratFunc_77 hL (by omega) rfl).2
    have hlc : W.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hPolynomialGtAlgebraMap
    have hcast : ((2 * W.natDegree : ℕ) : submoduleInProof) = ((2 * (B.natDegree + B'.natDegree) + 3 : ℕ) : submoduleInProof) := by
      push_cast at hc ⊢
      apply mul_left_cancel₀ hlc
      linear_combination -hc
    have := Nat.cast_injective hcast
    omega
  have hM : M l (submoduleRatFunc l C - submoduleRatFunc l C') = 0 := by
    have h1 := ratFunc_88 submoduleInProof l C
    have h2 := ratFunc_88 submoduleInProof l C'
    have hMvPolynomialIdentity_7 : ratFuncSubmodule_2 l C = ratFuncSubmodule_2 l C' := by unfold ratFuncSubmodule_2; rw [ecInProof_2, hn]
    rw [hMvPolynomialIdentity_7, h2, hp] at h1
    unfold M at h1 ⊢
    rw [subIdentity_236]
    linear_combination h1
  have hL := (ratFunc_87 submoduleInProof l hAlgebraMapNeZero hl1Impl (submoduleRatFunc l C - submoduleRatFunc l C') 0 0 (by simp [hM])).1
  rw [sub_eq_zero] at hL
  have hnR : ((valuationIdentity l C' : ℕ) : RatFunc submoduleInProof) ≠ 0 := by
    rw [← map_natCast (algebraMap submoduleInProof (RatFunc submoduleInProof))]
    exact (_root_.map_ne_zero _).2 hCoeffNeMapZero
  have hD0 := RatFunc.algebraMap_ne_zero (monicEqToFinset l C).ne_zero
  have hRatFuncIdentity_2 := RatFunc.algebraMap_ne_zero (monicEqToFinset l C').ne_zero
  unfold submoduleRatFunc at hL
  rw [hn, div_eq_div_iff (mul_ne_zero hnR hD0) (mul_ne_zero hnR hRatFuncIdentity_2)] at hL
  have hWLeD : derivative (MvPolynomialIsHomogeneousCondition_2 l C) * MvPolynomialIsHomogeneousCondition_2 l C' = MvPolynomialIsHomogeneousCondition_2 l C * derivative (MvPolynomialIsHomogeneousCondition_2 l C') := by
    apply RatFunc.algebraMap_injective submoduleInProof
    rw [map_mul, map_mul]
    apply mul_left_cancel₀ hnR
    linear_combination hL
  have hDD := pEqQ_27 (monicEqToFinset l C) (monicEqToFinset l C') hWLeD
  exact le_antisymm (cBound_42 C C' hDD) (cBound_42 C' C hDD.symm)

end ContainsSpecialLinearCardCondition_9

theorem linearCombinationSubNeZero (ratFunc_93 : SubmoduleCharZeroCondition_17) : SubmoduleCharZeroCondition_11 := by
  intro submoduleInProof _ _ _ l hAlgebraMapNeZero hl1Impl C _
  refine ⟨?_, linearCombinationInProof ratFunc_93 submoduleInProof l hAlgebraMapNeZero hl1Impl C⟩
  have h1 : l - 1 ≠ 0 := sub_ne_zero.2 hl1Impl
  simp [tendstoGtAtTop, charpolyCarrier, YaImpl, elimGt, a]
  field_simp
  ring

end

end IsogenyEstimates.V.DegreeNeBotDegreeXSubCTheory
