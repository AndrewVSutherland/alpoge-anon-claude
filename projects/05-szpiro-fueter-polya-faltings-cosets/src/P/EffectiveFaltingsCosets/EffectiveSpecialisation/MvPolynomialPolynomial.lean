module
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.NumberTheory.MahlerMeasure
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ValuationConditionCondition_4
open MvPolynomial Arithmetic.V.EffectiveForm

theorem sumLtPow {B : ℕ} : ∀ {s : ℕ} (f : Fin s → ℕ), (∀ j, f j < B) → ∑ j, f j * B ^ (j : ℕ) < B ^ s
  | 0, f, _ => by simp
  | s + 1, f, hf => by
    rw [Fin.sum_univ_succ]
    have ih := sumLtPow (fun j : Fin s => f j.succ) fun j => hf j.succ
    have htail : ∑ j : Fin s, f j.succ * B ^ ((j.succ : Fin (s + 1)) : ℕ) =
        B * ∑ j : Fin s, f j.succ * B ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Fin.val_succ, pow_succ]; ring
    rw [htail, Fin.val_zero, pow_zero, mul_one]
    calc f 0 + B * ∑ j : Fin s, f j.succ * B ^ (j : ℕ) < B + B * ∑ j : Fin s, f j.succ * B ^ (j : ℕ) :=
          Nat.add_lt_add_right (hf 0) _
      _ = B * (∑ j : Fin s, f j.succ * B ^ (j : ℕ) + 1) := by ring
      _ ≤ B * B ^ s := Nat.mul_le_mul_left _ ih
      _ = B ^ (s + 1) := by ring

theorem fIdentity_66 {B : ℕ} (hB : 0 < B) : ∀ {s : ℕ} (f f' : Fin s → ℕ), (∀ j, f j < B) → (∀ j, f' j < B) →
    ∑ j, f j * B ^ (j : ℕ) = ∑ j, f' j * B ^ (j : ℕ) → f = f'
  | 0, f, f', _, _, _ => funext fun j => j.elim0
  | s + 1, f, f', hf, hf', h => by
    have htail : ∀ f : Fin (s + 1) → ℕ, ∑ j, f j * B ^ (j : ℕ) = f 0 + B * ∑ j : Fin s, f j.succ * B ^ (j : ℕ) :=
      fun f => by
        rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [Fin.val_succ, pow_succ]; ring
    rw [htail f, htail f'] at h
    have h0 : f 0 = f' 0 := by
      have := congrArg (· % B) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hf' 0)] using this
    rw [h0] at h
    have hrestImpl := fIdentity_66 hB (fun j : Fin s => f j.succ) (fun j : Fin s => f' j.succ) (fun j => hf j.succ)
      (fun j => hf' j.succ) (Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel h))
    funext j
    exact Fin.cases h0 (fun j => congrFun hrestImpl j) j

variable {σ : Type} [Fintype σ]

def sumEquivFin (B : ℕ) (m : σ →₀ ℕ) : ℕ := ∑ i, m i * B ^ (Fintype.equivFin σ i : ℕ)

def mvPolynomialPolynomial_11 (A : Type) [CommRing A] (B : ℕ) : MvPolynomial σ A →ₐ[A] Polynomial A :=
  aeval fun i => Polynomial.X ^ B ^ (Fintype.equivFin σ i : ℕ)

theorem monomialEqPolynomial_3 {A : Type} [CommRing A] (B : ℕ) (m : σ →₀ ℕ) (a : A) :
    mvPolynomialPolynomial_11 A B (monomial m a) = Polynomial.C a * Polynomial.X ^ sumEquivFin B m := by
  rw [mvPolynomialPolynomial_11, aeval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _, sumEquivFin]
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, Polynomial.algebraMap_eq]
  congr 2
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem equivFinIdentity_9 (B : ℕ) (m : σ →₀ ℕ) :
    sumEquivFin B m = ∑ j, m ((Fintype.equivFin σ).symm j) * B ^ (j : ℕ) :=
  Fintype.sum_equiv (Fintype.equivFin σ) _ _ fun i => by simp

theorem mIdentity_48 {B : ℕ} (hB : 0 < B) {m m' : σ →₀ ℕ} (hm : ∀ i, m i < B) (hm' : ∀ i, m' i < B)
    (h : sumEquivFin B m = sumEquivFin B m') : m = m' := by
  rw [equivFinIdentity_9, equivFinIdentity_9] at h
  have := fIdentity_66 hB _ _ (fun j => hm _) (fun j => hm' _) h
  ext i
  simpa using congrFun this (Fintype.equivFin σ i)

theorem cardStrictBound_13 {B : ℕ} {m : σ →₀ ℕ} (hm : ∀ i, m i < B) : sumEquivFin B m < B ^ Fintype.card σ := by
  rw [equivFinIdentity_9]
  exact sumLtPow _ fun j => hm _

theorem coeffIdentity_143 {A : Type} [CommRing A] {B : ℕ} (hB : 0 < B) (p : MvPolynomial σ A)
    (hp : ∀ m ∈ p.support, ∀ i, m i < B) {m0 : σ →₀ ℕ} (hm0 : ∀ i, m0 i < B) :
    (mvPolynomialPolynomial_11 A B p).coeff (sumEquivFin B m0) = p.coeff m0 := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [monomialEqPolynomial_3, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single m0]
  · simp
  · intro m hm hNeInProof
    exact if_neg fun h => hNeInProof (mIdentity_48 hB hm0 (hp m hm) h).symm
  · intro h
    simp [notMem_support_iff.mp h]

theorem coeffEqZero_91 {A : Type} [CommRing A] (B : ℕ) (p : MvPolynomial σ A) {n : ℕ}
    (hn : ∀ m ∈ p.support, sumEquivFin B m ≠ n) : (mvPolynomialPolynomial_11 A B p).coeff n = 0 := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [monomialEqPolynomial_3, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  exact Finset.sum_eq_zero fun m hm => if_neg fun h => hn m hm h.symm

theorem castRingHomIdentity_31 {A : Type} [CommRing A] (B : ℕ) (R : MvPolynomial σ ℤ) :
    mvPolynomialPolynomial_11 A B (R.map (Int.castRingHom A)) = (mvPolynomialPolynomial_11 ℤ B R).map (Int.castRingHom A) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp [mvPolynomialPolynomial_11]
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.map_add]
  | mul_X p i hp =>
    simp only [map_mul, hp, MvPolynomial.map_X, Polynomial.map_mul]
    simp [mvPolynomialPolynomial_11]

theorem cNeCastRingHom {b : ℕ} {R : MvPolynomial σ ℤ} (hR : Bounded b R)
    (hR0Impl : R ≠ 0) {P : MvPolynomial σ ℚ} (hP : P ∣ R.map (Int.castRingHom ℚ)) :
    ∃ (P' : MvPolynomial σ ℤ) (c : ℚ), c ≠ 0 ∧ P'.map (Int.castRingHom ℚ) = C c * P ∧
      Bounded ((b + 2) ^ (Fintype.card σ + 2)) P' := by
  classical
  set s := Fintype.card σ with hs
  set B := b + 1 with hBdefImpl
  have hB : 0 < B := Nat.succ_pos b
  have hMapInjectiveDistinct : R.map (Int.castRingHom ℚ) ≠ 0 := fun h =>
    hR0Impl (map_injective _ (RingHom.injective_int (Int.castRingHom ℚ)) (by simpa using h))
  obtain ⟨Q, hQ⟩ := hP
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hQ
    exact hMapInjectiveDistinct hQ
  have hAevalGtElim : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact hMapInjectiveDistinct hQ
  have hPdeg : P.totalDegree ≤ b := by
    have h1 := totalDegree_mul_of_isDomain hP0 hAevalGtElim
    rw [← hQ] at h1
    have h2 : (R.map (Int.castRingHom ℚ)).totalDegree ≤ b := (Finset.sup_mono (support_map_subset _ _)).trans hR.1
    omega
  have hSupport_4 : ∀ m ∈ P.support, ∀ i, m i < B := fun m hm i =>
    Nat.lt_succ_of_le ((monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree P i).trans hPdeg))
  have hSupport_5 : ∀ m ∈ R.support, ∀ i, m i < B := fun m hm i =>
    Nat.lt_succ_of_le ((monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree R i).trans hR.1))
  set contentInProof_2 := mvPolynomialPolynomial_11 ℚ B P with hExpIdentity_19
  set contentInProof_3 := mvPolynomialPolynomial_11 ℤ B R with hFinrankNeNe_2
  have hCastRingHomEqBy_3 : contentInProof_2 ∣ contentInProof_3.map (Int.castRingHom ℚ) := by
    rw [hFinrankNeNe_2, ← castRingHomIdentity_31, hQ, map_mul]
    exact dvd_mul_right _ _
  have hNeInProof : ∀ {A : Type} [CommRing A] (p : MvPolynomial σ A), p ≠ 0 → (∀ m ∈ p.support, ∀ i, m i < B) →
      mvPolynomialPolynomial_11 A B p ≠ 0 := fun p hp contentInProof_4 h => by
    obtain ⟨m, hm⟩ : p.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hp)
    have hc := coeffIdentity_143 hB p contentInProof_4 (contentInProof_4 m hm)
    rw [h, Polynomial.coeff_zero] at hc
    exact mem_support_iff.mp hm hc.symm
  have hContent_3 : contentInProof_2 ≠ 0 := hNeInProof P hP0 hSupport_4
  have hContent_2 : contentInProof_3 ≠ 0 := hNeInProof R hR0Impl hSupport_5
  obtain ⟨β, hIntermediateFieldIdentity_8, hβ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) contentInProof_2
  set q0 := IsLocalization.integerNormalization (nonZeroDivisors ℤ) contentInProof_2 with pNat_4
  have filterInProof_54 : (β : ℤ) ≠ 0 := nonZeroDivisors.ne_zero hIntermediateFieldIdentity_8
  have hCoeffNeEqCOfNatDegreeEqZero : q0 ≠ 0 := fun h => by
    rw [h, Polynomial.map_zero] at hβ
    exact hContent_3 ((smul_eq_zero.mp hβ.symm).resolve_left filterInProof_54)
  set q := q0.primPart with rangePolynomial_2
  have hIsPrimitiveEqPolynomial : q.IsPrimitive := Polynomial.isPrimitive_primPart q0
  have hcont : q0.content ≠ 0 := mt Polynomial.content_eq_zero_iff.mp hCoeffNeEqCOfNatDegreeEqZero
  have hQ0EqPolynomial : q0 = Polynomial.C q0.content * q := Polynomial.eq_C_content_mul_primPart q0
  set lam : ℚ := (β : ℚ) / (q0.content : ℚ) with hLamExp
  have hContinuousEqFunProp : (q0.content : ℚ) ≠ 0 := by exact_mod_cast hcont
  have hlam : lam ≠ 0 := div_ne_zero (by exact_mod_cast filterInProof_54) hContinuousEqFunProp
  have hCoeffEqMvPolynomial : ∀ k, (q.coeff k : ℚ) = lam * contentInProof_2.coeff k := fun k => by
    have h2 := congrArg (fun p => Polynomial.coeff p k) hβ
    simp only [Polynomial.coeff_map, Polynomial.coeff_smul] at h2
    rw [hQ0EqPolynomial, Polynomial.coeff_C_mul, algebraMap_int_eq, eq_intCast, Int.cast_mul, zsmul_eq_mul] at h2
    rw [hLamExp, div_mul_eq_mul_div, eq_div_iff hContinuousEqFunProp]
    linear_combination h2
  have hResidueEqMinpoly : q.map (Int.castRingHom ℚ) = Polynomial.C lam * contentInProof_2 := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, eq_intCast, hCoeffEqMvPolynomial]
  have hCastRingHomEqBy_2 : q.map (Int.castRingHom ℚ) ∣ contentInProof_3.map (Int.castRingHom ℚ) := by
    rw [hResidueEqMinpoly]
    exact (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hlam)).mul_left_dvd.mpr hCastRingHomEqBy_3
  obtain ⟨S, hS⟩ := (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast q contentInProof_3 hIsPrimitiveEqPolynomial).mpr hCastRingHomEqBy_2
  have hS0 : S ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hS
    exact hContent_2 hS
  set D := q.natDegree with hD
  have hDiscrIdentity_2 : D < B ^ s := by
    have h1 : D ≤ contentInProof_3.natDegree := Polynomial.natDegree_le_of_dvd ⟨S, hS⟩ hContent_2
    have h2 : contentInProof_3.natDegree < B ^ s := by
      by_contra! hgeImpl
      apply Polynomial.leadingCoeff_ne_zero.mpr hContent_2
      refine coeffEqZero_91 B R fun m hm heq => ?_
      have := cardStrictBound_13 (hSupport_5 m hm)
      rw [← hs] at this
      omega
    omega
  set subgroupEquiv_3 : Polynomial ℂ := contentInProof_3.map (Int.castRingHom ℂ) with hCm
  have hSubgroupEquivIdentity_4 : subgroupEquiv_3.support ⊆ R.support.image (sumEquivFin B) := fun n hn => by
    by_contra hni
    apply Polynomial.mem_support_iff.mp hn
    rw [hCm, Polynomial.coeff_map, coeffEqZero_91 B R fun m hm heq => hni (Finset.mem_image.mpr ⟨m, hm, heq⟩),
      map_zero]
  have hSupportEqBy_6 : (∑ m ∈ R.support, |(R.coeff m : ℝ)|) ≤ 2 ^ b := by
    have := hR.2
    have hcast : ((∑ m ∈ R.support, (R.coeff m).natAbs : ℕ) : ℝ) ≤ 2 ^ b := by exact_mod_cast this
    simpa [Nat.cast_sum, Nat.cast_natAbs] using hcast
  have hM : subgroupEquiv_3.mahlerMeasure ≤ 2 ^ b := by
    refine (Polynomial.mahlerMeasure_le_sum_norm_coeff subgroupEquiv_3).trans ?_
    rw [Polynomial.sum_def]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hSubgroupEquivIdentity_4 fun _ _ _ => norm_nonneg _).trans ?_
    rw [Finset.sum_image fun m hm m' hm' h => mIdentity_48 hB (hSupport_5 m hm) (hSupport_5 m' hm') h]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun m hm => ?_)) hSupportEqBy_6
    rw [hCm, Polynomial.coeff_map, hFinrankNeNe_2, coeffIdentity_143 hB R hSupport_5 (hSupport_5 m hm), eq_intCast, Complex.norm_intCast]
  have hRangeEqBy_6 : (∑ k ∈ Finset.range (D + 1), |(q.coeff k : ℝ)|) ≤ 2 ^ D * 2 ^ b := by
    calc (∑ k ∈ Finset.range (D + 1), |(q.coeff k : ℝ)|) ≤ ∑ k ∈ Finset.range (D + 1), (D.choose k : ℝ) * 2 ^ b :=
          Finset.sum_le_sum fun k _ => by
            have h := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure k
              (q.map (Int.castRingHom ℂ)) (S.map (Int.castRingHom ℂ)) (Polynomial.one_le_mahlerMeasure_of_ne_zero hS0)
            rw [← Polynomial.map_mul, ← hS, ← hCm,
              Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _), Polynomial.coeff_map, eq_intCast,
              Complex.norm_intCast] at h
            exact h.trans (mul_le_mul_of_nonneg_left hM (by positivity))
      _ = 2 ^ D * 2 ^ b := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose D
  obtain ⟨P', hCoeffInProof_26⟩ : ∃ P' : MvPolynomial σ ℤ, P' = ∑ m ∈ P.support, monomial m (q.coeff (sumEquivFin B m)) :=
    ⟨_, rfl⟩
  have hCoeffEqSupport : ∀ m, P'.coeff m = if m ∈ P.support then q.coeff (sumEquivFin B m) else 0 := fun m => by
    simp only [hCoeffInProof_26, coeff_sum, coeff_monomial]
    exact Finset.sum_ite_eq' _ _ _
  have hSupportIdentity_25 : P'.support ⊆ P.support := fun m hm => by
    by_contra h
    exact mem_support_iff.mp hm (by rw [hCoeffEqSupport, if_neg h])
  refine ⟨P', lam, hlam, ?_, ⟨?_, ?_⟩⟩
  · ext m
    rw [coeff_map, hCoeffEqSupport, coeff_C_mul]
    split_ifs with hm
    · rw [eq_intCast, hCoeffEqMvPolynomial, hExpIdentity_19, coeffIdentity_143 hB P hSupport_4 (hSupport_4 m hm)]
    · rw [map_zero, notMem_support_iff.mp hm, mul_zero]
  · refine (Finset.sup_mono hSupportIdentity_25).trans (hPdeg.trans ?_)
    exact (Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)
  ·
    have hinj : Set.InjOn (sumEquivFin B) P'.support := fun m hm m' hm' h =>
      mIdentity_48 hB (hSupport_4 m (hSupportIdentity_25 hm)) (hSupport_4 m' (hSupportIdentity_25 hm')) h
    have himgImpl : P'.support.image (sumEquivFin B) ⊆ Finset.range (D + 1) := fun k hk => by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
      have hc : q.coeff (sumEquivFin B m) ≠ 0 := by
        have := mem_support_iff.mp hm
        rwa [hCoeffEqSupport, if_pos (hSupportIdentity_25 hm)] at this
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hc))
    have hnatImpl : ∑ m ∈ P'.support, (P'.coeff m).natAbs ≤ ∑ k ∈ Finset.range (D + 1), (q.coeff k).natAbs := by
      calc ∑ m ∈ P'.support, (P'.coeff m).natAbs = ∑ m ∈ P'.support, (q.coeff (sumEquivFin B m)).natAbs :=
            Finset.sum_congr rfl fun m hm => by rw [hCoeffEqSupport, if_pos (hSupportIdentity_25 hm)]
        _ = ∑ k ∈ P'.support.image (sumEquivFin B), (q.coeff k).natAbs := (Finset.sum_image (f := fun k => (q.coeff k).natAbs) (s := P'.support) (g := sumEquivFin B) hinj).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg himgImpl fun _ _ _ => Nat.zero_le _
    have hCardBound_19 : ∑ k ∈ Finset.range (D + 1), (q.coeff k).natAbs ≤ 2 ^ D * 2 ^ b := by
      have h1 : ((∑ k ∈ Finset.range (D + 1), (q.coeff k).natAbs : ℕ) : ℝ) ≤ ((2 ^ D * 2 ^ b : ℕ) : ℝ) := by
        push_cast
        simpa [Nat.cast_natAbs] using hRangeEqBy_6
      exact Nat.cast_le.mp h1
    have hexpImpl : D + b ≤ (b + 2) ^ (s + 2) := by
      have h3 : B ^ s ≤ (b + 2) ^ s := Nat.pow_le_pow_left (by omega) s
      have h4 : 1 ≤ (b + 2) ^ s := Nat.one_le_pow _ _ (by omega)
      have h5 : (b + 2) ^ (s + 2) = (b + 2) ^ s * (b + 2) ^ 2 := by ring
      rw [h5]
      have h6Impl : D + b ≤ (b + 2) ^ s + b := by omega
      refine h6Impl.trans ?_
      have h7 : b ≤ (b + 2) ^ s * b := Nat.le_mul_of_pos_left b h4
      nlinarith [h7, h4]
    calc ∑ m ∈ P'.support, (P'.coeff m).natAbs ≤ 2 ^ D * 2 ^ b := hnatImpl.trans hCardBound_19
      _ = 2 ^ (D + b) := (pow_add 2 D b).symm
      _ ≤ 2 ^ ((b + 2) ^ (s + 2)) := Nat.pow_le_pow_right (by norm_num) hexpImpl

end Corollaries.LogCotangent.ValuationConditionCondition_4
