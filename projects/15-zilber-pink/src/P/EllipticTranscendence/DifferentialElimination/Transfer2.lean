import Mathlib
import P.EllipticTranscendence.DifferentialElimination.NumberFieldValuationCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.M.VarsMapOfInjectiveSumFinsetSumTheory

open MvPolynomial

noncomputable section

section MvPolynomialCertIsHomogeneousData

variable {FractionRingMvPolynomialCarrier : Type*} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

omit [IsDomain R] [CharZero R] in
theorem evalIdentity_445 (φ : R →+* FractionRingMvPolynomialCarrier) (η : Fin 10 → FractionRingMvPolynomialCarrier) (δ : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier)
    (hφ : ∀ r, δ (φ r) = 0) (G : MvPolynomial (Fin 10) R) :
    δ (eval₂ φ η G) = ∑ m, eval₂ φ η (pderiv m G) * δ (η m) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [hφ]
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p k hp =>
    rw [Finset.sum_congr rfl (fun m _ => by rw [pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X, add_mul])]
    rw [Finset.sum_add_distrib]
    have h2 : ∑ m, eval₂ φ η p * eval₂ φ η (pderiv m (X k)) * δ (η m) = eval₂ φ η p * δ (η k) := by
      rw [Finset.sum_eq_single k (fun b _ hb => by rw [pderiv_X_of_ne hb.symm]; simp) (by simp)]
      simp
    rw [h2]
    rw [eval₂_mul, eval₂_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun m _ => by ring)

omit [IsDomain R] [CharZero R] in
theorem pderivEqZero_24 (S : Finset (Fin 10)) (G : MvPolynomial (Fin 10) R)
    (hS : ∀ α, G.coeff α ≠ 0 → ∀ m ∉ S, α m = 0) (m : Fin 10) (hm : m ∉ S) : pderiv m G = 0 := by
  ext α
  rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases h : G.coeff (α + Finsupp.single m 1) = 0
  · rw [h, zero_mul]
  · have := hS _ h m hm
    simp at this

theorem evalEqCoeff_33 (φ : R →+* FractionRingMvPolynomialCarrier) (η : Fin 10 → FractionRingMvPolynomialCarrier) (S : Finset (Fin 10)) (δ : Fin 10 → Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier)
    (hφ : ∀ j ∈ S, ∀ r, δ j (φ r) = 0)
    (hη : ∀ j ∈ S, ∀ m ∈ S, δ j (η m) = if m = j then 1 else 0) :
    ∀ (n : ℕ) (G : MvPolynomial (Fin 10) R), G.totalDegree < n → G ≠ 0 →
      (∀ α, G.coeff α ≠ 0 → ∀ m ∉ S, α m = 0) → eval₂ φ η G = 0 →
        ∃ α, G.coeff α ≠ 0 ∧ φ (G.coeff α) = 0 := by
  intro n
  induction n with
  | zero => intro G h; omega
  | succ n ih =>
    intro G hdegImpl hG hS logHeightLeFinrank
    by_cases hj : ∃ j ∈ S, pderiv j G ≠ 0
    · obtain ⟨j, hjSImpl, hj0⟩ := hj
      have hsupp : ∀ α, (pderiv j G).coeff α ≠ 0 → G.coeff (α + Finsupp.single j 1) ≠ 0 := by
        intro α h h'
        rw [coeff_pderiv, h', zero_mul] at h
        exact h rfl
      have coeffInProof_54 : (pderiv j G).totalDegree < n := by
        obtain ⟨α0, hα0⟩ : ∃ α, (pderiv j G).coeff α ≠ 0 := by
          by_contra hc
          push Not at hc
          exact hj0 (MvPolynomial.ext _ _ (fun α => by rw [hc α, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]))
        have key : ∀ α, (pderiv j G).coeff α ≠ 0 → (α.sum fun _ e => e) < n := by
          intro α hα
          have h1 := le_totalDegree (mem_support_iff.mpr (hsupp α hα))
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h1
          omega
        have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (key α0 hα0)
        unfold totalDegree
        rw [Finset.sup_lt_iff (by simpa using hn)]
        intro α hα
        exact key α (mem_support_iff.mp hα)
      have hS' : ∀ α, (pderiv j G).coeff α ≠ 0 → ∀ m ∉ S, α m = 0 := by
        intro α hα m hm
        have := hS _ (hsupp α hα) m hm
        simp only [Finsupp.add_apply] at this
        omega
      have hMvPolynomialIdentity_3 : eval₂ φ η (pderiv j G) = 0 := by
        have h1 := evalIdentity_445 φ η (δ j) (hφ j hjSImpl) G
        rw [logHeightLeFinrank, Derivation.map_zero, Finset.sum_eq_single j] at h1
        · rw [hη j hjSImpl j hjSImpl, if_pos rfl, mul_one] at h1
          exact h1.symm
        · intro b _ hb
          by_cases hbSImpl : b ∈ S
          · rw [hη j hjSImpl b hbSImpl, if_neg hb, mul_zero]
          · rw [pderivEqZero_24 S G hS b hbSImpl, eval₂_zero, zero_mul]
        · simp
      obtain ⟨α, hα, hHboundIdentity⟩ := ih _ coeffInProof_54 hj0 hS' hMvPolynomialIdentity_3
      refine ⟨α + Finsupp.single j 1, hsupp α hα, ?_⟩
      rw [coeff_pderiv, map_mul] at hHboundIdentity
      rcases mul_eq_zero.mp hHboundIdentity with h | h
      · exact h
      · exfalso
        rw [map_add, map_natCast, map_one] at h
        exact (Nat.cast_add_one_ne_zero (α j)) h
    · push Not at hj
      have hzeroImpl : ∀ α, G.coeff α ≠ 0 → α = 0 := by
        intro α hα
        ext m
        by_cases hm : m ∈ S
        · by_contra hNeInProof
          simp only [Finsupp.coe_zero, Pi.zero_apply] at hNeInProof
          have h1 : (pderiv m G).coeff (α - Finsupp.single m 1) ≠ 0 := by
            rw [coeff_pderiv]
            have hle : Finsupp.single m 1 ≤ α :=
              Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hNeInProof)
            rw [tsub_add_cancel_of_le hle]
            refine mul_ne_zero hα ?_
            have hm1 : (α - Finsupp.single m 1 : Fin 10 →₀ ℕ) m + 1 = α m := by
              rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
            rw [show (((α - Finsupp.single m 1 : Fin 10 →₀ ℕ) m : ℕ) : R) + 1 =
                (((α - Finsupp.single m 1 : Fin 10 →₀ ℕ) m + 1 : ℕ) : R) by push_cast; ring, hm1]
            exact_mod_cast hNeInProof
          rw [hj m hm, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
          exact h1 rfl
        · simpa using hS α hα m hm
      have h0 : G.coeff 0 ≠ 0 := by
        by_contra hc
        apply hG
        ext α
        by_cases hα : G.coeff α = 0
        · rw [hα, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        · rw [hzeroImpl α hα] at hα; exact absurd hc hα
      refine ⟨0, h0, ?_⟩
      rw [eval₂_eq, Finset.sum_eq_single 0] at logHeightLeFinrank
      · simpa using logHeightLeFinrank
      · intro b hb hb0Impl
        exact absurd (hzeroImpl b (mem_support_iff.mp hb)) hb0Impl
      · intro h; exact absurd (mem_support_iff.mpr h0) h

end MvPolynomialCertIsHomogeneousData

end

end IsogenyEstimates.M.VarsMapOfInjectiveSumFinsetSumTheory

namespace IsogenyEstimates.M.VarsMapOfInjectiveSumFinsetSumTheory

open MvPolynomial

noncomputable section

section Chain

variable {FractionRingMvPolynomialCarrier : Type*} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier]

theorem derivativeIdentity_11 (d : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier) (matrixInProof_43 : Fin 5 → FractionRingMvPolynomialCarrier)
    (hd : ∀ k, d (matrixInProof_43 k) = d (matrixInProof_43 0) * aeval matrixInProof_43 (D ℚ (X k))) (B : CharpolyCarrier ℚ) :
    d (aeval matrixInProof_43 B) = d (matrixInProof_43 0) * aeval matrixInProof_43 (D ℚ B) := by
  induction B using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, Derivation.map_algebraMap, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap,
      map_zero, mul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, mul_add]
  | mul_X p k hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hd k, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
    ring

theorem aevalEqOne_15 (matrixInProof_43 : Fin 5 → FractionRingMvPolynomialCarrier) : aeval matrixInProof_43 (D ℚ (X 0)) = 1 := by
  simp [D, e, rangeIdentity_3, ratFunc_6, charpolyCarrier, YaImpl, charpolyCarrier_2, charpolyCarrier_4, charpolyCarrier_3, pderiv_X]

theorem aevalEqMatrix_12 (matrixInProof_43 : Fin 5 → FractionRingMvPolynomialCarrier) : aeval matrixInProof_43 (D ℚ (X 1)) = -(2 * matrixInProof_43 1 ^ 2 * (2 * matrixInProof_43 0 - 1)) := by
  simp [D, e, rangeIdentity_3, ratFunc_6, charpolyCarrier, YaImpl, charpolyCarrier_2, charpolyCarrier_4, charpolyCarrier_3, pderiv_X]

theorem aevalIdentity_833 (matrixInProof_43 : Fin 5 → FractionRingMvPolynomialCarrier) (k : Fin 5) : aeval matrixInProof_43 (D ℚ (X k)) = aeval matrixInProof_43 (D ℤ (X k)) := by
  fin_cases k <;> simp [D, e, rangeIdentity_3, ratFunc_6, charpolyCarrier, YaImpl, charpolyCarrier_2, charpolyCarrier_4, charpolyCarrier_3, pderiv_X]

theorem matrixIdentity_885 (d : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier) (matrixInProof_43 : Fin 5 → FractionRingMvPolynomialCarrier) (h : aeval matrixInProof_43 (tendstoGtAtTop ℤ) = 0) :
    d (matrixInProof_43 1) = d (matrixInProof_43 0) * (-(2 * matrixInProof_43 1 ^ 2 * (2 * matrixInProof_43 0 - 1))) := by
  have h1 : 2 * matrixInProof_43 0 * (matrixInProof_43 0 - 1) * matrixInProof_43 1 - 1 = 0 := by simpa [tendstoGtAtTop, charpolyCarrier, YaImpl] using h
  have d2 : d (2 : FractionRingMvPolynomialCarrier) = 0 := by
    have := d.map_natCast 2
    simpa using this
  have h2 := congrArg d h1
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero, map_zero, d2] at h2
  linear_combination matrixInProof_43 1 * h2 - d (matrixInProof_43 1) * h1

theorem matrixIdentity_570 (d : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier) (matrixInProof_43 : Fin 5 → FractionRingMvPolynomialCarrier) (hr : aeval matrixInProof_43 (tendstoGtAtTop ℤ) = 0)
    (hn : AevalCondition_9 d matrixInProof_43 0) : ∀ k, d (matrixInProof_43 k) = d (matrixInProof_43 0) * aeval matrixInProof_43 (D ℚ (X k)) := by
  intro k
  fin_cases k
  · simp [aevalEqOne_15]
  · simp only [Fin.mk_one, Fin.isValue]
    rw [matrixIdentity_885 d matrixInProof_43 hr, aevalEqMatrix_12]
  · have := hn 0
    rw [aevalIdentity_833]
    simpa [powerSeries_7] using this
  · have := hn 1
    rw [aevalIdentity_833]
    simpa [powerSeries_7] using this
  · have := hn 2
    rw [aevalIdentity_833]
    simpa [powerSeries_7] using this

theorem pderivEqPolynomial_3 (d : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier) (matrixInProof_43 : Fin 5 → FractionRingMvPolynomialCarrier)
    (hd : ∀ k, d (matrixInProof_43 k) = d (matrixInProof_43 0) * aeval matrixInProof_43 (D ℚ (X k))) (hd0Impl : d (matrixInProof_43 0) ≠ 0) (B : CharpolyCarrier ℚ)
    (hB : aeval matrixInProof_43 B = 0) : ∀ j, aeval matrixInProof_43 ((D ℚ)^[j] B) = 0 := by
  intro j
  induction j with
  | zero => simpa using hB
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have := derivativeIdentity_11 d matrixInProof_43 hd ((D ℚ)^[j] B)
    rw [ih, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hd0Impl

theorem aevalEqZero_99 (d : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier) (u : Fin 2 → FractionRingMvPolynomialCarrier) (hu : ∀ b, d (u b) = 0)
    (r : MvPolynomial (Fin 2) ℚ) : d (aeval u r) = 0 := by
  induction r using MvPolynomial.induction_on with
  | C a => rw [aeval_C, Derivation.map_algebraMap]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p k hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hu k, mul_zero, mul_zero,
      add_zero]

theorem transfer {F : Type*} [Field F] [CharZero F] (y q : Fin 5 → F) (ξ : Fin 10 → F)
    (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → FractionRingMvPolynomialCarrier)
    (hx : ∀ i, aeval ξ (lam i) = IsogenyEstimates.E.appendInProof y q i)
    (hG : ∀ G : MvPolynomial (Fin 10) ℚ, aeval η G = 0 → aeval ξ G = 0) (B : CharpolyCarrier ℚ)
    (hB : aeval (IsogenyEstimates.E.aevalLam lam η) B = 0) : aeval y B = 0 := by
  set L : Fin 5 → MvPolynomial (Fin 10) ℚ := fun k => map (algebraMap ℤ ℚ) (lam (Fin.castAdd 5 k))
  have e1 : aeval (IsogenyEstimates.E.aevalLam lam η) B = aeval η (bind₁ L B) := by
    rw [aeval_bind₁]
    have : (fun k => aeval η (L k)) = IsogenyEstimates.E.aevalLam lam η := by
      funext k
      simp only [L, IsogenyEstimates.E.aevalLam, aeval_map_algebraMap]
    rw [this]
  have e2 : aeval y B = aeval ξ (bind₁ L B) := by
    rw [aeval_bind₁]
    have : (fun k => aeval ξ (L k)) = y := by
      funext k
      simp only [L, aeval_map_algebraMap, hx, IsogenyEstimates.E.appendInProof, Fin.append_left]
    rw [this]
  rw [e2]
  exact hG _ (e1 ▸ hB)

end Chain

end

end IsogenyEstimates.M.VarsMapOfInjectiveSumFinsetSumTheory

namespace IsogenyEstimates.M.VarsMapOfInjectiveSumFinsetSumTheory

open MvPolynomial IsogenyEstimates.E IsogenyEstimates.G

noncomputable section

section Rel

theorem leadIdentity {j : Fin 10} {p : MvPolynomial (Fin 10) ℤ} (h : TotalDegreeCondition_2 j p) :
    TotalDegreeCondition_2 j (map (algebraMap ℤ ℚ) p) := by
  have hinj : Function.Injective (algebraMap ℤ ℚ) := (algebraMap ℤ ℚ).injective_int
  have hsupp : (map (algebraMap ℤ ℚ) p).support = p.support := support_map_of_injective p hinj
  have hdegImpl : (map (algebraMap ℤ ℚ) p).totalDegree = p.totalDegree := by
    unfold totalDegree; rw [hsupp]
  obtain ⟨⟨hvImpl, hc⟩, hpos⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [vars_map_of_injective _ hinj]; exact hvImpl
  · rw [hdegImpl, coeff_map]
    intro h0
    apply hc
    exact hinj (by rw [h0, map_zero])
  · rw [hdegImpl]; exact hpos

theorem algebraMapLeTotalDegree (p : MvPolynomial (Fin 10) ℤ) :
    (map (algebraMap ℤ ℚ) p).totalDegree ≤ p.totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective p (algebraMap ℤ ℚ).injective_int]

def finsuppSingle_40 (z' kkImpl : ℕ) (hz : z' ≤ 9) (ι : Fin 2 ⊕ Fin z' → Fin (kkImpl + 1)) : Fin 10 →₀ ℕ :=
  ∑ k : Fin z', Finsupp.single (⟨k.val, by omega⟩ : Fin 10) (ι (Sum.inr k)).val

def finsuppSingle_52 {z' kkImpl : ℕ} (ι : Fin 2 ⊕ Fin z' → Fin (kkImpl + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (ι (Sum.inl 0)).val + Finsupp.single 1 (ι (Sum.inl 1)).val

theorem finsuppSingleEqInr (z' kkImpl : ℕ) (hz : z' ≤ 9) (ι : Fin 2 ⊕ Fin z' → Fin (kkImpl + 1)) (k : Fin z') :
    finsuppSingle_40 z' kkImpl hz ι ⟨k.val, by omega⟩ = (ι (Sum.inr k)).val := by
  unfold finsuppSingle_40
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    rw [Finsupp.single_apply, if_neg]
    intro h
    apply hb
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · simp

theorem finsuppSingleEqZero_2 (z' kkImpl : ℕ) (hz : z' ≤ 9) (ι : Fin 2 ⊕ Fin z' → Fin (kkImpl + 1)) (m : Fin 10)
    (hm : z' ≤ m.val) : finsuppSingle_40 z' kkImpl hz ι m = 0 := by
  unfold finsuppSingle_40
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [Finsupp.single_apply, if_neg]
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem finsuppSingleLeMul (z' kkImpl : ℕ) (hz : z' ≤ 9) (ι : Fin 2 ⊕ Fin z' → Fin (kkImpl + 1)) :
    ((finsuppSingle_40 z' kkImpl hz ι).sum fun _ e => e) ≤ z' * kkImpl := by
  unfold finsuppSingle_40
  rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  simp only [Finsupp.sum_single_index]
  calc ∑ k : Fin z', (ι (Sum.inr k)).val ≤ ∑ _k : Fin z', kkImpl :=
        Finset.sum_le_sum (fun k _ => Nat.lt_succ_iff.mp (ι (Sum.inr k)).isLt)
    _ = z' * kkImpl := by simp

theorem finCasesFinsuppSingleEq {z' kkImpl : ℕ} (hz : z' ≤ 9) (ι ι' : Fin 2 ⊕ Fin z' → Fin (kkImpl + 1))
    (h1 : finsuppSingle_40 z' kkImpl hz ι = finsuppSingle_40 z' kkImpl hz ι') (h2 : finsuppSingle_52 ι = finsuppSingle_52 ι') : ι = ι' := by
  funext c
  rcases c with b | k
  · have := congrArg (fun f : Fin 2 →₀ ℕ => f b) h2
    fin_cases b <;> simp [finsuppSingle_52] at this <;> exact Fin.ext this
  · have := congrArg (fun f : Fin 10 →₀ ℕ => f ⟨k.val, by omega⟩) h1
    simp only [finsuppSingleEqInr] at this
    exact Fin.ext this

theorem powStrictBound_116 (z' δ P : ℕ) (hz : z' ≤ 9) (hδ : 1 ≤ δ) (hP : P ≤ δ ^ 10) :
    1 * P * ((z' + 2) * matrixZMod_7 δ + 0 * 1 + 1) ^ (z' + 1) < (matrixZMod_7 δ + 1) ^ (2 + z') := by
  set kkImpl := matrixZMod_7 δ with hkkImpl
  have hk : kkImpl = 11 ^ 10 * δ ^ 10 := by rw [hkkImpl]; unfold matrixZMod_7 matrixZMod; rfl
  have h1 : (z' + 2) * kkImpl + 0 * 1 + 1 ≤ (z' + 2) * (kkImpl + 1) := by nlinarith
  have h2 : (z' + 2) ^ (z' + 1) ≤ 11 ^ 10 :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by norm_num) (by omega))
  calc 1 * P * ((z' + 2) * kkImpl + 0 * 1 + 1) ^ (z' + 1)
      ≤ δ ^ 10 * ((z' + 2) * (kkImpl + 1)) ^ (z' + 1) := by
        rw [one_mul]; exact Nat.mul_le_mul hP (Nat.pow_le_pow_left h1 _)
    _ = δ ^ 10 * (z' + 2) ^ (z' + 1) * (kkImpl + 1) ^ (z' + 1) := by rw [mul_pow, mul_assoc]
    _ ≤ δ ^ 10 * 11 ^ 10 * (kkImpl + 1) ^ (z' + 1) := by gcongr
    _ = kkImpl * (kkImpl + 1) ^ (z' + 1) := by rw [hk]; ring
    _ < (kkImpl + 1) * (kkImpl + 1) ^ (z' + 1) := by
        apply Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
    _ = (kkImpl + 1) ^ (2 + z') := by ring

variable {FractionRingMvPolynomialCarrier : Type*} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier]

theorem toRingHomEqZero (hMap_7 : RelPolynomialCondition) (z' δ : ℕ) (hz : z' ≤ 9) (hLe_112 : 1024 ≤ δ)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (htriImpl : ConstVarSaturationData (z' + 1) δ m)
    (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (hlam : ∀ i, (lam i).IsHomogeneous 1)
    (η : Fin 10 → FractionRingMvPolynomialCarrier) (hm0 : ∀ j : Fin 10, z' + 1 ≤ j.val → aeval η (m j) = 0) (i : Fin 5) :
    ∃ G : MvPolynomial (Fin 10) (MvPolynomial (Fin 2) ℚ), G ≠ 0 ∧
      (∀ α, G.coeff α ≠ 0 → ∀ m' : Fin 10, z' ≤ m'.val → α m' = 0) ∧
      (∀ α, (G.coeff α).totalDegree ≤ 2 * matrixZMod_7 δ) ∧
      eval₂ (aeval (![aevalLam lam η 0, aevalLam lam η i] : Fin 2 → FractionRingMvPolynomialCarrier)).toRingHom η G = 0 := by
  set kkImpl := matrixZMod_7 δ
  set I := Fin 2 ⊕ Fin z' → Fin (kkImpl + 1)
  set hLNonneg : MvPolynomial (Fin 10) ℚ := map (algebraMap ℤ ℚ) (lam (Fin.castAdd 5 0))
  set StarIdentityConstantCoeffCondition : MvPolynomial (Fin 10) ℚ := map (algebraMap ℤ ℚ) (lam (Fin.castAdd 5 i))
  let Ψ : I → MvPolynomial (Fin 10) ℚ := fun ι =>
    hLNonneg ^ (ι (Sum.inl 0)).val * StarIdentityConstantCoeffCondition ^ (ι (Sum.inl 1)).val * monomial (finsuppSingle_40 z' kkImpl hz ι) 1
  let Rel : Fin 10 → Polynomial (MvPolynomial (Fin 10) ℚ) := fun j =>
    Polynomial.C (map (algebraMap ℤ ℚ) (m j))
  have hL : ∀ i', (map (algebraMap ℤ ℚ) (lam i')).totalDegree ≤ 1 := fun i' =>
    le_trans (algebraMapLeTotalDegree _) (hlam i').totalDegree_le
  have hDegreeEqBy : ∀ ι, (Ψ ι).totalDegree ≤ (z' + 2) * kkImpl := by
    intro ι
    have a1 := Nat.lt_succ_iff.mp (ι (Sum.inl 0)).isLt
    have a2 := Nat.lt_succ_iff.mp (ι (Sum.inl 1)).isLt
    have a3 := finsuppSingleLeMul z' kkImpl hz ι
    calc (Ψ ι).totalDegree
        ≤ (hLNonneg ^ (ι (Sum.inl 0)).val).totalDegree + (StarIdentityConstantCoeffCondition ^ (ι (Sum.inl 1)).val).totalDegree +
            (monomial (finsuppSingle_40 z' kkImpl hz ι) (1 : ℚ)).totalDegree :=
          le_trans (totalDegree_mul _ _) (Nat.add_le_add_right (totalDegree_mul _ _) _)
      _ ≤ (ι (Sum.inl 0)).val * 1 + (ι (Sum.inl 1)).val * 1 + ((finsuppSingle_40 z' kkImpl hz ι).sum fun _ e => e) := by
          gcongr
          · exact le_trans (totalDegree_pow _ _) (Nat.mul_le_mul_left _ (hL _))
          · exact le_trans (totalDegree_pow _ _) (Nat.mul_le_mul_left _ (hL _))
          · exact totalDegree_monomial_le _ _
      _ ≤ (z' + 2) * kkImpl := by nlinarith
  have hP : (∏ j ∈ univFilter_8 (n := 10) (z' + 1), ((Rel j).coeff 0).totalDegree) ≤ δ ^ 10 := by
    calc (∏ j ∈ univFilter_8 (n := 10) (z' + 1), ((Rel j).coeff 0).totalDegree)
        ≤ δ ^ (univFilter_8 (n := 10) (z' + 1)).card := by
          apply Finset.prod_le_pow_card
          intro j hj
          have hj' : z' + 1 ≤ j.val := by simpa [univFilter_8] using hj
          simp only [Rel, Polynomial.coeff_C_zero]
          exact le_trans (algebraMapLeTotalDegree _) (htriImpl j hj').2.1
      _ ≤ δ ^ 10 := by
          apply Nat.pow_le_pow_right (by omega)
          exact le_trans (Finset.card_le_univ _) (by simp)
  have hcard : Fintype.card I = (kkImpl + 1) ^ (2 + z') := by
    simp [I, Fintype.card_sum]
  obtain ⟨v, hvImpl, A, -, hA⟩ := hMap_7 10 (z' + 1) 1 0 ((z' + 2) * kkImpl) Rel I Ψ
    (fun j hj => by simpa [Rel] using leadIdentity (htriImpl j hj).1)
    (fun j _ i' hi' => by
      simp only [Rel, Polynomial.coeff_C, if_neg (show i' ≠ 0 by omega), totalDegree_zero]
      exact Nat.zero_le _)
    hDegreeEqBy
    (by rw [hcard]; exact powStrictBound_116 z' δ _ hz (by omega) hP)
  have hA0Impl := hA 0 Nat.one_pos
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff, Rel,
    Polynomial.coeff_mul_C, sub_eq_zero] at hA0Impl
  have hzeroImpl : aeval η (∑ ι, v ι • Ψ ι) = 0 := by
    rw [hA0Impl, map_sum]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hj' : z' + 1 ≤ j.val := by simpa [univFilter_8] using hj
    rw [map_mul, aeval_map_algebraMap, hm0 j hj', mul_zero]
  let mvPolynomialInProof_1052 : MvPolynomial (Fin 10) (MvPolynomial (Fin 2) ℚ) :=
    ∑ ι, monomial (finsuppSingle_40 z' kkImpl hz ι) (monomial (finsuppSingle_52 ι) (v ι))
  have hcoeff : ∀ α, mvPolynomialInProof_1052.coeff α =
      ∑ ι, if finsuppSingle_40 z' kkImpl hz ι = α then monomial (finsuppSingle_52 ι) (v ι) else 0 := by
    intro α
    simp only [mvPolynomialInProof_1052, coeff_sum, coeff_monomial]
  refine ⟨mvPolynomialInProof_1052, ?_, ?_, ?_, ?_⟩
  · obtain ⟨dualNumber_37, hAlgebraMapNeRoot⟩ := Function.ne_iff.mp hvImpl
    intro hG
    have h := congrArg (fun G => (G.coeff (finsuppSingle_40 z' kkImpl hz dualNumber_37)).coeff (finsuppSingle_52 dualNumber_37)) hG
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    rw [hcoeff, coeff_sum, Finset.sum_eq_single dualNumber_37] at h
    · simp at h; exact hAlgebraMapNeRoot h
    · intro b _ hb
      by_cases h1 : finsuppSingle_40 z' kkImpl hz b = finsuppSingle_40 z' kkImpl hz dualNumber_37
      · rw [if_pos h1, coeff_monomial, if_neg]
        exact fun h2 => hb (finCasesFinsuppSingleEq hz b dualNumber_37 h1 h2)
      · rw [if_neg h1, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · simp
  · intro α hα m' hm'
    rw [hcoeff] at hα
    obtain ⟨ι, -, hι⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
    by_cases h1 : finsuppSingle_40 z' kkImpl hz ι = α
    · rw [← h1]; exact finsuppSingleEqZero_2 z' kkImpl hz ι m' hm'
    · rw [if_neg h1] at hι; exact absurd rfl hι
  · intro α
    rw [hcoeff]
    unfold totalDegree
    apply Finset.sup_le
    intro s hs
    obtain ⟨ι, -, hι⟩ := Finset.mem_biUnion.mp (support_sum hs)
    by_cases h1 : finsuppSingle_40 z' kkImpl hz ι = α
    · rw [if_pos h1] at hι
      have := support_monomial_subset hι
      rw [Finset.mem_singleton] at this
      subst this
      have a1 := Nat.lt_succ_iff.mp (ι (Sum.inl 0)).isLt
      have a2 := Nat.lt_succ_iff.mp (ι (Sum.inl 1)).isLt
      simp only [finsuppSingle_52]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl]
      omega
    · rw [if_neg h1] at hι; simp at hι
  · rw [← coe_eval₂Hom, map_sum]
    rw [map_sum] at hzeroImpl
    rw [← hzeroImpl]
    refine Finset.sum_congr rfl (fun ι _ => ?_)
    rw [coe_eval₂Hom, eval₂_monomial]
    change aeval (![aevalLam lam η 0, aevalLam lam η i] : Fin 2 → FractionRingMvPolynomialCarrier) (monomial (finsuppSingle_52 ι) (v ι)) * _ = _
    rw [aeval_monomial]
    simp only [finsuppSingle_52]
    rw [Finsupp.prod_add_index' (fun _ => by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
    simp only [Ψ, hLNonneg, StarIdentityConstantCoeffCondition, map_mul, map_pow, aeval_map_algebraMap, aeval_monomial, map_one,
      one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, aevalLam, Algebra.smul_def, AlgHom.commutes]
    ring

end Rel

end

end IsogenyEstimates.M.VarsMapOfInjectiveSumFinsetSumTheory

namespace IsogenyEstimates.M.VarsMapOfInjectiveSumFinsetSumTheory

theorem mulLePow_53 (δ : ℕ) (hδ : 1024 ≤ δ) : 2 * IsogenyEstimates.E.matrixZMod_7 δ ≤ δ ^ 14 := by
  unfold IsogenyEstimates.E.matrixZMod_7 IsogenyEstimates.E.matrixZMod
  have h4 : 1024 ^ 4 ≤ δ ^ 4 := Nat.pow_le_pow_left hδ 4
  calc 2 * (11 ^ 10 * δ ^ 10) = (2 * 11 ^ 10) * δ ^ 10 := by ring
    _ ≤ δ ^ 4 * δ ^ 10 := Nat.mul_le_mul_right _ (by norm_num at h4 ⊢; omega)
    _ = δ ^ 14 := by ring

end IsogenyEstimates.M.VarsMapOfInjectiveSumFinsetSumTheory

namespace IsogenyEstimates.M

open MvPolynomial IsogenyEstimates.E IsogenyEstimates.G

theorem lamMatrix_3 (hMap_7 : IsogenyEstimates.E.RelPolynomialCondition) : IsogenyEstimates.M.NumberFieldValuationCondition := by
  intro F _ _ y q hy hq ht z δ ξ lam mu m hδ hz hst FractionRingMvPolynomialCarrier _ _ η d hgen hr0 hSpanGtWithLp w hw hDistBound_9 hN
  obtain ⟨hZBound_6, hlinImpl, hx, htriImpl, -⟩ := hst
  obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
  set matrixInProof_43 := aevalLam lam η with hyyImpl
  have hd : ∀ j : Fin 10, j.val < z' + 1 → ∀ k, d j (matrixInProof_43 k) = d j (matrixInProof_43 0) * aeval matrixInProof_43 (D ℚ (X k)) :=
    fun j hj => VarsMapOfInjectiveSumFinsetSumTheory.matrixIdentity_570 (d j) matrixInProof_43 hr0 (hN j hj)
  have hwz : w.val < z' + 1 := by omega
  intro i hi
  obtain ⟨mvPolynomialInProof_1052, hG0Impl, hS, hCardEqBy_77, logHeightLeFinrank⟩ := VarsMapOfInjectiveSumFinsetSumTheory.toRingHomEqZero hMap_7 z' δ (by omega) hδ m htriImpl lam
    (fun i => (hlinImpl.1 i).1) η hgen.2.2.2.1 i
  let S : Finset (Fin 10) := Finset.univ.filter (fun k => k.val < z')
  let δ' : Fin 10 → Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier := fun j => d j - (d j (matrixInProof_43 0) / d w (matrixInProof_43 0)) • d w
  have hMatrixIdentity_165 : ∀ j : Fin 10, j.val < z' + 1 → ∀ k, δ' j (matrixInProof_43 k) = 0 := by
    intro j hj k
    simp only [δ', Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
    rw [hd j hj k, hd w hwz k, ← mul_assoc, div_mul_cancel₀ _ hDistBound_9, sub_self]
  obtain ⟨α, hα, hHboundIdentity⟩ := VarsMapOfInjectiveSumFinsetSumTheory.evalEqCoeff_33 (aeval (![matrixInProof_43 0, matrixInProof_43 i] : Fin 2 → FractionRingMvPolynomialCarrier)).toRingHom η S δ'
    (fun j hj r => by
      have hj' : j.val < z' := by simpa [S] using hj
      exact VarsMapOfInjectiveSumFinsetSumTheory.aevalEqZero_99 (δ' j) ![matrixInProof_43 0, matrixInProof_43 i]
        (fun b => by fin_cases b <;> simp [hMatrixIdentity_165 j (by omega)]) r)
    (fun j hj m' hm' => by
      have hj' : j.val < z' := by simpa [S] using hj
      have hHmIdentity : m'.val < z' := by simpa [S] using hm'
      have hNeInProof : m' ≠ w := fun h => by rw [h] at hHmIdentity; omega
      simp only [δ', Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
      rw [hSpanGtWithLp j (by omega) m' (by omega), hSpanGtWithLp w hwz m' (by omega), if_neg hNeInProof, mul_zero, sub_zero])
    (mvPolynomialInProof_1052.totalDegree + 1) mvPolynomialInProof_1052 (Nat.lt_succ_self _) hG0Impl
    (fun α h m' hm' => hS α h m' (by simpa [S] using hm')) logHeightLeFinrank
  refine ⟨mvPolynomialInProof_1052.coeff α, hα, le_trans (hCardEqBy_77 α) (VarsMapOfInjectiveSumFinsetSumTheory.mulLePow_53 δ hδ), fun j => ?_⟩
  apply VarsMapOfInjectiveSumFinsetSumTheory.transfer y q ξ lam η hx hgen.2.2.2.2.2.2
  apply VarsMapOfInjectiveSumFinsetSumTheory.pderivEqPolynomial_3 (d w) matrixInProof_43 (hd w hwz) hDistBound_9
  have hc : aeval matrixInProof_43 (aeval (![X 0, X i] : Fin 2 → CharpolyCarrier ℚ) (mvPolynomialInProof_1052.coeff α)) =
      aeval (![matrixInProof_43 0, matrixInProof_43 i] : Fin 2 → FractionRingMvPolynomialCarrier) (mvPolynomialInProof_1052.coeff α) := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have : (fun b => aeval matrixInProof_43 ((![X 0, X i] : Fin 2 → CharpolyCarrier ℚ) b)) = ![matrixInProof_43 0, matrixInProof_43 i] := by
      funext b
      fin_cases b <;> simp
    rw [this]
  rw [hc]
  exact hHboundIdentity

end IsogenyEstimates.M
