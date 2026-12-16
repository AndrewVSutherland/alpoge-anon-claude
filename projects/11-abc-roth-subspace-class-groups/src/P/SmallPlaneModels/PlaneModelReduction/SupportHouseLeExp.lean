import P.SmallPlaneModels.PlaneModelReduction.FoldlRange
import P.SmallPlaneModels.PlaneModelReduction.SupportHouse

noncomputable section
namespace ExplicitBounds.PlaneModelReduction
open Arithmetic Arithmetic.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ}

private def CoeffNatDegreeCondition_3 (P : (𝓞 K)[X][X]) (d : ℕ) : Prop := ∀ i, (P.coeff i).natDegree ≤ d

omit [NumberField K] in
private lemma CoeffNatDegreeCondition_3.mono {P : (𝓞 K)[X][X]} {a b : ℕ} (h : CoeffNatDegreeCondition_3 P a) (hab : a ≤ b) :
    CoeffNatDegreeCondition_3 P b :=
  fun i => (h i).trans hab

omit [NumberField K] in
private lemma CoeffNatDegreeCondition_3.mul {P Q : (𝓞 K)[X][X]} {a b : ℕ} (hP : CoeffNatDegreeCondition_3 P a) (hQ : CoeffNatDegreeCondition_3 Q b) :
    CoeffNatDegreeCondition_3 (P * Q) (a + b) := fun j => by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ =>
    (natDegree_mul_le).trans (Nat.add_le_add (hP _) (hQ _))

omit [NumberField K] in
private lemma CoeffNatDegreeCondition_3.intermediateFieldGt {P Q : (𝓞 K)[X][X]} {d : ℕ} (hP : CoeffNatDegreeCondition_3 P d) (hQ : CoeffNatDegreeCondition_3 Q d) :
    CoeffNatDegreeCondition_3 (P - Q) d := fun i => by
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (hP i) (hQ i))

omit [NumberField K] in
private lemma CoeffNatDegreeCondition_3.add {P Q : (𝓞 K)[X][X]} {d : ℕ} (hP : CoeffNatDegreeCondition_3 P d) (hQ : CoeffNatDegreeCondition_3 Q d) :
    CoeffNatDegreeCondition_3 (P + Q) d := fun i => by
  rw [coeff_add]
  exact (natDegree_add_le _ _).trans (max_le (hP i) (hQ i))

omit [NumberField K] in
private lemma coeffC_2 {p : (𝓞 K)[X]} {d : ℕ} (h : p.natDegree ≤ d) : CoeffNatDegreeCondition_3 (C p) d :=
    fun i => by
  rw [coeff_C]
  split_ifs
  · exact h
  · simp

omit [NumberField K] in
private lemma mapNatCastCoeffC (m : ℕ) : CoeffNatDegreeCondition_3 (m : (𝓞 K)[X][X]) 0 := by
  rw [← map_natCast C m]
  exact coeffC_2 (natDegree_natCast m).le

omit [NumberField K] in
private lemma sumMonomialEqDerivative (P : (𝓞 K)[X][X]) (i : ℕ) : (sumMonomial_2 P).coeff i =
    derivative (P.coeff i) := by
  rw [sumMonomial_2, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

omit [NumberField K] in
private lemma sumMonomialLeNatDegree (P : (𝓞 K)[X][X]) : (sumMonomial_2 P).natDegree ≤ P.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [sumMonomialEqDerivative, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), derivative_zero]

omit [NumberField K] in
private lemma CoeffNatDegreeCondition_3.sumMonomial_2 {P : (𝓞 K)[X][X]} {d : ℕ} (h : CoeffNatDegreeCondition_3 P d) : CoeffNatDegreeCondition_3 (sumMonomial_2 P) d :=
    fun i => by
  rw [sumMonomialEqDerivative]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h i))

omit [NumberField K] in
private lemma CoeffNatDegreeCondition_3.derivPowerSeries {P : (𝓞 K)[X][X]} {d : ℕ} (h : CoeffNatDegreeCondition_3 P d) :
    CoeffNatDegreeCondition_3 (derivative P) d := fun i => by
  rw [coeff_derivative, ← C_eq_natCast, ← C_1, ← map_add, mul_comm]
  exact (natDegree_C_mul_le _ _).trans (h _)

omit [NumberField K] in
private lemma sumMonomialEqDerivative_2 (p : (𝓞 K)[X]) : sumMonomial_2 (C p) = C (derivative p) := by
  rw [sumMonomial_2, ← monomial_zero_left, sum_monomial_index _ _ (by simp)]
  simp

theorem natDegreeLeCoeff_2 (M : ModelInProof K δ Λ) (e c k n : ℕ) (A : (𝓞 K)[X][X])
    (hA : A.natDegree ≤ n)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    (sumMonomialDerivative M e c k A).natDegree ≤ n + 6 * δ ^ 3 ∧
      ∀ j, ((sumMonomialDerivative M e c k A).coeff j).natDegree ≤ n + 6 * δ ^ 3 := by
  obtain ⟨hg, hB, hΔ, hR⟩ := M.sized
  have hValueNonneg_26 : M.Δ.natDegree ≤ 2 * δ ^ 3 := by simpa using (hΔ.2 0).1
  have hR0Impl : M.R.natDegree ≤ 2 * δ ^ 3 := by simpa using (hR.2 0).1
  have hδ : δ ≤ δ ^ 3 := by
    rcases Nat.eq_zero_or_pos δ with h | h
    · simp [h]
    · exact Nat.le_self_pow (by norm_num) δ
  generalize δ ^ 3 = D at hg hB hΔ hR hValueNonneg_26 hR0Impl hδ ⊢
  refine ⟨?_, fun j => ?_⟩
  · have t1 : (C M.Δ * sumMonomial_2 A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_C _).le ((sumMonomialLeNatDegree A).trans hA)).trans
          (by omega)
    have t2 : (sumMonomial_2 M.g * M.B * derivative A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le
          ((sumMonomialLeNatDegree M.g).trans M.degree) hB.1)
        ((natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans hA))).trans (by omega)
    have t3Impl : (((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_natCast _).le (natDegree_C _).le)
        hA).trans (by omega)
    have univPiFinset : (C M.Δ * sumMonomial_2 A - sumMonomial_2 M.g * M.B * derivative A -
        ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A).natDegree ≤ n + 6 * D :=
      (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le t1 t2)) t3Impl)
    unfold sumMonomialDerivative
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_natCast _).le
          (natDegree_C _).le) univPiFinset).trans (by omega)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le
          (natDegree_natCast _).le (natDegree_C _).le) (natDegree_C _).le) hA).trans (by omega)
  · have hAEqLeTrans : CoeffNatDegreeCondition_3 A n := hA'
    have hgi : CoeffNatDegreeCondition_3 (sumMonomial_2 M.g) (2 * D) := CoeffNatDegreeCondition_3.sumMonomial_2 fun i => (hg.2 i).1
    have hBi : CoeffNatDegreeCondition_3 M.B (2 * D) := fun i => (hB.2 i).1
    have hCastSuccIdentity_2 : CoeffNatDegreeCondition_3 (C M.R) (2 * D) := coeffC_2 hR0Impl
    have hMemInsertSelfDistinct : CoeffNatDegreeCondition_3 (C M.Δ) (2 * D) := coeffC_2 hValueNonneg_26
    have hDerivativeIdentity_19 : CoeffNatDegreeCondition_3 (C (derivative M.R)) (2 * D) :=
      coeffC_2 ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hR0Impl))
    have hDerivativeIdentity_14 : CoeffNatDegreeCondition_3 (C (derivative M.Δ)) (2 * D) :=
      coeffC_2 ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hValueNonneg_26))
    have hX : CoeffNatDegreeCondition_3 (C M.Δ * sumMonomial_2 A - sumMonomial_2 M.g * M.B * derivative A -
        ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A) (n + 4 * D) :=
      (((hMemInsertSelfDistinct.mul hAEqLeTrans.sumMonomial_2).mono (by omega)).intermediateFieldGt
          (((hgi.mul hBi).mul hAEqLeTrans.derivPowerSeries).mono (by omega))).intermediateFieldGt
        ((((mapNatCastCoeffC _).mul hDerivativeIdentity_14).mul hAEqLeTrans).mono (by omega))
    have hK : CoeffNatDegreeCondition_3 (sumMonomialDerivative M e c k A) (n + 6 * D) :=
      ((((mapNatCastCoeffC e).mul hCastSuccIdentity_2).mul hX).mono (by omega)).add
        (((((mapNatCastCoeffC c).mul hDerivativeIdentity_19).mul hMemInsertSelfDistinct).mul hAEqLeTrans).mono (by omega))
    exact hK j

private lemma supportHouseLeM (m : ℕ) : supportHouse (m : (𝓞 K)[X][X]) ≤ m := by
  induction m with
  | zero => simp [supportHouse]
  | succ m ih =>
    have h1 : supportHouse (1 : (𝓞 K)[X][X]) ≤ 1 := by simpa using supportHouseLeMax (0 : (𝓞 K)[X][X]) 0
    push_cast
    exact (supportHouseBound_2 _ _).trans (add_le_add ih h1)

private lemma supportHouseIdentity (P : (𝓞 K)[X][X]) : supportHouse (-P) = supportHouse P := by
  simp [supportHouse, house]

private lemma supportHouseBound_15 (P Q : (𝓞 K)[X][X]) : supportHouse (P - Q) ≤ supportHouse P + supportHouse Q := by
  rw [sub_eq_add_neg, ← supportHouseIdentity Q]
  exact supportHouseBound_2 _ _

private lemma supportHouseLeExp_7 {p : (𝓞 K)[X]} {m : ℕ} (h : SizedImpl (C p) m Λ) :
    supportHouse (C (derivative p)) ≤ m * ((m + 1) ^ 2 * Real.exp Λ) := by
  rw [← sumMonomialEqDerivative_2]
  exact (supportHouseBound_16 (C p) m fun i => (h.2 i).1).trans
    (mul_le_mul_of_nonneg_left (supportHouseLeExp h) (Nat.cast_nonneg _))

theorem supportHouseLeExp_3 (M : ModelInProof K δ Λ) (hδ : 1 ≤ δ) (e c k n : ℕ) (he : e ≤ δ)
    (hc : c ≤ 2 * δ ^ 4)
    (hk : k ≤ 2 * δ ^ 5) (hn : n ≤ 14 * δ ^ 8) (A : (𝓞 K)[X][X]) (hA : A.natDegree ≤ n)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    supportHouse (sumMonomialDerivative M e c k A) ≤ Real.exp (3 * Λ + 100 * δ) * supportHouse A := by
  obtain ⟨hg, hB, hΔ, hR⟩ := M.sized
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (le_max_left _ _)).trans ((hR.2 0).2 0)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = δ := ⟨_, rfl⟩
  have hd1Impl : 1 ≤ d := by rw [hd]; exact_mod_cast hδ
  have hd0Impl : 0 ≤ d := zero_le_one.trans hd1Impl
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (2 * d ^ 3 + 1) ^ 2 * Real.exp Λ := ⟨_, rfl⟩
  have hQ1Impl : 1 ≤ Q := by
    rw [hQ]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by nlinarith [one_le_pow₀ (n := 3) hd1Impl]))
      (Real.one_le_exp hΛ)
  have heightLeFinrank : ∀ {P : (𝓞 K)[X][X]}, SizedImpl P (2 * δ ^ 3) Λ → supportHouse P ≤ Q := fun h => by
    have := supportHouseLeExp h
    push_cast at this
    rwa [← hd, ← hQ] at this
  have hSupportHouseIdentity_3 : ∀ {p : (𝓞 K)[X]}, SizedImpl (C p) (2 * δ ^ 3) Λ → supportHouse (C (derivative p)) ≤
      2 * d ^ 3 * Q :=
    fun h => by
      have := supportHouseLeExp_7 h
      push_cast at this
      rwa [← hd, ← hQ] at this
  have ha := supportHouseNonneg A
  have hAckBound := heightLeFinrank hR
  have spaceInProof_32 := heightLeFinrank hΔ
  have addBound_13 := heightLeFinrank hB
  have hNatDegreeMulLeOfLe_2 := hSupportHouseIdentity_3 hR
  have hNatDegreeMulLeOfLe := hSupportHouseIdentity_3 hΔ
  have hSupportHouseEqBy_4 : supportHouse (sumMonomial_2 M.g) ≤ 2 * d ^ 3 * Q := by
    have := (supportHouseBound_16 M.g _ fun i => (hg.2 i).1).trans
      (mul_le_mul_of_nonneg_left (heightLeFinrank hg) (Nat.cast_nonneg _))
    push_cast at this
    rwa [← hd] at this
  have grpOverPrimes : supportHouse (sumMonomial_2 A) ≤ n * supportHouse A := supportHouseBound_16 A n hA'
  have hSupportHouseIdentity_2 : supportHouse (derivative A) ≤ n * supportHouse A :=
    (supportHouseLeNatDegree A).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hA) ha)
  have be : supportHouse (e : (𝓞 K)[X][X]) ≤ d :=
    (supportHouseLeM e).trans (by rw [hd]; exact_mod_cast he)
  have toAffinePoint : supportHouse (c : (𝓞 K)[X][X]) ≤ 2 * d ^ 4 :=
    (supportHouseLeM c).trans (by rw [hd]; exact_mod_cast hc)
  have bkImpl : supportHouse ((k + 1 : ℕ) : (𝓞 K)[X][X]) ≤ 2 * d ^ 5 + 1 :=
    (supportHouseLeM _).trans (by rw [hd]; push_cast; exact_mod_cast Nat.add_le_add_right hk 1)
  have normIff : (n : ℝ) ≤ 14 * d ^ 8 := by rw [hd]; exact_mod_cast hn
  have hs := supportHouseNonneg (K := K)
  have step : supportHouse (sumMonomialDerivative M e c k A) ≤ supportHouse (e : (𝓞 K)[X][X]) * supportHouse (C M.R) *
      (supportHouse (C M.Δ) * supportHouse (sumMonomial_2 A) + supportHouse (sumMonomial_2 M.g) * supportHouse M.B * supportHouse
          (derivative A) +
        supportHouse ((k + 1 : ℕ) : (𝓞 K)[X][X]) * supportHouse (C (derivative M.Δ)) * supportHouse A) +
      supportHouse (c : (𝓞 K)[X][X]) * supportHouse (C (derivative M.R)) * supportHouse
          (C M.Δ) * supportHouse A := by
    unfold sumMonomialDerivative
    refine (supportHouseBound_2 _ _).trans (add_le_add ?_ ?_)
    · refine (supportHouseBound _ _).trans (mul_le_mul (supportHouseBound _ _) ?_ (hs _)
        (mul_nonneg (hs _) (hs _)))
      refine (supportHouseBound_15 _ _).trans (add_le_add ((supportHouseBound_15 _ _).trans (add_le_add
        (supportHouseBound _ _) ((supportHouseBound _ _).trans
            (mul_le_mul_of_nonneg_right (supportHouseBound _ _)
        (hs _))))) ((supportHouseBound _ _).trans
            (mul_le_mul_of_nonneg_right (supportHouseBound _ _) (hs _))))
    · exact (supportHouseBound _ _).trans (mul_le_mul_of_nonneg_right ((supportHouseBound _ _).trans
        (mul_le_mul_of_nonneg_right (supportHouseBound _ _) (hs _))) (hs _))
  have step2Impl : supportHouse (sumMonomialDerivative M e c k A) ≤ (d * Q * (Q * n + 2 * d ^ 3 * Q * Q * n +
      (2 * d ^ 5 + 1) * (2 * d ^ 3 * Q)) + 2 * d ^ 4 * (2 * d ^ 3 * Q) * Q) * supportHouse A := by
    have hAevalGtElim : 0 ≤ Q := zero_le_one.trans hQ1Impl
    have hAlgebraMapMembership := mul_le_mul be hAckBound (hs _) hd0Impl
    have hX1 := mul_le_mul spaceInProof_32 grpOverPrimes (hs _) hAevalGtElim
    have hX2 := mul_le_mul (mul_le_mul hSupportHouseEqBy_4 addBound_13 (hs _) (by positivity)) hSupportHouseIdentity_2 (hs _) (by positivity)
    have varsX := mul_le_mul_of_nonneg_right (mul_le_mul bkImpl hNatDegreeMulLeOfLe (hs _) (by positivity)) ha
    have hY := mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul toAffinePoint hNatDegreeMulLeOfLe_2 (hs _) (by positivity)) spaceInProof_32 (hs _)
      (by positivity)) ha
    refine step.trans (le_of_le_of_eq (add_le_add
        (mul_le_mul hAlgebraMapMembership (add_le_add (add_le_add hX1 hX2) varsX)
      (add_nonneg (add_nonneg (mul_nonneg (hs _) (hs _))
          (mul_nonneg (mul_nonneg (hs _) (hs _)) (hs _)))
        (mul_nonneg (mul_nonneg (hs _) (hs _)) ha)) (by positivity)) hY) (by ring))
  have key : d * Q * (Q * n + 2 * d ^ 3 * Q * Q * n + (2 * d ^ 5 + 1) * (2 * d ^ 3 * Q)) +
      2 * d ^ 4 * (2 * d ^ 3 * Q) * Q ≤ 52 * d ^ 12 * Q ^ 3 := by
    have hAevalGtElim : 0 ≤ Q := zero_le_one.trans hQ1Impl
    have f1 : d ^ 9 * Q ^ 2 ≤ d ^ 12 * Q ^ 3 := mul_le_mul (pow_le_pow_right₀ hd1Impl (by norm_num))
      (pow_le_pow_right₀ hQ1Impl (by norm_num)) (by positivity) (by positivity)
    have f2 : d ^ 4 * Q ^ 2 ≤ d ^ 12 * Q ^ 3 := mul_le_mul (pow_le_pow_right₀ hd1Impl (by norm_num))
      (pow_le_pow_right₀ hQ1Impl (by norm_num)) (by positivity) (by positivity)
    have f3Impl : d ^ 7 * Q ^ 2 ≤ d ^ 12 * Q ^ 3 := mul_le_mul (pow_le_pow_right₀ hd1Impl (by norm_num))
      (pow_le_pow_right₀ hQ1Impl (by norm_num)) (by positivity) (by positivity)
    have f4 := mul_le_mul_of_nonneg_left normIff (by positivity : (0 : ℝ) ≤ d * Q ^ 2)
    have f5 := mul_le_mul_of_nonneg_left normIff (by positivity : (0 : ℝ) ≤ d ^ 4 * Q ^ 3)
    nlinarith [f1, f2, f3Impl, f4, f5]
  have key2Impl : 52 * d ^ 12 * Q ^ 3 ≤ Real.exp (3 * Λ + 100 * δ) := by
    have h3 : 2 * d ^ 3 + 1 ≤ 3 * d ^ 3 := by nlinarith [one_le_pow₀ (n := 3) hd1Impl]
    have hE : Real.exp (3 * Λ + 100 * d) = Real.exp Λ ^ 3 * Real.exp d ^ 100 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
    have hexpImpl : d + 1 ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
    have hpowImpl : 37908 * d ^ 30 ≤ Real.exp d ^ 100 := by
      calc 37908 * d ^ 30 ≤ 2 ^ 70 * d ^ 30 := by gcongr; norm_num
        _ ≤ (d + 1) ^ 70 * (d + 1) ^ 30 := by gcongr <;> linarith
        _ = (d + 1) ^ 100 := by ring
        _ ≤ Real.exp d ^ 100 := by gcongr
    calc 52 * d ^ 12 * Q ^ 3 = 52 * d ^ 12 * (2 * d ^ 3 + 1) ^ 6 * Real.exp Λ ^ 3 := by
          rw [hQ]; ring
      _ ≤ 52 * d ^ 12 * (3 * d ^ 3) ^ 6 * Real.exp Λ ^ 3 := by gcongr
      _ = 37908 * d ^ 30 * Real.exp Λ ^ 3 := by ring
      _ ≤ Real.exp d ^ 100 * Real.exp Λ ^ 3 := by gcongr
      _ = Real.exp (3 * Λ + 100 * δ) := by rw [← hd, hE]; ring
  exact step2Impl.trans (mul_le_mul_of_nonneg_right (key.trans key2Impl) ha)

end ExplicitBounds.PlaneModelReduction
