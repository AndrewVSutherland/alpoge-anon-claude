import P.SmallPlaneModels.PlaneModelReduction.OverModel

noncomputable section
namespace ExplicitBounds.PlaneModelReduction
open Arithmetic Arithmetic.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic.D

variable {K : Type} [Field K] [NumberField K]

private lemma abcStatementLeLog_8 {x : K} (hx : IsIntegral ℤ x) :
    AbcStatement.ht x ≤ Real.log (max 1 (house x)) := by
  obtain ⟨a, rfl⟩ : ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = x := ⟨⟨x, hx⟩, rfl⟩
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [AbcStatement.ht, div_le_iff₀ hd, NumberField.logHeight₁_eq]
  have hfin : ∑ᶠ v : FinitePlace K, Real.posLog (v (algebraMap (𝓞 K) K a)) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
    have h1 : v (algebraMap (𝓞 K) K a) ≤ 1 := by
      rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
      exact FinitePlace.norm_le_one K (FinitePlace.maximalIdeal v) a
    rw [Real.posLog_def]
    exact max_eq_left (Real.log_nonpos (by positivity) h1)
  rw [hfin, add_zero]
  calc ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v (algebraMap (𝓞 K) K a))
      ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (max 1 (house (algebraMap (𝓞 K) K a))) := by
        refine Finset.sum_le_sum fun v _ => ?_
        gcongr
        rw [← Real.posLog_eq_log_max_one (house_nonneg _)]
        rw [← InfinitePlace.norm_embedding_eq]
        refine Real.posLog_le_posLog ?_ ?_
        · linarith [norm_nonneg (v.embedding (algebraMap (𝓞 K) K a))]
        exact norm_embedding_le_house _ _
    _ = Real.log (max 1 (house (algebraMap (𝓞 K) K a))) * finrank ℚ K := by
        rw [← Finset.sum_mul, mul_comm, ← InfinitePlace.sum_mult_eq]
        push_cast
        ring

omit [NumberField K] in
private lemma coeffEqRange_7 (F G : K[X]) (m : ℕ) :
    (F * G).coeff m =
      ∑ b ∈ Finset.range (G.natDegree + 1), (if b ≤ m then F.coeff (m - b) else 0) * G.coeff b := by
  conv_lhs => rw [G.as_sum_range_C_mul_X_pow]
  rw [Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, coeff_mul_X_pow', coeff_mul_C]
  split_ifs <;> simp

private lemma houseLeNatDegree (F G : K[X]) {A B : ℝ} (hF : ∀ j, house (F.coeff j) ≤ A)
    (hG : ∀ j, house (G.coeff j) ≤ B) (m : ℕ) :
    house ((F * G).coeff m) ≤ (G.natDegree + 1) * (A * B) := by
  have hA : 0 ≤ A := (house_nonneg _).trans (hF 0)
  rw [coeffEqRange_7]
  refine (house_sum_le_sum_house _ _).trans ?_
  calc ∑ b ∈ Finset.range (G.natDegree + 1),
        house ((if b ≤ m then F.coeff (m - b) else 0) * G.coeff b)
      ≤ ∑ b ∈ Finset.range (G.natDegree + 1), A * B := by
        refine Finset.sum_le_sum fun b _ => (house_mul_le _ _).trans ?_
        refine mul_le_mul ?_ (hG b) (house_nonneg _) hA
        split_ifs
        · exact hF _
        · simpa [house] using hA
    _ = (G.natDegree + 1) * (A * B) := by simp

private lemma houseLeNatDegree_2 (G : K[X]) {B : ℝ} (hG : ∀ j, house (G.coeff j) ≤ B)
    (k m : ℕ) : house ((G ^ k).coeff m) ≤ ((G.natDegree + 1) * B) ^ k := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero, pow_zero, coeff_one]
    split_ifs
    · simpa using (house_intCast (K := K) 1).le
    · have h0 : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
      rw [h0]
      exact zero_le_one
  | succ k ih =>
    rw [pow_succ]
    refine (houseLeNatDegree _ _ ih hG m).trans (le_of_eq ?_)
    ring

private lemma houseBound_21 (x y : K) : house (x - y) ≤ house x + house y := by
  have hneg : house (-y) = house y := by simp [house]
  rw [sub_eq_add_neg, ← hneg]
  exact house_add_le _ _

private lemma isIntegralLeNatDegree_2 (Q E : K[X]) {H M : ℝ} (hH : 0 ≤ H) (hM : 1 ≤ M)
    (hPi : ∀ j, IsIntegral ℤ ((Q * E).coeff j)) (hEi : ∀ j, IsIntegral ℤ (E.coeff j))
    (houseInProof_7 : ∀ j, house ((Q * E).coeff j) ≤ H) (idealSpan_49 : ∀ j, house (E.coeff j) ≤ M) (r : ℕ)
    (hr : r ≤ Q.natDegree) :
    IsIntegral ℤ (E.leadingCoeff ^ (r + 1) * Q.coeff (Q.natDegree - r)) ∧
      house (E.leadingCoeff ^ (r + 1) * Q.coeff (Q.natDegree - r)) ≤
        H * ((E.natDegree + 1) * M) ^ r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  set n := Q.natDegree with hn
  set e := E.natDegree with he
  set c := E.leadingCoeff with hc
  have hc' : c = E.coeff e := rfl
  have hM0Impl : 0 ≤ M := zero_le_one.trans hM
  have hcM : house c ≤ M := hc' ▸ idealSpan_49 e
  have key : c ^ (r + 1) * Q.coeff (n - r) = c ^ r * (Q * E).coeff (n - r + e) -
      ∑ b ∈ Finset.range e, c ^ r * Q.coeff (n - r + e - b) * E.coeff b := by
    rw [coeffEqRange_7, Finset.sum_congr rfl fun b hb => by
      rw [ite_eq_left (by simp only [Finset.mem_range] at hb; omega)], Finset.sum_range_succ,
      Nat.add_sub_cancel, ← hc', ← he, mul_add, Finset.mul_sum]
    simp only [← mul_assoc]
    ring
  set T : ℝ := if r = 0 then 0 else H * M ^ r * (e + 1) ^ (r - 1) with hT
  have hT0Impl : 0 ≤ T := by rw [hT]; split_ifs <;> positivity
  have htermImpl : ∀ b ∈ Finset.range e, IsIntegral ℤ (c ^ r * Q.coeff (n - r + e - b) * E.coeff b) ∧
      house (c ^ r * Q.coeff (n - r + e - b) * E.coeff b) ≤ T := by
    intro b hb
    simp only [Finset.mem_range] at hb
    by_cases hs : r < e - b
    · have hz : Q.coeff (n - r + e - b) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have h0 : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
      rw [hz, mul_zero, zero_mul, h0]
      exact ⟨isIntegral_zero, hT0Impl⟩
    · rw [not_lt] at hs
      obtain ⟨hu, logHeightInProof_13⟩ := ih (r - (e - b)) (by omega) (by omega)
      have hidx : n - r + e - b = n - (r - (e - b)) := by omega
      have hsplit : c ^ r * Q.coeff (n - r + e - b) * E.coeff b =
          c ^ (e - b - 1) * (c ^ (r - (e - b) + 1) * Q.coeff (n - (r - (e - b)))) * E.coeff b := by
        rw [hidx, ← mul_assoc, ← pow_add]
        congr 3
        omega
      rw [hsplit]
      refine ⟨((hEi e).pow _ |>.mul hu).mul (hEi b), ?_⟩
      have hr0 : r ≠ 0 := by omega
      rw [hT, ite_eq_right hr0]
      calc house (c ^ (e - b - 1) * (c ^ (r - (e - b) + 1) * Q.coeff (n - (r - (e - b)))) *
            E.coeff b)
          ≤ M ^ (e - b - 1) * (H * ((e + 1) * M) ^ (r - (e - b))) * M := by
            refine (house_mul_le _ _).trans (mul_le_mul ?_ (idealSpan_49 b) (house_nonneg _) (by positivity))
            refine (house_mul_le _ _).trans (mul_le_mul ?_ logHeightInProof_13 (house_nonneg _) (by positivity))
            exact (house_pow _ _).le.trans (pow_le_pow_left₀ (house_nonneg _) hcM _)
        _ = H * M ^ r * (e + 1) ^ (r - (e - b)) := by
            have : M ^ (e - b - 1) * M ^ (r - (e - b)) * M = M ^ r := by
              rw [← pow_add, ← pow_succ]
              congr 1
              omega
            rw [mul_pow, ← this]
            ring
        _ ≤ H * M ^ r * (e + 1) ^ (r - 1) := by
            gcongr
            · linarith
            · omega
  refine ⟨?_, ?_⟩
  · rw [key]
    exact ((hEi e).pow _ |>.mul (hPi _)).sub (IsIntegral.sum _ fun b hb => (htermImpl b hb).1)
  · rw [key]
    refine (houseBound_21 _ _).trans ?_
    have h1 : house (c ^ r * (Q * E).coeff (n - r + e)) ≤ M ^ r * H :=
      (house_mul_le _ _).trans (mul_le_mul ((house_pow _ _).le.trans
        (pow_le_pow_left₀ (house_nonneg _) hcM _)) (houseInProof_7 _) (house_nonneg _) (by positivity))
    have h2 : house (∑ b ∈ Finset.range e, c ^ r * Q.coeff (n - r + e - b) * E.coeff b) ≤ e * T :=
      (house_sum_le_sum_house _ _).trans ((Finset.sum_le_sum fun b hb => (htermImpl b hb).2).trans
        (by simp))
    refine (add_le_add h1 h2).trans ?_
    rw [hT]
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      simp
    · rw [ite_eq_right h.ne']
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      have h1 : (1 : ℝ) ≤ (e + 1) ^ r' :=
        one_le_pow₀ (by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)])
      have housePhase : 0 ≤ H * M ^ (r' + 1) := by positivity
      simp only [Nat.add_sub_cancel, mul_pow, pow_succ (_ + 1 : ℝ) r']
      nlinarith [mul_le_mul_of_nonneg_left h1 housePhase, (Nat.cast_nonneg e : (0 : ℝ) ≤ e)]

theorem abcStatementLeNatDegree {P D : (𝓞 K)[X]} (k : ℕ) {ℓ : ℝ} (hD : D ≠ 0)
    (hdvd : D.map (algebraMap (𝓞 K) K) ^ k ∣ P.map (algebraMap (𝓞 K) K))
    (hP : ∀ j, Real.log (max 1 (house ((P.coeff j : 𝓞 K) : K))) ≤ ℓ)
    (hD' : ∀ j, Real.log (max 1 (house ((D.coeff j : 𝓞 K) : K))) ≤ ℓ) (j : ℕ) :
    AbcStatement.ht ((P.map (algebraMap (𝓞 K) K) / D.map (algebraMap (𝓞 K) K) ^ k).coeff j) ≤
      (4 * P.natDegree + 4) * ((k + 1) * (ℓ + Real.log (D.natDegree + 2)) + Real.log
          (P.natDegree + 2) + 1) := by
  have hinj := RingOfIntegers.coe_injective (K := K)
  have hℓ : 0 ≤ ℓ := (Real.log_nonneg (le_max_left _ _)).trans (hP 0)
  have hp0 : (0 : ℝ) ≤ P.natDegree := Nat.cast_nonneg _
  have hd0Impl : (0 : ℝ) ≤ D.natDegree := Nat.cast_nonneg _
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hLogEqLogNonneg_2 : 0 ≤ Real.log (P.natDegree + 2) := Real.log_nonneg (by linarith)
  have hLogEqBy : 0 ≤ Real.log (D.natDegree + 2) := Real.log_nonneg (by linarith)
  have hLogEqLogNonneg_98 : 0 ≤ Real.log (D.natDegree + 1) := Real.log_nonneg (by linarith)
  have hLogIdentity_162 : Real.log (D.natDegree + 1) ≤ Real.log (D.natDegree + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  set polynomialInProof_3 := P.map (algebraMap (𝓞 K) K) with coneInProof_46
  set mvPowerSeries_7 := D.map (algebraMap (𝓞 K) K) with hValueEqZero_19
  set E := mvPowerSeries_7 ^ k with hE
  set Q := polynomialInProof_3 / E with hQ
  have hE0 : E ≠ 0 := pow_ne_zero _ ((Polynomial.map_ne_zero_iff hinj).mpr hD)
  have hMulEqMulComm : Q * E = polynomialInProof_3 := by rw [mul_comm]; exact EuclideanDomain.mul_div_cancel' hE0 hdvd
  by_cases hj : Q = 0 ∨ Q.natDegree < j
  · have hz : Q.coeff j = 0 := by
      rcases hj with h | h
      · rw [h, coeff_zero]
      · exact coeff_eq_zero_of_natDegree_lt h
    rw [hz, AbcStatement.ht, Height.logHeight₁_zero, zero_div]
    positivity
  rw [not_or, not_lt] at hj
  obtain ⟨hAevalGtElim, hj⟩ := hj
  have hexpImpl : ∀ x : 𝓞 K, Real.log (max 1 (house (x : K))) ≤ ℓ →
      house (algebraMap (𝓞 K) K x) ≤ Real.exp ℓ :=
    fun x hx => (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).mp hx)
  have houseInProof_7 : ∀ i, house (polynomialInProof_3.coeff i) ≤ Real.exp ℓ := fun i => by rw [coeff_map]; exact hexpImpl _ (hP i)
  have isHomogeneousTotalDegree_4 : ∀ i, house (mvPowerSeries_7.coeff i) ≤ Real.exp ℓ := fun i => by
    rw [coeff_map]; exact hexpImpl _ (hD' i)
  set M := ((D.natDegree + 1) * Real.exp ℓ) ^ k with hMdefImpl
  have idealSpan_49 : ∀ i, house (E.coeff i) ≤ M := fun i => by
    have := houseLeNatDegree_2 mvPowerSeries_7 isHomogeneousTotalDegree_4 k i
    rwa [hValueEqZero_19, natDegree_map_eq_of_injective hinj] at this
  have hWithZeroIdentity : 1 ≤ Real.exp ℓ := Real.one_le_exp hℓ
  have hM : 1 ≤ M := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) hWithZeroIdentity)
  have hPi : ∀ i, IsIntegral ℤ ((Q * E).coeff i) := fun i => by
    rw [hMulEqMulComm, coeff_map]; exact RingOfIntegers.isIntegral_coe _
  have hEi : ∀ i, IsIntegral ℤ (E.coeff i) := fun i => by
    rw [hE, hValueEqZero_19, ← Polynomial.map_pow, coeff_map]; exact RingOfIntegers.isIntegral_coe _
  set n := Q.natDegree with hn
  set e := E.natDegree with he
  have hdegImpl : n + e = P.natDegree := by
    rw [hn, he, ← natDegree_mul hAevalGtElim hE0, hMulEqMulComm, coneInProof_46, natDegree_map_eq_of_injective hinj]
  set r := n - j with hr
  obtain ⟨hu, logHeightInProof_13⟩ := isIntegralLeNatDegree_2 Q E (Real.exp_pos ℓ).le hM hPi hEi
    (by rw [hMulEqMulComm]; exact houseInProof_7) idealSpan_49 r (by omega)
  have hnr : n - r = j := by omega
  rw [← hn, hnr] at hu logHeightInProof_13
  set c := E.leadingCoeff with hc
  have hc0 : c ≠ 0 := leadingCoeff_ne_zero.mpr hE0
  have hcM : house c ≤ M := idealSpan_49 e
  have hsplit : Q.coeff j = (c ^ (r + 1))⁻¹ * (c ^ (r + 1) * Q.coeff j) := by
    rw [inv_mul_cancel_left₀ (pow_ne_zero _ hc0)]
  have hFinrankIdentity : AbcStatement.ht (Q.coeff j) ≤
      (r + 1) * AbcStatement.ht c + AbcStatement.ht (c ^ (r + 1) * Q.coeff j) := by
    conv_lhs => rw [hsplit]
    simp only [AbcStatement.ht]
    rw [← mul_div_assoc, ← add_div]
    gcongr
    refine (Height.logHeight₁_mul_le _ _).trans (le_of_eq ?_)
    rw [Height.logHeight₁_inv, Height.logHeight₁_pow]
    push_cast
    ring
  have hc1 : AbcStatement.ht c ≤ Real.log M :=
    (abcStatementLeLog_8 (hEi e)).trans (Real.log_le_log (by positivity) (max_le hM hcM))
  have hu1 : AbcStatement.ht (c ^ (r + 1) * Q.coeff j) ≤ Real.log (Real.exp ℓ * ((e + 1) * M) ^ r) := by
    refine (abcStatementLeLog_8 hu).trans (Real.log_le_log (by positivity) (max_le ?_ logHeightInProof_13))
    exact one_le_mul_of_one_le_of_one_le hWithZeroIdentity (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
      (by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]) hM))
  have hMeasureLeAdd : Real.log M = k * (Real.log (D.natDegree + 1) + ℓ) := by
    rw [hMdefImpl, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_exp]
  have logNumberField_4 : Real.log (Real.exp ℓ * ((e + 1) * M) ^ r) =
      ℓ + r * (Real.log (e + 1) + Real.log M) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow,
      Real.log_mul (by positivity) (by positivity)]
  have hrp : (r : ℝ) ≤ P.natDegree := by exact_mod_cast (show r ≤ P.natDegree by omega)
  have hLogIdentity_38 : Real.log (e + 1) ≤ Real.log (P.natDegree + 2) := by
    refine Real.log_le_log (by positivity) ?_
    have : (e : ℝ) ≤ P.natDegree := by exact_mod_cast (show e ≤ P.natDegree by omega)
    linarith
  have hLogEqLogNatCastNonneg_12 : 0 ≤ Real.log (e + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)])
  refine hFinrankIdentity.trans ?_
  rw [logNumberField_4, hMeasureLeAdd] at hu1
  rw [hMeasureLeAdd] at hc1
  have hX : k * (Real.log (D.natDegree + 1) + ℓ) ≤ (k + 1) * (ℓ + Real.log (D.natDegree + 2)) := by
    nlinarith
  have hClosedBallMembership : 0 ≤ k * (Real.log (D.natDegree + 1) + ℓ) := by positivity
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  nlinarith [mul_le_mul hrp hX hClosedBallMembership hp0, mul_le_mul hrp hLogIdentity_38 hLogEqLogNatCastNonneg_12 hp0,
    mul_le_mul_of_nonneg_left hc1 (by linarith : (0 : ℝ) ≤ r + 1)]

end ExplicitBounds.PlaneModelReduction
