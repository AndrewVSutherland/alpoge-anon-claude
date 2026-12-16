module
public import P.DiophantineApplications.CurveDerivativeSizes.Coeff

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField AbcStatement Finset
open NatDegreeProdLeTotalWeightEqTheory
namespace NatDegreeProdLeTotalWeightEqTheory

section ZMODCondition
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

theorem inlCondition {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : InlCondition F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : InlCondition F t y g' H' f := by
  obtain ⟨A, B, hB, hA, hBd, coeffInProof_56, coeffInProof_57, hidImpl⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, hBd.trans hg,
    fun i j => (coeffInProof_56 i j).trans hH, fun j => (coeffInProof_57 j).trans hH, hidImpl⟩

theorem inlConditionAlgebraMap (t y : K) (c : F) : InlCondition F t y 0 (ht c) (algebraMap F K c) := by
  refine ⟨C (C c), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_,
    by simp⟩
  · rw [coeff_C]
    split_ifs <;> simp
  · rw [coeff_C]
    split_ifs
    · rw [coeff_C]
      split_ifs
      · exact le_rfl
      · simp [valueNonneg_2]
    · simp [valueNonneg_2]
  · rw [coeff_one]
    split_ifs <;> simp [valueNonneg_2]

theorem existsInlCondition (t y : K) : InlCondition F t y 1 0 t := by
  refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, by simp⟩
  · rw [coeff_C]
    split_ifs <;> simp
  · rw [coeff_C]
    split_ifs
    · rw [coeff_X]
      split_ifs <;> simp
    · simp
  · rw [coeff_one]
    split_ifs <;> simp

theorem coeffLeAdd_7 {F : Type} [Field F] [NumberField F] (n : ℕ) {p : F[X]}
    {CoeffWeightedHomogeneousComponent : ℝ} (h : ∀ j, ht (p.coeff j) ≤ CoeffWeightedHomogeneousComponent) : coeffInProof_16 n p ≤ (n + 1) * CoeffWeightedHomogeneousComponent := by
  refine (coeffBound_7 n p).trans ?_
  calc ∑ i : Fin (n + 1), ht (p.coeff i) ≤ ∑ _i : Fin (n + 1), CoeffWeightedHomogeneousComponent :=
        Finset.sum_le_sum fun i _ => h i
    _ = (n + 1) * CoeffWeightedHomogeneousComponent := by simp

theorem logBound_601 {a b L : ℕ} (ha : a ≤ L) (hb : b ≤ L) :
    Real.log ((a * b : ℕ)) ≤ 2 * Real.log (L : ℕ) := by
  rcases Nat.eq_zero_or_pos (a * b) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    have := Real.log_natCast_nonneg L
    linarith
  · have h2 : a * b ≤ L ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul ha hb
    have h3 : Real.log ((L : ℝ) ^ 2) = 2 * Real.log (L : ℝ) := by
      rw [Real.log_pow]; norm_num
    rw [← h3]
    apply Real.log_le_log (by exact_mod_cast h)
    exact_mod_cast h2

theorem submoduleBound_67 {c g H Hc submoduleInProof_23 : ℝ} (hc : 0 ≤ c) (hg : 1 ≤ g) (hH : 0 ≤ H)
    (hHc : 0 ≤ Hc) (hL : 0 ≤ submoduleInProof_23) :
    2 * Hc + (c * ((g + 1) * H) + c * (2 * submoduleInProof_23)) + 2 * submoduleInProof_23 ≤
        (c + 1) * ((g + 1) * (Hc + (c + 1) * H) + 2 * (c + 2) * submoduleInProof_23) ∧
      c * ((g + 1) * Hc + c * ((g + 1) * H) + (g + 1) * H + (c + 2) * (2 * submoduleInProof_23)) + c * (2 * submoduleInProof_23) ≤
        (c + 1) * ((g + 1) * (Hc + (c + 1) * H) + 2 * (c + 2) * submoduleInProof_23) := by
  have hcg : 0 ≤ c * g := mul_nonneg hc (by linarith)
  have hMulEqMulNonneg : 0 ≤ (g + 1) * H := mul_nonneg (by linarith) hH
  constructor
  · have e : (c + 1) * ((g + 1) * (Hc + (c + 1) * H) + 2 * (c + 2) * submoduleInProof_23) -
        (2 * Hc + (c * ((g + 1) * H) + c * (2 * submoduleInProof_23)) + 2 * submoduleInProof_23) =
        Hc * (c * g + c + (g - 1)) + (g + 1) * H * (c ^ 2 + c + 1) + 2 * (c + 1) ^ 2 * submoduleInProof_23 := by
      ring
    have t1 : 0 ≤ Hc * (c * g + c + (g - 1)) := mul_nonneg hHc (by linarith)
    have t2 : 0 ≤ (g + 1) * H * (c ^ 2 + c + 1) :=
      mul_nonneg hMulEqMulNonneg (add_nonneg (add_nonneg (sq_nonneg c) hc) zero_le_one)
    have t3Impl : 0 ≤ 2 * (c + 1) ^ 2 * submoduleInProof_23 := mul_nonneg (by positivity) hL
    linarith
  · have e : (c + 1) * ((g + 1) * (Hc + (c + 1) * H) + 2 * (c + 2) * submoduleInProof_23) -
        (c * ((g + 1) * Hc + c * ((g + 1) * H) + (g + 1) * H + (c + 2) * (2 * submoduleInProof_23)) + c * (2 * submoduleInProof_23)) =
        (g + 1) * Hc + (c + 1) * ((g + 1) * H) + 4 * submoduleInProof_23 := by
      ring
    have t1 : 0 ≤ (g + 1) * Hc := mul_nonneg (by linarith) hHc
    have t2 : 0 ≤ (c + 1) * ((g + 1) * H) := mul_nonneg (by linarith) hMulEqMulNonneg
    linarith

theorem inlConditionCard {ι : Type} [Fintype ι] {t y : K}
    (htrImpl : Transcendental F t) {g : ℕ} (hg : 1 ≤ g) {H Hc : ℝ} (hH : 0 ≤ H) (hHc : 0 ≤ Hc)
    (f : ι → K) (hf : ∀ l, InlCondition F t y g H (f l)) (P : ι → F[X]) (hP : ∀ l, (P l).natDegree ≤ g)
    (houseInProof_7 : ∀ l j, ht ((P l).coeff j) ≤ Hc) (E : F[X]) (hE0 : E ≠ 0) (hE : E.natDegree ≤ 1)
    (idealSpan_49 : ∀ j, ht (E.coeff j) ≤ Hc) :
    InlCondition F t y ((Fintype.card ι + 2) * g + 1)
      ((Fintype.card ι + 1) * ((g + 1) * (Hc + (Fintype.card ι + 1) * H) +
        2 * (Fintype.card ι + 2) * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ))))
      ((∑ l, aeval t (P l) * f l) / aeval t E) := by
  classical
  choose A B hB hA hBd coeffInProof_56 coeffInProof_57 hidImpl using hf
  obtain ⟨Q, hQ⟩ : ∃ Q : ι → F[X], Q = fun l => ∏ l', if l' = l then (1 : F[X]) else B l' :=
    ⟨_, rfl⟩
  have hEt : aeval t E ≠ 0 := fun h => htrImpl ⟨E, hE0, h⟩
  have hcard : (Finset.univ : Finset ι).card = Fintype.card ι := Finset.card_univ
  have hQLeB : ∀ l, Q l * B l = ∏ l', B l' := by
    intro l
    have h1 : B l = ∏ l', if l' = l then B l' else 1 := by simp
    rw [hQ, h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l' _ => ?_
    split_ifs with h <;> simp [h]
  have hNatDegreeLeN_2 : ∀ l, (Q l).natDegree ≤ Fintype.card ι * g := by
    intro l
    rw [hQ]
    exact (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ g fun l' _ => by
      split_ifs <;> simp [hBd]).trans (by simp))
  have hNatDegreeIdentity_45 : (∏ l', B l').natDegree ≤ Fintype.card ι * g :=
    (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ g fun l' _ => hBd l').trans
      (by simp))
  have hcoefImpl : ∀ i, (∑ l, C (P l * Q l) * A l).coeff i = ∑ l, P l * Q l * (A l).coeff i := by
    intro i
    rw [finsetSum_coeff]
    simp only [coeff_C_mul]
  have hCoeffIdentity_101 : ∀ i l, (P l * Q l * (A l).coeff i).natDegree ≤ g + Fintype.card ι * g + g :=
    fun i l => natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans
      (add_le_add (hP l) (hNatDegreeLeN_2 l))) ((hA l).2 i))
  have hpQ : ∀ l, coeffInProof_16 (Fintype.card ι * g) (Q l) ≤ Fintype.card ι * ((g + 1) * H) +
      Fintype.card ι * Real.log (((Fintype.card ι * g + 2) * (g + 2) : ℕ)) := by
    intro l
    have h := coeffBound_8 Finset.univ (fun l' => if l' = l then (1 : F[X]) else B l') g
      (fun l' _ => by split_ifs <;> simp [hBd])
    rw [hcard] at h
    have h2 : ∑ l' ∈ Finset.univ, coeffInProof_16 g (if l' = l then (1 : F[X]) else B l') ≤
        ∑ _l' ∈ (Finset.univ : Finset ι), (g + 1) * H := by
      refine Finset.sum_le_sum fun l' _ => ?_
      split_ifs
      · exact coeffLeAdd_7 g fun j => by rw [coeff_one]; split_ifs <;> simp [hH]
      · exact coeffLeAdd_7 g (coeffInProof_57 l')
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at h2
    rw [hQ]
    beta_reduce at h ⊢
    linarith
  refine ⟨∑ l, C (P l * Q l) * A l, E * ∏ l, B l,
    mul_ne_zero hE0 (Finset.prod_ne_zero_iff.mpr fun l _ => hB l), ⟨?_, fun i => ?_⟩, ?_,
    fun i j => ?_, fun j => ?_, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun l _ =>
      (natDegree_C_mul_le _ _).trans ((hA l).1.trans (by nlinarith))
  · rw [hcoefImpl i]
    exact natDegree_sum_le_of_forall_le _ _ fun l _ => (hCoeffIdentity_101 i l).trans (by nlinarith)
  · exact natDegree_mul_le.trans (by nlinarith)
  · rw [hcoefImpl i]
    have hCoeffIdentity_59 : (∑ l, P l * Q l * (A l).coeff i).natDegree ≤ g + Fintype.card ι * g + g :=
      natDegree_sum_le_of_forall_le _ _ fun l _ => hCoeffIdentity_101 i l
    have h1 := coeffBound_18 hCoeffIdentity_59 j
    have h2 := coeffBound_13 Finset.univ (fun l => P l * Q l * (A l).coeff i)
      (g + Fintype.card ι * g + g)
    rw [hcard] at h2
    have hAddLeL := Real.log_natCast_nonneg ((Fintype.card ι + 2) * g + 2)
    have submoduleSubfield_3 : Real.log (((g + Fintype.card ι * g + 2) * (g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      logBound_601 (by nlinarith) (by nlinarith)
    have linearIndependentInProof_56 : Real.log (((g + 2) * (Fintype.card ι * g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      logBound_601 (by nlinarith) (by nlinarith)
    have hLogBound_58 : Real.log (((Fintype.card ι * g + 2) * (g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      logBound_601 (by nlinarith) (by nlinarith)
    have lamIdentity : Real.log (((g + Fintype.card ι * g + g + 2) * (g + Fintype.card ι * g + g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      logBound_601 (by nlinarith) (by nlinarith)
    have hc0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have htermImpl : ∀ l, coeffInProof_16 (g + Fintype.card ι * g + g) (P l * Q l * (A l).coeff i) ≤
        (g + 1) * Hc + Fintype.card ι * ((g + 1) * H) + (g + 1) * H +
          (Fintype.card ι + 2) * (2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ))) := by
      intro l
      have m1 := coeffBound_10 (natDegree_mul_le.trans (add_le_add (hP l) (hNatDegreeLeN_2 l)))
        ((hA l).2 i)
      have prodEqMul := coeffBound_10 (hP l) (hNatDegreeLeN_2 l)
      have q := hpQ l
      have p1 := coeffLeAdd_7 g (houseInProof_7 l)
      have a1 := coeffLeAdd_7 g (fun j => coeffInProof_56 l i j)
      have hMulLeMulOfNonnegLeftIdentity_68 := mul_le_mul_of_nonneg_left hLogBound_58 hc0
      linarith
    have hs : ∑ l ∈ Finset.univ, coeffInProof_16 (g + Fintype.card ι * g + g) (P l * Q l * (A l).coeff i) ≤
        ∑ _l ∈ (Finset.univ : Finset ι), ((g + 1) * Hc + Fintype.card ι * ((g + 1) * H) +
          (g + 1) * H + (Fintype.card ι + 2) * (2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)))) :=
      Finset.sum_le_sum fun l _ => htermImpl l
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hs
    have hMulLeMulOfNonnegLeftIdentity_70 := mul_le_mul_of_nonneg_left lamIdentity hc0
    have hb := (submoduleBound_67 (c := (Fintype.card ι : ℝ)) (g := (g : ℝ)) hc0
      (by exact_mod_cast hg) hH hHc hAddLeL).2
    linarith
  · have hN : (E * ∏ l', B l').natDegree ≤ 1 + Fintype.card ι * g :=
      natDegree_mul_le.trans (add_le_add hE hNatDegreeIdentity_45)
    have h1 := coeffBound_18 hN j
    have h2 := coeffBound_10 hE hNatDegreeIdentity_45
    have h3 := coeffBound_8 Finset.univ B g (fun l _ => hBd l)
    rw [hcard] at h3
    have h4 : ∑ l ∈ Finset.univ, coeffInProof_16 g (B l) ≤ ∑ _l ∈ (Finset.univ : Finset ι), (g + 1) * H :=
      Finset.sum_le_sum fun l _ => coeffLeAdd_7 g (coeffInProof_57 l)
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at h4
    have h5 := coeffLeAdd_7 1 idealSpan_49
    norm_num at h5
    have hAddLeL := Real.log_natCast_nonneg ((Fintype.card ι + 2) * g + 2)
    have l1 : Real.log (((1 + 2) * (Fintype.card ι * g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      logBound_601 (by nlinarith) (by nlinarith)
    have l2Impl : Real.log (((Fintype.card ι * g + 2) * (g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      logBound_601 (by nlinarith) (by nlinarith)
    have hc0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have expLeNorm := mul_le_mul_of_nonneg_left l2Impl hc0
    have hb := (submoduleBound_67 (c := (Fintype.card ι : ℝ)) (g := (g : ℝ)) hc0
      (by exact_mod_cast hg) hH hHc hAddLeL).1
    linarith
  · have key : ∀ l, aeval t (P l * Q l) * (aeval t (B l) * f l) =
        aeval t (∏ l', B l') * (aeval t (P l) * f l) := by
      intro l
      rw [← hQLeB l]
      simp only [map_mul]
      ring
    rw [eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C]
    simp only [← hidImpl]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    simp only [key]
    rw [← Finset.mul_sum, map_mul]
    field_simp

theorem coeffLeH {F : Type} [Field F] [NumberField F] {p : F[X]} {H : ℝ}
    (hH : 0 ≤ H) (hp : ∀ j, ht (p.coeff j) ≤ H) (j : ℕ) : ht ((X * p).coeff j) ≤ H := by
  cases j with
  | zero => simpa [coeff_X_mul_zero] using hH
  | succ n => rw [coeff_X_mul]; exact hp n

theorem coeffLeExpSym {F : Type} [Field F] [NumberField F] {E p : F[X]}
    {H expSym_6 : ℝ} (hH : 0 ≤ H) (hE : E.natDegree ≤ 1) (idealSpan_49 : ∀ j, ht (E.coeff j) ≤ expSym_6)
    (hp : ∀ j, ht (p.coeff j) ≤ H) (j : ℕ) :
    ht ((E * p).coeff j) ≤ 2 * (H + expSym_6) + Real.log 2 := by
  have hOneLeMul_5 := Polynomial.eq_X_add_C_of_natDegree_le_one hE
  have h2 : (C (E.coeff 1) * X + C (E.coeff 0)) * p = C (E.coeff 1) * (X * p) + C (E.coeff 0) * p := by
    ring
  rw [hOneLeMul_5, h2, coeff_add, coeff_C_mul, coeff_C_mul]
  have h3 := addLeLog_2 (E.coeff 1 * (X * p).coeff j) (E.coeff 0 * p.coeff j)
  have h4 := mulLeAdd_2 (E.coeff 1) ((X * p).coeff j)
  have h5 := mulLeAdd_2 (E.coeff 0) (p.coeff j)
  have h6Impl := coeffLeH hH hp j
  linarith [idealSpan_49 0, idealSpan_49 1, hp j]

theorem inlConditionExpSym {t y f₀ : K} (htrImpl : Transcendental F t) {g : ℕ} {H expSym_6 : ℝ}
    (hH : 0 ≤ H) (hHe : 0 ≤ expSym_6) (hf : InlCondition F t y g H f₀) (c : F) (E : F[X]) (hE0 : E ≠ 0)
    (hE : E.natDegree ≤ 1) (idealSpan_49 : ∀ j, ht (E.coeff j) ≤ expSym_6) :
    InlCondition F t y (g + 1) (2 * (H + expSym_6) + ht c + Real.log 2) (algebraMap F K c * f₀ / aeval t E) := by
  obtain ⟨A, B, hB, hA, hBd, coeffInProof_56, coeffInProof_57, hidImpl⟩ := hf
  have hEt : aeval t E ≠ 0 := fun h => htrImpl ⟨E, hE0, h⟩
  have hl2Impl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc := valueNonneg_2 c
  refine ⟨C (C c) * A, E * B, mul_ne_zero hE0 hB, ⟨?_, fun i => ?_⟩, ?_, fun i j => ?_,
    fun j => ?_, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (hA.1.trans (Nat.le_succ g))
  · rw [coeff_C_mul]
    exact (natDegree_C_mul_le _ _).trans ((hA.2 i).trans (Nat.le_succ _))
  · exact natDegree_mul_le.trans (by omega)
  · rw [coeff_C_mul, coeff_C_mul]
    have := mulLeAdd_2 c ((A.coeff i).coeff j)
    linarith [coeffInProof_56 i j]
  · have := coeffLeExpSym hH hE idealSpan_49 coeffInProof_57 j
    linarith
  · rw [eval₂_mul, eval₂_C, ← hidImpl, map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
    field_simp

end ZMODCondition

end NatDegreeProdLeTotalWeightEqTheory
end Corollaries.Curves
