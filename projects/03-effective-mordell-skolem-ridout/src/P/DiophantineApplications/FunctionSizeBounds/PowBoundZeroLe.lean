module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition4

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem inlCondition {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : InlCondition F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : InlCondition F t y g' H' f := by
  obtain ⟨A, B, hB, ⟨hA₁, hA₂⟩, hBd, hasCompactSupportInProof_5, hBc, he⟩ := h
  exact ⟨A, B, hB, ⟨hA₁.trans hg, fun i => (hA₂ i).trans hg⟩, hBd.trans hg,
    fun i j => (hasCompactSupportInProof_5 i j).trans hH, fun j => (hBc j).trans hH, he⟩

private theorem valueEqZero_357 : ht (0 : F) = 0 := by
  unfold ht
  simp

private theorem valueEqZero_443 : ht (1 : F) = 0 := by
  unfold ht
  simp

private theorem coeffLeH_3 {H : ℝ} (hH : 0 ≤ H) (j : ℕ) : ht ((1 : F[X]).coeff j) ≤ H := by
  rw [coeff_one]
  split_ifs <;> simp [valueEqZero_357, valueEqZero_443, hH]

private theorem repEqZero_2 (t y : K) (g : ℕ) {H : ℝ} (hH : 0 ≤ H) : InlCondition F t y g H 0 :=
  ⟨0, 1, one_ne_zero, ⟨by simp, fun i => by simp⟩, by simp,
    fun i j => by simp [valueEqZero_357, hH], coeffLeH_3 hH, by simp⟩

private theorem repEqAeval (t y : K) (r : F[X]) {g : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hr : r.natDegree ≤ g) (hrc : ∀ j, ht (r.coeff j) ≤ H) : InlCondition F t y g H (aeval t r) := by
  refine ⟨C r, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_,
    coeffLeH_3 hH, by simp⟩
  · rw [coeff_C]
    split_ifs <;> simp [hr]
  · rw [coeff_C]
    split_ifs
    · exact hrc j
    · simp [valueEqZero_357, hH]

private theorem inlConditionAeval (t y : K) (Δ : F[X]) (hΔ : Δ ≠ 0) (i j : ℕ) {g : ℕ} {H : ℝ}
    (hH : 0 ≤ H) (hi : i ≤ g) (hj : j ≤ g) (hNatDegreeLeG_2 : Δ.natDegree ≤ g)
    (coeffInProof_63 : ∀ k, ht (Δ.coeff k) ≤ H) : InlCondition F t y g H (t ^ i * y ^ j / aeval t Δ) := by
  by_cases h0 : aeval t Δ = 0
  · rw [h0, div_zero]
    exact ⟨0, Δ, hΔ, ⟨by simp, fun k => by simp⟩, hNatDegreeLeG_2, fun k l => by simp [valueEqZero_357, hH], coeffInProof_63,
      by simp⟩
  · refine ⟨monomial j (monomial i 1), Δ, hΔ, ⟨(natDegree_monomial_le _).trans hj, fun k => ?_⟩,
      hNatDegreeLeG_2, fun k l => ?_, coeffInProof_63, ?_⟩
    · rw [coeff_monomial]
      split_ifs
      · exact (natDegree_monomial_le _).trans hi
      · simp
    · rw [coeff_monomial]
      split_ifs
      · rw [coeff_monomial]
        split_ifs <;> simp [valueEqZero_357, valueEqZero_443, hH]
      · simp [valueEqZero_357, hH]
    · rw [eval₂_monomial]
      field_simp
      simp [mul_comm]

private theorem addBound_517 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b + 1 ≤ G b :=
  ((Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem addBound_492 {G : ℕ → ℕ} (hG : ValuationCondition G) (c : ℕ) : G c * (1 + c) ≤ G (G c) := by
  have h1 := addBound_517 hG c
  have h2 := hG.2 (G c)
  have h3 : (G c + 2) ^ 2 ≤ (G c + 2) ^ (G c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

private theorem powBoundInProof_6 {G : ℕ → ℕ} (hG : ValuationCondition G) (g : ℕ) {s s' : ℕ} (h : s ≤ s') :
    G^[s] g ≤ G^[s'] g :=
  Function.monotone_iterate_of_id_le (fun b => (Nat.le_succ b).trans (addBound_517 hG b)) h g

private theorem oneLePow_27 {G : ℕ → ℕ} (hG : ValuationCondition G) (g : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    1 ≤ G^[s] g := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  exact (Nat.le_add_left 1 _).trans (addBound_517 hG _)

variable {G : ℕ → ℕ} {P : F[X][X]} {t y : K} {D : Derivation F K K} {g : ℕ} {H : ℝ}

private theorem inlCondition_19 (hG : ValuationCondition G) (hH : 0 ≤ H) {s s' : ℕ} (h : s ≤ s') {f : K}
    (hf : InlCondition F t y (G^[s] g) (G^[s] g * (1 + H)) f) :
    InlCondition F t y (G^[s'] g) (G^[s'] g * (1 + H)) f := by
  have hle := powBoundInProof_6 hG g h
  exact inlCondition hf hle (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by linarith))

private theorem addLeN_5 (hG : ValuationCondition G) (hL : SubmonoidConditionRepCondition G) (hP : IsModel P t y) (hD : D t = 1)
    (hdegImpl : DegreeLe P g) (hH : height P ≤ H) (hH0 : 0 ≤ H) {s : ℕ} (hs : 1 ≤ s) {a b : K}
    (ha : InlCondition F t y (G^[s] g) (G^[s] g * (1 + H)) a)
    (hb : InlCondition F t y (G^[s] g) (G^[s] g * (1 + H)) b) (f : K)
    (hf : f = a + b ∨ f = a * b ∨ f = D a) :
    InlCondition F t y (G^[s + 2] g) (G^[s + 2] g * (1 + H)) f := by
  have e2 : G^[s + 2] g = G (G (G^[s] g)) := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  rw [e2]
  have hgcImpl : g ≤ G^[s] g := powBoundInProof_6 hG g (Nat.zero_le s)
  have hc1 : (1 : ℝ) ≤ G^[s] g := by exact_mod_cast oneLePow_27 hG g hs
  have coeffInProof_54 : DegreeLe P (G^[s] g) := ⟨hdegImpl.1.trans hgcImpl, fun i => (hdegImpl.2 i).trans hgcImpl⟩
  have hHImpl : height P ≤ G^[s] g * (1 + H) := by nlinarith
  have key := ((hL F K P t y D (G^[s] g) (G^[s] g * (1 + H)) hP hD coeffInProof_54 hHImpl).2 a b ha hb).1 f
    (by rcases hf with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h)))
  refine inlCondition key ((Nat.le_succ _).trans (addBound_517 hG _)) ?_
  have hm : ((G (G^[s] g) : ℕ) : ℝ) * (1 + (G^[s] g : ℝ)) ≤ (G (G (G^[s] g)) : ℝ) := by
    exact_mod_cast addBound_492 hG (G^[s] g)
  have hCoeffMemSubring : (0 : ℝ) ≤ G (G^[s] g) := Nat.cast_nonneg _
  calc (G (G^[s] g) : ℝ) * (1 + G^[s] g * (1 + H))
      ≤ (G (G^[s] g) : ℝ) * ((1 + G^[s] g) * (1 + H)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hCoeffMemSubring
    _ = ((G (G^[s] g) : ℝ) * (1 + G^[s] g)) * (1 + H) := by ring
    _ ≤ (G (G (G^[s] g)) : ℝ) * (1 + H) := mul_le_mul_of_nonneg_right hm (by linarith)

private theorem inlCondition_23 (hG : ValuationCondition G) (hL : SubmonoidConditionRepCondition G) (hP : IsModel P t y)
    (hD : D t = 1) (hdegImpl : DegreeLe P g) (hH : height P ≤ H) (hH0 : 0 ≤ H) {s : ℕ} (hs : 1 ≤ s)
    {x : K} (hx : InlCondition F t y (G^[s] g) (G^[s] g * (1 + H)) x) (k : ℕ) :
    InlCondition F t y (G^[s + 2 * k] g) (G^[s + 2 * k] g * (1 + H)) ((k : K) * x) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact repEqZero_2 t y _ (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  | succ k ih =>
    have hx' := inlCondition_19 hG hH0 (show s ≤ s + 2 * k by omega) hx
    have h := addLeN_5 (D := D) hG hL hP hD hdegImpl hH hH0 (s := s + 2 * k) (by omega) ih hx' _
      (Or.inl rfl)
    rw [show s + 2 * (k + 1) = s + 2 * k + 2 by ring]
    convert h using 1
    push_cast
    ring

private theorem inlCondition_37 (hG : ValuationCondition G) (hL : SubmonoidConditionRepCondition G) (hP : IsModel P t y)
    (hD : D t = 1) (hdegImpl : DegreeLe P g) (hH : height P ≤ H) (hH0 : 0 ≤ H) {r : F[X]}
    (hr : InlCondition F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t r))
    (hr' : InlCondition F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t (derivative r))) {e i : ℕ}
    (he : e ≤ g) (hi : i ≤ g) {s : ℕ} (hs : 4 ≤ s) {f : K}
    (hf : InlCondition F t y (G^[s] g) (G^[s] g * (1 + H)) f) :
    InlCondition F t y (G^[s + (2 * g + 6)] g) (G^[s + (2 * g + 6)] g * (1 + H))
      (aevalDerivative_3 D t r e i f) := by
  have hrs := inlCondition_19 hG hH0 (show 4 ≤ s + 2 by omega) hr
  have hHrIdentity := inlCondition_19 hG hH0 (show 4 ≤ s by omega) hr'
  have h1 := addLeN_5 hG hL hP hD hdegImpl hH hH0 (by omega) hf hf (D f) (Or.inr (Or.inr rfl))
  have h2 := addLeN_5 hG hL hP hD hdegImpl hH hH0 (s := s + 2) (by omega) hrs h1 _
    (Or.inr (Or.inl rfl))
  have h3 := inlCondition_23 hG hL hP hD hdegImpl hH hH0 (s := s + 2 + 2) (by omega) h2 e
  have h4 := addLeN_5 hG hL hP hD hdegImpl hH hH0 (by omega) hHrIdentity hf _ (Or.inr (Or.inl rfl))
  have h5 := inlCondition_23 hG hL hP hD hdegImpl hH hH0 (s := s + 2) (by omega) h4 i
  have h3Impl := inlCondition_19 hG hH0 (show s + 2 + 2 + 2 * e ≤ s + 2 * g + 4 by omega) h3
  have h5' := inlCondition_19 hG hH0 (show s + 2 + 2 * i ≤ s + 2 * g + 4 by omega) h5
  have h6Impl := addLeN_5 hG hL hP hD hdegImpl hH hH0 (by omega) h3Impl h5' _ (Or.inl rfl)
  rw [show s + (2 * g + 6) = s + 2 * g + 4 + 2 by ring]
  exact h6Impl

private theorem inlCondition_38 (hG : ValuationCondition G) (hL : SubmonoidConditionRepCondition G) (hP : IsModel P t y)
    (hD : D t = 1) (hdegImpl : DegreeLe P g) (hH : height P ≤ H) (hH0 : 0 ≤ H) {r : F[X]}
    (hr : InlCondition F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t r))
    (hr' : InlCondition F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t (derivative r))) {i : ℕ}
    (hi : i ≤ g) (n : ℕ) (hn : n ≤ g) {s : ℕ} (hs : 4 ≤ s) {f : K}
    (hf : InlCondition F t y (G^[s] g) (G^[s] g * (1 + H)) f) :
    InlCondition F t y (G^[s + n * (2 * g + 6)] g) (G^[s + n * (2 * g + 6)] g * (1 + H))
      (aevalDerivative_4 D t r i n f) := by
  induction n with
  | zero => simpa [aevalDerivative_4] using hf
  | succ n ih =>
    have h := inlCondition_37 hG hL hP hD hdegImpl hH hH0 hr hr' (e := n + 1) hn hi
      (show 4 ≤ s + n * (2 * g + 6) by omega) (ih (by omega))
    rw [show s + (n + 1) * (2 * g + 6) = s + n * (2 * g + 6) + (2 * g + 6) by ring]
    exact h

private theorem inlCondition_25 (hG : ValuationCondition G) (hL : SubmonoidConditionRepCondition G) (hP : IsModel P t y)
    (hD : D t = 1) (hdegImpl : DegreeLe P g) (hH : height P ≤ H) (hH0 : 0 ≤ H) {r : F[X]}
    (hr : InlCondition F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t r))
    (hr' : InlCondition F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t (derivative r))) {n : ℕ}
    (hn : n ≤ g) (M : ℕ) (hM : M ≤ g) {s : ℕ} (hs : 4 ≤ s) {f : K}
    (hf : InlCondition F t y (G^[s] g) (G^[s] g * (1 + H)) f) :
    InlCondition F t y (G^[s + M * (n * (2 * g + 6))] g) (G^[s + M * (n * (2 * g + 6))] g * (1 + H))
      (aevalDerivative_2 D t r n M f) := by
  induction M generalizing s f with
  | zero => simpa [aevalDerivative_2] using hf
  | succ M ih =>
    have h1 := inlCondition_38 hG hL hP hD hdegImpl hH hH0 hr hr' (i := M + 1) hM n hn hs hf
    have h2 := ih (by omega) (show 4 ≤ s + n * (2 * g + 6) by omega) h1
    rw [show s + (M + 1) * (n * (2 * g + 6)) = s + n * (2 * g + 6) + M * (n * (2 * g + 6)) by
      ring]
    exact h2

theorem powBoundZeroLe : ValuationConditionNumberField_2 := by
  intro G hG hL F K _ _ _ _ P t y r D g M H hP hD hdegImpl hH hH0 hΔ hNatDegreeLeG_2 hrd hM coeffInProof_63 hrc i j hi hj
  have hPowBound_78 : g ≤ G^[4] g := powBoundInProof_6 hG g (Nat.zero_le 4)
  have h4 : 2 * g ≤ G^[4] g := by
    have h1 : G^[1] g ≤ G^[4] g := powBoundInProof_6 hG g (by omega)
    have h2 := hG.2 g
    have h3 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [Function.iterate_one] at h1
    nlinarith
  have hc1 : (1 : ℝ) ≤ G^[4] g := by exact_mod_cast oneLePow_27 hG g (by omega)
  have realInProof_55 : H ≤ G^[4] g * (1 + H) := by nlinarith
  have hSizeIdentity : 0 ≤ G^[4] g * (1 + H) := by nlinarith
  have hbase := inlConditionAeval (F := F) t y P.discr hΔ i j hSizeIdentity (by omega)
    (by have := hdegImpl.1; omega) (hNatDegreeLeG_2.trans hPowBound_78) (fun k => (coeffInProof_63 k).trans realInProof_55)
  have hr2Impl : InlCondition F t y (G^[2] g) (G^[2] g * (1 + H)) (aeval t r) := by
    have hg2 : g ≤ G^[2] g := powBoundInProof_6 hG g (Nat.zero_le 2)
    have hc2Impl : (1 : ℝ) ≤ G^[2] g := by exact_mod_cast oneLePow_27 hG g (by omega)
    exact repEqAeval t y r (by nlinarith) (hrd.trans hg2) (fun k => (hrc k).trans (by nlinarith))
  have hr := inlCondition_19 hG hH0 (show 2 ≤ 4 by omega) hr2Impl
  have hderImpl : D (aeval t r) = aeval t (derivative r) := by
    rw [Derivation.map_aeval, hD, smul_eq_mul, mul_one]
  have hr' := addLeN_5 hG hL hP hD hdegImpl hH hH0 (s := 2) (by omega) hr2Impl hr2Impl _
    (Or.inr (Or.inr hderImpl.symm))
  have h := inlCondition_25 hG hL hP hD hdegImpl hH hH0 hr hr' hdegImpl.1 M hM (le_refl 4) hbase
  refine inlCondition_19 hG hH0 ?_ h
  have hMaxEqMaxLe : M * (P.natDegree * (2 * g + 6)) ≤ g * (g * (2 * g + 6)) :=
    Nat.mul_le_mul hM (Nat.mul_le_mul_right _ hdegImpl.1)
  have hPowEqPowBound_2 : (g + 2) ^ 4 ≤ (g + 2) ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
  have aevalEqEvalEval : 4 + g * (g * (2 * g + 6)) ≤ (g + 2) ^ 4 := by
    ring_nf
    nlinarith [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  omega

end Corollaries.Curves
