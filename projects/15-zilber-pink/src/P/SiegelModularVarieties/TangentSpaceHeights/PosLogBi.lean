import P.SiegelThetaBounds.ThetaCharacteristics.LogDerivHasDerivAt
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.InrInlCondition
open Matrix Complex Filter Topology SiegelModularVarieties SiegelModularVarieties.ThetaGaloisAction SiegelModularVarieties.GaloisOrbitLemmas
open Real (posLog)
variable {g M : ℕ}

section
variable {k : Type} [Field k] {v : AbsoluteValue k ℝ} {E : ℝ} {n m : ℕ} {a b : k}
def MvPolynomialCardCondition_2 (v : AbsoluteValue k ℝ) (E : ℝ) (n : ℕ) (a : k) : Prop := v a ≤ E ^ n
theorem MvPolynomialCardCondition_2.mul (ha : MvPolynomialCardCondition_2 v E n a) (hb : MvPolynomialCardCondition_2 v E m b) : MvPolynomialCardCondition_2 v E (n + m) (a * b) := by
  rw [MvPolynomialCardCondition_2, map_mul, pow_add]; exact mul_le_mul ha hb (v.nonneg _) ((v.nonneg _).trans ha)
theorem MvPolynomialCardCondition_2.pow (ha : MvPolynomialCardCondition_2 v E m a) (n : ℕ) : MvPolynomialCardCondition_2 v E (m * n) (a ^ n) := by
  rw [MvPolynomialCardCondition_2, map_pow, pow_mul]; exact pow_le_pow_left₀ (v.nonneg _) ha n
theorem MvPolynomialCardCondition_2.existsCharZeroIsAlgClosed (ha : MvPolynomialCardCondition_2 v E n a) : MvPolynomialCardCondition_2 v E n (-a) := (v.map_neg a).trans_le ha
variable (h1 : 1 ≤ E) (hE : ∀ p q, v (p + q) ≤ E * max (v p) (v q))
include h1
theorem MvPolynomialCardCondition_2.mono (ha : MvPolynomialCardCondition_2 v E n a) (h : n ≤ m) : MvPolynomialCardCondition_2 v E m a := le_trans ha (pow_le_pow_right₀ h1 h)
theorem MvPolynomialCardCondition_2.aevalIff : MvPolynomialCardCondition_2 v E n 0 := v.map_zero.trans_le (by positivity)
include hE
theorem MvPolynomialCardCondition_2.add (ha : MvPolynomialCardCondition_2 v E n a) (hb : MvPolynomialCardCondition_2 v E n b) : MvPolynomialCardCondition_2 v E (n + 1) (a + b) :=
  (hE a b).trans (by rw [pow_succ']; exact mul_le_mul_of_nonneg_left (max_le ha hb) (zero_le_one.trans h1))
theorem MvPolynomialCardCondition_2.mprInProof {ι : Type} {f : ι → k} (h : ∀ i, MvPolynomialCardCondition_2 v E n (f i)) (s : Finset ι) : MvPolynomialCardCondition_2 v E (n + s.card) (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact .aevalIff h1
  | cons i s _ ih => rw [Finset.sum_cons, Finset.card_cons]; exact MvPolynomialCardCondition_2.add h1 hE (MvPolynomialCardCondition_2.mono h1 (h i) le_self_add) ih
theorem MvPolynomialCardCondition_2.natDegreeNeEval {H κ : Type} [Fintype H] [DecidableEq κ] {w : H → k} {y : κ → k} (hw : ∀ η, MvPolynomialCardCondition_2 v E 0 (w η))
    (hy : ∀ e, MvPolynomialCardCondition_2 v E 0 (y e)) (i j : H → κ) (c : κ) : MvPolynomialCardCondition_2 v E (1 + Fintype.card H) (natDegreeNeEval w i j y c) :=
  have t : ∀ (p : Prop) [Decidable p] e, MvPolynomialCardCondition_2 v E 0 (if p then y e else 0) := fun p _ e => by
    split_ifs; exacts [hy e, .aevalIff h1]
  MvPolynomialCardCondition_2.mprInProof h1 hE (fun η => (hw η).mul (MvPolynomialCardCondition_2.add h1 hE (t _ _) (t _ _))) _
end

theorem expEqSum (h4 : 4 ∣ M) (h : 0 < M) : ∃ n : ℕ, ∀ τ ∈ pNeEval g, ∀ (k : Type) [Field k] (φ : k →+* ℂ) (c₀ c₁ : toLexInProof g M) z
    (u x : toLexInProof g M → k) (v : AbsoluteValue k ℝ) (κ : ℝ) (ζ : k), φ ζ = ex (1 / (8 * M ^ 2)) → spanBound M τ c₀ ≠ 0 → logBound_4 M τ c₁ z ≠ 0 →
    (∀ c, φ (u c) = matrixIdentity_3 M c₀ τ c ∧ φ (x c) = logBound_4 M τ c z / logBound_4 M τ c₁ z ∧ v (x c) ≤ 1) → 0 ≤ κ →
    (∀ p q, v (p + q) ≤ Real.exp κ * max (v p) (v q)) → ∃ A : Matrix (toLexInProof g M) (toLexInProof g M) k,
      (∀ b c, v (A b c) ≤ Real.exp (n * (κ + posLog (v 2⁻¹) + ∑ e, (posLog (v (u e)) + posLog (v (u e)⁻¹))))) ∧
      ∀ w b, matrixLog_2 M τ c₀ 0 w b = ∑ c, φ (A b c) * matrixLog_2 M τ c₁ z w c := by
  refine ⟨g + g + 7 + 2 * Fintype.card (idealMvPowerSeries_2 g → Fin 2), fun τ hτ k _ φ c₀ c₁ z u x v κ ζ hζ z0 z1Impl hx padicAlgCl_21 hκ => ?_⟩
  choose hu hx powBoundCastInjective using hx
  rw [Real.exp_nat_mul]
  obtain ⟨E, hE⟩ : ∃ E, Real.exp (κ + posLog (v 2⁻¹) + ∑ e, (posLog (v (u e)) + posLog (v (u e)⁻¹))) = E := ⟨_, rfl⟩
  have p0 := @Real.posLog_nonneg
  have s0 := fun e => Finset.single_le_sum (f := fun e => posLog (v (u e)) + posLog (v (u e)⁻¹))
    (fun e _ => add_nonneg p0 p0) (Finset.mem_univ e)
  generalize ∑ e, (posLog (v (u e)) + posLog (v (u e)⁻¹)) = S at s0 hE ⊢
  have s1 := (add_nonneg p0 p0).trans (s0 c₀)
  have aevalIdentity_50 : ∀ a, posLog (v a) ≤ κ + posLog (v 2⁻¹) + S → MvPolynomialCardCondition_2 v E 1 a := fun a b => ((Real.le_exp_log _).trans
    (Real.exp_le_exp.2 ((le_max_right _ _).trans b))).trans (hE.trans (pow_one E).symm).le
  have h1 : 1 ≤ E := hE ▸ Real.one_le_exp (add_nonneg (add_nonneg padicAlgCl_21 p0) s1)
  have hA : ∀ p q, v (p + q) ≤ E * max (v p) (v q) := fun p q => (hκ p q).trans (mul_le_mul_of_nonneg_right
    (hE ▸ Real.exp_le_exp.2 (by linarith [@p0 (v 2⁻¹)])) ((v.nonneg _).trans (le_max_left _ _)))
  have b2Impl := aevalIdentity_50 2⁻¹ (by linarith)
  have bu := fun e => aevalIdentity_50 (u e) (by linarith [s0 e, @p0 (v 2⁻¹), @p0 (v (u e)⁻¹)])
  have bi := fun e => aevalIdentity_50 (u e)⁻¹ (by linarith [s0 e, @p0 (v 2⁻¹), @p0 (v (u e))])
  replace powBoundCastInjective : ∀ c, MvPolynomialCardCondition_2 v E 0 (x c) := fun c => (powBoundCastInjective c).trans (pow_zero E).ge
  have coreInProof_2 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have elimInProof_5 : ∀ n : ℕ, MvPolynomialCardCondition_2 v E 0 (ζ ^ n) := fun n => by
    rw [MvPolynomialCardCondition_2, map_pow, (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (n := 8 * M ^ 2) (by positivity)).1 (by
      rw [← map_pow, φ.injective (a₁ := ζ ^ _) (a₂ := 1) (by
        rw [map_pow, hζ, powEqMul_19, map_one]; exact (congrArg ex (by push_cast; field_simp)).trans (mulEqPow 1)), map_one]),
      one_pow, pow_zero]
  rw [hE]
  choose q q1Impl q2Impl using fun a b => idealInclusion h4 h hτ (subringInProof_20 a + subringInProof_20 b + subringInProof_20 c₀)
  choose n p H using fun a b => addBound_37 h4 h a b (q a b) c₀ (q2Impl a b)
  replace H := fun a b t => (Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _).trans
    (H a b τ hτ t z (logBound_4 M τ c₁ t) (logBound_4 M τ c₁ z))
  obtain ⟨y, hy⟩ : ∃ y : toLexInProof g M → k, ∀ a, φ (y a) = 2 ^ g * logBound_4 M τ a (z + z) * spanBound M τ c₀ ^ 3 / logBound_4 M τ c₁ z ^ 4 :=
    ⟨fun a => (u (q a c₀))⁻¹ * ∑ η, ζ ^ n a c₀ η * (x (p a c₀ η 2) * x (p a c₀ η 3)) * (x (p a c₀ η 0) * x (p a c₀ η 1)),
      fun a => by
        have := q1Impl a c₀
        simp only [map_mul, map_inv₀, map_sum, map_pow, hu, hx, hζ, H, sub_self, subringEqSpanBound, matrixIdentity_3]
        field_simp⟩
  obtain ⟨n', p', D⟩ := cardInProof_30 (.trans ⟨2, rfl⟩ h4) h (a := subringInProof_20 c₁) (b := subringInProof_20 c₁) (c := subringInProof_20 c₁) (d := -subringInProof_20 c₁) (s := subringInProof_20 c₁)
    (add_neg_cancel_right _ _)
  replace D := D τ hτ z z z (-z) (-z) (by ring)
  simp only [mapNegSmulNegEq, add_neg_cancel, neg_zero, subringEqSpanBound, ← neg_add, neg_neg] at D
  replace D : ∑ η, 2⁻¹ ^ (g + g) * ζ ^ n' η * u (p' η 0) * u (p' η 2) * u (p' η 3) * y (p' η 1) = 1 := φ.injective (by
    rw [map_one, ← div_self (mul_ne_zero (pow_ne_zero g two_ne_zero) (mul_ne_zero (mul_ne_zero (mul_ne_zero z1Impl z1Impl) z1Impl) z1Impl)),
      map_sum, eq_comm, div_eq_iff (by simpa using z1Impl), Finset.sum_mul]
    refine D.trans (Finset.sum_congr rfl fun η _ => ?_)
    simp only [map_mul, map_inv₀, map_pow, map_ofNat, hu, hy, hζ, matrixIdentity_3, inv_pow, pow_add]
    field_simp)
  have : Nonempty (toLexInProof g M) := ⟨c₀⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => v (y a)
  have y0Impl : y a ≠ 0 := fun e => by
    simp [fun b => v.nonpos_iff.1 ((ha b).trans (congrArg v e).le |>.trans v.map_zero.le)] at D
  have bi' : MvPolynomialCardCondition_2 v E (1 * (g + g) + 3 + Fintype.card (idealMvPowerSeries_2 g → Fin 2)) (y a)⁻¹ := by
    rw [← one_div, ← D, Finset.sum_div]
    simp only [mul_div_assoc]
    exact MvPolynomialCardCondition_2.mprInProof h1 hA (fun η => (((((b2Impl.pow _).mul (elimInProof_5 _)).mul (bu _)).mul (bu _)).mul (bu _)).mul (m := 0)
      ((map_div₀ v _ _).trans_le ((div_le_one_of_le₀ (ha _) (v.nonneg _)).trans (pow_zero E).ge))) _
  let L : toLexInProof g M → toLexInProof g M → k := fun b =>
    natDegreeNeEval (fun η => ζ ^ n a b η * (x (p a b η 2) * x (p a b η 3))) (p a b · 0) (p a b · 1) x
  have bL : ∀ b c, MvPolynomialCardCondition_2 v E (1 + Fintype.card (idealMvPowerSeries_2 g → Fin 2)) (L b c) := fun b => MvPolynomialCardCondition_2.natDegreeNeEval h1 hA (fun η => (elimInProof_5 _).mul ((powBoundCastInjective _).mul (powBoundCastInjective _))) powBoundCastInjective _ _
  refine ⟨of fun b c => (y a)⁻¹ * ((u (q a b))⁻¹ * L b c + -((u (q a c₀))⁻¹ * u b * L c₀ c)), fun b c =>
    MvPolynomialCardCondition_2.mono h1 (bi'.mul (MvPolynomialCardCondition_2.add h1 hA (MvPolynomialCardCondition_2.mono h1 ((bi _).mul (bL b c)) (by omega)) (((bi _).mul (bu b)).mul (bL c₀ c)).existsCharZeroIsAlgClosed))
      (by omega), fun w b => ?_⟩
  have powMemAddSubmonoid := (subringEqSpanBound τ c₀).trans_ne z0
  have := mvPolynomialGtBit (κ := matrixIdentity_3 M c₀ τ (q a b)) (κ' := matrixIdentity_3 M c₀ τ (q a c₀)) (hasDerivAtGtLogBound hτ w powMemAddSubmonoid b)
    (hasDerivAtGtSum_3 _ (p a b · 0) (p a b · 1) (hasDerivAtGtLogBound hτ w z1Impl)) (hasDerivAtGtSum_3 _ (p a c₀ · 0) (p a c₀ · 1) (hasDerivAtGtLogBound hτ w z1Impl)) (by
      filter_upwards [valueNeZero_13 hτ w z1Impl, valueNeZero_13 hτ w powMemAddSubmonoid] with s c d
      rw [H a b, H a c₀, add_sub_cancel_left, zero_add, matrixIdentity_3, matrixIdentity_3]
      rw [zero_add] at d
      field_simp)
  rw [H a c₀] at this
  simp only [zero_smul, add_zero, sub_self, subringEqSpanBound, matrixIdentity_3] at this
  have y1Impl := (map_ne_zero φ).2 y0Impl
  have e : 2 ^ g * (logBound_4 M τ a (z + z) * spanBound M τ c₀ * spanBound M τ (q a c₀) * spanBound M τ c₀) / (logBound_4 M τ c₁ z ^ 2 * logBound_4 M τ c₁ z ^ 2) =
      φ (y a) * (spanBound M τ (q a c₀) / spanBound M τ c₀) := by rw [hy]; field_simp
  rw [e] at this
  simp only [L, of_apply, map_mul, map_add, map_neg, map_inv₀, mvPolynomialIdentity_28, map_pow, hu, hx, hζ, mul_assoc, add_mul, neg_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, matrixIdentity_3]
  rw [← (inv_mul_eq_iff_eq_mul₀ (div_ne_zero (q1Impl a c₀) z0)).2 this]
  have := q1Impl a b
  have := q1Impl a c₀
  field_simp
  ring

end OptimalSubvarieties.InrInlCondition
