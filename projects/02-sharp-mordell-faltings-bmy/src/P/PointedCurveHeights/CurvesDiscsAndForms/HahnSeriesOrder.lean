import P.PointedCurveHeights.PointedCurveNormalForms.FramePre
import P.MilnorWoodMethod.HolomorphicFormNorms.MapMulAlgEquivEq
import P.PointedCurveHeights.SmoothPlaneCurves.HdiscCoprime

noncomputable section

open Set
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.ToLinearMapSmulEqZModAddRightData.ArithmeticCondition_6.OrderSingleOrderPowTheory
open GenusImpl
open HahnSeries (single)

variable {K : Type} [Field K]

theorem orderIdentity_6 {u : K⸨X⸩} {m : ℤ} (hm : u.coeff m ≠ 0) (h : ∀ n < m, u.coeff n = 0) : u.order = m :=
  le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hm) <| not_lt.1 fun hlt =>
    HahnSeries.ne_zero_of_coeff_ne_zero hm (HahnSeries.coeff_order_eq_zero.1 (h _ hlt))

theorem orderIdentity_11 {k : ℕ} {u : K⸨X⸩} (h : CoeffCondition_2 k u) : u ≠ 0 ∧ u.order = -k :=
  have h1 : u.coeff (-k) ≠ 0 := h.1 ▸ one_ne_zero
  ⟨HahnSeries.ne_zero_of_coeff_ne_zero h1, orderIdentity_6 h1 h.2⟩

theorem orderIdentity_33 {u v : K⸨X⸩} (h : u.order < v.order) (hvImpl : v.order ≤ 0) : (u + v).order = u.order := by
  have hu : u ≠ 0 := fun h0 => by
    rw [h0, HahnSeries.order_zero] at h
    omega
  refine orderIdentity_6 ?_ fun n hn => ?_
  · rw [HahnSeries.coeff_add, HahnSeries.coeff_eq_zero_of_lt_order h, add_zero]
    exact fun h0 => hu (HahnSeries.coeff_order_eq_zero.1 h0)
  · rw [HahnSeries.coeff_add, HahnSeries.coeff_eq_zero_of_lt_order hn,
      HahnSeries.coeff_eq_zero_of_lt_order (hn.trans h), add_zero]

theorem toRingHomNonneg (c : K) : (algebraMap K K⸨X⸩ c).order = 0 := by
  rw [algebraMapEqHahnSeries]
  by_cases hc : c = 0
  · simp [hc]
  · exact HahnSeries.order_single hc

theorem polynomialDistinct_7 {x : K⸨X⸩} (hx : CoeffCondition_2 2 x) (P : Polynomial K) : ∃ n : ℕ,
    (Polynomial.aeval x P).order = -(2 * n) ∧ (n = 0 → ∃ c, Polynomial.aeval x P = algebraMap K _ c) := by
  induction P using Polynomial.recOnHorner with
  | M0 => exact ⟨0, by simp, fun _ => ⟨0, by simp⟩⟩
  | MC P a _ _ ih =>
    obtain ⟨n, hn, hc⟩ := ih
    rw [map_add, Polynomial.aeval_C]
    rcases n.eq_zero_or_pos with h0 | h0
    · obtain ⟨c, hc⟩ := hc h0
      rw [hc, ← map_add]
      exact ⟨0, toRingHomNonneg _, fun _ => ⟨_, rfl⟩⟩
    · exact ⟨n, (orderIdentity_33 (by rw [hn, toRingHomNonneg]; omega) (toRingHomNonneg a).le).trans hn, fun h => by omega⟩
  | MX P _ ih =>
    obtain ⟨n, hn, -⟩ := ih
    rw [map_mul, Polynomial.aeval_X]
    by_cases h0 : Polynomial.aeval x P = 0
    · exact ⟨0, by simp [h0], fun _ => ⟨0, by simp [h0]⟩⟩
    · refine ⟨n + 1, ?_, fun h => by omega⟩
      rw [HahnSeries.order_mul h0 (orderIdentity_11 hx).1, hn, (orderIdentity_11 hx).2]
      push_cast
      ring

open MvPolynomial in
theorem mvPolynomialMonomial_5 {a b : ℕ} (hab : 0 < a * b) {w z : K⸨X⸩} {c : K} (h : z ^ a = w ^ b + algebraMap K _ c) :
    MvPolynomialAevalCondition_4 a b w z (X 1 ^ a - X 0 ^ b - C c) := by
  refine ⟨by simp [h], fun m hm => ?_⟩
  have : (X 1 ^ a - X 0 ^ b - C c - X 1 ^ a + X 0 ^ b : MvPolynomial (Fin 2) K) = monomial 0 (-c) := by
    rw [← C_apply, map_neg]
    ring
  rw [this] at hm
  rw [Finset.mem_singleton.1 (support_monomial_subset hm)]
  simpa using hab

theorem coeffCondition_93 {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : CoeffCondition_4 1 Φ) {k : ℕ} {u : K⸨X⸩} (h : CoeffCondition_2 k u) :
    CoeffCondition_2 k (Φ u) :=
  ⟨by simpa [h.1] using (hΦ _ u h.2).2, (hΦ _ u h.2).1⟩

theorem coeffConditionSingle (k : ℕ) : CoeffCondition_2 k (single (-(k : ℤ)) (1 : K)) :=
  ⟨HahnSeries.coeff_single_same _ _, fun _ hn => HahnSeries.coeff_single_of_ne hn.ne⟩

structure TranscendentalAevalCondition_2 (g : ℕ) (x y : K⸨X⸩) : Prop where
  left : CoeffCondition_2 2 x
  right : CoeffCondition_2 (2 * g + 1) y
  eqn : y ^ 2 = x ^ (2 * g + 1) + 1

variable {g : ℕ} {x y : K⸨X⸩}

theorem TranscendentalAevalCondition_2.cardIffValuationIdentity (h : TranscendentalAevalCondition_2 g x y) (k : ℤ) :
    (∃ f ∈ Algebra.adjoin K {x, y}, f.order = k) ↔ ∃ i : ℕ, k = i * -2 ∨ k = i * -2 + -(2 * g + 1) := by
  obtain ⟨hx0, hx2⟩ := orderIdentity_11 h.left
  obtain ⟨hy0, hy3Impl⟩ := orderIdentity_11 h.right
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨P, Q, rfl⟩ : ∃ P Q : Polynomial K, f = Polynomial.aeval x P + Polynomial.aeval x Q * y := by
      induction hf using Algebra.adjoin_induction with
      | mem z hz =>
        rcases hz with rfl | rfl
        exacts [⟨.X, 0, by simp⟩, ⟨0, 1, by simp⟩]
      | algebraMap c => exact ⟨.C c, 0, by simp⟩
      | add _ _ _ _ h₁ h₂ =>
        obtain ⟨P, Q, rfl⟩ := h₁
        obtain ⟨P', Q', rfl⟩ := h₂
        exact ⟨P + P', Q + Q', by simp only [map_add]; ring⟩
      | mul _ _ _ _ h₁ h₂ =>
        obtain ⟨P, Q, rfl⟩ := h₁
        obtain ⟨P', Q', rfl⟩ := h₂
        refine ⟨P * P' + Q * Q' * (.X ^ (2 * g + 1) + 1), P * Q' + Q * P', ?_⟩
        simp only [map_add, map_mul, map_pow, map_one, Polynomial.aeval_X, ← h.eqn]
        ring
    obtain ⟨n, hn, -⟩ := polynomialDistinct_7 h.left P
    obtain ⟨m, hm, -⟩ := polynomialDistinct_7 h.left Q
    by_cases h0 : Polynomial.aeval x Q = 0
    · exact ⟨n, Or.inl (by rw [h0, zero_mul, add_zero]; omega)⟩
    have hm' := HahnSeries.order_mul h0 hy0
    rcases lt_or_gt_of_ne (show (Polynomial.aeval x P).order ≠ (Polynomial.aeval x Q * y).order by omega) with hl | hl
    · exact ⟨n, Or.inl (by rw [orderIdentity_33 hl (by omega)]; omega)⟩
    · exact ⟨m, Or.inr (by rw [add_comm (Polynomial.aeval x P), orderIdentity_33 hl (by omega)]; omega)⟩
  · have hxA : x ∈ Algebra.adjoin K {x, y} := Algebra.subset_adjoin (Or.inl rfl)
    have hyA : y ∈ Algebra.adjoin K {x, y} := Algebra.subset_adjoin (Or.inr rfl)
    rintro ⟨i, rfl | rfl⟩
    · exact ⟨x ^ i, pow_mem hxA i, by simp [HahnSeries.order_pow, hx2]⟩
    · exact ⟨x ^ i * y, mul_mem (pow_mem hxA i) hyA, by
        simp [HahnSeries.order_mul (pow_ne_zero i hx0) hy0, HahnSeries.order_pow, hx2, hy3Impl]⟩

theorem TranscendentalAevalCondition_2.cardLeDistBound (h : TranscendentalAevalCondition_2 g x y) : (∀ f ∈ Algebra.adjoin K {x, y}, f.order ≤ 0) ∧
    {k : ℕ | ∀ f ∈ Algebra.adjoin K {x, y}, f.order ≠ -k}.encard = g := by
  refine ⟨fun f hf => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := (h.cardIffValuationIdentity _).1 ⟨f, hf, rfl⟩
    omega
  have : {k : ℕ | ∀ f ∈ Algebra.adjoin K {x, y}, f.order ≠ -k} = ↑((Finset.range g).image fun i => 2 * i + 1) := by
    ext k
    simp only [mem_ofPred_eq, Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_range]
    refine ⟨fun hk => by_contra fun hn => ?_, fun ⟨j, hj, e⟩ f hf hk => ?_⟩
    · obtain ⟨f, hf, e⟩ := (h.cardIffValuationIdentity (-k)).2 (by
        rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
        · exact ⟨j, Or.inl (by omega)⟩
        · have : ¬j < g := fun hj => hn ⟨j, hj, rfl⟩
          exact ⟨j - g, Or.inr (by omega)⟩)
      exact hk f hf e
    · obtain ⟨i, hi⟩ := (h.cardIffValuationIdentity _).1 ⟨f, hf, hk⟩
      omega
  rw [this, encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ fun a b e => by omega, Finset.card_range]

theorem TranscendentalAevalCondition_2.map {L : Type} [Field L] (ρ : K →+* L) (h : TranscendentalAevalCondition_2 g x y) : TranscendentalAevalCondition_2 g (x.map ρ) (y.map ρ) := by
  have monic : ∀ {k : ℕ} {u : K⸨X⸩}, CoeffCondition_2 k u → CoeffCondition_2 k (u.map ρ) := fun hu =>
    ⟨by rw [HahnSeries.map_coeff, hu.1, map_one], fun n hn => by rw [HahnSeries.map_coeff, hu.2 n hn, map_zero]⟩
  refine ⟨monic h.left, monic h.right, ?_⟩
  let φ : K⸨X⸩ →+* L⸨X⸩ :=
    { toFun := fun u => u.map ρ
      map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
      map_mul' := fun _ _ => HahnSeries.map_mul ρ.toNonUnitalRingHom
      map_zero' := by ext; simp
      map_add' := fun _ _ => by ext; simp }
  have e := congrArg φ h.eqn
  rwa [map_pow, map_add, map_pow, map_one] at e

theorem TranscendentalAevalCondition_2.valuationIdentity_4 (h : TranscendentalAevalCondition_2 g x y) {b : K} (hb : b ^ 2 = 1) : ∃ χ : Algebra.adjoin K {x, y} →ₐ[K] K,
    ∀ f, (f.1 = x → χ f = 0) ∧ (f.1 = y → χ f = b) := by
  have hr : Algebra.adjoin K {x, y} = (MvPolynomial.aeval ![x, y]).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval, Matrix.range_cons, Matrix.range_cons_empty, singleton_union]
  rw [hr]
  have hk : RingHom.ker (MvPolynomial.aeval (R := K) ![x, y]).rangeRestrict.toRingHom ≤
      RingHom.ker (MvPolynomial.aeval (R := K) ![0, b]).toRingHom := fun G hG => by
    obtain ⟨H, rfl⟩ := (GenusImpl.NormalForms.framePre.rootIff.relation K 2 (2 * g + 1) x y two_pos (by omega) (by simp) h.left
      h.right).2.2.1 _ G (mvPolynomialMonomial_5 (c := 1) (by omega) (by simp [h.eqn])) (congrArg Subtype.val hG)
    simp [RingHom.mem_ker, hb]
  have key := AlgHom.liftOfSurjective_apply _ (AlgHom.rangeRestrict_surjective _) _ hk
  refine ⟨AlgHom.liftOfSurjective _ (AlgHom.rangeRestrict_surjective _) _ hk, fun f =>
    ⟨fun e => .trans ?_ ((key (.X 0)).trans (by simp)), fun e => .trans ?_ ((key (.X 1)).trans (by simp))⟩⟩
  all_goals exact congrArg _ (Subtype.ext (by simpa using e))

variable [CharZero K]

theorem isIntegrallyClosedInProof [IsAlgClosed K] {C : MvPolynomialPolynomialConstBallData K g} (hC : C.IsAdmissibleImpl) (x y : C.ring) (h : TranscendentalAevalCondition_2 g x.1 y.1) :
    IsIntegrallyClosed C.ring := by
  refine ((GenusImpl.NormalForms.framePre.extensionsInProof_3 g).1 K C hC).1.2 fun χ => ?_
  have hχ : χ y ^ 2 = χ x ^ (2 * g + 1) + 1 := by
    have h' : y ^ 2 = x ^ (2 * g + 1) + 1 := Subtype.ext h.eqn
    rw [← map_pow, h', map_add, map_pow, map_one]
  by_cases h0 : χ y = 0
  · have hx0 : χ x ≠ 0 := fun h' => by simp [h0, h'] at hχ
    refine ⟨_, by simp [RingHom.mem_ker], (((GenusImpl.NormalForms.framePre.strictValuation K g (2 * g + 1) 2 C y x _ hC (by omega) two_pos
      (by simp) h.right h.left (mvPolynomialMonomial_5 (c := -1) (by omega) (by simp [h.eqn]))).2 χ).1 ?_).2⟩
    simpa [hx0] using (Nat.cast_ne_zero (R := K)).2 (2 * g).succ_ne_zero
  · refine ⟨_, by simp [RingHom.mem_ker], (((GenusImpl.NormalForms.framePre.strictValuation K g 2 (2 * g + 1) C x y _ hC two_pos (by omega)
      (by simp) h.left h.right (mvPolynomialMonomial_5 (c := 1) (by omega) (by simp [h.eqn]))).2 χ).1 ?_).2⟩
    simpa using h0

theorem TranscendentalAevalCondition_2.adjoinInProof_3 (h : TranscendentalAevalCondition_2 g x y) (hg : 0 < g) : IsPointedCurve g (Algebra.adjoin K {x, y}) := by
  obtain ⟨C, hC, -, hring⟩ := (GenusImpl.NormalForms.framePre.rootIff.extensionsInProof K g _).1 h.cardLeDistBound.1 h.cardLeDistBound.2
  refine ⟨hring ▸ PlaneCurves.hdiscCoprime GenusImpl.NormalForms.framePre K g C hg
    (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))) hC fun L _ _ ρ => ?_, h.cardLeDistBound⟩
  have := ρ.charZero_iff ρ.injective |>.1 inferInstance
  obtain ⟨hV, -, -, hmem, -⟩ := (GenusImpl.NormalForms.framePre.rootIff.genusInProof K g C hC).2.2.2.2.2.1 L ρ
  exact iff_of_true ⟨(), by simp⟩ (isIntegrallyClosedInProof hV ⟨_, hmem x (hring ▸ Algebra.subset_adjoin (Or.inl rfl))⟩
    ⟨_, hmem y (hring ▸ Algebra.subset_adjoin (Or.inr rfl))⟩ (h.map ρ))

variable (K g) in
theorem existsSingle_3 : ∃ y : K⸨X⸩, TranscendentalAevalCondition_2 g (single (-(2 : ℕ) : ℤ) 1) y := by
  have hm : CoeffCondition_2 (2 * (2 * g + 1)) (single (-(2 * (2 * g + 1) : ℕ) : ℤ) (1 : K) + 1) :=
    ⟨by rw [HahnSeries.coeff_add, HahnSeries.coeff_single_same, HahnSeries.coeff_one, if_neg (by omega), add_zero],
      fun n hn => by rw [HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne hn.ne, HahnSeries.coeff_one,
        if_neg (by omega), add_zero]⟩
  obtain ⟨Φ, ⟨hΦ, e⟩, -⟩ := GenusImpl.NormalForms.framePre.rootIff.root K _ _ (by omega)
    (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (by omega))) hm
  have hΨ : CoeffCondition_4 1 Φ.symm := by simpa using (((GenusImpl.NormalForms.framePre.rootIff.genusInProof_2 K).2 1).2 Φ hΦ).1
  refine ⟨_, coeffConditionSingle 2, coeffCondition_93 hΨ (coeffConditionSingle _), ?_⟩
  have e₁ : 2 • (-(2 * g + 1 : ℕ) : ℤ) = -(2 * (2 * g + 1) : ℕ) := by push_cast; ring
  have e₂ : (2 * g + 1) • (-(2 : ℕ) : ℤ) = -(2 * (2 * g + 1) : ℕ) := by rw [nsmul_eq_mul]; push_cast; ring
  rw [← map_pow, Φ.symm_apply_eq, HahnSeries.single_pow, HahnSeries.single_pow, one_pow, one_pow, e₁, e₂, e]

end Arithmetic.MilnorWood.MarkedCurves.ToLinearMapSmulEqZModAddRightData.ArithmeticCondition_6.OrderSingleOrderPowTheory
