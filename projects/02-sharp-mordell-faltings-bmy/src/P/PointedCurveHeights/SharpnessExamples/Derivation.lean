import P.PointedCurveHeights.SharpnessExamples.ArithmeticConditionCondition

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

namespace GcdCondition_3

lemma algebraMapLeOne_3 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℤ) :
    w (n : F) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (map_one w) (map_neg_eq_map w)
    (fun x y => w.add_le x y)

lemma applyNonnegCastMulEq {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (m n : ℤ)
    (h : w ((m * n : ℤ) : F) = 1) : w (m : F) = 1 ∧ w (n : F) = 1 := by
  have hm := algebraMapLeOne_3 w m
  have hn := algebraMapLeOne_3 w n
  have h0 : 0 ≤ w (m : F) := apply_nonneg w _
  have h1 : 0 ≤ w (n : F) := apply_nonneg w _
  rw [Int.cast_mul, map_mul] at h
  constructor <;> nlinarith

lemma finsuppMembershipIdentity {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') (t : Λ) :
    (finsuppMembership t).map f = finsuppMembership (f t) := by
  simp [finsuppMembership, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub]

lemma multEqOne (v : InfinitePlace ℚ) : v.mult = 1 := by
  rw [Subsingleton.elim v Rat.infinitePlace]
  exact Rat.isReal_infinitePlace.mult_eq_one

lemma depIdentity_7 {L : Type} [Field L] [Algebra ℚ L] (O : ValuationSubring L) (t : ℕ) (ht : 13 ≤ t)
    (a : ℚ) (ha : a = (3 * (t : ℚ) ^ 2 + 6 * t - 1) / (4 * ((t : ℚ) ^ 2 - 1)))
    (hvImpl : O.valuation (algebraMap ℚ L a) < 1) : O.valuation ((t : ℤ) : L) = 1 := by
  have cardLeOfAddLeRight : ((t : ℚ) ^ 2 - 1) ≠ 0 := by
    have : (13 : ℚ) ≤ t := by exact_mod_cast ht
    nlinarith
  have key : a * (4 * ((t : ℚ) ^ 2 - 1)) = 3 * (t : ℚ) ^ 2 + 6 * t - 1 := by
    rw [ha]; field_simp
  have hAlgebraMapEqAdd : algebraMap ℚ L a * (4 * ((t : L) ^ 2 - 1)) = (t : L) * (3 * t + 6) - 1 := by
    have := congrArg (algebraMap ℚ L) key
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_one] at this
    rw [this]; ring
  have hmem : ∀ n : ℤ, (n : L) ∈ O := fun n => intCast_mem O n
  have htle : O.valuation (t : L) ≤ 1 := (O.valuation_le_one_iff _).2 (by exact_mod_cast hmem t)
  rw [Int.cast_natCast]
  by_contra hNeInProof
  have htlt : O.valuation (t : L) < 1 := lt_of_le_of_ne htle hNeInProof
  have hs : O.valuation (3 * (t : L) + 6) ≤ 1 := (O.valuation_le_one_iff _).2 (by
    have : (3 * (t : L) + 6) = ((3 * (t : ℤ) + 6 : ℤ) : L) := by push_cast; ring
    rw [this]; exact hmem _)
  have hq : O.valuation (4 * ((t : L) ^ 2 - 1)) ≤ 1 := (O.valuation_le_one_iff _).2 (by
    have : 4 * ((t : L) ^ 2 - 1) = ((4 * ((t : ℤ) ^ 2 - 1) : ℤ) : L) := by push_cast; ring
    rw [this]; exact hmem _)
  have h1 : O.valuation ((t : L) * (3 * t + 6)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) htlt
  have h2 : O.valuation ((t : L) * (3 * t + 6) - 1) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [Valuation.map_one]), Valuation.map_one]
  have h3 : O.valuation (algebraMap ℚ L a * (4 * ((t : L) ^ 2 - 1))) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) hvImpl
  rw [hAlgebraMapEqAdd, h2] at h3
  exact lt_irrefl _ h3

lemma logPos_23 {t : ℝ} (ht : 13 ≤ t) : 0 < (t + 1) * (3 * t - 1) * (t - 3) ∧
    Real.log ((t + 1) * (3 * t - 1) * (t - 3)) ≤ Real.log 6 + 3 * Real.log t := by
  have h0 : 0 < (t + 1) * (3 * t - 1) * (t - 3) := by
    apply mul_pos (mul_pos _ _) _ <;> linarith
  refine ⟨h0, ?_⟩
  have e1 : (t + 1) * (3 * t - 1) ≤ 6 * t ^ 2 := by nlinarith
  have e2 : (t + 1) * (3 * t - 1) * (t - 3) ≤ 6 * t ^ 3 := by
    have := mul_le_mul e1 (by linarith : t - 3 ≤ t) (by linarith) (by positivity)
    linarith [show 6 * t ^ 2 * t = 6 * t ^ 3 by ring]
  calc Real.log ((t + 1) * (3 * t - 1) * (t - 3)) ≤ Real.log (6 * t ^ 3) := Real.log_le_log h0 e2
    _ = Real.log 6 + 3 * Real.log t := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring

lemma instConjActToConjAct {a ap K C0 B L psImpl : ℝ} (hap : ap = max a 0) (hValueNonneg_144 : 0 ≤ psImpl)
    (hps : psImpl ≤ K + 3 * L) (hbig : C0 + ap * K + B < 3 * (1 - ap) * L)
    (hlowImpl : 3 * L - C0 ≤ a * psImpl + B) : False := by
  have hValuationIdentity_23 : 0 ≤ ap := hap ▸ le_max_right _ _
  have e3Impl : a * psImpl ≤ ap * (K + 3 * L) :=
    calc a * psImpl ≤ ap * psImpl := mul_le_mul_of_nonneg_right (hap ▸ le_max_left _ _) hValueNonneg_144
      _ ≤ ap * (K + 3 * L) := mul_le_mul_of_nonneg_left hps hValuationIdentity_23
  nlinarith


lemma algebraMapEqHahnSeries_5 (q : ℚ) : algebraMap ℚ ℚ⸨X⸩ q = HahnSeries.single 0 q := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, PowerSeries.coe_C, HahnSeries.C_apply]

lemma laurentSeriesEqOne_3 (q : ℚ) :
    LaurentSeries.derivative ℚ (algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1) = 1 := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, algebraMapEqHahnSeries_5]
  simp only [HahnSeries.coeff_add', Pi.add_apply, HahnSeries.coeff_single, HahnSeries.coeff_one]
  rcases lt_trichotomy n 0 with h | h | h
  · have h2 : n + 1 ≠ 1 := by omega
    by_cases h0 : n + 1 = 0
    · simp [h0, h.ne]
    · simp [h0, h2, h.ne]
  · subst h; simp
  · have h1 : n + 1 ≠ 0 := by omega
    have h2 : n + 1 ≠ 1 := by omega
    simp [h1, h2, h.ne']

lemma zNeOrder {z : ℚ⸨X⸩} (h0 : z.coeff 0 ≠ 0) (hn : ∀ n < 0, z.coeff n = 0) :
    z ≠ 0 ∧ z.order = 0 := by
  have hz : z ≠ 0 := fun h => h0 (by rw [h]; rfl)
  refine ⟨hz, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_⟩
  by_contra hlt
  exact hz (HahnSeries.coeff_order_eq_zero.1 (hn _ (lt_of_not_ge hlt)))

lemma algebraMapDistinct_28 {q : ℚ} (hq : q ≠ 0) : algebraMap ℚ ℚ⸨X⸩ q ≠ 0 ∧
    (algebraMap ℚ ℚ⸨X⸩ q).order = 0 ∧ (algebraMap ℚ ℚ⸨X⸩ q).coeff 0 = q := by
  have hc : ∀ n, (algebraMap ℚ ℚ⸨X⸩ q).coeff n = if n = 0 then q else 0 := by
    intro n; rw [algebraMapEqHahnSeries_5, HahnSeries.coeff_single]; convert rfl
  have h := zNeOrder (z := algebraMap ℚ ℚ⸨X⸩ q) (by rw [hc]; simpa using hq)
    (fun n hn => by rw [hc]; simp [hn.ne])
  exact ⟨h.1, h.2, by rw [hc]; simp⟩

lemma algebraMapDistinct_27 {q : ℚ} (hq : q ≠ 0) : algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1 ≠ 0 ∧
    (algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1).order = 0 ∧
    (algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1).coeff 0 = q := by
  have hc : ∀ n, (algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1).coeff n =
      (if n = 0 then q else 0) + if n = 1 then 1 else 0 := by
    intro n
    rw [algebraMapEqHahnSeries_5, HahnSeries.coeff_add', Pi.add_apply, HahnSeries.coeff_single,
      HahnSeries.coeff_single]
    convert rfl
  have h := zNeOrder (z := algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1)
    (by rw [hc]; simpa using hq)
    (fun n hn => by rw [hc]; simp [hn.ne, show n ≠ 1 by omega])
  exact ⟨h.1, h.2, by rw [hc]; simp⟩

lemma mulNeOrder {u v : ℚ⸨X⸩} (hu : u ≠ 0) (hvImpl : v ≠ 0) (hu0 : u.order = 0)
    (hv0Impl : v.order = 0) :
    u * v ≠ 0 ∧ (u * v).order = 0 ∧ (u * v).coeff 0 = u.coeff 0 * v.coeff 0 := by
  have h : u.leadingCoeff * v.leadingCoeff ≠ 0 :=
    mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.2 hu) (HahnSeries.leadingCoeff_ne_zero.2 hvImpl)
  have hc := HahnSeries.coeff_mul_order_add_order u v
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hu0, hv0Impl, add_zero] at hc
  exact ⟨mul_ne_zero hu hvImpl, by rw [HahnSeries.order_mul_of_ne_zero h, hu0, hv0Impl, add_zero], hc⟩

lemma orderDistinct {u v : ℚ⸨X⸩} (hu : u ≠ 0) (hvImpl : v ≠ 0) (hu0 : u.order = 0)
    (hv0Impl : v.order = 0) :
    u / v ≠ 0 ∧ (u / v).order = 0 ∧ (u / v).coeff 0 = u.coeff 0 / v.coeff 0 := by
  have hw : u / v ≠ 0 := div_ne_zero hu hvImpl
  have e : u / v * v = u := div_mul_cancel₀ u hvImpl
  have ho : (u / v).order = 0 := by
    have h : (u / v).leadingCoeff * v.leadingCoeff ≠ 0 :=
      mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.2 hw) (HahnSeries.leadingCoeff_ne_zero.2 hvImpl)
    have := HahnSeries.order_mul_of_ne_zero h
    rw [e, hu0, hv0Impl, add_zero] at this
    exact this.symm
  have hc := (mulNeOrder hw hvImpl ho hv0Impl).2.2
  rw [e] at hc
  have hv1 : v.coeff 0 ≠ 0 := fun h => hvImpl (HahnSeries.coeff_order_eq_zero.1 (by rw [hv0Impl]; exact h))
  refine ⟨hw, ho, ?_⟩
  rw [hc, mul_div_cancel_right₀ _ hv1]

lemma unfoldIdeal_2 {G : ℚ[X]} (h : G.Separable) (r : ℚ) : UnivSupCondition_2 r G := by
  obtain ⟨u, v, huv⟩ := h
  unfold UnivSupCondition_2
  rw [Ideal.mem_span_pair]
  exact ⟨C r * u, C r * v, by rw [mul_assoc, mul_assoc, ← mul_add, huv, mul_one]⟩

lemma aevalInProof_58 (e : IndependentGeneratorDimensionData) (loc : WittVectorCardCondition) {K : Type} [Field K] [Algebra ℚ K] {g : ℕ}
    (j : K →ₐ[ℚ] ℚ⸨X⸩) (hg : AlgebraMapRangeCondition ℚ K g) (hs : ∃ s, (j s).order = 1) (G p : ℚ[X]) (x y : K)
    (a : ℚ) (hAlgebraMapIdentity_12 : j x = algebraMap ℚ _ a + HahnSeries.single 1 1) (hy : y ≠ 0)
    (hyx : y ^ 2 = aeval x G) (hG : IsSmoothIsSaturatedCondition 2 G) (hp : p.natDegree ≤ 1) :
    IsPluriform 1 (regularOff j) (j (aeval x p / y)) := by
  apply loc ℚ K g j hg hs
  intro O hO
  obtain ⟨D0Impl, hD0⟩ := e.leibniz ℚ
  let _ : Algebra K ℚ⸨X⸩ := j.toRingHom.toAlgebra
  have : IsScalarTower ℚ K ℚ⸨X⸩ := ⟨fun r k m => by
    change j (r • k) * m = r • (j k * m)
    rw [GenusImpl.algebraMapIdentity_7, Algebra.smul_def, map_mul, j.commutes, mul_assoc]⟩
  have hj : ∀ z, algebraMap K ℚ⸨X⸩ z = j z := fun z => rfl
  let D : Derivation ℚ K ℚ⸨X⸩ := D0Impl.compAlgebraMap K
  have hD : ∀ f, D f = LaurentSeries.derivative ℚ (j f) := fun f => hD0 (j f)
  have hsep := (e.reverse ℚ ℚ 2 G hG).1
  obtain ⟨a1, ha1Impl, b1Impl, hb1, u, hu, v, hvImpl, -, -, h⟩ := e.orderInProof_17 ℚ K ℚ⸨X⸩ D O 2 G p 1 x y hO
    (by rw [hG.2.2.1]) (by omega) (unfoldIdeal_2 hG.2.1 1) (unfoldIdeal_2 hsep 1) hy hyx
  have h' : j (aeval x p / y) = j a1 * LaurentSeries.derivative ℚ (j u) +
      j b1Impl * LaurentSeries.derivative ℚ (j v) := by
    rw [hD, hD, hD, hAlgebraMapIdentity_12, laurentSeriesEqOne_3, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def] at h
    simpa [hj] using h
  rw [h']
  exact AddSubgroup.add_mem _ (AddSubgroup.subset_closure ⟨a1, ha1Impl, u, hu, rfl⟩)
    (AddSubgroup.subset_closure ⟨b1Impl, hb1, v, hvImpl, rfl⟩)

def derivationInProof_82 {L : Type} [Field L] (d : L →+ L) (hd : ∀ a b, d (a * b) = a * d b + b * d a) :
    Derivation ℤ L L where
  toFun := d
  map_add' := d.map_add
  map_smul' n a := map_zsmul d n a
  map_one_eq_zero' := by
    have h := hd 1 1
    simp only [one_mul, mul_one] at h
    show d 1 = 0
    linear_combination -h
  leibniz' a b := by simp [hd, smul_eq_mul]

lemma valuationBound_95 {R : ℕ} (integerInProof_27 : ∀ (t : ℤ) (L : Type) [Field L] (D : Derivation ℤ L L)
      (O : ValuationSubring L) (x y : L), t % 12 = 1 → y ≠ 0 → y ^ 2 = aeval x (finsuppMembership t) →
        ValuationSubringAlgebraMapCondition_2 O D x y (R * x / y * D x) ∧ (O.valuation t = 1 → ValuationSubringAlgebraMapCondition_2 O D x y (R / y * D x)))
    {L : Type} [Field L] (d : L →+ L) (hd : ∀ a b, d (a * b) = a * d b + b * d a)
    (O : ValuationSubring L)
    (t : ℤ) (x y : L) (ht : t % 12 = 1) (hy : y ≠ 0) (hyx : y ^ 2 = aeval x (finsuppMembership t)) :
    (∃ u ∈ Subfield.closure {x, y}, O.valuation (R * x / y * d x) ≤ O.valuation (d u / u)) ∧
      (O.valuation t = 1 → ∃ u ∈ Subfield.closure {x, y},
        O.valuation (R / y * d x) ≤ O.valuation (d u / u)) :=
  integerInProof_27 t L (derivationInProof_82 d hd) O x y ht hy hyx

lemma aevalIdentity_809 {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L] (j : K →ₐ[ℚ] L) (x : K)
    (P : ℤ[X]) : j (aeval x P) = aeval (j x) P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def]
  refine (Polynomial.hom_eval₂ P (algebraMap ℤ K) j.toRingHom x).trans ?_
  congr 1
  exact RingHom.ext_int _ _

lemma subfieldBound_3 (e : IndependentGeneratorDimensionData) {K : Type} [Field K] [Algebra ℚ K] {g : ℕ} (j : K →ₐ[ℚ] ℚ⸨X⸩)
    (hg : AlgebraMapRangeCondition ℚ K g) (hs : ∃ s, (j s).order = 1) (x y : K) :
    Subfield.closure {j x, j y} ≤ Subfield.closure (regularOff j : Set ℚ⸨X⸩) := by
  have key : ∀ f : K, j f ∈ Subfield.closure (regularOff j : Set ℚ⸨X⸩) := by
    intro f
    obtain ⟨c, hc0, hc, hcf⟩ := (e.cardLeDistBound ℚ K g j hg hs).2.2 f
    have h1 : j c ∈ regularOff j := Algebra.subset_adjoin ⟨c, hc, rfl⟩
    have h2 : j (c * f) ∈ regularOff j := Algebra.subset_adjoin ⟨c * f, hcf, rfl⟩
    have e1 : j f = j (c * f) / j c := by
      rw [map_mul, mul_div_cancel_left₀ _ ((map_ne_zero j).2 hc0)]
    rw [e1]
    exact Subfield.div_mem _ (Subfield.subset_closure h2) (Subfield.subset_closure h1)
  rw [Subfield.closure_le]
  rintro z (rfl | rfl)
  · exact key x
  · exact key y

lemma valuationLeMul (e : IndependentGeneratorDimensionData) {K : Type} [Field K] [Algebra ℚ K] {g : ℕ} (j : K →ₐ[ℚ] ℚ⸨X⸩)
    (hg : AlgebraMapRangeCondition ℚ K g) (hs : ∃ s, (j s).order = 1) (x y : K) (η : ℚ⸨X⸩)
    (v : AbsoluteValue ℚ ℝ)
    (h : ∀ O : ValuationSubring ℚ⸨X⸩, (∀ a, algebraMap ℚ ℚ⸨X⸩ a ∈ O ↔ v a ≤ 1) →
      ∃ u ∈ Subfield.closure {j x, j y},
        O.valuation η ≤ O.valuation (LaurentSeries.derivative ℚ u / u)) :
    IsIntegralForm 1 (regularOff j) η v := by
  intro O hO
  obtain ⟨u, hu, hle⟩ := h O hO
  exact ⟨u, subfieldBound_3 e j hg hs x y hu, by rwa [pow_one]⟩

lemma comapIffValuation_14 {O : ValuationSubring ℚ⸨X⸩} {v : AbsoluteValue ℚ ℝ}
    (hO : ∀ q, algebraMap ℚ ℚ⸨X⸩ q ∈ O ↔ v q ≤ 1) {q : ℚ} (hq : q ≠ 0) (h : v q < 1) :
    O.valuation (algebraMap ℚ ℚ⸨X⸩ q) < 1 := by
  by_contra hc
  rw [not_lt] at hc
  have h1 : O.valuation (algebraMap ℚ ℚ⸨X⸩ q⁻¹) ≤ 1 := by
    rw [map_inv₀, map_inv₀]
    exact inv_le_one_of_one_le₀ hc
  have h2 := (hO q⁻¹).1 ((O.valuation_le_one_iff _).1 h1)
  rw [map_inv₀] at h2
  have hvImpl : 0 < v q := v.pos hq
  have := (inv_le_one₀ hvImpl).1 h2
  linarith

end GcdCondition_3

theorem locLaw_2 : GcdConditionCondition_9 := by
  intro e loc locLaw_3 law two cof n hn a ha b B hF
  obtain ⟨R, hR0Impl, integerInProof_27⟩ := e.orderInProof_7
  obtain ⟨c, t₀, hc0, hENNRealGt⟩ := e.orderInProof_11
  obtain ⟨D0Impl, hD0⟩ := e.leibniz ℚ
  have hg2 : 2 ≤ 2 * n + 1 - n.gcd 4 := by
    have := Nat.gcd_le_left 4 hn
    omega
  set g := 2 * n + 1 - n.gcd 4 with hg
  set ap := max a 0 with hap
  have hMaxLtIdentity : ap < 1 := max_lt ha one_pos
  have hValuationIdentity_23 : 0 ≤ ap := le_max_right _ _
  set K0 : ℝ := Real.log (small g) + Real.log 6 + Real.log n with hK0
  set C0 : ℝ := 5 + Real.log R + Real.log c + Real.log 8 + Real.log n with hC0Impl
  have hLogEqLogPos_7 : 0 < Real.log 13 := Real.log_pos (by norm_num)
  have hden : 0 < 3 * (1 - ap) * Real.log 13 := by
    have : 0 < 1 - ap := by linarith
    positivity
  obtain ⟨j₁, hj₁⟩ := exists_nat_gt ((C0 + ap * K0 + B) / (3 * (1 - ap) * Real.log 13))
  obtain ⟨s, hsj⟩ : ∃ s : ℕ, s = j₁ + t₀ + 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = 13 ^ s := ⟨_, rfl⟩
  have hjtImpl : s < t := by rw [ht]; exact Nat.lt_pow_self (by norm_num)
  have hLeSelfPowIdentity_6 : 13 ≤ t := by rw [ht]; exact Nat.le_self_pow (by omega) 13
  have ht0Impl : t₀ ≤ t := by omega
  have hLogIdentity_19 : Real.log t = s * Real.log 13 := by rw [ht]; push_cast; rw [Real.log_pow]
  have hbig : C0 + ap * K0 + B < 3 * (1 - ap) * Real.log t := by
    rw [div_lt_iff₀ hden] at hj₁
    rw [hLogIdentity_19]
    have : (j₁ : ℝ) ≤ s := by rw [hsj]; push_cast; linarith
    nlinarith
  have hmodImpl : ((t : ℕ) : ℤ) % 12 = 1 := by
    have h := Int.ModEq.pow s (show (13 : ℤ) ≡ 1 [ZMOD 12] by decide)
    rw [one_pow] at h
    rw [ht]; push_cast; exact h
  set a' : ℚ := (3 * (t : ℚ) ^ 2 + 6 * t - 1) / (4 * ((t : ℚ) ^ 2 - 1)) with ha'
  obtain ⟨-, habs, naturalInProof_70, carrierInProof_15⟩ := e.orderInProof_19 t a' hLeSelfPowIdentity_6 rfl
  have hQMembership : (13 : ℚ) ≤ t := by exact_mod_cast hLeSelfPowIdentity_6
  have hSubtypeDistinct : a' ≠ 0 := by
    rw [ha']
    exact div_ne_zero (ne_of_gt (by nlinarith)) (ne_of_gt (by nlinarith))
  have hSubNeAbsZero : a' - 1 ≠ 0 := fun h => by rw [h, abs_zero] at naturalInProof_70; norm_num at naturalInProof_70
  obtain ⟨K, _, _, x, y, j, bbImpl, hyx, ⟨hAlgebraMapIdentity_12, hyo, hyc, hbbImpl⟩, hdegImpl, hgen, hred⟩ :=
    cof n t a' hn hLeSelfPowIdentity_6 rfl
  have hs1 : ∃ s, (j s).order = 1 := ⟨x - algebraMap ℚ K a', by
    rw [map_sub, hAlgebraMapIdentity_12, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hyc
    exact hbbImpl hyc.symm
  have hMapNeZeroDistinct_17 : j y ≠ 0 := (map_ne_zero j).2 hy0
  set G : ℚ[X] := (finsuppMembership (t : ℤ)).map (Int.castRingHom ℚ) with hG
  have evalRingHomInProof_6 : G = finsuppMembership (t : ℚ) := by rw [hG, GcdCondition_3.finsuppMembershipIdentity]; simp
  have filterInProof_55 : IsSmoothIsSaturatedCondition 2 G := by
    rw [evalRingHomInProof_6]
    refine (e.orderInProof_2 ℚ (t : ℚ) (by norm_num)).1 ?_
    have h1 : (0 : ℚ) < t := by linarith
    have h2 : (0 : ℚ) < t + 1 := by linarith
    have h3 : (0 : ℚ) < 3 * t - 1 := by linarith
    have h4 : (0 : ℚ) < t - 3 := by linarith
    exact (mul_pos (mul_pos (mul_pos h1 h2) h3) h4).ne'
  have hPowEqAeval_3 : y ^ 2 = aeval x G := by
    rw [hyx, hG, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
  obtain ⟨hA, hgood⟩ := e.placeDistinct ℚ K g j (by omega) hgen hs1
  have hHahnSeries_8 : (13 : ℤ) ≤ t := by exact_mod_cast hLeSelfPowIdentity_6
  set M : ℤ := ((t : ℤ) + 1) * (3 * t - 1) * (t - 3) with hM
  have hM0Impl : 0 < M := mul_pos (mul_pos (by omega) (by omega)) (by omega)
  have hsm0 : 0 < small g := Nat.factorial_pos _
  have hNonnegativeNeDivNeZero : (n : ℤ) * ((small g : ℤ) * M) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hn.ne') (mul_ne_zero (by exact_mod_cast hsm0.ne') hM0Impl.ne')
  obtain ⟨S, hS, hS0, hSLeMul⟩ := e.heightOneSpectrum_13 ℚ _ hNonnegativeNeDivNeZero
  have hS' : ∀ w ∉ S, GoodReduction g (regularOff j) w.1 := by
    intro w hw
    obtain ⟨hwn, hrestImpl⟩ := GcdCondition_3.applyNonnegCastMulEq w n _ (hS w hw)
    obtain ⟨hsmImpl, hWMemM⟩ := GcdCondition_3.applyNonnegCastMulEq w (small g) M hrestImpl
    have hdivImpl : 78 ∣ small g := by
      unfold small
      refine Nat.dvd_factorial (by norm_num) ?_
      calc 78 ≤ 10 ^ 4 := by norm_num
        _ ≤ (4 * g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    obtain ⟨q, hq⟩ : (78 : ℤ) ∣ (small g : ℤ) := by exact_mod_cast hdivImpl
    have hsmImpl_2 := hsmImpl
    rw [hq] at hsmImpl
    have hDivPosIdentity_4 := (GcdCondition_3.applyNonnegCastMulEq w 78 q hsmImpl).1
    have hGcdConditionIdentity := GcdCondition_3.applyNonnegCastMulEq w 6 13 (by norm_num at hDivPosIdentity_4 ⊢; exact hDivPosIdentity_4)
    have ht1Impl : w (((t : ℕ) : ℤ) : ℚ) = 1 := by
      have h13 := hGcdConditionIdentity.2
      rw [ht]; push_cast; rw [map_pow]; norm_num at h13; rw [h13, one_pow]
    have vAdd_7 : w (6 * (n : ℚ) * ((t : ℚ) * ((t : ℚ) + 1) * (3 * (t : ℚ) - 1) * ((t : ℚ) - 3)))
        = 1 := by
      have e6 : (6 * (n : ℚ) * ((t : ℚ) * ((t : ℚ) + 1) * (3 * (t : ℚ) - 1) * ((t : ℚ) - 3))) =
          ((6 : ℤ) : ℚ) * ((n : ℤ) : ℚ) * ((((t : ℕ) : ℤ) : ℚ) * ((M : ℤ) : ℚ)) := by
        rw [hM]; push_cast; ring
      rw [e6, map_mul, map_mul, map_mul, hGcdConditionIdentity.1, hwn, ht1Impl, hWMemM]; norm_num
    rw [Int.cast_natCast] at hsmImpl_2
    exact hgood w hsmImpl_2 (hred w vAdd_7)
  have hRootInProof_4 := @hF ℚ ℚ _ _ _ _ (Algebra.id ℚ) (by simp) (regularOff j) S hA hS' 1 one_pos
  set sc : ℚ := (t : ℚ) / (c * n) with hscImpl
  have hCoeffEqPosOfNeZero : (0 : ℚ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have hCoeffNeMapZero : (0 : ℚ) < n := by exact_mod_cast hn
  have hScNeZero : sc ≠ 0 := (div_pos (by linarith) (mul_pos hCoeffEqPosOfNeZero hCoeffNeMapZero)).ne'
  set p0 : ℚ[X] := C sc * (X - 1) with hp0
  set θ := j (aeval x (C (R : ℚ)) / y) with hθ
  set θ' := j (aeval x (C (R : ℚ) * X) / y) with hIcoMembership
  set hValuePos_3 := j (aeval x p0 / y) with hValueNonneg_21
  have hArgIdentity_2 : θ = algebraMap ℚ ℚ⸨X⸩ R / j y := by
    rw [hθ, map_div₀, aeval_C, AlgHom.commutes]
  have hAlgebraMapIdentity_214 : θ' = algebraMap ℚ ℚ⸨X⸩ R * j x / j y := by
    rw [hIcoMembership, map_div₀, map_mul, aeval_C, aeval_X, map_mul, AlgHom.commutes]
  have hAlgebraMapIdentity_207 : hValuePos_3 = algebraMap ℚ ℚ⸨X⸩ sc *
      (algebraMap ℚ ℚ⸨X⸩ (a' - 1) + HahnSeries.single 1 1) / j y := by
    rw [hValueNonneg_21, hp0, map_div₀, map_mul, aeval_C, map_sub, aeval_X, map_one, map_mul,
      AlgHom.commutes, map_sub, map_one, hAlgebraMapIdentity_12, (algebraMap ℚ ℚ⸨X⸩).map_sub a' 1,
      (algebraMap ℚ ℚ⸨X⸩).map_one]
    ring
  obtain ⟨hR1, hR2Impl, hR3⟩ := GcdCondition_3.algebraMapDistinct_28 (q := (R : ℚ)) (by exact_mod_cast hR0Impl)
  obtain ⟨hx1, hx2, hx3⟩ := GcdCondition_3.algebraMapDistinct_27 hSubtypeDistinct
  obtain ⟨hz1Impl, hz2, hz3⟩ := GcdCondition_3.algebraMapDistinct_27 hSubNeAbsZero
  obtain ⟨hs1', hs2', hPowEqCeilLtAddOne⟩ := GcdCondition_3.algebraMapDistinct_28 hScNeZero
  have hCoeffIdentity_6 : θ.coeff 0 = R / bbImpl := by
    rw [hArgIdentity_2, (GcdCondition_3.orderDistinct hR1 hMapNeZeroDistinct_17 hR2Impl hyo).2.2, hR3, hyc]
  have hCoeffEqMul : θ'.coeff 0 = R * a' / bbImpl := by
    obtain ⟨m1, prodEqMul, maxLeMaxRightMap⟩ := GcdCondition_3.mulNeOrder hR1 hx1 hR2Impl hx2
    rw [hAlgebraMapIdentity_214, hAlgebraMapIdentity_12, (GcdCondition_3.orderDistinct m1 hMapNeZeroDistinct_17 prodEqMul hyo).2.2, maxLeMaxRightMap, hR3, hx3, hyc]
  have commuteInProof_15 : hValuePos_3.coeff 0 = sc * (a' - 1) / bbImpl := by
    obtain ⟨m1, prodEqMul, maxLeMaxRightMap⟩ := GcdCondition_3.mulNeOrder hs1' hz1Impl hs2' hz2
    rw [hAlgebraMapIdentity_207, (GcdCondition_3.orderDistinct m1 hMapNeZeroDistinct_17 prodEqMul hyo).2.2, maxLeMaxRightMap, hPowEqCeilLtAddOne, hz3, hyc]
  have hCoeffDistinct_11 : hValuePos_3.coeff 0 ≠ 0 := by
    rw [commuteInProof_15]; exact div_ne_zero (mul_ne_zero hScNeZero hSubNeAbsZero) hbbImpl
  have hplImpl : ∀ p : ℚ[X], p.natDegree ≤ 1 → IsPluriform 1 (regularOff j) (j (aeval x p / y)) :=
    fun p hp => GcdCondition_3.aevalInProof_58 e loc j hgen hs1 G p x y a' hAlgebraMapIdentity_12 hy0 hPowEqAeval_3 filterInProof_55 hp
  have hSubalgebraEqBy_31 : ∀ σ : ℚ →+* ℂ, HasUnitMass 1 (regularOff j) hValuePos_3 σ := by
    intro σ
    refine locLaw_3 ℚ K g G p0 x y a' bbImpl j σ hgen ⟨hAlgebraMapIdentity_12, hyo, hyc, hbbImpl⟩ hPowEqAeval_3 ?_
    have hps : p0.map σ = C ((n : ℂ)⁻¹) * (C ((t : ℂ) / c) * (X - 1)) := by
      rw [hp0, hscImpl, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_one, map_div₀, map_mul, map_natCast, map_natCast, map_natCast,
        ← mul_assoc, ← C_mul]
      congr 2
      ring
    have hMvPolynomialEqZero : G.map σ = finsuppMembership (t : ℂ) := by
      rw [evalRingHomInProof_6, GcdCondition_3.finsuppMembershipIdentity, map_natCast]
    rw [hdegImpl, hps, hMvPolynomialEqZero, law.1 _ _ _ (inv_ne_zero (by exact_mod_cast hn.ne'))]
    have h1 : ‖(n : ℂ)⁻¹‖ₑ = (n : ℝ≥0∞)⁻¹ := by
      rw [enorm_inv (by exact_mod_cast hn.ne'), enorm_eq_nnnorm, Complex.nnnorm_natCast,
        ENNReal.coe_natCast]
    have h2 : (n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)
    calc _ = 4 * eNNRealLeMetric (C ((t : ℂ) / c) * (X - 1)) (finsuppMembership (t : ℂ)) *
          ((n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) ^ 2 := by rw [h1]; push_cast; ring
      _ ≤ 1 := by rw [h2, one_pow, mul_one]; exact hENNRealGt t ht0Impl
  let ddImpl : ℚ⸨X⸩ →+ ℚ⸨X⸩ := (LaurentSeries.derivative ℚ).toAddMonoidHom
  have hdd : ∀ u v : ℚ⸨X⸩, ddImpl (u * v) = u * ddImpl v + v * ddImpl u := by
    intro u v
    have := D0Impl.leibniz u v
    rw [hD0, hD0, hD0, smul_eq_mul, smul_eq_mul] at this
    exact this
  have hGcdConditionIdentity_2 : ddImpl (j x) = 1 := by rw [hAlgebraMapIdentity_12]; exact GcdCondition_3.laurentSeriesEqOne_3 a'
  have hint : ∀ v : FinitePlace ℚ, (v a' < 1 → IsIntegralForm 1 (regularOff j) θ v.1) ∧
      IsIntegralForm 1 (regularOff j) θ' v.1 := by
    intro v
    refine ⟨fun hvImpl => GcdCondition_3.valuationLeMul e j hgen hs1 x y θ v.1 fun O hO => ?_,
      GcdCondition_3.valuationLeMul e j hgen hs1 x y θ' v.1 fun O hO => ?_⟩
    · have hl := (GcdCondition_3.valuationBound_95 integerInProof_27 ddImpl hdd O (t : ℤ) (j x) (j y) hmodImpl hMapNeZeroDistinct_17
        (by rw [← map_pow, hyx, GcdCondition_3.aevalIdentity_809])).2
        (GcdCondition_3.depIdentity_7 O t hLeSelfPowIdentity_6 a' rfl (GcdCondition_3.comapIffValuation_14 hO hSubtypeDistinct hvImpl))
      rw [hGcdConditionIdentity_2, mul_one] at hl
      rw [hArgIdentity_2, map_natCast]
      exact hl
    · have hl := (GcdCondition_3.valuationBound_95 integerInProof_27 ddImpl hdd O (t : ℤ) (j x) (j y) hmodImpl hMapNeZeroDistinct_17
        (by rw [← map_pow, hyx, GcdCondition_3.aevalIdentity_809])).1
      rw [hGcdConditionIdentity_2, mul_one] at hl
      rw [hAlgebraMapIdentity_214, map_natCast]
      exact hl
  have hb := two ℚ (regularOff j) (fun _ => hValuePos_3) θ θ' bbImpl a' R _ hbbImpl hR0Impl
    (fun v => ⟨hplImpl p0 (by rw [hp0]; compute_degree!), hCoeffDistinct_11, fun σ _ => hSubalgebraEqBy_31 σ⟩)
    (hplImpl _ (by compute_degree!)) (hplImpl _ (by compute_degree!)) hCoeffIdentity_6 hCoeffEqMul hint hRootInProof_4
  have polynomialCondition_13 : hValuePos_3.coeff 0 * bbImpl = sc * (a' - 1) := by rw [commuteInProof_15, div_mul_cancel₀ _ hbbImpl]
  simp only [polynomialCondition_13, Nat.cast_one, one_mul, Module.finrank_self, Rat.numberField_discr,
    Int.cast_one, abs_one, Real.log_one, mul_zero, add_zero, Fintype.sum_unique,
    GcdCondition_3.multEqOne, Rat.infinitePlace_apply] at hb
  have hc : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have normAddLe : (13 : ℝ) ≤ t := by exact_mod_cast hLeSelfPowIdentity_6
  have hMulEqMulNonneg_27 : (0 : ℝ) < t := by linarith only [normAddLe]
  have hLogEqPosLogEqZeroIff : log⁺ ((|a'| : ℚ) : ℝ) = 0 := (Real.posLog_eq_zero_iff _).2 (by
    rw [Rat.cast_abs, abs_abs]; exact_mod_cast habs)
  have hlg : Real.log t - (Real.log 8 + Real.log c + Real.log n) ≤
      Real.log ((|sc * (a' - 1)| : ℚ) : ℝ) := by
    have h8Impl : ((1 / 8 : ℚ) : ℝ) ≤ ((|a' - 1| : ℚ) : ℝ) := Rat.cast_le.2 naturalInProof_70
    have hx : (t : ℝ) / (8 * c * n) ≤ ((|sc * (a' - 1)| : ℚ) : ℝ) := by
      rw [show (|sc * (a' - 1)| : ℚ) = sc * |a' - 1| by
        rw [abs_mul, abs_of_pos (by rw [hscImpl]; positivity : (0 : ℚ) < sc)]]
      push_cast at h8Impl ⊢
      rw [hscImpl]
      push_cast
      calc (t : ℝ) / (8 * c * n) = t / (c * n) * (1 / 8) := by field_simp
        _ ≤ t / (c * n) * |(a' : ℝ) - 1| := by gcongr
    have := Real.log_le_log (by positivity) hx
    rwa [Real.log_div hMulEqMulNonneg_27.ne' (by positivity), Real.log_mul (by positivity) hnR.ne',
      Real.log_mul (by norm_num) hc.ne'] at this
  have hSMemR : (0 : ℝ) < small g := by exact_mod_cast hsm0
  obtain ⟨hGcdConditionLogPos, hMulEqMulLeOfLeOneRight⟩ := GcdCondition_3.logPos_23 normAddLe
  have hnn : (((n : ℤ) * ((small g : ℤ) * M) : ℤ) : ℝ) =
      (n : ℝ) * ((small g : ℝ) * (((t : ℝ) + 1) * (3 * t - 1) * (t - 3))) := by
    rw [hM]; push_cast; ring
  have hps : primeSum (S : Set (FinitePlace ℚ)) ≤ K0 + 3 * Real.log t := by
    have h := hSLeMul
    rw [Module.finrank_self, Nat.cast_one, one_mul, hnn,
      abs_of_pos (mul_pos hnR (mul_pos hSMemR hGcdConditionLogPos)), Real.log_mul hnR.ne' (mul_pos hSMemR hGcdConditionLogPos).ne',
      Real.log_mul hSMemR.ne' hGcdConditionLogPos.ne'] at h
    rw [hK0]; linarith only [h, hMulEqMulLeOfLeOneRight]
  rw [hLogEqPosLogEqZeroIff, sub_zero] at hb
  exact GcdCondition_3.instConjActToConjAct hap hS0 hps hbig
    (by linarith only [hb, carrierInProof_15, hlg, hC0Impl])

end Arithmetic.MilnorWood.SharpnessExamples
