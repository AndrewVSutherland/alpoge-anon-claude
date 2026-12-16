import P.PointedCurveHeights.SharpnessExamples.HeightBelow

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

namespace revIdealMembership_2

def nonnegativeInProof (t : ℤ) : ℤ := 6 * t * (t + 1) * (3 * t - 1) * (t - 3)

theorem finsuppMembershipIdentity {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') (t : Λ) :
    (finsuppMembership t).map f = finsuppMembership (f t) := by
  simp [finsuppMembership, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow]

theorem finsuppMembershipBound {Λ : Type} [CommRing Λ] (t : Λ) : (finsuppMembership t).natDegree ≤ 6 := by
  unfold finsuppMembership
  compute_degree

theorem unfoldIdeal {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') {R : Λ} {G : Λ[X]}
    (h : UnivSupCondition_2 R G) : UnivSupCondition_2 (f R) (G.map f) := by
  unfold UnivSupCondition_2 at *
  have := Ideal.mem_map_of_mem (Polynomial.mapRingHom f) h
  rw [Ideal.map_span, Set.image_pair] at this
  simpa [Polynomial.derivative_map] using this

theorem unfoldPowAdd {Λ : Type} [CommRing Λ] {N : Λ} {G : Λ[X]} {a : ℕ} (h : UnivSupCondition_2 (N ^ a) G)
    (b : ℕ) : UnivSupCondition_2 (N ^ (a + b)) G := by
  unfold UnivSupCondition_2 at *
  rw [pow_add, C_mul]
  exact Ideal.mul_mem_right _ _ h

theorem existsNonnegativeFinsuppMembership (rev : ReflectSeparableCondition) (idealMembership : IsAlgClosedSubringCondition) (reflectMap_2 : FinsuppMembershipDerivativeCondition) :
    ∃ e : ℕ, ∀ t : ℤ, UnivSupCondition_2 (nonnegativeInProof t ^ e) (finsuppMembership t) ∧ UnivSupCondition_2 (nonnegativeInProof t ^ e) (reflect 6 (finsuppMembership t)) := by
  set N : ℤ[X] := 6 * X * (X + 1) * (3 * X - 1) * (X - 3) with hN
  have hgood : ∀ (κ : Type) [Field κ] (ρ : ℤ[X] →+* κ), ρ N ≠ 0 →
      IsSmoothIsSaturatedCondition 2 ((finsuppMembership (X : ℤ[X])).map ρ) := by
    intro κ _ ρ hρ
    rw [finsuppMembershipIdentity]
    have hWideBound : ρ N = 6 * (ρ X * (ρ X + 1) * (3 * ρ X - 1) * (ρ X - 3)) := by
      simp only [hN, map_mul, map_add, map_sub, map_ofNat, map_one]
      ring
    rw [hWideBound] at hρ
    exact (reflectMap_2 κ (ρ X) (left_ne_zero_of_mul hρ)).1 (right_ne_zero_of_mul hρ)
  obtain ⟨e₁, h₁⟩ := idealMembership ℤ[X] (finsuppMembership X) N fun κ _ ρ h => (hgood κ ρ h).2.1
  obtain ⟨e₂, h₂⟩ := idealMembership ℤ[X] (reflect 6 (finsuppMembership X)) N fun κ _ ρ h => by
    rw [← reflect_map]
    exact (rev κ κ 2 _ (hgood κ ρ h)).1
  refine ⟨e₁ + e₂, fun t => ?_⟩
  have hφ : Polynomial.evalRingHom t N = nonnegativeInProof t := by simp [hN, nonnegativeInProof]
  have hf : (finsuppMembership (X : ℤ[X])).map (Polynomial.evalRingHom t) = finsuppMembership t := by
    rw [finsuppMembershipIdentity]; simp
  constructor
  · have := unfoldIdeal (Polynomial.evalRingHom t) (unfoldPowAdd h₁ e₂)
    rwa [map_pow, hφ, hf] at this
  · have := unfoldIdeal (Polynomial.evalRingHom t) (add_comm e₂ e₁ ▸ unfoldPowAdd h₂ e₁)
    rwa [map_pow, hφ, ← reflect_map, hf] at this

section valuation
variable {L : Type} [Field L] (O : ValuationSubring L)

theorem valuationLeOne_62 (m : ℤ) : O.valuation (m : L) ≤ 1 :=
  (O.valuation_le_one_iff _).2 (intCast_mem O m)

theorem reflectMap {D : Derivation ℤ L L} {x y η η' : L} (h : ValuationSubringAlgebraMapCondition_2 O D x y η')
    (hle : O.valuation η ≤ O.valuation η') : ValuationSubringAlgebraMapCondition_2 O D x y η := by
  obtain ⟨u, hu, h⟩ := h
  exact ⟨u, hu, hle.trans h⟩

theorem mapMulMulLeOfLeOneLeft {D : Derivation ℤ L L} {x y η c : L} (hc : c ∈ O) (h : ValuationSubringAlgebraMapCondition_2 O D x y η) :
    ValuationSubringAlgebraMapCondition_2 O D x y (c * η) := by
  refine reflectMap O h ?_
  rw [map_mul]
  exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hc)

theorem valuationBound_101 (D : Derivation ℤ L L) {a u : L} (ha : a ∈ O) (hu : u ∈ O) :
    O.valuation (a * D u) ≤ O.valuation (D u / u) := by
  by_cases h0 : u = 0
  · simp [h0]
  · have : a * D u = (a * u) * (D u / u) := by field_simp
    rw [this, map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (mul_mem ha hu))

theorem leTotalValuation (D : Derivation ℤ L L) {x y η a b u v : L} (ha : a ∈ O) (hb : b ∈ O)
    (hu : u ∈ O) (hvImpl : v ∈ O) (huc : u ∈ Subfield.closure {x, y})
    (hvc : v ∈ Subfield.closure {x, y}) (h : η = a * D u + b * D v) : ValuationSubringAlgebraMapCondition_2 O D x y η := by
  rcases le_total (O.valuation (D u / u)) (O.valuation (D v / v)) with h1 | h1
  · refine ⟨v, hvc, ?_⟩
    rw [h]
    exact (Valuation.map_add _ _ _).trans
      (max_le ((valuationBound_101 O D ha hu).trans h1) (valuationBound_101 O D hb hvImpl))
  · refine ⟨u, huc, ?_⟩
    rw [h]
    exact (Valuation.map_add _ _ _).trans
      (max_le (valuationBound_101 O D ha hu) ((valuationBound_101 O D hb hvImpl).trans h1))

theorem valuationEqOne_125 (h6Impl : O.valuation (6 : L) < 1) (m : ℤ) {s : L} (hs : O.valuation s = 1) :
    O.valuation (6 * (m : L) + s) = 1 := by
  rw [Valuation.map_add_eq_of_lt_right _ ?_, hs]
  rw [hs, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (valuationLeOne_62 O m)) h6Impl

theorem valuationIdentity_153 (h6Impl : O.valuation (6 : L) < 1) (t : ℤ) (ht : t % 12 = 1) (e : ℕ) (w : L) :
    O.valuation (((48 ^ e : ℕ) : L) * w) = O.valuation (algebraMap ℤ L (nonnegativeInProof t ^ e) * w) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = 12 * k + 1 := ⟨t / 12, by omega⟩
  have hfac : nonnegativeInProof (12 * k + 1) =
      48 * ((6 * (2 * k) + 1) * (6 * k + 1) * (6 * (3 * k) + 1) * (6 * k + -1)) := by
    unfold nonnegativeInProof; ring
  have honeImpl : O.valuation (1 : L) = 1 := map_one _
  have hValuationIdentity_100 : O.valuation (-1 : L) = 1 := by rw [Valuation.map_neg, map_one]
  rw [algebraMap_int_eq, eq_intCast, hfac]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
    Nat.cast_pow, Nat.cast_ofNat, map_mul, map_pow]
  rw [show (6 : L) * (2 * (k : L)) = 6 * ((2 * k : ℤ) : L) by push_cast; ring,
    show (6 : L) * (3 * (k : L)) = 6 * ((3 * k : ℤ) : L) by push_cast; ring,
    valuationEqOne_125 O h6Impl _ honeImpl, valuationEqOne_125 O h6Impl _ honeImpl, valuationEqOne_125 O h6Impl _ honeImpl,
    valuationEqOne_125 O h6Impl _ hValuationIdentity_100]
  simp

end valuation

section residue
variable {L : Type} [Field L] (O : ValuationSubring L)

theorem valuationIffIsLocalRing_2 (w : O) : O.valuation (w : L) = 1 ↔ IsLocalRing.residue O w ≠ 0 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit, O.valuation_eq_one_iff]

theorem valuationIffIsLocalRing (w : O) : O.valuation (w : L) < 1 ↔ IsLocalRing.residue O w = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff]

theorem valuationIffIsLocalRing_5 (m : ℤ) :
    O.valuation (m : L) = 1 ↔ (m : IsLocalRing.ResidueField O) ≠ 0 := by
  have := valuationIffIsLocalRing_2 O (m : O)
  simpa using this

theorem valuationIffIsLocalRing_6 (m : ℤ) :
    O.valuation (m : L) < 1 ↔ (m : IsLocalRing.ResidueField O) = 0 := by
  have := valuationIffIsLocalRing O (m : O)
  simpa using this

theorem valuationIffCastRingHom (P : ℤ[X]) (w : O) :
    O.valuation (aeval (w : L) P) = 1 ↔
      (P.map (Int.castRingHom (IsLocalRing.ResidueField O))).eval
        (IsLocalRing.residue O w) ≠ 0 := by
  have h1 : aeval (w : L) P = ((aeval w P : O) : L) := by
    have := Polynomial.aeval_algebraMap_apply L w P
    exact this
  have h2 : IsLocalRing.residue O (aeval w P) =
      (P.map (Int.castRingHom _)).eval (IsLocalRing.residue O w) := by
    rw [aeval_def, Polynomial.hom_eval₂, eval_map]
    congr 1
  rw [h1, valuationIffIsLocalRing_2, h2]

end residue

theorem aevalInProof_66 (res : DerivationValuationSubringCondition) {L : Type} [Field L] (D : Derivation ℤ L L)
    (O : ValuationSubring L) (e : ℕ) (t : ℤ) (x y : L) (ht : t % 12 = 1) (hy : y ≠ 0)
    (hxy : y ^ 2 = aeval x (finsuppMembership t))
    (hk : UnivSupCondition_2 (nonnegativeInProof t ^ e) (finsuppMembership t) ∧ UnivSupCondition_2 (nonnegativeInProof t ^ e) (reflect 6 (finsuppMembership t)))
    (h6Impl : O.valuation (6 : L) < 1) (p : ℤ[X]) (hp : p.natDegree + 1 ≤ 2) :
    ValuationSubringAlgebraMapCondition_2 O D x y (((48 ^ e : ℕ) : L) * (aeval x p / y * D x)) := by
  obtain ⟨a, ha, b, hb, u, hu, v, hvImpl, huc, hvc, heq⟩ :=
    res ℤ L L D O 2 (finsuppMembership t) p (nonnegativeInProof t ^ e) x y (fun c => by simp [intCast_mem])
      (finsuppMembershipBound t) hp hk.1 hk.2 hy hxy
  have differentiableOnEqExp : ValuationSubringAlgebraMapCondition_2 O D x y (algebraMap ℤ L (nonnegativeInProof t ^ e) * (aeval x p / y * D x)) := by
    refine leTotalValuation O D ha hb hu hvImpl huc hvc ?_
    rw [← smul_eq_mul a, ← smul_eq_mul b, ← heq, smul_eq_mul]
    ring
  exact reflectMap O differentiableOnEqExp (valuationIdentity_153 O h6Impl t ht e _).le

theorem valuationInProof_75 (measureTor : SpecAlgebraicClosureCarrier) (reflectMap_2 : FinsuppMembershipDerivativeCondition) (spanBoundLeK : IsCompactIndLinearIndependentYData) {L : Type} [Field L]
    (D : Derivation ℤ L L) (O : ValuationSubring L) (t : ℤ) (x y : L) (hy : y ≠ 0)
    (hxy : y ^ 2 = aeval x (finsuppMembership t)) (h6Impl : O.valuation (6 : L) = 1) {c : L} (hc : c ∈ O) :
    ValuationSubringAlgebraMapCondition_2 O D x y (c * x / y * D x) ∧
      (O.valuation (t : L) = 1 → ValuationSubringAlgebraMapCondition_2 O D x y (c / y * D x)) := by
  have h2 : O.valuation (2 : L) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)) ?_
    calc (1 : _) = O.valuation (6 : L) := h6Impl.symm
      _ = O.valuation (2 : L) * O.valuation (3 : L) := by rw [← map_mul]; norm_num
      _ ≤ O.valuation (2 : L) :=
        mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (ofNat_mem O 3))
  have hIsLocalRingDistinct_2 : (6 : IsLocalRing.ResidueField O) ≠ 0 := by
    have := (valuationIffIsLocalRing_5 O 6).1 (by exact_mod_cast h6Impl)
    exact_mod_cast this
  have hfam : finsuppMembership (t : IsLocalRing.ResidueField O) =
      (finsuppMembership t).map (Int.castRingHom (IsLocalRing.ResidueField O)) := by
    rw [finsuppMembershipIdentity]; simp
  obtain ⟨-, hroots, hinf⟩ := reflectMap_2 _ (t : IsLocalRing.ResidueField O) hIsLocalRingDistinct_2
  by_cases hx : x ∈ O
  · by_cases hallImpl : ∀ i ≤ 2, (derivative^[i] (finsuppMembership (t : IsLocalRing.ResidueField O))).eval
        (IsLocalRing.residue O ⟨x, hx⟩) = 0
    · obtain ⟨ht0Impl, hx0⟩ := hroots _ hallImpl
      have htv : O.valuation (t : L) < 1 := (valuationIffIsLocalRing_6 O t).2 ht0Impl
      have hxv : O.valuation x < 1 := (valuationIffIsLocalRing O ⟨x, hx⟩).2 hx0
      have hcusp := spanBoundLeK L D O t x y hy hxy h6Impl htv hxv
      refine ⟨?_, fun h => absurd h htv.ne⟩
      rw [show c * x / y * D x = c * (x / y * D x) by ring]
      exact mapMulMulLeOfLeOneLeft O hc hcusp
    · push Not at hallImpl
      obtain ⟨i, hi, hNeInProof⟩ := hallImpl
      have hunit : O.valuation (aeval x (derivative^[i] (finsuppMembership t))) = 1 := by
        rw [show x = ((⟨x, hx⟩ : O) : L) from rfl, valuationIffCastRingHom,
          ← iterate_derivative_map, ← hfam]
        exact hNeInProof
      have elimNode := measureTor L D O (finsuppMembership t) x y hx hy hxy h2 ⟨i, hi, hunit⟩
      refine ⟨?_, fun _ => ?_⟩
      · rw [show c * x / y * D x = (c * x) * (1 / y * D x) by ring]
        exact mapMulMulLeOfLeOneLeft O (mul_mem hc hx) elimNode
      · rw [show c / y * D x = c * (1 / y * D x) by ring]
        exact mapMulMulLeOfLeOneLeft O hc elimNode
  · have hx0 : x ≠ 0 := fun h => hx (h ▸ zero_mem O)
    have hZImpl : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
    have hCons : O.valuation x⁻¹ < 1 := by
      refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hZImpl) fun h => hx ?_
      rw [← O.valuation_le_one_iff, ← inv_inv x, map_inv₀, h, inv_one]
    have hZ0 : IsLocalRing.residue O ⟨x⁻¹, hZImpl⟩ = 0 := (valuationIffIsLocalRing O ⟨x⁻¹, hZImpl⟩).1 hCons
    have hY : (y / x ^ 3) ^ 2 = aeval x⁻¹ (reflect 6 (finsuppMembership t)) := by
      let := invertibleOfNonzero hx0
      have := eval₂_reflect_mul_pow (algebraMap ℤ L) x 6 (finsuppMembership t) (finsuppMembershipBound t)
      rw [invOf_eq_inv, ← aeval_def, ← aeval_def, ← hxy] at this
      rw [div_pow, ← this, ← pow_mul]
      exact mul_div_cancel_right₀ _ (pow_ne_zero _ hx0)
    obtain ⟨i, hi, hNeInProof⟩ := hinf
    have hunit : O.valuation (aeval x⁻¹ (derivative^[i] (reflect 6 (finsuppMembership t)))) = 1 := by
      rw [show x⁻¹ = ((⟨x⁻¹, hZImpl⟩ : O) : L) from rfl, valuationIffCastRingHom, hZ0,
        ← iterate_derivative_map, ← reflect_map, ← hfam]
      exact hNeInProof
    have hYne : y / x ^ 3 ≠ 0 := div_ne_zero hy (pow_ne_zero _ hx0)
    obtain ⟨u, hu, hle⟩ :=
      measureTor L D O (reflect 6 (finsuppMembership t)) x⁻¹ (y / x ^ 3) hZImpl hYne hY h2 ⟨i, hi, hunit⟩
    have hclImpl : Subfield.closure {x⁻¹, y / x ^ 3} ≤ Subfield.closure {x, y} := by
      rw [Subfield.closure_le]
      rintro z (rfl | rfl)
      · exact inv_mem (Subfield.subset_closure (by simp))
      · exact div_mem (Subfield.subset_closure (by simp))
          (pow_mem (Subfield.subset_closure (by simp)) _)
    have hform : 1 / (y / x ^ 3) * D x⁻¹ = -(x / y * D x) := by
      rw [Derivation.leibniz_inv, smul_eq_mul]
      field_simp
    have differentiableOnEqExp : ValuationSubringAlgebraMapCondition_2 O D x y (x / y * D x) :=
      ⟨u, hclImpl hu, by rw [← Valuation.map_neg, ← hform]; exact hle⟩
    refine ⟨?_, fun _ => ?_⟩
    · rw [show c * x / y * D x = c * (x / y * D x) by ring]
      exact mapMulMulLeOfLeOneLeft O hc differentiableOnEqExp
    · rw [show c / y * D x = (c * x⁻¹) * (x / y * D x) by field_simp]
      exact mapMulMulLeOfLeOneLeft O (mul_mem hc hZImpl) differentiableOnEqExp

end revIdealMembership_2

theorem revIdealMembership_2 : HeightBelowElimConditionCondition_3 := by
  intro rev idealMembership res measureTor reflectMap_2 spanBoundLeK
  obtain ⟨e, hk⟩ := revIdealMembership_2.existsNonnegativeFinsuppMembership rev idealMembership reflectMap_2
  refine ⟨48 ^ e, by positivity, fun t L _ D O x y ht hy hxy => ?_⟩
  have hR : ((48 ^ e : ℕ) : L) ∈ O := natCast_mem O _
  by_cases h6Impl : O.valuation (6 : L) < 1
  · refine ⟨?_, fun _ => ?_⟩
    · have := revIdealMembership_2.aevalInProof_66 res D O e t x y ht hy hxy (hk t) h6Impl X (by simp)
      rw [aeval_X] at this
      rw [show ((48 ^ e : ℕ) : L) * x / y * D x = ((48 ^ e : ℕ) : L) * (x / y * D x) by ring]
      exact this
    · have := revIdealMembership_2.aevalInProof_66 res D O e t x y ht hy hxy (hk t) h6Impl 1 (by simp)
      rw [map_one] at this
      rw [show ((48 ^ e : ℕ) : L) / y * D x = ((48 ^ e : ℕ) : L) * (1 / y * D x) by ring]
      exact this
  · have hMulLeOne_2 : O.valuation (6 : L) = 1 :=
      le_antisymm ((O.valuation_le_one_iff _).2 (ofNat_mem O 6)) (not_lt.1 h6Impl)
    exact revIdealMembership_2.valuationInProof_75 measureTor reflectMap_2 spanBoundLeK D O t x y hy hxy hMulLeOne_2 hR

end Arithmetic.MilnorWood.SharpnessExamples
