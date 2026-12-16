module
public import P.FaltingsHeightBounds.GaussValuationExtensions.FiniteDimensionalFiniteOfFinrank
public import P.FaltingsHeightBounds.GaussValuationExtensions.HformPrime
public import P.FaltingsHeightBounds.GaussValuationExtensions.PlaceAlgebraMap
public import P.FaltingsHeightBounds.GaussValuationResidues.PrimeOneLt

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
namespace Lift
open Module Polynomial IntermediateField
open scoped NNReal ENNReal

theorem submoduleLeOne {K : Type} [Field K] (w : Valuation K ℝ≥0) (n : ℕ) : w n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (w.map_add _ _).trans (max_le ih (by rw [map_one]))

theorem haveIFiniteDimensional_4 {E F : Type} [Field E] [Field F] [Algebra E F] {v : Valuation F ℝ≥0} {y : F}
    {P : E[X]} (hP : P.Monic) (hdegImpl : P.natDegree = finrank E F) (hpos : 0 < finrank E F) (hy : E⟮y⟯ = ⊤)
    (oneLeExpExp : aeval y P = 0) (hcoImpl : ∀ i, v (algebraMap E F (P.coeff i)) ≤ 1)
    (hderImpl : v (aeval y (derivative P)) = 1) : IsIntegralAlgebraMapCondition E v y := by
  haveI : FiniteDimensional E F := Module.finite_of_finrank_pos hpos
  have hint : IsIntegral E y := .of_finite E y
  have hminImpl : P = minpoly E y := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hP (minpoly.dvd E y oneLeExpExp) ?_
    rw [hdegImpl, ← IntermediateField.adjoin.finrank hint, hy, IntermediateField.finrank_top']
  subst hminImpl
  exact ⟨hint, hy, hcoImpl, hderImpl⟩

theorem algebraMapIdentity_611 {E F : Type} [Field E] [Field F] [Algebra AlgebraicClosureCarrier E] [Algebra AlgebraicClosureCarrier F] [Algebra E F]
    [IsScalarTower AlgebraicClosureCarrier E F] {s : FieldPointAbsoluteValueStrictData} {u : Valuation E ℝ≥0} (hu : ArithmeticCondition_4 s u) {w : Valuation F ℝ≥0}
    (hw : w.comap (algebraMap E F) = u) (c : AlgebraicClosureCarrier) : w (algebraMap AlgebraicClosureCarrier F c) = s.v c := by
  rw [IsScalarTower.algebraMap_apply AlgebraicClosureCarrier E F, ← hu.const, ← hw, Valuation.comap_apply]

theorem algebraMapIdentity_471 {E F : Type} [Field E] [Field F] [Algebra E F] {u : Valuation E ℝ≥0}
    {w : Valuation F ℝ≥0} (hw : w.comap (algebraMap E F) = u) (e : E) : w (algebraMap E F e) = u e := by
  rw [← hw, Valuation.comap_apply]

theorem unfoldNegSmulEq {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ} (φ : F) (x : Fin g → F) :
    natDegreeIdentity L (-φ) x = -natDegreeIdentity L φ x := by
  simp [natDegreeIdentity, neg_smul]

theorem algebraMapIdentity_11 (hM : CharZeroAlgebraMapCondition) {E F : Type} [Field E] [Field F] [Algebra AlgebraicClosureCarrier E] [Algebra AlgebraicClosureCarrier F] [Algebra E F]
    [IsScalarTower AlgebraicClosureCarrier E F] {g : ℕ} {φ ψ : E} {x T : Fin g → E} (h : natDegreeIdentity AlgebraicClosureCarrier φ x = natDegreeIdentity AlgebraicClosureCarrier ψ T) :
    natDegreeIdentity AlgebraicClosureCarrier (algebraMap E F φ) (algebraMap E F ∘ x) = natDegreeIdentity AlgebraicClosureCarrier (algebraMap E F ψ) (algebraMap E F ∘ T) := by
  have hc : (algebraMap E F).comp (algebraMap AlgebraicClosureCarrier E) = (algebraMap AlgebraicClosureCarrier F).comp (RingHom.id AlgebraicClosureCarrier) :=
    RingHom.ext fun c => (IsScalarTower.algebraMap_apply AlgebraicClosureCarrier E F c).symm
  have h0 : ∑ j, natDegreeIdentity AlgebraicClosureCarrier (![φ, -ψ] j) (![x, T] j) = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [unfoldNegSmulEq, h, add_neg_cancel]
  have h1 := (hM AlgebraicClosureCarrier E AlgebraicClosureCarrier F (RingHom.id AlgebraicClosureCarrier) (algebraMap E F) g 2 ![φ, -ψ] ![x, T] hc).1 h0
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg] at h1
  rw [unfoldNegSmulEq, add_neg_eq_zero] at h1
  exact h1

theorem existsValuationAlgebraMap_2 (hM : CharZeroAlgebraMapCondition) (hV : IsAlgebraicValuationCondition_3) (hP : ValuationComapCondition_3) (hF : ValuationComapCondition_2) {E F : Type}
    [Field E] [Field F] [Algebra AlgebraicClosureCarrier E] [Algebra AlgebraicClosureCarrier F] [Algebra E F] [IsScalarTower AlgebraicClosureCarrier E F]
    [FiniteDimensional E F] {s : FieldPointAbsoluteValueStrictData} {v' : Valuation E ℝ≥0} {g : ℕ} {T x : Fin g → E} {φ ψ : E} {y : F}
    (hv' : ArithmeticCondition_4 s v') (hT : OrthonormalCondition v' T) (hω : natDegreeIdentity AlgebraicClosureCarrier φ x = natDegreeIdentity AlgebraicClosureCarrier ψ T)
    (hy : ∀ v : Valuation F ℝ≥0, v.comap (algebraMap E F) = v' → IsIntegralAlgebraMapCondition E v y) :
    ∃ v : Valuation F ℝ≥0, ArithmeticConditionCondition s v (natDegreeIdentity AlgebraicClosureCarrier (algebraMap E F φ) (algebraMap E F ∘ x)) (v' ψ) := by
  obtain ⟨v, hvImpl⟩ := hV E F v'
  have hc : v.comap (algebraMap E F) = v' := Valuation.ext hvImpl
  have he := hy v hc
  have hplImpl := (hP E F s v y (hc ▸ hv') he).1
  have hfr := hF.1 E F s v y g T (hc ▸ hv') he (hc ▸ hT)
  exact ⟨v, hplImpl, algebraMap E F ∘ T, algebraMap E F ψ, hfr, algebraMapIdentity_11 hM hω, hvImpl ψ⟩

theorem kNeAlgebraMap {E : Type} [Field E] [Algebra AlgebraicClosureCarrier E] {s : FieldPointAbsoluteValueStrictData} {v : Valuation E ℝ≥0}
    (hvImpl : ArithmeticCondition_4 s v) {f : E} (hf : f ≠ 0) {n : ℕ} (hn : 0 < n) :
    ∃ k : AlgebraicClosureCarrier, k ≠ 0 ∧ v (f * (algebraMap AlgebraicClosureCarrier E k ^ n)⁻¹) = 1 := by
  obtain ⟨K, π, hS, -, hπ, -, hvalImpl⟩ := hvImpl.level {f}
  obtain ⟨m, hm⟩ := hvalImpl f (hS (Finset.mem_coe.2 (Finset.mem_singleton_self f))) hf
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (π ^ m) hn
  have hk0Impl : k ≠ 0 := by
    rintro rfl
    exact zpow_ne_zero m hπ (by rw [← hk]; exact zero_pow hn.ne')
  refine ⟨k, hk0Impl, ?_⟩
  rw [map_mul, map_inv₀, map_pow, hvImpl.const, ← map_pow, hk, map_zpow₀, hm,
    mul_inv_cancel₀ (zpow_ne_zero _ ((Valuation.ne_zero_iff _).2 hπ))]

theorem algebraMapIdentity_391 {E F : Type} [Field E] [Field F] [Algebra E F] {σ : F ≃ₐ[E] F} {z c : F} {a : E}
    (ha : a ≠ 0) (hσ : σ z = c * z) (hz : E⟮z⟯ = ⊤) :
    σ (z * algebraMap E F a) = c * (z * algebraMap E F a) ∧ E⟮z * algebraMap E F a⟯ = ⊤ := by
  refine ⟨by rw [map_mul, AlgEquiv.commutes, hσ, mul_assoc], ?_⟩
  rw [eq_top_iff, ← hz, adjoin_simple_le_iff]
  have h1 : z * algebraMap E F a * algebraMap E F a⁻¹ = z := by
    rw [mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, mul_one]
  have h2 := mul_mem (mem_adjoin_simple_self E (z * algebraMap E F a))
    (IntermediateField.algebraMap_mem E⟮z * algebraMap E F a⟯ a⁻¹)
  rwa [h1] at h2

theorem cNePow_5 (hC : PrimeIsPrimitiveRootCondition) (s : FieldPointAbsoluteValueStrictData) {r : ℝ≥0} (hr : r < 1) (g : ℕ) :
    ∃ c : AlgebraicClosureCarrier, c ≠ 0 ∧ s.v c < 1 ∧ r < s.v c ^ g := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · obtain ⟨c, h0, h1⟩ := (hC s).2.2.1 0 zero_lt_one
    exact ⟨c, (Valuation.ne_zero_iff _).1 h0.ne', h1, by simpa using hr⟩
  · obtain ⟨c, h0, h1⟩ := (hC s).2.2.1 (r ^ ((g : ℝ)⁻¹)) (NNReal.rpow_lt_one hr (by positivity))
    refine ⟨c, (Valuation.ne_zero_iff _).1 (lt_of_le_of_lt zero_le h0).ne', h1, ?_⟩
    calc r = (r ^ ((g : ℝ)⁻¹)) ^ g := (NNReal.rpow_inv_natCast_pow r hg.ne').symm
      _ < s.v c ^ g := pow_lt_pow_left₀ h0 zero_le hg.ne'

theorem unfoldLift (hK : PrimeFinrankCondition_2) (hW : UpdateConditionValuationCondition) (hN : ValuationCondition_30) (hE : ValuationFinrankCondition_2) :
    LiftConeConditionCondition := by
  unfold LiftConeConditionCondition Lift ArithmeticAbelianHeightsCondition_35
  intro hB hM hV hC hP hF hX hS hD overInProof_24 hBallMembership_2 E F _ _ _ _ _ _ s l g φ x σ t hl hdegImpl hσ ht
  haveI : FiniteDimensional E F := Module.finite_of_finrank_pos (hdegImpl ▸ hl.pos)
  obtain ⟨v, t₀, hn, httImpl⟩ : ∃ (v : Valuation E ℝ≥0) (t₀ : ℝ≥0), ArithmeticConditionCondition s v (natDegreeIdentity AlgebraicClosureCarrier φ x) t₀ ∧ t < t₀ := by
    simp only [valuationInProof_3, lt_iSup_iff] at ht
    obtain ⟨v, t₀, hn, h⟩ := ht
    exact ⟨v, t₀, hn, ENNReal.coe_lt_coe.1 h⟩
  obtain ⟨T, ψ, hT, hω, hψ⟩ := ((hX E s v g).2 _ _ hn).1
  have hvImpl := hT.place
  have ht₀ : 0 < t₀ := lt_of_le_of_lt zero_le httImpl
  obtain ⟨ζ, z₀, hζ, hz₀, hHcpos_4, ⟨f₀, hf₀⟩, intermediateFieldAdjoin_55⟩ := hK E F l σ hl hdegImpl hσ
  have hHcpos_2 : f₀ ≠ 0 := by
    rintro rfl
    exact hz₀ ((pow_eq_zero_iff hl.ne_zero).1 (by rw [← hf₀, map_zero]))
  obtain ⟨k, hk0Impl, hf1⟩ := kNeAlgebraMap hvImpl hHcpos_2 hl.pos
  obtain ⟨hAlgebraMapIdentity_11, hgen⟩ := algebraMapIdentity_391 (σ := σ) (inv_ne_zero ((map_ne_zero (algebraMap AlgebraicClosureCarrier E)).2 hk0Impl)) hHcpos_4 intermediateFieldAdjoin_55
  set z := z₀ * algebraMap E F (algebraMap AlgebraicClosureCarrier E k)⁻¹ with ratFunc_83
  set f := f₀ * (algebraMap AlgebraicClosureCarrier E k ^ l)⁻¹ with hfdefImpl
  have hzf : z ^ l = algebraMap E F f := by
    rw [ratFunc_83, hfdefImpl, mul_pow, ← hf₀, ← map_pow, ← map_mul, inv_pow]
  by_cases hlpImpl : l = s.p
  swap
  ·
    have hl1Impl : s.v l = 1 := ((hC s).2.2.2 l ζ hl hζ).2 hlpImpl
    have het : ∀ w : Valuation F ℝ≥0, w.comap (algebraMap E F) = v → IsIntegralAlgebraMapCondition E w z := by
      intro w hw
      have hwz : w z = 1 := by
        have h : w z ^ l = 1 := by rw [← map_pow, hzf, algebraMapIdentity_471 hw, hf1]
        exact (pow_eq_one_iff_of_nonneg zero_le hl.ne_zero).1 h
      have hwl : w (l : F) = 1 := by
        rw [← map_natCast (algebraMap AlgebraicClosureCarrier F), algebraMapIdentity_611 hvImpl hw, hl1Impl]
      refine haveIFiniteDimensional_4 (monic_X_pow_sub_C f hl.ne_zero) (by rw [natDegree_X_pow_sub_C, hdegImpl])
        (hdegImpl ▸ hl.pos) hgen (by simp [hzf]) (fun i => ?_) ?_
      · rw [algebraMapIdentity_471 hw, coeff_sub, coeff_X_pow, coeff_C]
        refine (v.map_sub _ _).trans (max_le ?_ ?_) <;> split_ifs <;> simp [hf1]
      · simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_mul, aeval_C, map_pow,
          aeval_X, map_natCast, hwl, hwz, one_pow, mul_one]
    obtain ⟨w, hw⟩ := existsValuationAlgebraMap_2 hM hV hP hF hvImpl hT.frame hω het
    refine ⟨w, v ψ, 1, hw, ?_, ?_, Or.inl rfl⟩
    · rw [one_pow, mul_one, hψ]; exact httImpl.le
    · rw [one_pow]; exact submoduleLeOne s.v l
  ·
    subst hlpImpl
    set e := s.v (ζ - 1)
    have hep : e ^ (s.p - 1) = s.v s.p := ((hC s).2.2.2 s.p ζ hl hζ).1
    have hHcpos : s.v s.p < 1 := s.lt
    have he0 : 0 < e := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 (hζ.ne_one hl.one_lt)))
    have hValueNeZero_27 : 0 < e ^ (s.p - 1) := pow_pos he0 _
    have he1 : e < 1 := by
      by_contra h
      exact absurd hHcpos (not_lt.2 (hep ▸ one_le_pow₀ (not_lt.1 h)))
    have hpp : e ^ s.p = e ^ (s.p - 1) * e := by rw [← pow_succ, Nat.sub_add_cancel hl.one_lt.le]
    obtain ⟨c, hc0, hc1, hcg⟩ := cNePow_5 hC s ((div_lt_one ht₀).2 httImpl) g
    have hcpos : 0 < s.v c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hc0)
    set R := min (e ^ s.p / s.v c) (e ^ (s.p - 1))
    have hR : e ^ s.p < R := lt_min ((lt_div_iff₀ hcpos).2 (mul_lt_of_lt_one_right (pow_pos he0 _) hc1))
      (by rw [hpp]; exact mul_lt_of_lt_one_right hValueNeZero_27 he1)
    have hR1 : R < 1 := lt_of_le_of_lt (min_le_right _ _) (hep ▸ hHcpos)
    have houseCoeff : R * s.v c ≤ e ^ s.p := (le_div_iff₀ hcpos).1 (min_le_left _ _)
    obtain ⟨h, hh1Impl, hcaseImpl⟩ := hD E s v g T f ζ R hvImpl hT.mvPolynomialInProof_17 hf1 hζ hR
    have listHeightLog : h ≠ 0 := by rintro rfl; simp at hh1Impl
    obtain ⟨hInvNeZero_2, hInvNeZero⟩ := algebraMapIdentity_391 (σ := σ) (inv_ne_zero listHeightLog) hAlgebraMapIdentity_11 hgen
    have hz₂ : (z * algebraMap E F h⁻¹) ^ s.p = algebraMap E F (f / h ^ s.p) := by
      rw [mul_pow, hzf, ← map_pow, ← map_mul, inv_pow, div_eq_mul_inv]
    have hPowEqMapDiv : v (f / h ^ s.p) = 1 := by rw [map_div₀, map_pow, hf1, hh1Impl, one_pow, div_one]
    rcases hcaseImpl with aevalInProof_80 | ⟨c', u, h1, h2, hu, hfu, hnp⟩
    ·
      have finsuppSingle_54 : ψ ≠ 0 := by
        rintro rfl
        rw [map_zero] at hψ
        exact (not_lt_zero' (hψ ▸ httImpl))
      obtain ⟨v', T', k', hv', hT', hScIdentity_4, hψ', hk', valuationAlgebraMap_5⟩ :=
        hN hB hC hS E s v g T ψ (f / h ^ s.p) c R hT finsuppSingle_54 aevalInProof_80 hR1 hc0 hc1
      obtain ⟨-, hHcpos_3⟩ := algebraMapIdentity_391 (σ := σ)
        (inv_ne_zero ((map_ne_zero (algebraMap AlgebraicClosureCarrier E)).2 hk')) hInvNeZero_2 hInvNeZero
      have hAlgebraMapIdentity_36 : (z * algebraMap E F h⁻¹ * algebraMap E F (algebraMap AlgebraicClosureCarrier E k')⁻¹) ^ s.p =
          algebraMap E F (f / h ^ s.p / algebraMap AlgebraicClosureCarrier E k' ^ s.p) := by
        rw [mul_pow, hz₂, ← map_pow, ← map_mul, inv_pow, ← div_eq_mul_inv]
      have het : ∀ w : Valuation F ℝ≥0, w.comap (algebraMap E F) = v' →
          IsIntegralAlgebraMapCondition E w ((z * algebraMap E F h⁻¹ * algebraMap E F (algebraMap AlgebraicClosureCarrier E k')⁻¹ - 1) /
            algebraMap AlgebraicClosureCarrier F (ζ - 1)) := by
        intro w hw
        refine hE hC E F s w ζ _ _ hdegImpl (algebraMapIdentity_611 hv' hw) hζ hHcpos_3 hAlgebraMapIdentity_36 ?_
        rw [← map_one (algebraMap E F), ← map_sub, algebraMapIdentity_471 hw]
        exact valuationAlgebraMap_5.trans houseCoeff
      obtain ⟨w, hw⟩ := existsValuationAlgebraMap_2 hM hV hP hF hv' hT' (hω.trans hScIdentity_4) het
      refine ⟨w, _, 1, hw, ?_, ?_, Or.inl rfl⟩
      · rw [one_pow, mul_one, map_mul, map_pow, hv'.const, hψ', hψ]
        have := (div_lt_iff₀ ht₀).1 hcg
        rw [mul_comm]; exact this.le
      · rw [one_pow]; exact hHcpos.le
    ·
      obtain ⟨w, hw, algebraMapInProof_169⟩ := hW hB hM hC hV hX overInProof_24 hBallMembership_2 E F s g v T x φ ψ (f / h ^ s.p) u σ _ ζ c' hdegImpl hT hω hζ
        h1 h2 hu hnp hPowEqMapDiv hfu hz₂ hInvNeZero_2
      have hValueNonneg_36 : 0 < s.v c' := lt_of_le_of_lt zero_le h1
      refine ⟨w, _, e / s.v c', hw, ?_, ?_, Or.inr ⟨(div_lt_one hValueNonneg_36).2 h1, fun y => ?_⟩⟩
      · rw [hψ]; exact mul_le_mul_of_nonneg_right httImpl.le zero_le
      · rw [← hep]
        exact pow_le_pow_left₀ zero_le ((le_div_iff₀ hValueNonneg_36).2 (mul_le_of_le_one_right zero_le h2)) _
      · rw [div_mul_eq_mul_div, le_div_iff₀ hValueNonneg_36]
        exact algebraMapInProof_169 y

end Lift

public theorem specCoordBlowupChartRing : LiftConeConditionCondition :=
  Lift.unfoldLift Lift.finiteDimensionalFiniteOfFinrank Lift.hformPrime Lift.placeAlgebraMap_2 Lift.primeOneLt

end Arithmetic.AbelianHeights.Dual
