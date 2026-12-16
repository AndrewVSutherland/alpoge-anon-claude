import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul
import P.ArithmeticHyperbolicity.GeneralTypeModels.BirationalData

noncomputable section

namespace Arithmetic.GeneralTypeModels

open Arithmetic.V.SchemeSetting

namespace hderivLiftIsTranscendenceBasis

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem existsHeightOneSpectrumAsIdeal {E : IntermediateField L K} (D : ValuationSubring E) :
    ∃ O : ValuationSubring K, O.comap (algebraMap E K) = D := by
  obtain ⟨A, hA, hloc⟩ :=
    IsLocalRing.exists_factor_valuationRing ((algebraMap E K).comp D.subtype)
  refine ⟨A, le_antisymm (fun x hx => ?_) fun x hx => hA ⟨x, hx⟩⟩
  by_contra hxD
  have hx0 : x ≠ 0 := fun h => hxD (h ▸ D.zero_mem)
  have hinv : x⁻¹ ∈ D := (D.mem_or_inv_mem x).resolve_left hxD
  have hunit : IsUnit (((algebraMap E K).comp D.subtype).codRestrict A.toSubring hA
      ⟨x⁻¹, hinv⟩) := by
    refine IsUnit.of_mul_eq_one ⟨algebraMap E K x, hx⟩ (Subtype.ext ?_)
    simp [hx0]
  have := hloc
  obtain ⟨c, hc⟩ := (IsLocalHom.map_nonunit _ hunit).exists_right_inv
  have hc' : x⁻¹ * (c : E) = 1 := congrArg Subtype.val hc
  rw [inv_mul_eq_one₀ hx0] at hc'
  exact hxD (hc' ▸ c.2)

theorem comapIffValuation_27 {E : Type} [Field E] (φ : E →+* K) (O : ValuationSubring K) (a c : E) :
    (O.comap φ).valuation a = (O.comap φ).valuation c ↔ O.valuation (φ a) = O.valuation (φ c) := by
  rw [le_antisymm_iff, le_antisymm_iff, comapIffValuation_11, comapIffValuation_11]

theorem mulEqDerivative {p : ℕ} (D : Fin p → Derivation L K K) (u : Fin p → K) :
    matrixDependent D u = (∏ i, (u i)⁻¹) * adjugateEqPerm D u := by
  unfold matrixDependent adjugateEqPerm
  have h : (Matrix.of fun a i => D a (u i) / u i) =
      (Matrix.of fun a i => D a (u i)) * Matrix.diagonal fun i => (u i)⁻¹ := by
    ext a i
    simp [Matrix.mul_diagonal, div_eq_mul_inv]
  rw [h, Matrix.det_mul, Matrix.det_diagonal, mul_comm]

theorem piTensorProductIdentity_3 {E : Type} [Field E] [Algebra L E] (p m : ℕ) (j : E) (τ : Fin p → E) :
    (PiTensorProduct.tprod E fun _ : Fin m => j • wedgeD L p τ : PluriForm L E p m) =
      j ^ m • (PiTensorProduct.tprod E fun _ : Fin m => wedgeD L p τ : PluriForm L E p m) := by
  rw [(PiTensorProduct.tprod E).map_smul_univ (fun _ => j) (fun _ => wedgeD L p τ)]
  simp [Finset.prod_const]

theorem eNNRealLeM {E : IntermediateField L K} (X : Model L K) (μ : ValuationSubring K → ENNReal)
    (D : ValuationSubring E) (m a : ℕ) (ha : a ≤ m)
    (h : ∀ O e, LocalRingCondition X O → ComapAlgebraMapCondition E O D e →
      (m : ENNReal) / (e * μ O) ≤ ((m - a : ℕ) : ENNReal)) :
    (a : ENNReal) + m / arithmeticInProof_52 X μ E D ≤ m := by
  have hle : (m : ENNReal) / arithmeticInProof_52 X μ E D ≤ ((m - a : ℕ) : ENNReal) := by
    unfold arithmeticInProof_52
    rw [div_eq_mul_inv]
    simp_rw [ENNReal.inv_iInf, ENNReal.mul_iSup]
    refine iSup_le fun O => iSup_le fun e => iSup_le fun hO => ?_
    rw [← div_eq_mul_inv]
    exact h O e hO.1 hO.2
  calc (a : ENNReal) + m / arithmeticInProof_52 X μ E D ≤ a + ((m - a : ℕ) : ENNReal) :=
        by gcongr
    _ = m := by rw [← Nat.cast_add, Nat.add_sub_cancel' ha]

theorem eNNRealBound_37 (hquotInProof : UnitIsUnitPosEuclideanDomainData) (X : Model L K) (Δ : ModelCountSizeEqnData X) (O : ValuationSubring K)
    (m e n' : ℕ) (G y x : K) (hP : LocalRingCondition X O) (π : K) (hπ : ValuationCondition_12 O π)
    (hValuationIdentity_4 : O.valuation G = O.valuation π ^ (e * n')) (he0 : 0 < e) (hy0 : y ≠ 0)
    (hValuationBound_2 : O.valuation G ^ Δ.level ≤ O.valuation y ^ m) (hx1 : O.valuation x < 1)
    (hyx : y = x ^ Δ.level ∨ ∃ j, Δ.GroundMvPolynomialMonicDownData O j x ∧ y = x ^ Δ.weight j) :
    (m : ENNReal) / (e * valuationLevel Δ O) ≤ n' := by
  have hlev : Δ.level ≠ 0 := Δ.valuePos_15.ne'
  obtain ⟨-, π₀, hπ₀⟩ := hquotInProof L K X O hP
  have hValueNonneg_24 : 0 < O.valuation π₀ := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hπ₀.1.1)
  have hSubMemIdeal_2 : O.valuation π₀ < 1 := hπ₀.1.valuationLtOne_8
  rw [hπ.eq hπ₀.1] at hValuationIdentity_4
  have hLevelEqValuePos : (0 : ℤ) < Δ.level := by exact_mod_cast Δ.valuePos_15
  have hexpImpl : ∀ t : ℤ, O.valuation x = O.valuation π₀ ^ t → 0 < t := by
    intro t ht
    by_contra h
    rw [not_lt] at h
    have h' := (zpow_le_zpow_iff_right_of_lt_one₀ hValueNonneg_24 hSubMemIdeal_2).2 h
    rw [zpow_zero, ← ht] at h'
    exact absurd hx1 (not_lt.2 h')
  have e1 : O.valuation G ^ Δ.level = O.valuation π₀ ^ ((e * n' * Δ.level : ℕ) : ℤ) := by
    rw [hValuationIdentity_4, ← pow_mul, zpow_natCast]
  rcases hyx with rfl | ⟨jjImpl, hjj, rfl⟩
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (zero_pow hlev)
    obtain ⟨t, ht⟩ := hπ₀.2 x hx0
    have ht1Impl := hexpImpl t ht
    have e2 : O.valuation (x ^ Δ.level) ^ m = O.valuation π₀ ^ (t * ((Δ.level * m : ℕ) : ℤ)) := by
      rw [map_pow, ht, zpow_mul, zpow_natCast, pow_mul]
    have h0 := hValuationBound_2
    rw [e1, e2] at h0
    have h := (zpow_le_zpow_iff_right_of_lt_one₀ hValueNonneg_24 hSubMemIdeal_2).1 h0
    push_cast at h
    have hm : (m : ℤ) ≤ e * n' := by
      nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ t by omega)
        (show (0 : ℤ) ≤ Δ.level * m by positivity)]
    have hm' : m ≤ n' * e := by
      have : (m : ℤ) ≤ n' * e := by linarith
      exact_mod_cast this
    apply ENNReal.div_le_of_le_mul
    calc (m : ENNReal) ≤ ((n' * e : ℕ) : ENNReal) := by exact_mod_cast hm'
      _ = n' * (e * 1) := by push_cast; ring
      _ ≤ n' * (e * valuationLevel Δ O) := by
        gcongr
        unfold valuationLevel
        exact le_sup_left
  · have hmult : (Δ.level : ENNReal) / Δ.weight jjImpl ≤ valuationLevel Δ O := by
      obtain ⟨b, l, hb, hvx, hmax⟩ := hjj
      unfold valuationLevel
      refine le_sup_of_le_right (le_iSup₂_of_le jjImpl ⟨b, hb, fun l' => ?_⟩ le_rfl)
      unfold kerEqIdeal
      calc O.valuation (MvPolynomial.aeval X.x (Δ.eqn jjImpl l') / X.x b ^ Δ.deg jjImpl)
          = O.valuation (MvPolynomial.aeval X.x (Δ.eqn jjImpl l')) *
              (O.valuation (X.x b ^ Δ.deg jjImpl))⁻¹ := by
            rw [map_div₀, div_eq_mul_inv]
        _ ≤ O.valuation (MvPolynomial.aeval X.x (Δ.eqn jjImpl l)) *
              (O.valuation (X.x b ^ Δ.deg jjImpl))⁻¹ :=
            mul_le_mul_left (hmax l') _
        _ = O.valuation x := by rw [hvx, map_div₀, div_eq_mul_inv]
        _ < 1 := hx1
    by_cases hw : Δ.weight jjImpl = 0
    · have htop : valuationLevel Δ O = ⊤ := by
        rw [hw, Nat.cast_zero, ENNReal.div_zero (by exact_mod_cast hlev)] at hmult
        exact top_le_iff.1 hmult
      rw [htop, ENNReal.mul_top (by exact_mod_cast he0.ne'), ENNReal.div_top]
      exact zero_le
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (zero_pow hw)
    obtain ⟨t, ht⟩ := hπ₀.2 x hx0
    have ht1Impl := hexpImpl t ht
    have e2 : O.valuation (x ^ Δ.weight jjImpl) ^ m =
        O.valuation π₀ ^ (t * ((Δ.weight jjImpl * m : ℕ) : ℤ)) := by
      rw [map_pow, ht, zpow_mul, zpow_natCast, pow_mul]
    have h0 := hValuationBound_2
    rw [e1, e2] at h0
    have h := (zpow_le_zpow_iff_right_of_lt_one₀ hValueNonneg_24 hSubMemIdeal_2).1 h0
    push_cast at h
    have hmw : m * Δ.weight jjImpl ≤ n' * e * Δ.level := by
      have : (m : ℤ) * Δ.weight jjImpl ≤ n' * e * Δ.level := by
        nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ t by omega)
          (show (0 : ℤ) ≤ Δ.weight jjImpl * m by positivity)]
      exact_mod_cast this
    apply ENNReal.div_le_of_le_mul
    calc (m : ENNReal) ≤ ((n' * e * Δ.level : ℕ) : ENNReal) / (Δ.weight jjImpl : ENNReal) := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hw))
            (Or.inl (ENNReal.natCast_ne_top _))]
          exact_mod_cast hmw
      _ = n' * (e * (Δ.level / Δ.weight jjImpl)) := by
          push_cast
          rw [mul_div_assoc, mul_assoc]
      _ ≤ n' * (e * valuationLevel Δ O) := by gcongr

theorem centerInvariant [CharZero L] (hquotInProof : UnitIsUnitPosEuclideanDomainData) (orderInProof_33 : MvPolynomialReflMoveIntegerCases) (hLog : CharZeroMvPolynomialCondition_7) (X : Model L K)
    (Δ : ModelCountSizeEqnData X) (p m : ℕ) (E : IntermediateField L K) (τ : Fin p → E)
    (f : Fin (p + 1) → E) (i : Fin (p + 1)) (hτ : IsTranscendenceBasis L τ)
    (PolynomialIdentityCondition : Fin p → Derivation L K K) (ofSymmApply : ∀ a i, PolynomialIdentityCondition a (τ i : K) = if a = i then 1 else 0)
    (O : ValuationSubring K) (u : E) (hu : ValuationConditionValuationCondition (O.comap (algebraMap E K)) u)
    (hO : ∃ (w : Fin p → K) (y : K),
      (∀ i, w i ∈ IntermediateField.adjoin L
        (Set.range (fun a => (τ a : K)) ∪ Set.range fun i => (f i : K))) ∧
      matrixDependent PolynomialIdentityCondition w ≠ 0 ∧ y ≠ 0 ∧
      (∀ i, ((f i : K) / matrixDependent PolynomialIdentityCondition w ^ m) ^ Δ.level / y ^ m ∈ O) ∧
      (((∀ i, O.valuation (w i) = 1) ∧ y = 1) ∨
        ∃ x, O.valuation x < 1 ∧
          (y = x ^ Δ.level ∨ ∃ j, Δ.GroundMvPolynomialMonicDownData O j x ∧ y = x ^ Δ.weight j))) :
    ∃ k ≤ m, IsRegularOn L p m (O.comap (algebraMap E K) : Set E)
        (u ^ (m - k) • existsSubalgebraAlgebraicIndependent L m τ (f i)) ∧
      ∀ e, LocalRingCondition X O → ComapAlgebraMapCondition E O (O.comap (algebraMap E K)) e →
        (m : ENNReal) / (e * valuationLevel Δ O) ≤ k := by
  set D := O.comap (algebraMap E K) with discrInProof_5
  have hu0 : u ≠ 0 := hu.1.1
  have hR1 : ∀ (w : Fin p → E) (c : E) (k : ℕ), (∀ a, w a ≠ 0) → k ≤ m →
      D.valuation c ≤ D.valuation u ^ k →
      IsRegularOn L p m (D : Set E) (u ^ (m - k) • existsSubalgebraAlgebraicIndependent L m w (c / (∏ a, w a) ^ m)) := by
    intro w c k hw hk hc
    have h := hLog L E p m D u (u ^ (m - k) * c) w hu hw (by
      rw [map_mul, map_pow]
      calc D.valuation u ^ (m - k) * D.valuation c
          ≤ D.valuation u ^ (m - k) * D.valuation u ^ k := mul_le_mul_right hc _
        _ = D.valuation u ^ m := by rw [← pow_add, Nat.sub_add_cancel hk])
    unfold existsSubalgebraAlgebraicIndependent at h ⊢
    rwa [smul_smul, ← mul_div_assoc]
  obtain ⟨w, y, hSMembershipIdentity_2, hjacImpl, hy0, hg, hcaseImpl⟩ := hO
  have hwE : ∀ a, w a ∈ E := by
    have hle : IntermediateField.adjoin L
        (Set.range (fun a => (τ a : K)) ∪ Set.range fun i => (f i : K)) ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact (τ a).2
      · exact (f a).2
    exact fun a => hle (hSMembershipIdentity_2 a)
  let heightOneSpectrum_37 : Fin p → E := fun a => ⟨w a, hwE a⟩
  obtain ⟨j, hToSubringMembership, hMatrixGt⟩ := orderInProof_33 L K E p τ heightOneSpectrum_37 hτ
  have realInProof_106 : adjugateEqPerm PolynomialIdentityCondition (fun a => (τ a : K)) = 1 := by
    unfold adjugateEqPerm
    have h : (Matrix.of fun a b => PolynomialIdentityCondition a (τ b : K)) = 1 := by
      ext a b
      simp [ofSymmApply, Matrix.one_apply]
    rw [h, Matrix.det_one]
  have hJImpl : matrixDependent PolynomialIdentityCondition w = (∏ a, (w a)⁻¹) * (j : K) := by
    have h := hMatrixGt PolynomialIdentityCondition
    rw [realInProof_106, mul_one] at h
    rw [mulEqDerivative, ← h]
  have hGenNeMulNeZero : (∏ a, (w a)⁻¹) ≠ 0 ∧ (j : K) ≠ 0 := by
    rw [hJImpl] at hjacImpl
    exact mul_ne_zero_iff.1 hjacImpl
  have hw0 : ∀ a, w a ≠ 0 := fun a h =>
    Finset.prod_ne_zero_iff.1 hGenNeMulNeZero.1 a (Finset.mem_univ a) (by rw [h, inv_zero])
  have hLevel_4 : ∀ a, heightOneSpectrum_37 a ≠ 0 := fun a h => hw0 a (by
    have h' := congrArg (fun t : E => (t : K)) h
    simpa [heightOneSpectrum_37] using h')
  have hj0 : j ≠ 0 := fun h => hGenNeMulNeZero.2 (by simp [h])
  have hMulEqNorm_2 : (∏ a, w a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hw0 a
  have hProdNeProdNeZeroIff_2 : (∏ a, heightOneSpectrum_37 a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hLevel_4 a
  set g : E := f i * (∏ a, heightOneSpectrum_37 a) ^ m / j ^ m with finitePlaceLog_9
  have hcoe : (((∏ a, heightOneSpectrum_37 a : E)) : K) = ∏ a, w a := by
    rw [← IntermediateField.algebraMap_apply, map_prod]
    rfl
  have hToNatIdentity : ((g : E) : K) = (f i : K) / matrixDependent PolynomialIdentityCondition w ^ m := by
    rw [hJImpl, Finset.prod_inv_distrib, finitePlaceLog_9, IntermediateField.coe_div, IntermediateField.coe_mul,
      IntermediateField.coe_pow, IntermediateField.coe_pow, hcoe]
    have hJLeK : (j : K) ≠ 0 := hGenNeMulNeZero.2
    rw [inv_mul_eq_div, div_pow]
    field_simp
  have hη : existsSubalgebraAlgebraicIndependent L m τ (f i) = existsSubalgebraAlgebraicIndependent L m heightOneSpectrum_37 (g / (∏ a, heightOneSpectrum_37 a) ^ m) := by
    unfold existsSubalgebraAlgebraicIndependent
    rw [hToSubringMembership, piTensorProductIdentity_3, smul_smul]
    congr 1
    rw [finitePlaceLog_9]
    field_simp
  have hv0Impl : ∀ {z : K}, z ≠ 0 → O.valuation z ≠ 0 := fun h => (Valuation.ne_zero_iff _).2 h
  have hValuationBound_2 : O.valuation (g : K) ^ Δ.level ≤ O.valuation y ^ m := by
    have h := (O.valuation_le_one_iff _).2 (hg i)
    rw [← hToNatIdentity, map_div₀, map_pow, map_pow] at h
    exact (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ (hv0Impl hy0)))).1 h
  have hlev : Δ.level ≠ 0 := Δ.valuePos_15.ne'
  have hy1 : O.valuation y ≤ 1 := by
    rcases hcaseImpl with ⟨-, rfl⟩ | ⟨x, hx1, rfl | ⟨jjImpl, -, rfl⟩⟩
    · exact (map_one _).le
    · rw [map_pow]; exact pow_le_one' hx1.le _
    · rw [map_pow]; exact pow_le_one' hx1.le _
  have hg1 : O.valuation (g : K) ≤ 1 := (pow_le_one_iff hlev).1 (hValuationBound_2.trans (pow_le_one' hy1 m))
  have hDiscrEqOne : (O.comap (algebraMap E K)).valuation g ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap,
      ← O.valuation_le_one_iff]
    exact hg1
  have hbmImpl : ∀ e, LocalRingCondition X O → ComapAlgebraMapCondition E O (O.comap (algebraMap E K)) e →
      (m : ENNReal) / (e * valuationLevel Δ O) ≤ m := by
    intro e _ he
    apply ENNReal.div_le_of_le_mul
    have h1 : (1 : ENNReal) ≤ e * valuationLevel Δ O :=
      one_le_mul (by exact_mod_cast he.aIdentity) (by unfold valuationLevel; exact le_sup_left)
    calc (m : ENNReal) = m * 1 := (mul_one _).symm
      _ ≤ m * (e * valuationLevel Δ O) := mul_le_mul_right h1 _
  rcases hcaseImpl with ⟨hunit, -⟩ | ⟨x, hx1, hyx⟩
  · have hValuationIdentity_54 : O.valuation (algebraMap E K (∏ a, heightOneSpectrum_37 a)) = 1 := by
      rw [IntermediateField.algebraMap_apply, hcoe, map_prod]
      simp [hunit]
    refine ⟨m, le_rfl, ?_, hbmImpl⟩
    rw [Nat.sub_self, pow_zero, one_smul, hη]
    refine ⟨1, fun _ => g / (∏ a, heightOneSpectrum_37 a) ^ m, fun _ _ => heightOneSpectrum_37, fun _ => ?_, fun _ _ a => ?_, ?_⟩
    · rw [SetLike.mem_coe, ValuationSubring.mem_comap, ← O.valuation_le_one_iff]
      simp only [map_div₀, map_pow, hValuationIdentity_54, one_pow, div_one]
      rw [IntermediateField.algebraMap_apply]
      exact hg1
    · rw [SetLike.mem_coe, ValuationSubring.mem_comap, ← O.valuation_le_one_iff]
      exact (hunit a).le
    · simp [existsSubalgebraAlgebraicIndependent]
  · by_cases hg0 : g = 0
    · refine ⟨m, le_rfl, ?_, hbmImpl⟩
      rw [hη]
      exact hR1 heightOneSpectrum_37 g m hLevel_4 le_rfl (by rw [hg0, map_zero]; exact zero_le)
    obtain ⟨n, hn⟩ := hu.2 g hg0
    have hu1 : D.valuation u < 1 := hu.1.valuationLtOne_8
    have hValuationEqZeroLtIff_2 : 0 < D.valuation u := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu0)
    have hn0Impl : 0 ≤ n := (zpow_le_one_iff_right_of_lt_one₀ hValuationEqZeroLtIff_2 hu1).1 (hn ▸ hDiscrEqOne)
    obtain ⟨n', rfl⟩ := Int.eq_ofNat_of_zero_le hn0Impl
    rw [zpow_natCast] at hn
    refine ⟨min m n', min_le_left _ _, ?_, ?_⟩
    · rw [hη]
      exact hR1 heightOneSpectrum_37 g _ hLevel_4 (min_le_left _ _)
        (hn ▸ pow_le_pow_right_of_le_one' hu1.le (min_le_right _ _))
    intro e hP he
    have hBelowIdentity := hbmImpl e hP he
    have he0 := he.aIdentity
    obtain ⟨-, π, u', hπ, hu', hMatrixMembership⟩ := he
    have h1 : O.valuation (algebraMap E K g) = O.valuation (algebraMap E K (u' ^ n')) :=
      (comapIffValuation_27 _ O g (u' ^ n')).1 (by rw [← discrInProof_5, hn, map_pow, hu.1.eq hu'])
    have hValuationIdentity_4 : O.valuation (g : K) = O.valuation π ^ (e * n') := by
      calc O.valuation (g : K) = O.valuation (algebraMap E K g) := rfl
        _ = O.valuation (algebraMap E K (u' ^ n')) := h1
        _ = O.valuation (u' : K) ^ n' := by rw [map_pow, map_pow]; rfl
        _ = _ := by rw [hMatrixMembership, ← pow_mul]
    rcases le_total m n' with h | h
    · rw [min_eq_left h]
      exact hBelowIdentity
    · rw [min_eq_right h]
      exact eNNRealBound_37 hquotInProof X Δ O m e n' (g : K) y x hP π hπ hValuationIdentity_4 he0 hy0 hValuationBound_2 hx1 hyx

end hderivLiftIsTranscendenceBasis

open hderivLiftIsTranscendenceBasis in
theorem hderivLiftIsTranscendenceBasis : ArithmeticCondition_541 := by
  intro hAlgebraMapMemO hquotInProof orderInProof_33 hLog L K _ _ _ _ X Δ p m E Y τ f hE hF i D hD
  classical
  obtain ⟨hderivLift, u, hu⟩ := hquotInProof L E Y D hD
  obtain ⟨hind, -, PolynomialIdentityCondition, ofSymmApply, hO⟩ :=
    hAlgebraMapMemO L K X Δ p m (fun a => (τ a : K)) (fun i => (f i : K)) hF
  have hτ : IsTranscendenceBasis L τ := by
    obtain ⟨s, hs⟩ := hE
    have hAlgebraicIndependentEqHbasis : AlgebraicIndependent L τ :=
      AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom L E K) hind
    exact hAlgebraicIndependentEqHbasis.isTranscendenceBasis_of_trdeg_le_of_finite hs.cardinalMk_eq_trdeg.ge
  have hkeyImpl : ∀ O : ValuationSubring K, O.comap (algebraMap E K) = D → ∃ k ≤ m,
      IsRegularOn L p m (D : Set E) (u ^ (m - k) • existsSubalgebraAlgebraicIndependent L m τ (f i)) ∧
      ∀ e, LocalRingCondition X O → ComapAlgebraMapCondition E O D e →
        (m : ENNReal) / (e * valuationLevel Δ O) ≤ k := by
    intro O hPowEqBy_7
    have coeEvalRingHom : ∀ a : L, algebraMap L K a ∈ O := fun a => by
      have h := hderivLift a
      rw [← hPowEqBy_7, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at h
      exact h
    subst hPowEqBy_7
    exact centerInvariant hquotInProof orderInProof_33 hLog X Δ p m E τ f i hτ PolynomialIdentityCondition ofSymmApply O u hu (hO O coeEvalRingHom)
  obtain ⟨valuationSubringRatFunc_4, hSubalgebraEqSubmodule⟩ := existsHeightOneSpectrumAsIdeal D
  have hex : ∃ a, IsRegularOn L p m (D : Set E) (u ^ a • existsSubalgebraAlgebraicIndependent L m τ (f i)) := by
    obtain ⟨k, -, hk, -⟩ := hkeyImpl valuationSubringRatFunc_4 hSubalgebraEqSubmodule
    exact ⟨_, hk⟩
  have hbound : ∀ O : ValuationSubring K, O.comap (algebraMap E K) = D → ∃ k,
      Nat.find hex + k ≤ m ∧ ∀ e, LocalRingCondition X O → ComapAlgebraMapCondition E O D e →
        (m : ENNReal) / (e * valuationLevel Δ O) ≤ k := by
    intro O hO
    obtain ⟨k, injRingHom, hk, hbdImpl⟩ := hkeyImpl O hO
    have h1 : Nat.find hex ≤ m - k := Nat.find_min' hex hk
    exact ⟨k, by omega, hbdImpl⟩
  obtain ⟨k₀, hk₀, -⟩ := hbound valuationSubringRatFunc_4 hSubalgebraEqSubmodule
  refine ⟨u, Nat.find hex, hu.1, eNNRealLeM X _ D m _ (by omega) fun O e hP he => ?_,
    Nat.find_spec hex⟩
  obtain ⟨k, hk, hbdImpl⟩ := hbound O he.1
  exact (hbdImpl e hP he).trans (Nat.cast_le.2 (by omega))

end Arithmetic.GeneralTypeModels
