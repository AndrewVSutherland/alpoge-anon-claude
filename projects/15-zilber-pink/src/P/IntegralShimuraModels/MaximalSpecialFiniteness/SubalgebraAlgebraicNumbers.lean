import Mathlib
import P.IntegralShimuraModels.IntegralExpansions.MvPowerSeriesValuation

set_option autoImplicit false
set_option linter.all false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.deprecated false
noncomputable section

namespace PureShimura.IntegralExpansions
open PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof

section memCarrierInProof_4
variable (V : ValuationSubring ℂ)

theorem valuationLeOne_76 (n : ℤ) : V.valuation (n : ℂ) ≤ 1 :=
  (V.valuation_le_one_iff _).2 (intCast_mem V n)

theorem valuationEqOne_147 {p : ℕ} (hvImpl : V.valuation (p : ℂ) < 1) (hp : p.Prime) (n : ℕ) (hn : ¬ p ∣ n) :
    V.valuation (n : ℂ) = 1 := by
  have hc : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).2 hn
  obtain ⟨x, y, hxy⟩ : IsCoprime (p : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.2 hc
  refine le_antisymm (by simpa using valuationLeOne_76 V n) ?_
  by_contra h
  push Not at h
  have h1 : ((x : ℂ) * (p : ℂ) + (y : ℂ) * (n : ℂ)) = 1 := by exact_mod_cast hxy
  have h2 : V.valuation ((x : ℂ) * (p : ℂ) + (y : ℂ) * (n : ℂ)) < 1 := by
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]
      calc V.valuation (x : ℂ) * V.valuation (p : ℂ) ≤ 1 * V.valuation (p : ℂ) :=
            mul_le_mul_of_nonneg_right (valuationLeOne_76 V x) zero_le
        _ < 1 := by rw [one_mul]; exact hvImpl
    · rw [map_mul]
      calc V.valuation (y : ℂ) * V.valuation (n : ℂ) ≤ 1 * V.valuation (n : ℂ) :=
            mul_le_mul_of_nonneg_right (valuationLeOne_76 V y) zero_le
        _ < 1 := by rw [one_mul]; exact h
  rw [h1, map_one] at h2
  exact lt_irrefl _ h2

theorem valuationIdentity_162 {p : ℕ} (hvImpl : V.valuation (p : ℂ) < 1) (hp : p.Prime) (n : ℕ) (hn : n ≠ 0) :
    ∃ e : ℕ, V.valuation (n : ℂ) = V.valuation (p : ℂ) ^ e := by
  obtain ⟨e, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  refine ⟨e, ?_⟩
  rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, valuationEqOne_147 V hvImpl hp n' hn', mul_one]

theorem valuationIdentity_221 {p : ℕ} (hvImpl : V.valuation (p : ℂ) < 1) (hp : p.Prime) (n : ℤ) (hn : n ≠ 0) :
    ∃ e : ℕ, V.valuation (n : ℂ) = V.valuation (p : ℂ) ^ e := by
  obtain ⟨e, he⟩ := valuationIdentity_162 V hvImpl hp n.natAbs (Int.natAbs_ne_zero.2 hn)
  refine ⟨e, ?_⟩
  rw [← he]
  rcases Int.natAbs_eq n with h | h
  · conv_lhs => rw [h]
    simp
  · conv_lhs => rw [h]
    simp

theorem valuationIdentity_216 {p : ℕ} (hvImpl : V.valuation (p : ℂ) < 1) (hp : p.Prime) (q : ℚ) (hq : q ≠ 0) :
    ∃ m : ℤ, V.valuation (q : ℂ) = V.valuation (p : ℂ) ^ m := by
  have hpvImpl : V.valuation (p : ℂ) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  obtain ⟨a, ha⟩ := valuationIdentity_221 V hvImpl hp q.num (Rat.num_ne_zero.2 hq)
  obtain ⟨b, hb⟩ := valuationIdentity_162 V hvImpl hp q.den q.den_nz
  refine ⟨(a : ℤ) - b, ?_⟩
  rw [Rat.cast_def, map_div₀, ha, hb, zpow_sub₀ hpvImpl, zpow_natCast, zpow_natCast]

theorem valuationDistinct_18 {s : Finset ℕ} {f : ℕ → ℂ} (h0 : ∑ i ∈ s, f i = 0) (h1 : ∃ i ∈ s, f i ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ f i ≠ 0 ∧ V.valuation (f i) = V.valuation (f j) := by
  obtain ⟨k, hk, hfkImpl⟩ := h1
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i => V.valuation (f i)) ⟨k, hk⟩
  have hNeInProof : V.valuation (f i₀) ≠ 0 := by
    intro h
    have h' := hmax k hk
    rw [h] at h'
    exact hfkImpl ((Valuation.zero_iff _).1 (le_antisymm h' zero_le))
  have hMapZeroDistinct_6 : f i₀ ≠ 0 := fun h => hNeInProof (by rw [h, map_zero])
  have hex : ∃ j ∈ s.erase i₀, V.valuation (f j) = V.valuation (f i₀) := by
    by_contra hc
    push Not at hc
    have hlt : ∀ j ∈ s.erase i₀, V.valuation (f j) < V.valuation (f i₀) :=
      fun j hj => lt_of_le_of_ne (hmax j (Finset.mem_of_mem_erase hj)) (hc j hj)
    have hs := Valuation.map_sum_lt V.valuation hNeInProof hlt
    rw [← Finset.add_sum_erase s f hi₀] at h0
    have he : ∑ j ∈ s.erase i₀, f j = - f i₀ := by linear_combination h0
    rw [he, Valuation.map_neg] at hs
    exact lt_irrefl _ hs
  obtain ⟨j, hj, hOneBound_32⟩ := hex
  have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
  have hjs := Finset.mem_of_mem_erase hj
  rcases lt_or_gt_of_ne hji with h | h
  · exact ⟨j, hjs, i₀, hi₀, h, fun hz => hNeInProof (by rw [← hOneBound_32, hz, map_zero]), hOneBound_32⟩
  · exact ⟨i₀, hi₀, j, hjs, h, hMapZeroDistinct_6, hOneBound_32.symm⟩

theorem valuationIdentity_176 {p : ℕ} (hvImpl : V.valuation (p : ℂ) < 1) (hp : p.Prime) (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] (a : ℂ) (ha : a ∈ K) (ha0 : a ≠ 0) :
    ∃ m : ℤ, V.valuation a ^ (Module.finrank ℚ K).factorial = V.valuation (p : ℂ) ^ m := by
  have hpvImpl : V.valuation (p : ℂ) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hva : V.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
  have hIsIntegralEqIntermediateField : IsIntegral ℚ (⟨a, ha⟩ : K) := Algebra.IsIntegral.isIntegral _
  have hint : IsIntegral ℚ a := hIsIntegralEqIntermediateField.map (IsScalarTower.toAlgHom ℚ K ℂ)
  have hdegImpl : (minpoly ℚ a).natDegree ≤ Module.finrank ℚ K := by
    have h := minpoly.natDegree_le (A := ℚ) (⟨a, ha⟩ : K)
    rwa [← minpoly.algebraMap_eq (algebraMap K ℂ).injective] at h
  have hsum : ∑ i ∈ Finset.range ((minpoly ℚ a).natDegree + 1),
      (((minpoly ℚ a).coeff i : ℚ) : ℂ) * a ^ i = 0 := by
    have h := minpoly.aeval ℚ a
    rw [Polynomial.aeval_eq_sum_range] at h
    simpa [Algebra.smul_def] using h
  obtain ⟨i, hi, j, hj, hij, hfi, hvalImpl⟩ := valuationDistinct_18 V hsum ⟨(minpoly ℚ a).natDegree,
    Finset.self_mem_range_succ _, by rw [(minpoly.monic hint).coeff_natDegree]; simp [ha0]⟩
  have hci : (minpoly ℚ a).coeff i ≠ 0 := fun h => hfi (by simp [h])
  have hcj : (minpoly ℚ a).coeff j ≠ 0 := by
    intro h
    apply hfi
    apply (Valuation.zero_iff V.valuation).1
    rw [hvalImpl, h]
    simp
  obtain ⟨auxTerm, hmi⟩ := valuationIdentity_216 V hvImpl hp _ hci
  obtain ⟨measurableGtMvPolynomial, hmjImpl⟩ := valuationIdentity_216 V hvImpl hp _ hcj
  have hjle : j ≤ (minpoly ℚ a).natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have key : V.valuation a ^ (j - i) = V.valuation (p : ℂ) ^ (auxTerm - measurableGtMvPolynomial) := by
    rw [map_mul, map_mul, map_pow, map_pow, hmi, hmjImpl] at hvalImpl
    have hj' : j = i + (j - i) := by omega
    rw [hj', pow_add] at hvalImpl
    have e1 : V.valuation (p : ℂ) ^ measurableGtMvPolynomial * V.valuation a ^ i * V.valuation a ^ (j - i) =
        V.valuation (p : ℂ) ^ auxTerm * V.valuation a ^ i := by
      rw [mul_assoc, ← hvalImpl]
    rw [zpow_sub₀ hpvImpl, eq_div_iff (zpow_ne_zero _ hpvImpl)]
    apply mul_right_cancel₀ (pow_ne_zero i hva)
    rw [← e1]
    ac_rfl
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (by omega : 0 < j - i) (by omega : j - i ≤ Module.finrank ℚ K)
  refine ⟨(auxTerm - measurableGtMvPolynomial) * c, ?_⟩
  rw [hc, pow_mul, key, ← zpow_natCast, ← zpow_mul]

theorem valuationBound_127 {p : ℕ} (hvImpl : V.valuation (p : ℂ) < 1) (hp : p.Prime) (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] :
    ∃ π ∈ K, π ≠ 0 ∧ V.valuation π < 1 ∧ ∀ a ∈ K, V.valuation a < 1 → V.valuation a ≤ V.valuation π := by
  classical
  have hpvImpl : V.valuation (p : ℂ) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hD : 0 < (Module.finrank ℚ K).factorial := Nat.factorial_pos _
  have mulRingNorm : (p : ℂ) ∈ K := by simpa using K.algebraMap_mem (p : ℚ)
  have ex : ∃ n : ℕ, 0 < n ∧ ∃ a ∈ K, a ≠ 0 ∧ V.valuation a < 1 ∧
      V.valuation a ^ (Module.finrank ℚ K).factorial = V.valuation (p : ℂ) ^ (n : ℤ) :=
    ⟨_, hD, p, mulRingNorm, Nat.cast_ne_zero.2 hp.ne_zero, hvImpl, by rw [zpow_natCast]⟩
  obtain ⟨-, π, hK0Membership, hValueNeZero, primrecSuccPolynomial, hKaehlerDifferentialIdentity_3⟩ := Nat.find_spec ex
  refine ⟨π, hK0Membership, hValueNeZero, primrecSuccPolynomial, fun a haK ha1Impl => ?_⟩
  by_cases ha0 : a = 0
  · rw [ha0, map_zero]; exact zero_le
  obtain ⟨m, hm⟩ := valuationIdentity_176 V hvImpl hp K a haK ha0
  have hm0 : 0 < m := by
    by_contra hc
    push Not at hc
    have h1 : 1 ≤ V.valuation (p : ℂ) ^ m :=
      one_le_zpow_of_nonpos₀ (zero_lt_iff.2 hpvImpl) hvImpl.le hc
    have h2 : V.valuation a ^ (Module.finrank ℚ K).factorial < 1 := pow_lt_one₀ zero_le ha1Impl hD.ne'
    rw [hm] at h2
    exact absurd h1 (not_le.2 h2)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm0.le
  have hn : 0 < n := by exact_mod_cast hm0
  have hle : Nat.find ex ≤ n := Nat.find_min' ex ⟨hn, a, haK, ha0, ha1Impl, hm⟩
  have hD' : V.valuation a ^ (Module.finrank ℚ K).factorial ≤ V.valuation π ^ (Module.finrank ℚ K).factorial := by
    rw [hm, hKaehlerDifferentialIdentity_3]
    exact zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 hpvImpl) hvImpl.le (by exact_mod_cast hle)
  exact (pow_le_pow_iff_left₀ zero_le zero_le hD.ne').1 hD'

theorem subfieldClosureMonoLe (T : subgroupInProof) {K K' : IntermediateField ℚ ℂ} (h : K ≤ K') (u : Set T.R) :
    KInProof T K u ≤ KInProof T K' u := by
  apply Subfield.closure_mono
  apply Set.image_mono
  apply Set.union_subset_union_left
  rintro _ ⟨b, hb, rfl⟩
  refine ⟨b, ?_, rfl⟩
  simp only [Subring.mem_carrier, Subring.mem_comap, Subring.mem_inf] at hb ⊢
  exact ⟨hb.1, h hb.2⟩

theorem finiteDimensionalMembership_4 (T : subgroupInProof) (u : Set T.R) (y : T.Ω) (hy : y ∈ KInProof T ⊤ u) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ y ∈ KInProof T K u := by
  let ι' := {K : IntermediateField ℚ ℂ // FiniteDimensional ℚ K}
  have hdir : Directed (· ≤ ·) (fun K : ι' => KInProof T K.1 u) := by
    intro K1 K2
    have := K1.2
    have := K2.2
    exact ⟨⟨K1.1 ⊔ K2.1, inferInstance⟩, subfieldClosureMonoLe T le_sup_left u, subfieldClosureMonoLe T le_sup_right u⟩
  have hle : KInProof T ⊤ u ≤ ⨆ K : ι', KInProof T K.1 u := by
    apply Subfield.closure_le.2
    rintro _ ⟨c, hc, rfl⟩
    rcases hc with hc | hc
    · obtain ⟨b, -, rfl⟩ := hc
      have hb : IsAlgebraic ℚ (b : ℂ) := mem_algebraicClosure_iff.1 b.2
      have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {(b : ℂ)}) :=
        IntermediateField.adjoin.finiteDimensional hb.isIntegral
      refine (le_iSup (fun K : ι' => KInProof T K.1 u) ⟨IntermediateField.adjoin ℚ {(b : ℂ)}, inferInstance⟩)
        (Subfield.subset_closure ⟨algebraMap AlgebraicNumbersImpl T.R b, Or.inl ⟨b, ?_, rfl⟩, rfl⟩)
      simp only [Subring.mem_carrier, Subring.mem_comap, Subring.mem_inf]
      exact ⟨ValuationSubring.mem_top _, IntermediateField.mem_adjoin_simple_self ℚ (b : ℂ)⟩
    · exact (le_iSup (fun K : ι' => KInProof T K.1 u) ⟨⊥, inferInstance⟩)
        (Subfield.subset_closure ⟨c, Or.inr hc, rfl⟩)
  have : Nonempty ι' := ⟨⟨⊥, inferInstance⟩⟩
  obtain ⟨K, hK⟩ := (Subfield.mem_iSup_of_directed hdir).1 (hle hy)
  exact ⟨K.1, K.2, hK⟩

theorem finiteDimensionalBound (T : subgroupInProof) (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀] (r : ℕ)
    (u : Fin r → Set T.R) (y : Fin r → T.Ω) (hy : ∀ i, y i ∈ KInProof T ⊤ (u i)) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ K₀ ≤ K ∧ ∀ i, y i ∈ KInProof T K (u i) := by
  choose subringInProof_43 hKs hy' using fun i => finiteDimensionalMembership_4 T (u i) (y i) (hy i)
  have : ∀ i, FiniteDimensional ℚ (subringInProof_43 i) := hKs
  refine ⟨K₀ ⊔ ⨆ i, subringInProof_43 i, inferInstance, le_sup_left, fun i => subfieldClosureMonoLe T ?_ _ (hy' i)⟩
  exact le_sup_of_le_right (le_iSup subringInProof_43 i)

theorem subgroupValuationSubring : ∀ (T : subgroupInProof) (V : ValuationSubring ℂ) (p : ℕ) P, p.Prime → V.valuation p < 1 → submoduleInProof_23 V P →
    ∀ (r : ℕ) (u : Fin r → Set T.R) (y : Fin r → T.Ω),
    (∀ i, y i ∈ KInProof T ⊤ (u i)) → ∃ K π, P K π ∧ ∀ i, y i ∈ KInProof T K (u i) := by
  intro T V p P hp hvImpl hL r u y hy
  obtain ⟨K₀, hK₀, hP⟩ := hL
  have := hK₀
  obtain ⟨K, hK, hMemCarrier_5, hIsIntegralIdentity⟩ := finiteDimensionalBound T K₀ r u y hy
  have := hK
  obtain ⟨π, hK0Membership, hValueNeZero, primrecSuccPolynomial, hπ⟩ := valuationBound_127 V hvImpl hp K
  have hAlgebraicNumbersEqBy_3 : π ∈ AlgebraicNumbersImpl := by
    have hi : IsIntegral ℚ (⟨π, hK0Membership⟩ : K) := Algebra.IsIntegral.isIntegral _
    exact mem_algebraicClosure_iff'.2 (hi.map (IsScalarTower.toAlgHom ℚ K ℂ))
  refine ⟨K, ⟨π, hAlgebraicNumbersEqBy_3⟩, hP K hMemCarrier_5 hK ⟨π, hAlgebraicNumbersEqBy_3⟩ hK0Membership ?_ primrecSuccPolynomial ?_, hIsIntegralIdentity⟩
  · intro h
    apply hValueNeZero
    simpa using congrArg Subtype.val h
  · intro a ha ha1Impl
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hπ a ha ha1Impl) zero_le

end memCarrierInProof_4

section memCarrierInProof
open subgroupInProof

theorem algebraMapMembership_56 {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (V : ValuationSubring ℂ) {K : IntermediateField ℚ ℂ} (b : AlgebraicNumbersImpl)
    (hV : (b : ℂ) ∈ V) (hK : (b : ℂ) ∈ K) : algebraMap AlgebraicNumbersImpl T.R b ∈ m.A V K :=
  Subring.subset_closure (Or.inl (Subring.mem_map.2 ⟨b, Subring.mem_comap.2 (Subring.mem_inf.2 ⟨hV, hK⟩), rfl⟩))

theorem algebraMapIffValuation_5 {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (V : ValuationSubring ℂ) (aevalIdentity_910 : (m.aevalIdentity_2 V ⊤).IsPrime) (b : AlgebraicNumbersImpl)
    (hV : (b : ℂ) ∈ V) :
    (⟨algebraMap AlgebraicNumbersImpl T.R b, algebraMapMembership_56 m V b hV IntermediateField.mem_top⟩ : m.A V ⊤) ∈ m.aevalIdentity_2 V ⊤ ↔
      V.valuation (b : ℂ) < 1 := by
  constructor
  · intro h
    by_contra hc
    have h1 : V.valuation (b : ℂ) = 1 := le_antisymm ((V.valuation_le_one_iff _).2 hV) (not_lt.1 hc)
    have hb0Impl : b ≠ 0 := by
      rintro rfl
      simp at h1
    have hinv : ((b⁻¹ : AlgebraicNumbersImpl) : ℂ) ∈ V := by
      rw [← V.valuation_le_one_iff, IntermediateField.coe_inv, map_inv₀, h1, inv_one]
    apply aevalIdentity_910.ne_top
    rw [Ideal.eq_top_iff_one]
    have h2 := (m.aevalIdentity_2 V ⊤).mul_mem_left
      ⟨algebraMap AlgebraicNumbersImpl T.R b⁻¹, algebraMapMembership_56 m V _ hinv IntermediateField.mem_top⟩ h
    have e : (⟨algebraMap AlgebraicNumbersImpl T.R b⁻¹, algebraMapMembership_56 m V _ hinv IntermediateField.mem_top⟩ : m.A V ⊤) *
        ⟨algebraMap AlgebraicNumbersImpl T.R b, algebraMapMembership_56 m V b hV IntermediateField.mem_top⟩ = 1 := by
      apply Subtype.ext
      show algebraMap AlgebraicNumbersImpl T.R b⁻¹ * algebraMap AlgebraicNumbersImpl T.R b = 1
      rw [← map_mul, inv_mul_cancel₀ hb0Impl, map_one]
    rwa [e] at h2
  · intro h
    exact Ideal.subset_span ⟨b, h, rfl⟩

theorem valuationBound_85 {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (V : ValuationSubring ℂ) (aevalIdentity_910 : (m.aevalIdentity_2 V ⊤).IsPrime)
    {w : ValuationSubring T.Ω} (hw : m.valuationInProof V w) (b : AlgebraicNumbersImpl) (hV : (b : ℂ) ∈ V) :
    w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R b)) ≤ 1 ∧
      (w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R b)) < 1 ↔ V.valuation (b : ℂ) < 1) := by
  obtain ⟨h1, h2⟩ := hw ⟨algebraMap AlgebraicNumbersImpl T.R b, algebraMapMembership_56 m V b hV IntermediateField.mem_top⟩
  exact ⟨(w.valuation_le_one_iff _).2 h1, h2.trans (algebraMapIffValuation_5 m V aevalIdentity_910 b hV)⟩

theorem valuationIff_112 {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (V : ValuationSubring ℂ) (aevalIdentity_910 : (m.aevalIdentity_2 V ⊤).IsPrime)
    {w : ValuationSubring T.Ω} (hw : m.valuationInProof V w) (b : AlgebraicNumbersImpl) (hb : b ≠ 0) :
    (w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R b)) ≤ 1 ↔ V.valuation (b : ℂ) ≤ 1) ∧
      (w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R b)) < 1 ↔ V.valuation (b : ℂ) < 1) := by
  by_cases hV : V.valuation (b : ℂ) ≤ 1
  · obtain ⟨h1, h2⟩ := valuationBound_85 m V aevalIdentity_910 hw b ((V.valuation_le_one_iff _).1 hV)
    exact ⟨⟨fun _ => hV, fun _ => h1⟩, h2⟩
  · push Not at hV
    have hMatrixDistinct_2 : V.valuation ((b⁻¹ : AlgebraicNumbersImpl) : ℂ) < 1 := by
      rw [IntermediateField.coe_inv, map_inv₀]
      exact inv_lt_one_of_one_lt₀ hV
    obtain ⟨-, h2⟩ := valuationBound_85 m V aevalIdentity_910 hw b⁻¹ ((V.valuation_le_one_iff _).1 hMatrixDistinct_2.le)
    have hw1 := h2.2 hMatrixDistinct_2
    have hprodImpl : w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R b⁻¹)) * w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R b)) = 1 := by
      rw [← map_mul, ← map_mul, ← map_mul, inv_mul_cancel₀ hb, map_one, map_one, map_one]
    have hgt : 1 < w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R b)) := by
      by_contra hc
      push Not at hc
      have h3 : w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R b⁻¹)) * w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R b)) < 1 := by
        refine lt_of_le_of_lt ?_ hw1
        simpa using mul_le_mul_of_nonneg_left hc (zero_le : 0 ≤ w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R b⁻¹)))
      rw [hprodImpl] at h3
      exact lt_irrefl _ h3
    exact ⟨⟨fun h => absurd h (not_le.2 hgt), fun h => absurd h (not_le.2 hV)⟩,
      ⟨fun h => absurd h (not_lt.2 hgt.le), fun h => absurd h (not_lt.2 hV.le)⟩⟩

def SubmoduleSpanCondition_53 {T : subgroupInProof} (V : ValuationSubring ℂ) {S : Set T.R} (hS : LinearIndepOn AlgebraicNumbersImpl id S) (x : T.R) : Prop :=
  ∃ hx : x ∈ Submodule.span AlgebraicNumbersImpl (Set.range (fun y : S => id (y : T.R))),
    ∀ s, V.valuation ((((Module.Basis.span hS.linearIndependent).repr ⟨x, hx⟩ s : AlgebraicNumbersImpl)) : ℂ) < 1

theorem zeroMemSubmodule {T : subgroupInProof} (V : ValuationSubring ℂ) {S : Set T.R} (hS : LinearIndepOn AlgebraicNumbersImpl id S) :
    SubmoduleSpanCondition_53 V hS 0 := by
  refine ⟨zero_mem _, fun s => ?_⟩
  have e : (⟨0, zero_mem _⟩ : Submodule.span AlgebraicNumbersImpl (Set.range (fun y : S => id (y : T.R)))) = 0 := rfl
  simp [e]

theorem hxHy_2 {T : subgroupInProof} {V : ValuationSubring ℂ} {S : Set T.R} (hS : LinearIndepOn AlgebraicNumbersImpl id S) {x y : T.R}
    (hx : SubmoduleSpanCondition_53 V hS x) (hy : SubmoduleSpanCondition_53 V hS y) : SubmoduleSpanCondition_53 V hS (x + y) := by
  obtain ⟨hx, hx'⟩ := hx
  obtain ⟨hy, hy'⟩ := hy
  refine ⟨add_mem hx hy, fun s => ?_⟩
  have e : (⟨x + y, add_mem hx hy⟩ : Submodule.span AlgebraicNumbersImpl (Set.range (fun y : S => id (y : T.R)))) =
      ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
  rw [e, map_add, Finsupp.add_apply, IntermediateField.coe_add]
  exact Valuation.map_add_lt _ (hx' s) (hy' s)

theorem submoduleSpanInProof_39 {T : subgroupInProof} {V : ValuationSubring ℂ} {S : Set T.R} (hS : LinearIndepOn AlgebraicNumbersImpl id S) {s : T.R}
    (hs : s ∈ S) (e : AlgebraicNumbersImpl) (he : V.valuation (e : ℂ) < 1) : SubmoduleSpanCondition_53 V hS (e • s) := by
  classical
  have hmem : s ∈ Submodule.span AlgebraicNumbersImpl (Set.range (fun y : S => id (y : T.R))) :=
    Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
  refine ⟨Submodule.smul_mem _ e hmem, fun j => ?_⟩
  have e1 : (⟨e • s, Submodule.smul_mem _ e hmem⟩ : Submodule.span AlgebraicNumbersImpl (Set.range (fun y : S => id (y : T.R)))) =
      e • (Module.Basis.span hS.linearIndependent) ⟨s, hs⟩ := by
    rw [Module.Basis.span_apply]
    rfl
  rw [e1, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  split_ifs with h
  · rw [mul_one]; exact he
  · rw [mul_zero]; simp

theorem submoduleMemSpanIffExistsFinset {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (V : ValuationSubring ℂ) {S : Set T.R} (hS : LinearIndepOn AlgebraicNumbersImpl id S)
    (hTopIffSubmodule : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.coeffEqSupport V ⊤) S) {y : T.R} (hy : y ∈ m.A V ⊤) (e : AlgebraicNumbersImpl)
    (he : V.valuation (e : ℂ) < 1) : SubmoduleSpanCondition_53 V hS (e • y) := by
  obtain ⟨F, t, htS, -, hsum⟩ := Submodule.mem_span_iff_exists_finset_subset.1 ((hTopIffSubmodule y).1 hy)
  rw [← hsum, Finset.smul_sum]
  refine Finset.sum_induction _ (SubmoduleSpanCondition_53 V hS) (fun a b ha hb => hxHy_2 hS ha hb) (zeroMemSubmodule V hS)
    (fun a ha => ?_)
  obtain ⟨d, hd, hHcoordEachIdentity⟩ := Subring.mem_map.1 (F a).2
  have hCombEqSubMem : V.valuation (d : ℂ) ≤ 1 :=
    (V.valuation_le_one_iff _).2 (Subring.mem_inf.1 (Subring.mem_comap.1 hd)).1
  have e2 : e • (F a • a) = (e * d) • a := by
    rw [Subring.smul_def, smul_eq_mul, ← hHcoordEachIdentity, ← Algebra.smul_def, smul_smul]
  rw [e2]
  refine submoduleSpanInProof_39 hS (htS ha) _ ?_
  rw [IntermediateField.coe_mul, map_mul]
  calc V.valuation (e : ℂ) * V.valuation (d : ℂ) ≤ V.valuation (e : ℂ) * 1 :=
        mul_le_mul_of_nonneg_left hCombEqSubMem zero_le
    _ < 1 := by rwa [mul_one]

theorem submoduleSpanInProof_36 {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (V : ValuationSubring ℂ) {S : Set T.R} (hS : LinearIndepOn AlgebraicNumbersImpl id S)
    (hTopIffSubmodule : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.coeffEqSupport V ⊤) S) (x : m.A V ⊤) (hx : x ∈ m.aevalIdentity_2 V ⊤) :
    SubmoduleSpanCondition_53 V hS x.1 := by
  change x ∈ Submodule.span (m.A V ⊤) _ at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, hxb⟩ := hx
    rw [hxb]
    have h := submoduleMemSpanIffExistsFinset m V hS hTopIffSubmodule (one_mem _) b hb
    rwa [Algebra.smul_def, mul_one] at h
  | zero => exact zeroMemSubmodule V hS
  | add x y _ _ hx hy => exact hxHy_2 hS hx hy
  | smul r x _ hx =>
    obtain ⟨hxW, hx'⟩ := hx
    have hrep := congrArg Subtype.val ((Module.Basis.span hS.linearIndependent).linearCombination_repr ⟨x.1, hxW⟩)
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at hrep
    have hx1 : x.1 = ∑ i ∈ ((Module.Basis.span hS.linearIndependent).repr ⟨x.1, hxW⟩).support,
        ((Module.Basis.span hS.linearIndependent).repr ⟨x.1, hxW⟩ i) • (i : T.R) := by
      refine hrep.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [Submodule.coe_smul, Module.Basis.span_apply]
      rfl
    show SubmoduleSpanCondition_53 V hS (r.1 * x.1)
    rw [hx1, Finset.mul_sum]
    refine Finset.sum_induction _ (SubmoduleSpanCondition_53 V hS) (fun a b ha hb => hxHy_2 hS ha hb) (zeroMemSubmodule V hS)
      (fun i _ => ?_)
    rw [mul_smul_comm]
    exact submoduleMemSpanIffExistsFinset m V hS hTopIffSubmodule (mul_mem r.2 ((hTopIffSubmodule _).2 (Submodule.subset_span i.2))) _ (hx' i)

theorem cNeAlgebraMap_6 {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (V : ValuationSubring ℂ) (aevalIdentity_910 : (m.aevalIdentity_2 V ⊤).IsPrime) {S : Set T.R}
    (hS : LinearIndepOn AlgebraicNumbersImpl id S) (hTopIffSubmodule : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.coeffEqSupport V ⊤) S)
    {K : IntermediateField ℚ ℂ} (hSubmoduleIff_3 : ∀ f, f ∈ m.A V K ↔ f ∈ Submodule.span (T.coeffEqSupport V K) S)
    (f : T.R) (hf : f ∈ m.A V K) (rEqZero : f ≠ 0) :
    ∃ c : AlgebraicNumbersImpl, c ≠ 0 ∧ (c : ℂ) ∈ V ∧ (c : ℂ) ∈ K ∧ ∃ g ∈ m.A V K, ∃ hg : g ∈ m.A V ⊤,
      f = algebraMap AlgebraicNumbersImpl T.R c * g ∧ (⟨g, hg⟩ : m.A V ⊤) ∉ m.aevalIdentity_2 V ⊤ := by
  classical
  obtain ⟨F, t, htS, -, hsum⟩ := Submodule.mem_span_iff_exists_finset_subset.1 ((hSubmoduleIff_3 f).1 hf)
  choose B hB uniformPoints_4 using fun a => Subring.mem_map.1 (F a).2
  have hSubringIdentity_52 : ∀ a, (B a : ℂ) ∈ V ∧ (B a : ℂ) ∈ K := fun a => Subring.mem_inf.1 (Subring.mem_comap.1 (hB a))
  have hsum' : ∑ a ∈ t, algebraMap AlgebraicNumbersImpl T.R (B a) * a = f := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Subring.smul_def, smul_eq_mul, uniformPoints_4]
  have ht : t.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact rEqZero (by rw [← hsum']; simp)
  obtain ⟨a₀, ha₀, hmax⟩ := t.exists_max_image (fun a => V.valuation (B a : ℂ)) ht
  have hmax' : ∀ a ∈ t, V.valuation (B a : ℂ) ≤ V.valuation (B a₀ : ℂ) := hmax
  have hc0 : B a₀ ≠ 0 := by
    intro h0
    apply rEqZero
    rw [← hsum']
    refine Finset.sum_eq_zero fun a ha => ?_
    have h1 := hmax' a ha
    rw [h0] at h1
    have h3 : B a = 0 := by simpa using h1
    rw [h3, map_zero, zero_mul]
  have hq : ∀ a ∈ t, ((B a / B a₀ : AlgebraicNumbersImpl) : ℂ) ∈ V := by
    intro a ha
    rw [IntermediateField.coe_div, ← V.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hmax' a ha) zero_le
  have hAlgebraicNumbersMembership : ∀ K' : IntermediateField ℚ ℂ, (∀ a ∈ t, ((B a / B a₀ : AlgebraicNumbersImpl) : ℂ) ∈ K') →
      ∑ a ∈ t, algebraMap AlgebraicNumbersImpl T.R (B a / B a₀) * a ∈ Submodule.span (T.coeffEqSupport V K') S := by
    intro K' hK'
    refine Submodule.sum_mem _ fun a ha => ?_
    have hm : algebraMap AlgebraicNumbersImpl T.R (B a / B a₀) ∈ T.coeffEqSupport V K' :=
      Subring.mem_map.2 ⟨B a / B a₀, Subring.mem_comap.2 (Subring.mem_inf.2 ⟨hq a ha, hK' a ha⟩), rfl⟩
    have e : algebraMap AlgebraicNumbersImpl T.R (B a / B a₀) * a = (⟨_, hm⟩ : T.coeffEqSupport V K') • a := by
      rw [Subring.smul_def, smul_eq_mul]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (htS ha))
  have hToNatIdentity : ∑ a ∈ t, algebraMap AlgebraicNumbersImpl T.R (B a / B a₀) * a ∈ m.A V K :=
    (hSubmoduleIff_3 _).2 (hAlgebraicNumbersMembership K fun a _ => by
      rw [IntermediateField.coe_div]; exact div_mem (hSubringIdentity_52 a).2 (hSubringIdentity_52 a₀).2)
  have hgT : ∑ a ∈ t, algebraMap AlgebraicNumbersImpl T.R (B a / B a₀) * a ∈ m.A V ⊤ :=
    (hTopIffSubmodule _).2 (hAlgebraicNumbersMembership ⊤ fun a _ => IntermediateField.mem_top)
  refine ⟨B a₀, hc0, (hSubringIdentity_52 a₀).1, (hSubringIdentity_52 a₀).2, _, hToNatIdentity, hgT, ?_, ?_⟩
  · rw [Finset.mul_sum, ← hsum']
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : B a₀ * (B a / B a₀) = B a := by field_simp
    rw [← mul_assoc, ← map_mul, e]
  · intro hspImpl
    obtain ⟨hW, hsmImpl⟩ := submoduleSpanInProof_36 m V hS hTopIffSubmodule _ hspImpl
    have hlt := hsmImpl ⟨a₀, htS ha₀⟩
    have e1 : (⟨_, hW⟩ : Submodule.span AlgebraicNumbersImpl (Set.range (fun y : S => id (y : T.R)))) =
        ∑ a ∈ t.attach, (B a.1 / B a₀) • (Module.Basis.span hS.linearIndependent) ⟨a.1, htS a.2⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul, Module.Basis.span_apply, id, Algebra.smul_def]
      exact (Finset.sum_attach t (fun a => algebraMap AlgebraicNumbersImpl T.R (B a / B a₀) * a)).symm
    rw [e1, map_sum] at hlt
    simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finset_sum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul] at hlt
    rw [Finset.sum_eq_single ⟨a₀, ha₀⟩] at hlt
    · rw [Finsupp.single_eq_same, mul_one, div_self hc0] at hlt
      simp at hlt
    · intro b _ hb
      rw [Finsupp.single_eq_of_ne, mul_zero]
      intro h
      apply hb
      exact Subtype.ext (congrArg Subtype.val h).symm
    · intro h
      exact absurd (Finset.mem_attach _ _) h

theorem existsInjectiveIsFractionRing {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ) (y : T.Ω)
    (hy : y ∈ KInProof T K (Set.range m.z)) :
    ∃ f ∈ m.A V K, ∃ g ∈ m.A V K, g ≠ 0 ∧ y = T.ι f / T.ι g := by
  have hι : Function.Injective T.ι := IsFractionRing.injective T.R T.Ω
  have hNeInProof : ∀ g : T.R, g ≠ 0 → T.ι g ≠ 0 := fun g hg h => hg (hι (h.trans (map_zero _).symm))
  induction hy using Subfield.closure_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    rcases hc with hc | ⟨i, rfl⟩
    · obtain ⟨b, hb, rfl⟩ := Subring.mem_map.1 (SetLike.mem_coe.1 hc)
      have hValueEqZero_18 : (b : ℂ) ∈ K := (Subring.mem_inf.1 (Subring.mem_comap.1 hb)).2
      by_cases hbV : (b : ℂ) ∈ V
      · exact ⟨_, algebraMapMembership_56 m V b hbV hValueEqZero_18, 1, one_mem _, one_ne_zero, by rw [map_one, div_one]⟩
      · have hb0Impl : b ≠ 0 := by
          rintro rfl
          exact hbV (by simp)
        have hinv : ((b⁻¹ : AlgebraicNumbersImpl) : ℂ) ∈ V := by
          rw [← V.valuation_le_one_iff, not_le] at hbV
          rw [← V.valuation_le_one_iff, IntermediateField.coe_inv, map_inv₀]
          exact (inv_lt_one_of_one_lt₀ hbV).le
        have hMvPolynomialX : ((b⁻¹ : AlgebraicNumbersImpl) : ℂ) ∈ K := by
          rw [IntermediateField.coe_inv]
          exact inv_mem hValueEqZero_18
        have hR1 : algebraMap AlgebraicNumbersImpl T.R b * algebraMap AlgebraicNumbersImpl T.R b⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hb0Impl, map_one]
        refine ⟨1, one_mem _, _, algebraMapMembership_56 m V _ hinv hMvPolynomialX, right_ne_zero_of_mul_eq_one hR1, ?_⟩
        have h1 : T.ι (algebraMap AlgebraicNumbersImpl T.R b) * T.ι (algebraMap AlgebraicNumbersImpl T.R b⁻¹) = 1 := by
          rw [← map_mul, hR1, map_one]
        rw [map_one, eq_div_iff (right_ne_zero_of_mul_eq_one h1), h1]
    · exact ⟨m.z i, Subring.subset_closure (Or.inr ⟨i, rfl⟩), 1, one_mem _, one_ne_zero,
        by rw [map_one, div_one]⟩
  | one => exact ⟨1, one_mem _, 1, one_mem _, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨f1, hf1, g1, hg1, hg10, rfl⟩ := hx
    obtain ⟨f2, hf2, g2, hg2, hPowIdentity_37, rfl⟩ := hy
    refine ⟨f1 * g2 + f2 * g1, add_mem (mul_mem hf1 hg2) (mul_mem hf2 hg1), g1 * g2, mul_mem hg1 hg2,
      mul_ne_zero hg10 hPowIdentity_37, ?_⟩
    have h1 := hNeInProof g1 hg10
    have h2 := hNeInProof g2 hPowIdentity_37
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp
  | neg x _ hx =>
    obtain ⟨f, hf, g, hg, hg0, rfl⟩ := hx
    exact ⟨-f, neg_mem hf, g, hg, hg0, by rw [map_neg, neg_div]⟩
  | inv x _ hx =>
    obtain ⟨f, hf, g, hg, hg0, rfl⟩ := hx
    by_cases rEqZero : f = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [rEqZero]⟩
    · exact ⟨g, hg, f, hf, rEqZero, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨f1, hf1, g1, hg1, hg10, rfl⟩ := hx
    obtain ⟨f2, hf2, g2, hg2, hPowIdentity_37, rfl⟩ := hy
    exact ⟨f1 * f2, mul_mem hf1 hf2, g1 * g2, mul_mem hg1 hg2, mul_ne_zero hg10 hPowIdentity_37,
      by rw [map_mul, map_mul, div_mul_div_comm]⟩

theorem cNeHf {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (V : ValuationSubring ℂ) (aevalIdentity_910 : (m.aevalIdentity_2 V ⊤).IsPrime) {S : Set T.R}
    (hS : LinearIndepOn AlgebraicNumbersImpl id S) (hTopIffSubmodule : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.coeffEqSupport V ⊤) S)
    {K : IntermediateField ℚ ℂ} (hSubmoduleIff_3 : ∀ f, f ∈ m.A V K ↔ f ∈ Submodule.span (T.coeffEqSupport V K) S)
    {w : ValuationSubring T.Ω} (hw : m.valuationInProof V w) (y : T.Ω) (hy : y ∈ KInProof T K (Set.range m.z)) (hy0 : y ≠ 0) :
    ∃ c : AlgebraicNumbersImpl, c ≠ 0 ∧ (c : ℂ) ∈ K ∧ ∃ f' g' : T.R, ∃ hf' : f' ∈ m.A V ⊤, ∃ hg' : g' ∈ m.A V ⊤,
      (⟨g', hg'⟩ : m.A V ⊤) ∉ m.aevalIdentity_2 V ⊤ ∧ w.valuation (T.ι f') = 1 ∧ w.valuation (T.ι g') = 1 ∧
      y = T.ι (algebraMap AlgebraicNumbersImpl T.R c) * T.ι f' / T.ι g' := by
  have hι : Function.Injective T.ι := IsFractionRing.injective T.R T.Ω
  have honeImpl : ∀ g (hg : g ∈ m.A V ⊤), (⟨g, hg⟩ : m.A V ⊤) ∉ m.aevalIdentity_2 V ⊤ → w.valuation (T.ι g) = 1 := by
    intro g hg hspImpl
    obtain ⟨h1, h2⟩ := hw ⟨g, hg⟩
    exact le_antisymm ((w.valuation_le_one_iff _).2 h1) (not_lt.1 fun h => hspImpl (h2.1 h))
  obtain ⟨f, hf, g, hg, hg0, rfl⟩ := existsInjectiveIsFractionRing m V K y hy
  have rEqZero : f ≠ 0 := by
    rintro rfl
    simp at hy0
  obtain ⟨cf, hMinPosIdentity, -, hValuationEqBy_33, f', -, hMemCarrier, rfl, hMemCarrier_4⟩ := cNeAlgebraMap_6 m V aevalIdentity_910 hS hTopIffSubmodule hSubmoduleIff_3 f hf rEqZero
  obtain ⟨cg, hCgNeMapZero, -, hMemCarrier_2, g', -, hConnectedComponentIn_8, rfl, hMemCarrier_3⟩ := cNeAlgebraMap_6 m V aevalIdentity_910 hS hTopIffSubmodule hSubmoduleIff_3 g hg hg0
  refine ⟨cf / cg, div_ne_zero hMinPosIdentity hCgNeMapZero, by rw [IntermediateField.coe_div]; exact div_mem hValuationEqBy_33 hMemCarrier_2,
    f', g', hMemCarrier, hConnectedComponentIn_8, hMemCarrier_3, honeImpl f' hMemCarrier hMemCarrier_4, honeImpl g' hConnectedComponentIn_8 hMemCarrier_3, ?_⟩
  have hHgIdentity : T.ι g' ≠ 0 := fun h => by
    have h2 := honeImpl g' hConnectedComponentIn_8 hMemCarrier_3
    rw [h, map_zero] at h2
    exact zero_ne_one h2
  have hcg : T.ι (algebraMap AlgebraicNumbersImpl T.R cg) ≠ 0 := fun h =>
    hCgNeMapZero ((algebraMap AlgebraicNumbersImpl T.R).injective ((hι (h.trans (map_zero _).symm)).trans (map_zero _).symm))
  have hc : T.ι (algebraMap AlgebraicNumbersImpl T.R cf) = T.ι (algebraMap AlgebraicNumbersImpl T.R (cf / cg)) * T.ι (algebraMap AlgebraicNumbersImpl T.R cg) := by
    rw [← map_mul, ← map_mul, div_mul_cancel₀ _ hCgNeMapZero]
  rw [map_mul, map_mul, hc]
  field_simp

theorem rangeIdentity_306 {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (V : ValuationSubring ℂ) (aevalIdentity_910 : (m.aevalIdentity_2 V ⊤).IsPrime) {S : Set T.R}
    (hS : LinearIndepOn AlgebraicNumbersImpl id S) (hTopIffSubmodule : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.coeffEqSupport V ⊤) S)
    (K : IntermediateField ℚ ℂ) (hSubmoduleIff_3 : ∀ f, f ∈ m.A V K ↔ f ∈ Submodule.span (T.coeffEqSupport V K) S)
    (π : AlgebraicNumbersImpl) (hK0Membership : π.1 ∈ K) (hValueNeZero : π ≠ 0) (primrecSuccPolynomial : V.valuation π.1 < 1)
    (hVMembership_2 : ∀ a ∈ K, V.valuation a < 1 → a / π.1 ∈ V)
    (w : ValuationSubring T.Ω) (hw : m.valuationInProof V w) (hValuedStrictBound : ∀ y : T.Ω, ∃ j : ℕ, distBound_5 T π ^ j * y ∈ w) :
    LieSubtypeCondition (KInProof T K (.range m.z)) w (distBound_5 T π) ∧ ∀ y ∈ KInProof T K (.range m.z), y ∈ w →
            ∃ a b : m.A V ⊤, b ∉ m.aevalIdentity_2 V ⊤ ∧ y * T.ι b.1 = T.ι a.1 := by
  have hι : Function.Injective T.ι := IsFractionRing.injective T.R T.Ω
  have hMonoIdentity_18 : (π : ℂ) ∈ V := (V.valuation_le_one_iff _).1 primrecSuccPolynomial.le
  have hValuationIdentity_26 : ∀ (c : AlgebraicNumbersImpl) (f' g' : T.R), w.valuation (T.ι f') = 1 → w.valuation (T.ι g') = 1 →
      w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R c) * T.ι f' / T.ι g') = w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R c)) := by
    intro c f' g' h1 h2
    rw [map_div₀, map_mul, h1, h2, mul_one, div_one]
  refine ⟨⟨Subfield.subset_closure ⟨algebraMap AlgebraicNumbersImpl T.R π, Or.inl (Subring.mem_map.2 ⟨π, Subring.mem_comap.2
      (Subring.mem_inf.2 ⟨ValuationSubring.mem_top _, hK0Membership⟩), rfl⟩), rfl⟩, ?_, ?_, ?_, hValuedStrictBound⟩, ?_⟩
  · intro h
    apply hValueNeZero
    exact (algebraMap AlgebraicNumbersImpl T.R).injective ((hι (h.trans (map_zero _).symm)).trans (map_zero _).symm)
  · exact (valuationBound_85 m V aevalIdentity_910 hw π hMonoIdentity_18).2.2 primrecSuccPolynomial
  · intro a ha ha1Impl
    by_cases ha0 : a = 0
    · rw [ha0, map_zero]
      exact zero_le
    obtain ⟨c, hc0, hcKImpl, f', g', hf', hg', -, h1, h2, rfl⟩ := cNeHf m V aevalIdentity_910 hS hTopIffSubmodule hSubmoduleIff_3 hw a ha ha0
    rw [hValuationIdentity_26 c f' g' h1 h2] at ha1Impl ⊢
    have hVc : V.valuation (c : ℂ) < 1 := (valuationIff_112 m V aevalIdentity_910 hw c hc0).2.1 ha1Impl
    have hq : ((c / π : AlgebraicNumbersImpl) : ℂ) ∈ V := by
      rw [IntermediateField.coe_div]
      exact hVMembership_2 _ hcKImpl hVc
    have hle := (valuationBound_85 m V aevalIdentity_910 hw (c / π) hq).1
    have e : T.ι (algebraMap AlgebraicNumbersImpl T.R c) = T.ι (algebraMap AlgebraicNumbersImpl T.R (c / π)) * T.ι (algebraMap AlgebraicNumbersImpl T.R π) := by
      rw [← map_mul, ← map_mul, div_mul_cancel₀ _ hValueNeZero]
    rw [e, map_mul]
    calc w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R (c / π))) * w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R π))
        ≤ 1 * w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R π)) := mul_le_mul_of_nonneg_right hle zero_le
      _ = w.valuation (distBound_5 T π) := one_mul _
  · intro y hy hyw
    by_cases hy0 : y = 0
    · refine ⟨0, 1, fun h => aevalIdentity_910.ne_top ((Ideal.eq_top_iff_one _).2 h), ?_⟩
      rw [hy0, zero_mul]
      simp
    obtain ⟨c, hc0, hcKImpl, f', g', hf', hg', hspImpl, h1, h2, rfl⟩ := cNeHf m V aevalIdentity_910 hS hTopIffSubmodule hSubmoduleIff_3 hw y hy hy0
    have hw1 : w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R c)) ≤ 1 := by
      rw [← hValuationIdentity_26 c f' g' h1 h2]
      exact (w.valuation_le_one_iff _).2 hyw
    have hcVImpl : (c : ℂ) ∈ V := (V.valuation_le_one_iff _).1 ((valuationIff_112 m V aevalIdentity_910 hw c hc0).1.1 hw1)
    refine ⟨⟨algebraMap AlgebraicNumbersImpl T.R c * f', mul_mem (algebraMapMembership_56 m V c hcVImpl IntermediateField.mem_top) hf'⟩,
      ⟨g', hg'⟩, hspImpl, ?_⟩
    have hHgIdentity : T.ι g' ≠ 0 := fun h => by
      rw [h, map_zero] at h2
      exact zero_ne_one h2
    show T.ι (algebraMap AlgebraicNumbersImpl T.R c) * T.ι f' / T.ι g' * T.ι g' = T.ι (algebraMap AlgebraicNumbersImpl T.R c * f')
    rw [div_mul_cancel₀ _ hHgIdentity, map_mul]

def SubgroupValuationSubringCondition_4 : Prop := ∀ (T : subgroupInProof) (m : T.AlgebraicNumbersMatrixIntermediate) (V : ValuationSubring ℂ) (p : ℕ), TwoFamGenSymData m V p → ∀ A ∈ T.Op,
  ∀ u ⊆ T.aevalEqU A, u.Finite → ∃ K₀ : IntermediateField ℚ ℂ, FiniteDimensional ℚ K₀ ∧ ∀ K, K₀ ≤ K →
    FiniteDimensional ℚ K → TotalDegreeTopCondition (KInProof T K (.range m.z)) (KInProof T K (.range m.z ∪ u)) (A.relIndex m.Γ)

def SubgroupValuationSubringCondition_3 : Prop := ∀ (T : subgroupInProof) (m : T.AlgebraicNumbersMatrixIntermediate) (V : ValuationSubring ℂ) (p : ℕ), TwoFamGenSymData m V p →
  ∀ w, m.valuationInProof V w → ∀ π : AlgebraicNumbersImpl, π ≠ 0 → V.valuation (π : ℂ) < 1 → ∀ y : T.Ω, ∃ j : ℕ, distBound_5 T π ^ j * y ∈ w

theorem SubringCondition_7 (hD : SubgroupValuationSubringCondition_4) (hC : SubgroupValuationSubringCondition_3) : SubringSubCondition := by
  refine ⟨subgroupValuationSubring, ?_⟩
  intro T m V p hG A hA u hu hfin
  obtain ⟨hp, intermediateFieldInProof_6, hIntermediateField_7, s, ihxInProof_2, filterInProof_55⟩ := hG
  obtain ⟨K₁, hK₁, hdegImpl⟩ := hD T m V p ⟨hp, intermediateFieldInProof_6, hIntermediateField_7, s, ihxInProof_2, filterInProof_55⟩ A hA u hu hfin
  obtain ⟨S, hS, hTopIffSubmodule⟩ := filterInProof_55.adjoinIffSubmodule
  have hIntermediateFieldNonneg : FiniteDimensional ℚ intermediateFieldInProof_6 := ihxInProof_2.1
  refine ⟨K₁ ⊔ intermediateFieldInProof_6, inferInstance, fun K hK hKf π hK0Membership hValueNeZero primrecSuccPolynomial hVMembership_2 =>
    ⟨hdegImpl K (le_sup_left.trans hK) hKf, fun w hw => ?_⟩⟩
  exact rangeIdentity_306 m V filterInProof_55.adjoinMembership_2 hS (hTopIffSubmodule ⊤ le_top) K (hTopIffSubmodule K (le_sup_right.trans hK)) π hK0Membership hValueNeZero primrecSuccPolynomial hVMembership_2 w hw
    (hC T m V p ⟨hp, intermediateFieldInProof_6, hIntermediateField_7, s, ihxInProof_2, filterInProof_55⟩ w hw π hValueNeZero primrecSuccPolynomial)

section memCarrierInProof_2
open Polynomial

theorem rangeGt_16 {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (f : T.R) : (Set.range (fun g : m.Γ => T.ρ g.1 f)).Finite := by
  obtain ⟨A', hA', hfix⟩ := T.idealMembership_2 f
  have hidx : (A'.subgroupOf m.Γ).index ≠ 0 := m.op.2 A' hA'
  have : (A'.subgroupOf m.Γ).FiniteIndex := ⟨hidx⟩
  let φ : m.Γ ⧸ A'.subgroupOf m.Γ → T.R := Quotient.lift (fun g : m.Γ => T.ρ g.1 f) (by
    intro a b hab
    have hmem : ((a⁻¹ * b : m.Γ) : T.G) ∈ A' := Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 hab)
    have h1 : T.ρ ((a⁻¹ * b : m.Γ) : T.G) f = f := hfix _ hmem
    show T.ρ a.1 f = T.ρ b.1 f
    have hb : b.1 = a.1 * ((a⁻¹ * b : m.Γ) : T.G) := by simp
    rw [hb, map_mul, AlgEquiv.mul_apply, h1])
  have e : Set.range (fun g : m.Γ => T.ρ g.1 f) = Set.range φ := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨QuotientGroup.mk g, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨g, rfl⟩
  rw [e]
  exact Set.finite_range φ

theorem coeffDistinct_13 {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (f : T.R) : ∃ P : Polynomial T.R, P.Monic ∧ P.eval f = 0 ∧
    (∀ i, P.coeff i ∈ Algebra.adjoin AlgebraicNumbersImpl (Set.range m.z)) ∧ (f ≠ 0 → P.coeff 0 ≠ 0) := by
  classical
  have hO : ∀ h, h ∈ (rangeGt_16 m f).toFinset ↔ ∃ g : m.Γ, T.ρ g.1 f = h := fun h => by
    rw [Set.Finite.mem_toFinset]
    rfl
  refine ⟨∏ h ∈ (rangeGt_16 m f).toFinset, (Polynomial.X - Polynomial.C h), monic_prod_of_monic _ _ fun h _ => monic_X_sub_C h,
    ?_, ?_, ?_⟩
  · rw [eval_prod]
    apply Finset.prod_eq_zero ((hO f).2 ⟨1, by simp⟩)
    simp
  · intro i
    refine (m.full _).1 fun g hg => ?_
    have permInProof_11 : (∏ h ∈ (rangeGt_16 m f).toFinset, (Polynomial.X - Polynomial.C h)).map (T.ρ g : T.R →+* T.R) =
        ∏ h ∈ (rangeGt_16 m f).toFinset, (Polynomial.X - Polynomial.C h) := by
      rw [Polynomial.map_prod]
      simp only [Polynomial.map_sub, map_X, map_C]
      refine Finset.prod_nbij (fun h => T.ρ g h) ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨g', rfl⟩ := (hO a).1 ha
        refine (hO _).2 ⟨⟨g, hg⟩ * g', ?_⟩
        simp [map_mul, AlgEquiv.mul_apply]
      · intro a _ b _ hab
        exact (T.ρ g).injective hab
      · intro a ha
        obtain ⟨g', rfl⟩ := (hO a).1 ha
        refine ⟨T.ρ ((⟨g, hg⟩⁻¹ * g' : m.Γ) : T.G) f, (hO _).2 ⟨_, rfl⟩, ?_⟩
        show T.ρ g (T.ρ ((⟨g, hg⟩⁻¹ * g' : m.Γ) : T.G) f) = T.ρ g'.1 f
        rw [← AlgEquiv.mul_apply, ← map_mul]
        simp
      · intro a _
        rfl
    have h2 := congrArg (fun P => P.coeff i) permInProof_11
    simpa [Polynomial.coeff_map] using h2
  · intro rEqZero
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun h hh => ?_
    obtain ⟨g', rfl⟩ := (hO h).1 hh
    simp only [eval_sub, eval_X, eval_C, zero_sub, neg_ne_zero]
    exact fun h0 => rEqZero ((T.ρ g'.1).injective (h0.trans (map_zero _).symm))

end memCarrierInProof_2

theorem valuationGe {p : ℕ} (V : ValuationSubring ℂ) (hvImpl : V.valuation (p : ℂ) < 1) (hp : p.Prime) (π r : AlgebraicNumbersImpl)
    (hValueNeZero : π ≠ 0) (primrecSuccPolynomial : V.valuation (π : ℂ) < 1) : ∃ J : ℕ, ∀ j ≥ J, V.valuation ((π : ℂ) ^ j * r) ≤ 1 := by
  by_cases hr : r = 0
  · exact ⟨0, fun j _ => by simp [hr]⟩
  have hpvImpl : V.valuation (p : ℂ) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hfin : ∀ x : AlgebraicNumbersImpl, FiniteDimensional ℚ (IntermediateField.adjoin ℚ {(x : ℂ)}) := fun x =>
    IntermediateField.adjoin.finiteDimensional (mem_algebraicClosure_iff'.1 x.2)
  have hr0 : (r : ℂ) ≠ 0 := fun h => hr (Subtype.ext h)
  have hAlgebraMapNeRoot_4 : (π : ℂ) ≠ 0 := fun h => hValueNeZero (Subtype.ext h)
  obtain ⟨d, hd⟩ := valuationIdentity_176 V hvImpl hp _ (r : ℂ) (IntermediateField.mem_adjoin_simple_self ℚ _) hr0
  obtain ⟨e, he⟩ := valuationIdentity_176 V hvImpl hp _ (π : ℂ) (IntermediateField.mem_adjoin_simple_self ℚ _) hAlgebraMapNeRoot_4
  set a := (Module.finrank ℚ (IntermediateField.adjoin ℚ {(r : ℂ)})).factorial with mvPowerSeriesSlice
  set c := (Module.finrank ℚ (IntermediateField.adjoin ℚ {(π : ℂ)})).factorial with submoduleInProof_696
  have ha : 0 < a := Nat.factorial_pos _
  have hc : 0 < c := Nat.factorial_pos _
  have he0 : 0 < e := by
    by_contra h
    push Not at h
    have h1 : 1 ≤ V.valuation (p : ℂ) ^ e := one_le_zpow_of_nonpos₀ (zero_lt_iff.2 hpvImpl) hvImpl.le h
    have h2 : V.valuation (π : ℂ) ^ c < 1 := pow_lt_one₀ zero_le primrecSuccPolynomial hc.ne'
    rw [he] at h2
    exact absurd h1 (not_le.2 h2)
  refine ⟨c * d.natAbs, fun j hj => ?_⟩
  have k1Impl : V.valuation (π : ℂ) ^ (j * (a * c)) = V.valuation (p : ℂ) ^ (e * ((j * a : ℕ) : ℤ)) := by
    rw [show j * (a * c) = c * (j * a) by ring, pow_mul, he, zpow_mul, zpow_natCast]
  have k2Impl : V.valuation (r : ℂ) ^ (a * c) = V.valuation (p : ℂ) ^ (d * (c : ℤ)) := by
    rw [pow_mul, hd, zpow_mul, zpow_natCast]
  have h1 : (c : ℤ) * |d| ≤ (j : ℤ) := by
    have h := (Nat.cast_le (α := ℤ)).2 hj
    push_cast at h
    exact h
  have hexpImpl : 0 ≤ e * ((j * a : ℕ) : ℤ) + d * (c : ℤ) := by
    have h2 : -(d * (c : ℤ)) ≤ (c : ℤ) * |d| := by nlinarith [neg_abs_le d, abs_nonneg d]
    have ha1Impl : (1 : ℤ) ≤ a := by exact_mod_cast ha
    have hj0 : (0 : ℤ) ≤ j := by positivity
    have h4 : (j : ℤ) ≤ j * a := by nlinarith
    have h5 : (j : ℤ) * a ≤ e * (j * a) := le_mul_of_one_le_left (by positivity) (by omega)
    have h3 : (j : ℤ) ≤ e * ((j * a : ℕ) : ℤ) := by push_cast; linarith
    linarith
  have hX : V.valuation ((π : ℂ) ^ j * r) ^ (a * c) ≤ 1 ^ (a * c) := by
    rw [one_pow, map_mul, map_pow, mul_pow, ← pow_mul, k1Impl, k2Impl, ← zpow_add₀ hpvImpl]
    exact (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 hpvImpl) hvImpl.le hexpImpl).trans_eq (zpow_zero _)
  exact (pow_le_pow_iff_left₀ zero_le zero_le (Nat.mul_ne_zero ha.ne' hc.ne')).1 hX

theorem xMemW_5 {Ω : Type} [Field Ω] (w : ValuationSubring Ω) (x : Ω) (n : ℕ) (b : ℕ → Ω)
    (hb : ∀ i < n, b i ∈ w) (h : x ^ n + ∑ i ∈ Finset.range n, b i * x ^ i = 0) : x ∈ w := by
  by_contra hx
  rw [← w.valuation_le_one_iff, not_le] at hx
  have hx0 : w.valuation x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hlt : ∀ i ∈ Finset.range n, w.valuation (b i * x ^ i) < w.valuation x ^ n := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [map_mul, map_pow]
    calc w.valuation (b i) * w.valuation x ^ i ≤ 1 * w.valuation x ^ i :=
          mul_le_mul_of_nonneg_right ((w.valuation_le_one_iff _).2 (hb i hi')) zero_le
      _ = w.valuation x ^ i := one_mul _
      _ < w.valuation x ^ n := pow_lt_pow_right₀ hx hi'
  have hs := Valuation.map_sum_lt w.valuation (pow_ne_zero n hx0) hlt
  have he : ∑ i ∈ Finset.range n, b i * x ^ i = - x ^ n := by linear_combination h
  rw [he, Valuation.map_neg, map_pow] at hs
  exact lt_irrefl _ hs

theorem algebraMapGe_11 {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) {p : ℕ} (V : ValuationSubring ℂ) (hvImpl : V.valuation (p : ℂ) < 1)
    (hp : p.Prime) (π : AlgebraicNumbersImpl) (hValueNeZero : π ≠ 0) (primrecSuccPolynomial : V.valuation (π : ℂ) < 1) (c : T.R)
    (hc : c ∈ Algebra.adjoin AlgebraicNumbersImpl (Set.range m.z)) :
    ∃ J : ℕ, ∀ j ≥ J, algebraMap AlgebraicNumbersImpl T.R π ^ j * c ∈ m.A V ⊤ := by
  have hAMembership_3 : algebraMap AlgebraicNumbersImpl T.R π ∈ m.A V ⊤ :=
    algebraMapMembership_56 m V π ((V.valuation_le_one_iff _).1 primrecSuccPolynomial.le) IntermediateField.mem_top
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨0, fun j _ => mul_mem (pow_mem hAMembership_3 j) (Subring.subset_closure (Or.inr ⟨i, rfl⟩))⟩
  | algebraMap r =>
    obtain ⟨J, hJImpl⟩ := valuationGe V hvImpl hp π r hValueNeZero primrecSuccPolynomial
    refine ⟨J, fun j hj => ?_⟩
    rw [← map_pow, ← map_mul]
    refine algebraMapMembership_56 m V _ ?_ IntermediateField.mem_top
    rw [← V.valuation_le_one_iff]
    have h := hJImpl j hj
    push_cast
    exact h
  | add x y _ _ hx hy =>
    obtain ⟨LamAlgebraicNumbersCondition, h1⟩ := hx
    obtain ⟨NumberFieldIsCMCondition, h2⟩ := hy
    exact ⟨max LamAlgebraicNumbersCondition NumberFieldIsCMCondition, fun j hj => by
      rw [mul_add]
      exact add_mem (h1 j (le_of_max_le_left hj)) (h2 j (le_of_max_le_right hj))⟩
  | mul x y _ _ hx hy =>
    obtain ⟨LamAlgebraicNumbersCondition, h1⟩ := hx
    obtain ⟨NumberFieldIsCMCondition, h2⟩ := hy
    refine ⟨LamAlgebraicNumbersCondition + NumberFieldIsCMCondition, fun j hj => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, j = LamAlgebraicNumbersCondition + k := ⟨j - LamAlgebraicNumbersCondition, by omega⟩
    have e : algebraMap AlgebraicNumbersImpl T.R π ^ (LamAlgebraicNumbersCondition + k) * (x * y) =
        (algebraMap AlgebraicNumbersImpl T.R π ^ LamAlgebraicNumbersCondition * x) * (algebraMap AlgebraicNumbersImpl T.R π ^ k * y) := by
      rw [pow_add]
      ring
    rw [e]
    exact mul_mem (h1 LamAlgebraicNumbersCondition le_rfl) (h2 k (by omega))

theorem algebraMapMemW_3 {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) {p : ℕ} (V : ValuationSubring ℂ) (hvImpl : V.valuation (p : ℂ) < 1)
    (hp : p.Prime) (π : AlgebraicNumbersImpl) (hValueNeZero : π ≠ 0) (primrecSuccPolynomial : V.valuation (π : ℂ) < 1)
    {w : ValuationSubring T.Ω} (hw : m.valuationInProof V w) (f : T.R) :
    ∃ J : ℕ, T.ι (algebraMap AlgebraicNumbersImpl T.R π ^ J * f) ∈ w := by
  classical
  obtain ⟨P, hSubringGtMvPolynomial, hPf, hPc, -⟩ := coeffDistinct_13 m f
  choose J hJImpl using fun i => algebraMapGe_11 m V hvImpl hp π hValueNeZero primrecSuccPolynomial (P.coeff i) (hPc i)
  obtain ⟨t, ht⟩ : ∃ t, t = algebraMap AlgebraicNumbersImpl T.R π ^ ((Finset.range P.natDegree).sup J) := ⟨_, rfl⟩
  refine ⟨(Finset.range P.natDegree).sup J, ?_⟩
  rw [← ht]
  apply xMemW_5 w (T.ι (t * f)) P.natDegree (fun i => T.ι (P.coeff i * t ^ (P.natDegree - i)))
  · intro i hi
    have hle : J i ≤ (Finset.range P.natDegree).sup J * (P.natDegree - i) :=
      le_trans (Finset.le_sup (f := J) (Finset.mem_range.2 hi)) (Nat.le_mul_of_pos_right _ (by omega))
    have hmem := hJImpl i _ hle
    have e : P.coeff i * t ^ (P.natDegree - i) =
        algebraMap AlgebraicNumbersImpl T.R π ^ ((Finset.range P.natDegree).sup J * (P.natDegree - i)) * P.coeff i := by
      rw [ht, ← pow_mul, mul_comm]
    show T.ι (P.coeff i * t ^ (P.natDegree - i)) ∈ w
    rw [e]
    exact (hw ⟨_, hmem⟩).1
  · have logHeightLeFinrank : P.eval f = ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * f ^ i := Polynomial.eval_eq_sum_range f
    have key : ∑ i ∈ Finset.range P.natDegree, P.coeff i * t ^ (P.natDegree - i) * (t * f) ^ i + (t * f) ^ P.natDegree =
        t ^ P.natDegree * P.eval f := by
      rw [logHeightLeFinrank, Finset.sum_range_succ, hSubringGtMvPolynomial.coeff_natDegree, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ P.natDegree := le_of_lt (Finset.mem_range.1 hi)
        have e2 : t ^ P.natDegree = t ^ (P.natDegree - i) * t ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
        rw [e2]
        ring
      · ring
    have h0 : ∑ i ∈ Finset.range P.natDegree, P.coeff i * t ^ (P.natDegree - i) * (t * f) ^ i + (t * f) ^ P.natDegree = 0 := by
      rw [key, hPf, mul_zero]
    have h1 := congrArg T.ι h0
    rw [map_add, map_sum, map_zero] at h1
    rw [add_comm]
    simpa only [map_mul, map_pow] using h1

theorem valuationBound_136 {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) {p : ℕ} (V : ValuationSubring ℂ) (hvImpl : V.valuation (p : ℂ) < 1)
    (hp : p.Prime) (π : AlgebraicNumbersImpl) (hValueNeZero : π ≠ 0) (primrecSuccPolynomial : V.valuation (π : ℂ) < 1)
    {w : ValuationSubring T.Ω} (hw : m.valuationInProof V w) (aevalIdentity_910 : (m.aevalIdentity_2 V ⊤).IsPrime) {S : Set T.R}
    (hS : LinearIndepOn AlgebraicNumbersImpl id S) (hTopIffSubmodule : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.coeffEqSupport V ⊤) S)
    (b : T.R) (hb : b ≠ 0) :
    ∃ J : ℕ, w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R π)) ^ J ≤ w.valuation (T.ι b) := by
  obtain ⟨P, hSubringGtMvPolynomial, hPb, hPc, hP0⟩ := coeffDistinct_13 m b
  have hc0 := hP0 hb
  have hQ : b * P.divX.eval b = - P.coeff 0 := by
    have h := congrArg (Polynomial.eval b) (Polynomial.X_mul_divX_add P)
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, hPb] at h
    linear_combination h
  obtain ⟨LamAlgebraicNumbersCondition, hJ1⟩ := algebraMapMemW_3 m V hvImpl hp π hValueNeZero primrecSuccPolynomial hw (P.divX.eval b)
  obtain ⟨NumberFieldIsCMCondition, hJ2⟩ := algebraMapGe_11 m V hvImpl hp π hValueNeZero primrecSuccPolynomial _ (hPc 0)
  have hmem := hJ2 NumberFieldIsCMCondition le_rfl
  have hMem_36 : algebraMap AlgebraicNumbersImpl T.R π ≠ 0 := (map_ne_zero_iff _ (algebraMap AlgebraicNumbersImpl T.R).injective).2 hValueNeZero
  have hNeInProof : algebraMap AlgebraicNumbersImpl T.R π ^ NumberFieldIsCMCondition * P.coeff 0 ≠ 0 := mul_ne_zero (pow_ne_zero _ hMem_36) hc0
  obtain ⟨d, hd0Impl, hCombEqSubMem, -, g', -, hConnectedComponentIn_8, torsionPoints, hspImpl⟩ := cNeAlgebraMap_6 m V aevalIdentity_910 hS hTopIffSubmodule hTopIffSubmodule _ hmem hNeInProof
  have hDetEqOne : w.valuation (T.ι g') = 1 := by
    obtain ⟨h1, h2⟩ := hw ⟨g', hConnectedComponentIn_8⟩
    exact le_antisymm ((w.valuation_le_one_iff _).2 h1) (not_lt.1 fun h => hspImpl (h2.1 h))
  obtain ⟨IdealCondition, idealCondition⟩ := valuationGe V hvImpl hp π d⁻¹ hValueNeZero primrecSuccPolynomial
  have hq : ((π ^ IdealCondition * d⁻¹ : AlgebraicNumbersImpl) : ℂ) ∈ V := by
    rw [← V.valuation_le_one_iff]
    have h := idealCondition IdealCondition le_rfl
    push_cast
    exact h
  have hle3 := (valuationBound_85 m V aevalIdentity_910 hw (π ^ IdealCondition * d⁻¹) hq).1
  have hx1 : w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R π)) ≤ 1 :=
    (valuationBound_85 m V aevalIdentity_910 hw π ((V.valuation_le_one_iff _).1 primrecSuccPolynomial.le)).1
  have hA : w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R π)) ^ IdealCondition ≤ w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R d)) := by
    have e : T.ι (algebraMap AlgebraicNumbersImpl T.R π) ^ IdealCondition = T.ι (algebraMap AlgebraicNumbersImpl T.R (π ^ IdealCondition * d⁻¹)) * T.ι (algebraMap AlgebraicNumbersImpl T.R d) := by
      rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, mul_assoc, inv_mul_cancel₀ hd0Impl, mul_one]
    rw [← map_pow, e, map_mul]
    calc w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R (π ^ IdealCondition * d⁻¹))) * w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R d))
        ≤ 1 * w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R d)) := mul_le_mul_of_nonneg_right hle3 zero_le
      _ = _ := one_mul _
  have hB : w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R d)) =
      w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R π)) ^ NumberFieldIsCMCondition * (w.valuation (T.ι b) * w.valuation (T.ι (P.divX.eval b))) := by
    have e1 := congrArg (fun x => w.valuation (T.ι x)) torsionPoints
    simp only [map_mul, map_pow, hDetEqOne, mul_one] at e1
    rw [← e1]
    have e2 : P.coeff 0 = -(b * P.divX.eval b) := by rw [hQ, neg_neg]
    rw [e2, map_neg, Valuation.map_neg, map_mul, map_mul]
  have h1 : w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R π)) ^ LamAlgebraicNumbersCondition * w.valuation (T.ι (P.divX.eval b)) ≤ 1 := by
    have h := (w.valuation_le_one_iff _).2 hJ1
    simp only [map_mul, map_pow] at h
    exact h
  refine ⟨IdealCondition + LamAlgebraicNumbersCondition, ?_⟩
  calc w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R π)) ^ (IdealCondition + LamAlgebraicNumbersCondition)
      = w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R π)) ^ IdealCondition * w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R π)) ^ LamAlgebraicNumbersCondition := pow_add _ _ _
    _ ≤ (w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R π)) ^ NumberFieldIsCMCondition * (w.valuation (T.ι b) * w.valuation (T.ι (P.divX.eval b)))) *
        w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R π)) ^ LamAlgebraicNumbersCondition := mul_le_mul_of_nonneg_right (hB ▸ hA) zero_le
    _ = (w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R π)) ^ NumberFieldIsCMCondition * w.valuation (T.ι b)) *
        (w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R π)) ^ LamAlgebraicNumbersCondition * w.valuation (T.ι (P.divX.eval b))) := by ac_rfl
    _ ≤ (w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R π)) ^ NumberFieldIsCMCondition * w.valuation (T.ι b)) * 1 :=
        mul_le_mul_of_nonneg_left h1 zero_le
    _ = w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R π)) ^ NumberFieldIsCMCondition * w.valuation (T.ι b) := mul_one _
    _ ≤ 1 * w.valuation (T.ι b) := mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le hx1) zero_le
    _ = w.valuation (T.ι b) := one_mul _

theorem intermediateFieldValuation : SubgroupValuationSubringCondition_3 := by
  intro T m V p hG w hw π hValueNeZero primrecSuccPolynomial y
  obtain ⟨hp, intermediateFieldInProof_6, hIntermediateField_7, s, ihxInProof_2, filterInProof_55⟩ := hG
  obtain ⟨S, hS, hTopIffSubmodule⟩ := filterInProof_55.adjoinIffSubmodule
  have hvImpl : V.valuation (p : ℂ) < 1 := filterInProof_55.existsMvPolynomialTotalDegree.1
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := T.R) y
  have hb0Impl : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hι : Function.Injective T.ι := IsFractionRing.injective T.R T.Ω
  have complexInProof_10 : T.ι b ≠ 0 := fun h => hb0Impl (hι (h.trans (map_zero _).symm))
  obtain ⟨LamAlgebraicNumbersCondition, hJ1⟩ := algebraMapMemW_3 m V hvImpl hp π hValueNeZero primrecSuccPolynomial hw a
  obtain ⟨NumberFieldIsCMCondition, hJ2⟩ := valuationBound_136 m V hvImpl hp π hValueNeZero primrecSuccPolynomial hw filterInProof_55.adjoinMembership_2 hS (hTopIffSubmodule ⊤ le_top) b hb0Impl
  refine ⟨LamAlgebraicNumbersCondition + NumberFieldIsCMCondition, ?_⟩
  rw [← w.valuation_le_one_iff]
  have e : distBound_5 T π ^ (LamAlgebraicNumbersCondition + NumberFieldIsCMCondition) * (T.ι a / T.ι b) =
      T.ι (algebraMap AlgebraicNumbersImpl T.R π ^ LamAlgebraicNumbersCondition * a) * (T.ι (algebraMap AlgebraicNumbersImpl T.R π) ^ NumberFieldIsCMCondition / T.ι b) := by
    rw [map_mul, map_pow, pow_add]
    ring
  rw [e, map_mul, map_div₀, map_pow]
  have h1 := (w.valuation_le_one_iff _).2 hJ1
  have h2 : w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R π)) ^ NumberFieldIsCMCondition / w.valuation (T.ι b) ≤ 1 :=
    div_le_one_of_le₀ hJ2 zero_le
  calc w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R π ^ LamAlgebraicNumbersCondition * a)) *
        (w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R π)) ^ NumberFieldIsCMCondition / w.valuation (T.ι b))
      ≤ 1 * (w.valuation (T.ι (algebraMap AlgebraicNumbersImpl T.R π)) ^ NumberFieldIsCMCondition / w.valuation (T.ι b)) :=
        mul_le_mul_of_nonneg_right h1 zero_le
    _ ≤ 1 := by rw [one_mul]; exact h2

theorem subringCondition_29 (hD : SubgroupValuationSubringCondition_4) : SubringSubCondition := SubringCondition_7 hD intermediateFieldValuation

end memCarrierInProof

section memCarrierInProof_3
open Polynomial

theorem subfieldClosureMonoLe_2 (T : subgroupInProof) {K K' : IntermediateField ℚ ℂ} (h : K ≤ K') (u : Set T.R) :
    KInProof T K u ≤ KInProof T K' u := by
  apply Subfield.closure_mono
  apply Set.image_mono
  apply Set.union_subset_union_left
  rintro _ ⟨b, hb, rfl⟩
  refine ⟨b, ?_, rfl⟩
  simp only [Subring.mem_carrier, Subring.mem_comap, Subring.mem_inf] at hb ⊢
  exact ⟨hb.1, h hb.2⟩

theorem finiteDimensionalMembership_5 (T : subgroupInProof) (u : Set T.R) (y : T.Ω) (hy : y ∈ KInProof T ⊤ u) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ y ∈ KInProof T K u := by
  let ι' := {K : IntermediateField ℚ ℂ // FiniteDimensional ℚ K}
  have hdir : Directed (· ≤ ·) (fun K : ι' => KInProof T K.1 u) := by
    intro K1 K2
    have := K1.2
    have := K2.2
    exact ⟨⟨K1.1 ⊔ K2.1, inferInstance⟩, subfieldClosureMonoLe_2 T le_sup_left u, subfieldClosureMonoLe_2 T le_sup_right u⟩
  have hle : KInProof T ⊤ u ≤ ⨆ K : ι', KInProof T K.1 u := by
    apply Subfield.closure_le.2
    rintro _ ⟨c, hc, rfl⟩
    rcases hc with hc | hc
    · obtain ⟨b, -, rfl⟩ := hc
      have hb : IsAlgebraic ℚ (b : ℂ) := mem_algebraicClosure_iff.1 b.2
      have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {(b : ℂ)}) :=
        IntermediateField.adjoin.finiteDimensional hb.isIntegral
      refine (le_iSup (fun K : ι' => KInProof T K.1 u) ⟨IntermediateField.adjoin ℚ {(b : ℂ)}, inferInstance⟩)
        (Subfield.subset_closure ⟨algebraMap AlgebraicNumbersImpl T.R b, Or.inl ⟨b, ?_, rfl⟩, rfl⟩)
      simp only [Subring.mem_carrier, Subring.mem_comap, Subring.mem_inf]
      exact ⟨ValuationSubring.mem_top _, IntermediateField.mem_adjoin_simple_self ℚ (b : ℂ)⟩
    · exact (le_iSup (fun K : ι' => KInProof T K.1 u) ⟨⊥, inferInstance⟩)
        (Subfield.subset_closure ⟨c, Or.inr hc, rfl⟩)
  have : Nonempty ι' := ⟨⟨⊥, inferInstance⟩⟩
  obtain ⟨K, hK⟩ := (Subfield.mem_iSup_of_directed hdir).1 (hle hy)
  exact ⟨K.1, K.2, hK⟩

theorem finiteDimensionalMembership_6 (T : subgroupInProof) (u : Set T.R) (Y : Set T.Ω) (hY : Y.Finite) (h : Y ⊆ KInProof T ⊤ u) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ ∀ y ∈ Y, y ∈ KInProof T K u := by
  haveI : Finite Y := hY.to_subtype
  choose subringInProof_43 hKs hy' using fun y : Y => finiteDimensionalMembership_5 T u y.1 (h y.2)
  haveI : ∀ y, FiniteDimensional ℚ (subringInProof_43 y) := hKs
  exact ⟨⨆ y, subringInProof_43 y, inferInstance, fun y hy => subfieldClosureMonoLe_2 T (le_iSup subringInProof_43 ⟨y, hy⟩) u (hy' ⟨y, hy⟩)⟩

theorem unionBound_2 (T : subgroupInProof) (K : IntermediateField ℚ ℂ) (z u : Set T.R) : KInProof T K z ≤ KInProof T K (z ∪ u) :=
  Subfield.closure_mono (Set.image_mono (Set.union_subset_union_right _ Set.subset_union_left))

theorem rangeGt_15 {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (f : T.R) : (Set.range (fun g : m.Γ => T.ρ g.1 f)).Finite := by
  obtain ⟨A', hA', hfix⟩ := T.idealMembership_2 f
  have hidx : (A'.subgroupOf m.Γ).index ≠ 0 := m.op.2 A' hA'
  have : (A'.subgroupOf m.Γ).FiniteIndex := ⟨hidx⟩
  let φ : m.Γ ⧸ A'.subgroupOf m.Γ → T.R := Quotient.lift (fun g : m.Γ => T.ρ g.1 f) (by
    intro a b hab
    have hmem : ((a⁻¹ * b : m.Γ) : T.G) ∈ A' := Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 hab)
    have h1 : T.ρ ((a⁻¹ * b : m.Γ) : T.G) f = f := hfix _ hmem
    show T.ρ a.1 f = T.ρ b.1 f
    have hb : b.1 = a.1 * ((a⁻¹ * b : m.Γ) : T.G) := by simp
    rw [hb, map_mul, AlgEquiv.mul_apply, h1])
  have e : Set.range (fun g : m.Γ => T.ρ g.1 f) = Set.range φ := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨QuotientGroup.mk g, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨g, rfl⟩
  rw [e]
  exact Set.finite_range φ

theorem rangeGtLeRelIndex {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (A : Subgroup T.G) (hA : A ∈ T.Op) (f : T.R)
    (hf : ∀ g ∈ m.Γ, g ∈ A → T.ρ g f = f) :
    (rangeGt_15 m f).toFinset.card ≤ A.relIndex m.Γ := by
  classical
  have hidx : (A.subgroupOf m.Γ).index ≠ 0 := m.op.2 A hA
  have : (A.subgroupOf m.Γ).FiniteIndex := ⟨hidx⟩
  letI := (A.subgroupOf m.Γ).fintypeQuotientOfFiniteIndex
  let φ : m.Γ ⧸ A.subgroupOf m.Γ → T.R := Quotient.lift (fun g : m.Γ => T.ρ g.1 f) (by
    intro a b hab
    have hmem : ((a⁻¹ * b : m.Γ) : T.G) ∈ A := Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 hab)
    have h1 : T.ρ ((a⁻¹ * b : m.Γ) : T.G) f = f := hf _ (a⁻¹ * b).2 hmem
    show T.ρ a.1 f = T.ρ b.1 f
    have hb : b.1 = a.1 * ((a⁻¹ * b : m.Γ) : T.G) := by simp
    rw [hb, map_mul, AlgEquiv.mul_apply, h1])
  have e : (rangeGt_15 m f).toFinset = Finset.univ.image φ := by
    ext x
    rw [Set.Finite.mem_toFinset, Finset.mem_image]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨QuotientGroup.mk g, Finset.mem_univ _, rfl⟩
    · rintro ⟨q, -, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨g, rfl⟩
  rw [e]
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
  exact le_rfl

theorem coeffNeNatDegree {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (f : T.R) : ∃ P : Polynomial T.R, P.Monic ∧ P.eval f = 0 ∧
    (∀ i, P.coeff i ∈ Algebra.adjoin AlgebraicNumbersImpl (Set.range m.z)) ∧ (f ≠ 0 → P.coeff 0 ≠ 0) ∧
    P.natDegree = (rangeGt_15 m f).toFinset.card := by
  classical
  have hO : ∀ h, h ∈ (rangeGt_15 m f).toFinset ↔ ∃ g : m.Γ, T.ρ g.1 f = h := fun h => by
    rw [Set.Finite.mem_toFinset]
    rfl
  refine ⟨∏ h ∈ (rangeGt_15 m f).toFinset, (Polynomial.X - Polynomial.C h), monic_prod_of_monic _ _ fun h _ => monic_X_sub_C h,
    ?_, ?_, ?_, ?_⟩
  · rw [eval_prod]
    apply Finset.prod_eq_zero ((hO f).2 ⟨1, by simp⟩)
    simp
  · intro i
    refine (m.full _).1 fun g hg => ?_
    have permInProof_11 : (∏ h ∈ (rangeGt_15 m f).toFinset, (Polynomial.X - Polynomial.C h)).map (T.ρ g : T.R →+* T.R) =
        ∏ h ∈ (rangeGt_15 m f).toFinset, (Polynomial.X - Polynomial.C h) := by
      rw [Polynomial.map_prod]
      simp only [Polynomial.map_sub, map_X, map_C]
      refine Finset.prod_nbij (fun h => T.ρ g h) ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨g', rfl⟩ := (hO a).1 ha
        refine (hO _).2 ⟨⟨g, hg⟩ * g', ?_⟩
        simp [map_mul, AlgEquiv.mul_apply]
      · intro a _ b _ hab
        exact (T.ρ g).injective hab
      · intro a ha
        obtain ⟨g', rfl⟩ := (hO a).1 ha
        refine ⟨T.ρ ((⟨g, hg⟩⁻¹ * g' : m.Γ) : T.G) f, (hO _).2 ⟨_, rfl⟩, ?_⟩
        show T.ρ g (T.ρ ((⟨g, hg⟩⁻¹ * g' : m.Γ) : T.G) f) = T.ρ g'.1 f
        rw [← AlgEquiv.mul_apply, ← map_mul]
        simp
      · intro a _
        rfl
    have h2 := congrArg (fun P => P.coeff i) permInProof_11
    simpa [Polynomial.coeff_map] using h2
  · intro rEqZero
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun h hh => ?_
    obtain ⟨g', rfl⟩ := (hO h).1 hh
    simp only [eval_sub, eval_X, eval_C, zero_sub, neg_ne_zero]
    exact fun h0 => rEqZero ((T.ρ g'.1).injective (h0.trans (map_zero _).symm))
  · rw [natDegree_prod_of_monic]
    · simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    · intro h _
      exact monic_X_sub_C h

def subalgebraAlgebraicNumbers {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (A : Subgroup T.G) : Subalgebra AlgebraicNumbersImpl T.R where
  carrier := {f | ∀ g ∈ m.Γ, g ∈ A → T.ρ g f = f}
  mul_mem' := by
    intro a b ha hb g hg hgA
    rw [map_mul, ha g hg hgA, hb g hg hgA]
  add_mem' := by
    intro a b ha hb g hg hgA
    rw [map_add, ha g hg hgA, hb g hg hgA]
  algebraMap_mem' := by
    intro c g _ _
    exact AlgEquiv.commutes _ c

theorem adjoinBound_4 {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (A : Subgroup T.G) :
    Algebra.adjoin AlgebraicNumbersImpl (Set.range m.z) ≤ subalgebraAlgebraicNumbers m A := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩ g hg _
  exact (m.full (m.z i)).2 (Algebra.subset_adjoin ⟨i, rfl⟩) g hg

theorem evalMemS_2 {T : subgroupInProof} (S : Subalgebra AlgebraicNumbersImpl T.R) (P : Polynomial T.R) (hP : ∀ i, P.coeff i ∈ S)
    (x : T.R) (hx : x ∈ S) : P.eval x ∈ S := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hP i) (pow_mem hx _)

theorem adjoinNeZero {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (A : Subgroup T.G) (b : T.R) (hb : b ∈ subalgebraAlgebraicNumbers m A) (hb0Impl : b ≠ 0) :
    ∃ c ∈ subalgebraAlgebraicNumbers m A, b * c ∈ Algebra.adjoin AlgebraicNumbersImpl (Set.range m.z) ∧ b * c ≠ 0 := by
  obtain ⟨P, -, hP, hc, h0, -⟩ := coeffNeNatDegree m b
  have h2 := congrArg (eval b) (divX_mul_X_add P)
  rw [eval_add, eval_mul, eval_X, eval_C, hP] at h2
  have h3 : b * -(P.divX.eval b) = P.coeff 0 := by linear_combination -h2
  refine ⟨-(P.divX.eval b), neg_mem (evalMemS_2 _ _ ?_ b hb), ?_, ?_⟩
  · intro i
    rw [coeff_divX]
    exact adjoinBound_4 m A (hc _)
  · rw [h3]; exact hc 0
  · rw [h3]; exact h0 hb0Impl

theorem rangeMembership_36 {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (x : T.R) (hx : x ∈ Algebra.adjoin AlgebraicNumbersImpl (Set.range m.z)) :
    T.ι x ∈ KInProof T ⊤ (Set.range m.z) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Subfield.subset_closure ⟨x, Or.inr hx, rfl⟩
  | algebraMap r =>
    refine Subfield.subset_closure ⟨algebraMap AlgebraicNumbersImpl T.R r, Or.inl ⟨r, ?_, rfl⟩, rfl⟩
    simp only [Subring.mem_carrier, Subring.mem_comap, Subring.mem_inf]
    exact ⟨ValuationSubring.mem_top _, IntermediateField.mem_top (F := ℚ) (E := ℂ)⟩
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem monicEqCoeff {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (A : Subgroup T.G) (hA : A ∈ T.Op) (u : Set T.R) (hu : u ⊆ T.aevalEqU A)
    (θ : T.Ω) (hθ : θ ∈ KInProof T ⊤ (Set.range m.z ∪ u)) :
    ∃ p : Polynomial T.Ω, p.Monic ∧ p.natDegree ≤ A.relIndex m.Γ ∧ p.eval θ = 0 ∧
      ∀ i, p.coeff i ∈ KInProof T ⊤ (Set.range m.z) := by
  have hN : 1 ≤ A.relIndex m.Γ := Nat.one_le_iff_ne_zero.2 (m.op.2 A hA)
  have hι : Function.Injective T.ι := IsFractionRing.injective T.R T.Ω
  have hX : (T.coeffEqSupport ⊤ ⊤ : Set T.R) ∪ (Set.range m.z ∪ u) ⊆ subalgebraAlgebraicNumbers m A := by
    rintro x (hx | hx | hx)
    · obtain ⟨r, -, rfl⟩ := Subring.mem_map.1 (SetLike.mem_coe.1 hx)
      exact Subalgebra.algebraMap_mem _ r
    · exact adjoinBound_4 m A (Algebra.subset_adjoin hx)
    · intro g _ hgA
      exact hu hx g hgA
  have hclImpl : Subring.closure (T.ι '' ((T.coeffEqSupport ⊤ ⊤ : Set T.R) ∪ (Set.range m.z ∪ u))) ≤
      (subalgebraAlgebraicNumbers m A).toSubring.map T.ι := by
    refine Subring.closure_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Subring.mem_map.2 ⟨x, hX hx, rfl⟩
  obtain ⟨y, hy, w, hw, rfl⟩ := Subfield.mem_closure_iff.1 hθ
  obtain ⟨a, ha, rfl⟩ := Subring.mem_map.1 (hclImpl hy)
  obtain ⟨b, hb, rfl⟩ := Subring.mem_map.1 (hclImpl hw)
  by_cases hb0Impl : b = 0
  · subst hb0Impl
    refine ⟨X, monic_X, by rw [natDegree_X]; exact hN, by simp, fun i => ?_⟩
    rw [coeff_X]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  obtain ⟨c, hc, hn, hn0Impl⟩ := adjoinNeZero m A b hb hb0Impl
  have hc0 : c ≠ 0 := fun h => hn0Impl (by rw [h, mul_zero])
  have hfx : a * c ∈ subalgebraAlgebraicNumbers m A := mul_mem ha hc
  obtain ⟨P, hSubringGtMvPolynomial, hP, hPc, -, hNatDegreeLeN⟩ := coeffNeNatDegree m (a * c)
  have hcard := rangeGtLeRelIndex m A hA (a * c) hfx
  have hMapNeZeroIffDistinct_5 : T.ι (b * c) ≠ 0 := fun h => hn0Impl (hι (h.trans (map_zero _).symm))
  have hAlgebraMapEqAeval_4 : T.ι c ≠ 0 := fun h => hc0 (hι (h.trans (map_zero _).symm))
  have hArgIdentity_2 : T.ι a / T.ι b = (T.ι (b * c))⁻¹ * T.ι (a * c) := by
    rw [inv_mul_eq_div, map_mul, map_mul, mul_div_mul_right _ _ hAlgebraMapEqAeval_4]
  refine ⟨scaleRoots (P.map T.ι) (T.ι (b * c))⁻¹, (monic_scaleRoots_iff _).2 (hSubringGtMvPolynomial.map _), ?_, ?_, ?_⟩
  · rw [natDegree_scaleRoots, natDegree_map_eq_of_injective hι, hNatDegreeLeN]
    exact hcard
  · rw [hArgIdentity_2]
    have h := scaleRoots_eval₂_mul (RingHom.id T.Ω) (T.ι (a * c)) (T.ι (b * c))⁻¹ (p := P.map T.ι)
    have h' : eval ((T.ι (b * c))⁻¹ * T.ι (a * c)) (scaleRoots (P.map T.ι) (T.ι (b * c))⁻¹) =
        (T.ι (b * c))⁻¹ ^ (P.map T.ι).natDegree * eval (T.ι (a * c)) (P.map T.ι) := h
    rw [h', eval_map, eval₂_hom, hP, map_zero, mul_zero]
  · intro i
    rw [coeff_scaleRoots, coeff_map]
    exact mul_mem (rangeMembership_36 m _ (hPc i)) (pow_mem (inv_mem (rangeMembership_36 m _ hn)) _)

theorem isIntegralLeRelIndex {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (A : Subgroup T.G) (hA : A ∈ T.Op) (u : Set T.R) (hu : u ⊆ T.aevalEqU A)
    (θ : T.Ω) (hθ : θ ∈ KInProof T ⊤ (Set.range m.z ∪ u)) :
    IsIntegral (KInProof T ⊤ (Set.range m.z)) θ ∧ (minpoly (KInProof T ⊤ (Set.range m.z)) θ).natDegree ≤ A.relIndex m.Γ := by
  obtain ⟨p, hpmImpl, hpd, hp0, hpc⟩ := monicEqCoeff m A hA u hu θ hθ
  have hl : p ∈ Polynomial.lifts (algebraMap (KInProof T ⊤ (Set.range m.z)) T.Ω) :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun n => ⟨⟨p.coeff n, hpc n⟩, rfl⟩
  obtain ⟨q, hqp, hNatDegreeStrictBound, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hpmImpl
  have hq0Impl : Polynomial.aeval θ q = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hqp, hp0]
  refine ⟨⟨q, hqm, by rw [← Polynomial.aeval_def]; exact hq0Impl⟩, ?_⟩
  refine le_trans (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hqm.ne_zero hq0Impl)) ?_
  rw [hNatDegreeStrictBound]
  exact hpd


theorem existsIntermediateFieldFinite_3 {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (A : Subgroup T.G) (hA : A ∈ T.Op) (u : Set T.R) (hu : u ⊆ T.aevalEqU A)
    (hfin : u.Finite) : ∃ K₀ : IntermediateField ℚ ℂ, FiniteDimensional ℚ K₀ ∧ ∀ K, K₀ ≤ K →
    FiniteDimensional ℚ K → TotalDegreeTopCondition (KInProof T K (.range m.z)) (KInProof T K (.range m.z ∪ u)) (A.relIndex m.Γ) := by
  classical
  haveI : CharZero T.Ω := charZero_of_injective_ringHom
    (f := ((algebraMap T.R T.Ω).comp (algebraMap AlgebraicNumbersImpl T.R)).comp (algebraMap ℚ AlgebraicNumbersImpl)) (RingHom.injective _)
  set F := KInProof T ⊤ (Set.range m.z) with hF
  haveI : CharZero F := charZero_of_inj_zero fun n h => by
    have h' := congrArg F.subtype h
    rw [map_natCast, map_zero] at h'
    exact Nat.cast_eq_zero.1 h'
  have hmem : ∀ x ∈ u, T.ι x ∈ KInProof T ⊤ (Set.range m.z ∪ u) := fun x hx =>
    Subfield.subset_closure ⟨x, Or.inr (Or.inr hx), rfl⟩
  let E : IntermediateField F T.Ω := IntermediateField.adjoin F (T.ι '' u)
  haveI : Finite (T.ι '' u) := (hfin.image _).to_subtype
  have hint : ∀ x ∈ T.ι '' u, IsIntegral F x := by
    rintro _ ⟨x, hx, rfl⟩
    exact (isIntegralLeRelIndex m A hA u hu _ (hmem x hx)).1
  haveI : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin hint
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F E
  have hIsIntegralIdentity_21 : IntermediateField.adjoin F {(α : T.Ω)} = E := by
    simpa only [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] using
      congrArg IntermediateField.lift hα
  have hSubmoduleLeM : ∀ x : F, algebraMap F T.Ω x ∈ KInProof T ⊤ (Set.range m.z ∪ u) := fun x =>
    unionBound_2 T ⊤ _ u x.2
  have liminfInProof : E ≤ (KInProof T ⊤ (Set.range m.z ∪ u)).toIntermediateField hSubmoduleLeM := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hmem x hx
  have eNNRealOfReal_10 : (α : T.Ω) ∈ KInProof T ⊤ (Set.range m.z ∪ u) := liminfInProof α.2
  obtain ⟨hIsIntegralIdentity_6, hMvPolynomialIdentity_22⟩ := isIntegralLeRelIndex m A hA u hu _ eNNRealOfReal_10
  have hq : ∀ x ∈ u, ∃ q : Polynomial F, Polynomial.aeval (α : T.Ω) q = T.ι x := by
    intro x hx
    have h1 : T.ι x ∈ IntermediateField.adjoin F {(α : T.Ω)} := by
      rw [hIsIntegralIdentity_21]
      exact IntermediateField.subset_adjoin F _ ⟨x, hx, rfl⟩
    have h2 : T.ι x ∈ (IntermediateField.adjoin F {(α : T.Ω)}).toSubalgebra := h1
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hIsIntegralIdentity_6.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at h2
    obtain ⟨q, hq⟩ := (AlgHom.mem_range _).1 h2
    exact ⟨q, hq⟩
  choose! q hq using hq
  set μ := minpoly F (α : T.Ω) with hμ
  let Y : Set T.Ω := Set.range (fun i : Fin (μ.natDegree + 1) => ((μ.coeff i : F) : T.Ω)) ∪
    ⋃ x ∈ u, Set.range (fun i : Fin ((q x).natDegree + 1) => (((q x).coeff i : F) : T.Ω))
  have matroidIsBaseIff : Y.Finite := (Set.finite_range _).union (hfin.biUnion fun x _ => Set.finite_range _)
  have edgeInProof_8 : Y ⊆ KInProof T ⊤ (Set.range m.z) := by
    rintro y (⟨i, rfl⟩ | hy)
    · exact (μ.coeff i).2
    · obtain ⟨x, -, i, rfl⟩ := Set.mem_iUnion₂.1 hy
      exact ((q x).coeff i).2
  obtain ⟨K₀, hMemCarrier_6, hK₀⟩ := finiteDimensionalMembership_6 T _ Y matroidIsBaseIff edgeInProof_8
  refine ⟨K₀, hMemCarrier_6, fun K hK _ => ?_⟩
  set AlgebraicIndependentCardCondition := KInProof T K (Set.range m.z) with iteratedDerivInProof_2
  have hValuationEqBy_4 : ∀ y ∈ Y, y ∈ AlgebraicIndependentCardCondition := fun y hy => subfieldClosureMonoLe_2 T hK _ (hK₀ y hy)
  have hCoeffEqBy_30 : ∀ n, ((μ.coeff n : F) : T.Ω) ∈ AlgebraicIndependentCardCondition := by
    intro n
    by_cases hn : n ≤ μ.natDegree
    · exact hValuationEqBy_4 _ (Or.inl ⟨⟨n, Nat.lt_succ_of_le hn⟩, rfl⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hn)]
      exact zero_mem _
  have hPowBound_79 : ∀ x ∈ u, ∀ n, (((q x).coeff n : F) : T.Ω) ∈ AlgebraicIndependentCardCondition := by
    intro x hx n
    by_cases hn : n ≤ (q x).natDegree
    · exact hValuationEqBy_4 _ (Or.inr (Set.mem_iUnion₂.2 ⟨x, hx, ⟨n, Nat.lt_succ_of_le hn⟩, rfl⟩))
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hn)]
      exact zero_mem _
  have hl : μ.map (algebraMap F T.Ω) ∈ Polynomial.lifts (algebraMap AlgebraicIndependentCardCondition T.Ω) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hCoeffEqBy_30 n⟩, by rw [coeff_map]; rfl⟩
  obtain ⟨hSubalgebraEqForallFinTwo, hPolynomialLiftsAndNatDegreeEqAnd_4, hPolynomialLiftsAndNatDegreeEqAnd_7, hPolynomialLiftsAndNatDegreeEqAnd_2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl ((minpoly.monic hIsIntegralIdentity_6).map _)
  have hPolynomialIdentity_54 : Polynomial.aeval (α : T.Ω) hSubalgebraEqForallFinTwo = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hPolynomialLiftsAndNatDegreeEqAnd_4, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval F (α : T.Ω)
  have hIsIntegralEqPolynomial_3 : IsIntegral AlgebraicIndependentCardCondition (α : T.Ω) := ⟨hSubalgebraEqForallFinTwo, hPolynomialLiftsAndNatDegreeEqAnd_2, by rw [← Polynomial.aeval_def]; exact hPolynomialIdentity_54⟩
  have hdk : hSubalgebraEqForallFinTwo.natDegree = μ.natDegree := by
    rw [hPolynomialLiftsAndNatDegreeEqAnd_7, natDegree_map]
  have hDPos : 0 < μ.natDegree := minpoly.natDegree_pos hIsIntegralIdentity_6
  have hsub : KInProof T K (Set.range m.z ∪ u) ≤ (IntermediateField.adjoin AlgebraicIndependentCardCondition {(α : T.Ω)}).toSubfield := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with hx | hx | hx
    · exact IntermediateField.algebraMap_mem _ (⟨T.ι x, Subfield.subset_closure ⟨x, Or.inl hx, rfl⟩⟩ : AlgebraicIndependentCardCondition)
    · exact IntermediateField.algebraMap_mem _ (⟨T.ι x, Subfield.subset_closure ⟨x, Or.inr hx, rfl⟩⟩ : AlgebraicIndependentCardCondition)
    · show T.ι x ∈ IntermediateField.adjoin AlgebraicIndependentCardCondition {(α : T.Ω)}
      rw [← hq x hx, Polynomial.aeval_eq_sum_range]
      refine sum_mem fun i _ => ?_
      rw [Algebra.smul_def]
      refine mul_mem ?_ (pow_mem (IntermediateField.mem_adjoin_simple_self AlgebraicIndependentCardCondition _) _)
      exact IntermediateField.algebraMap_mem _ (⟨_, hPowBound_79 x hx i⟩ : AlgebraicIndependentCardCondition)
  refine ⟨unionBound_2 T K _ u, fun i : Fin (A.relIndex m.Γ) => (α : T.Ω) ^ (i : ℕ), fun y hy => ?_⟩
  have h2 : y ∈ (IntermediateField.adjoin AlgebraicIndependentCardCondition {(α : T.Ω)}).toSubalgebra := hsub hy
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hIsIntegralEqPolynomial_3.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at h2
  obtain ⟨r, rfl⟩ := (AlgHom.mem_range _).1 h2
  have hNeInProof : hSubalgebraEqForallFinTwo ≠ 1 := fun h => by
    have := congrArg natDegree h
    rw [natDegree_one, hdk] at this
    omega
  have hlt := natDegree_modByMonic_lt r hPolynomialLiftsAndNatDegreeEqAnd_2 hNeInProof
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root hPolynomialIdentity_54, Polynomial.aeval_eq_sum_range]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, ?_⟩, rfl⟩)
  rw [Finset.mem_range] at hi
  omega

end memCarrierInProof_3

theorem subringCondition_4 : SubringSubCondition :=
  subringCondition_29 fun _ m _ _ _ A hA u hu hfin => existsIntermediateFieldFinite_3 m A hA u hu hfin

end PureShimura.IntegralExpansions
