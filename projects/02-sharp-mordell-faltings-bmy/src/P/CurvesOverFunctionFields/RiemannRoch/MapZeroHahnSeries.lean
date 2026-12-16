import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

private theorem powIdentity_1088 (D : Derivation ℤ F F) {z : F} (hz : z ≠ 0) (m : ℤ) :
    D (z ^ m) = (m : F) * z ^ (m - 1) * D z := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast, D.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
    rcases n with _ | n
    · simp
    · push_cast
      rw [add_sub_cancel_right, zpow_natCast]
      ring
  · rw [zpow_neg, zpow_natCast, D.leibniz_inv, D.leibniz_pow, nsmul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    rcases n with _ | n
    · simp
    · have he : -((n + 1 : ℕ) : ℤ) - 1 = -((n + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [he, zpow_neg, zpow_natCast, Nat.add_sub_cancel]
      push_cast
      field_simp
      ring

private theorem valueEqZero_111 (hU : PlaceValuationIdentityCondition_10) (P : PlaceImpl k F) {z : F} (hz : P.valuationIdentity z = 1) (i : ℤ) :
    P.aevalEqZero_4 z i 0 = 0 :=
  (hU k F P z 0 0 (i + 1) (i + 1) (fun _ => 0) hz (Or.inl rfl) le_rfl (by simp)).1 i
    (by omega)

private theorem coeffIdentity_168 (hO : PlaceValuationIdentityCondition_9) (hU : PlaceValuationIdentityCondition_10) (P : PlaceImpl k F) {z : F}
    (hz : P.valuationIdentity z = 1) (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.powerSeriesExpand z f) (f : F)
    (i : ℤ) : P.aevalEqZero_4 z i f = (φ f).coeff i := by
  have hSupportEqIsWF : (Function.support fun i => P.aevalEqZero_4 z i f).IsPWO := by
    by_cases hf : f = 0
    · subst hf
      simp [valueEqZero_111 hU P hz]
    · refine Set.isPWO_iff_isWF.mpr (BddBelow.isWF ⟨P.valuationIdentity f, fun j hj => ?_⟩)
      by_contra hlt
      exact hj ((hO k F P z f hz hf).1 j (by omega))
  simp [hφ, PlaceImpl.powerSeriesExpand, hSupportEqIsWF]

private theorem iffInlAbsurd (hO : PlaceValuationIdentityCondition_9) (hU : PlaceValuationIdentityCondition_10) (P : PlaceImpl k F) {z : F}
    (hz : P.valuationIdentity z = 1) (n : ℤ) (f : F) : P.oneLeFinrank n f ↔ ∀ i < n, P.aevalEqZero_4 z i f = 0 := by
  by_cases hf : f = 0
  · subst hf
    exact ⟨fun _ i _ => valueEqZero_111 hU P hz i, fun _ => Or.inl rfl⟩
  constructor
  · rintro (h | h) i hi
    · exact absurd h hf
    · exact (hO k F P z f hz hf).1 i (by omega)
  · intro h
    refine Or.inr (not_lt.mp fun hlt => (hO k F P z f hz hf).2 (h _ hlt))

private theorem algebraMapInProof_3 (hM : PlaceValuationIdentityCondition_2) (P : PlaceImpl k F) {n m : ℤ} {x y : F} (hx : P.oneLeFinrank n x)
    (hy : P.oneLeFinrank m y) : P.oneLeFinrank (n + m) (x * y) := by
  rcases hx with rfl | hx
  · exact Or.inl (zero_mul y)
  rcases hy with rfl | hy
  · exact Or.inl (mul_zero x)
  by_cases hx0 : x = 0
  · exact Or.inl (by simp [hx0])
  by_cases hy0 : y = 0
  · exact Or.inl (by simp [hy0])
  exact Or.inr (by rw [hM k F P x y hx0 hy0]; omega)

omit [IrreducibleSubmoduleCondition k F] in
private theorem leTransInProof (P : PlaceImpl k F) {n m : ℤ} {x : F} (h : P.oneLeFinrank m x) (hnm : n ≤ m) :
    P.oneLeFinrank n x := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (le_trans hnm h)

theorem mapZeroHahnSeries : FrameConditionDerivationCondition_2 := by
  intro hB hO hU hH _ _ hM hA _ hR _ k F _ _ _ _ P z a b hz hab
  obtain ⟨φ, hφ, expInProof_152⟩ := hH k F P z hz
  have hz0Impl : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at expInProof_152
    exact HahnSeries.single_ne_zero one_ne_zero expInProof_152.symm
  have hc : ∀ f i, P.aevalEqZero_4 z i f = (φ f).coeff i := coeffIdentity_168 hO hU P hz φ hφ
  have hpowImpl : ∀ m : ℤ, φ (z ^ m) = HahnSeries.single m 1 := fun m => by
    rw [map_zpow₀, expInProof_152, ← RatFunc.single_zpow]
  have hφc : ∀ (r : k) (x : F) (j : ℤ),
      (φ (algebraMap k F r * x)).coeff j = r * (φ x).coeff j := fun r x j => by
    rw [map_mul, AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
      HahnSeries.coeff_single_mul, sub_zero]
  have hPowIdentity_980 : ∀ m : ℤ, P.oneLeFinrank m (z ^ m) := fun m => by
    rw [iffInlAbsurd hO hU P hz]
    intro i hi
    rw [hc, hpowImpl, HahnSeries.coeff_single_of_ne (by omega)]
  obtain ⟨c, hcb⟩ := hB k F P a b hab
  have hbdImpl : ∀ f, P.oneLeFinrank 0 f → P.oneLeFinrank (-max c 0) (a f) := fun f hf =>
    leTransInProof P (hcb f hf) (by omega)
  have hHouseEqBy : P.oneLeFinrank (-max c 0) (a z) := hbdImpl z (Or.inr (by omega))
  have key : ∀ (f : F) (i : ℤ), P.aevalEqZero_4 z i (a f) = b (P.aevalEqZero_4 z i f) +
      ∑ j ∈ Finset.Icc (P.valuationIdentity (a z)) (i + 1 - P.valuationIdentity f),
        P.aevalEqZero_4 z j (a z) * ((i - j + 1 : ℤ) : k) * P.aevalEqZero_4 z (i - j + 1) f := by
    intro f i
    by_cases hf : f = 0
    · subst hf
      simp only [map_zero, valueEqZero_111 hU P hz, mul_zero, Finset.sum_const_zero, add_zero]
    set L := P.valuationIdentity (a z) with hL
    set M := P.valuationIdentity f with hMdefImpl
    obtain ⟨N, hN⟩ : ∃ N : ℕ, |i| + |L| + max c 0 + |M| + 2 ≤ N :=
      ⟨(|i| + |L| + max c 0 + |M| + 2).toNat, Int.self_le_toNat _⟩
    have := le_abs_self i; have := neg_abs_le i; have := le_abs_self L; have := neg_abs_le L
    have := le_abs_self M; have := neg_abs_le M; have := le_max_right c 0
    set T := ∑ m ∈ Finset.Ico M (N : ℤ), algebraMap k F (P.aevalEqZero_4 z m f) * z ^ m with hT
    have hSubmoduleIdentity_7 : ∀ i', (φ T).coeff i' = if i' ∈ Finset.Ico M (N : ℤ) then P.aevalEqZero_4 z i' f else 0 := by
      intro i'
      rw [hT, map_sum, HahnSeries.coeff_sum]
      simp_rw [hφc, hpowImpl, HahnSeries.coeff_single, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
    have hLamBound_7 : P.oneLeFinrank N (f - T) := by
      rw [iffInlAbsurd hO hU P hz]
      intro i' hi'
      rw [hc, map_sub, HahnSeries.coeff_sub, hSubmoduleIdentity_7, ← hc]
      split_ifs with hm
      · ring
      · rw [Finset.mem_Ico] at hm
        rw [(hO k F P z f hz hf).1 i' (by omega), sub_zero]
    set g := (f - T) * z ^ (-(N : ℤ)) with hg
    have hg0 : P.oneLeFinrank 0 g := by
      have h := algebraMapInProof_3 hM P hLamBound_7 (hPowIdentity_980 (-(N : ℤ)))
      rwa [add_neg_cancel] at h
    have hRLeG : f - T = z ^ (N : ℤ) * g := by
      rw [hg, mul_comm, mul_assoc, ← zpow_add₀ hz0Impl]
      simp
    have haR : P.oneLeFinrank (N - 1 - max c 0) (a (f - T)) := by
      rw [hRLeG, Derivation.leibniz, smul_eq_mul, smul_eq_mul, powIdentity_1088 a hz0Impl]
      refine hA k F P _ _ _ (leTransInProof P (algebraMapInProof_3 hM P (hPowIdentity_980 N) (hbdImpl g hg0)) (by omega)) ?_
      have hNF : P.oneLeFinrank 0 ((N : ℤ) : F) := (hR k F P _).1 (intCast_mem _ _)
      have h3 := algebraMapInProof_3 hM P (algebraMapInProof_3 hM P (algebraMapInProof_3 hM P hg0 hNF) (hPowIdentity_980 ((N : ℤ) - 1))) hHouseEqBy
      exact leTransInProof P (by simpa only [mul_assoc] using h3) (by omega)
    have hzeroImpl : (φ (a (f - T))).coeff i = 0 := by
      rw [← hc]
      exact (iffInlAbsurd hO hU P hz _ _).1 haR i (by omega)
    have htermImpl : ∀ m : ℤ, (φ (a (algebraMap k F (P.aevalEqZero_4 z m f) * z ^ m))).coeff i =
        P.aevalEqZero_4 z m f * (m : k) * P.aevalEqZero_4 z (i - m + 1) (a z) +
          (if i = m then b (P.aevalEqZero_4 z m f) else 0) := by
      intro m
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, powIdentity_1088 a hz0Impl, hab,
        ← map_intCast (algebraMap k F) m]
      rw [show algebraMap k F (P.aevalEqZero_4 z m f) * (algebraMap k F (m : k) * z ^ (m - 1) * a z) =
          algebraMap k F (P.aevalEqZero_4 z m f * m) * (z ^ (m - 1) * a z) by rw [map_mul]; ring,
        mul_comm (z ^ m), map_add, HahnSeries.coeff_add, hφc, hφc, map_mul, hpowImpl, hpowImpl,
        HahnSeries.coeff_single_mul, HahnSeries.coeff_single, one_mul,
        show i - (m - 1) = i - m + 1 by ring, ← hc, mul_ite, mul_one, mul_zero]
      split_ifs <;> rfl
    have hsplit : a f = a T + a (f - T) := by rw [← map_add, add_sub_cancel]
    rw [hc, hsplit, map_add, HahnSeries.coeff_add, hzeroImpl, add_zero, hT, map_sum, map_sum,
      HahnSeries.coeff_sum]
    simp_rw [htermImpl]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, add_comm]
    congr 1
    · split_ifs with himImpl
      · rfl
      · rw [Finset.mem_Ico] at himImpl
        rw [(hO k F P z f hz hf).1 i (by omega), map_zero]
    · symm
      rw [Finset.sum_nbij' (fun j => i - j + 1) (fun m => i - m + 1)
        (t := Finset.Icc M (i + 1 - L)) (g := fun m => P.aevalEqZero_4 z m f * (m : k) *
          P.aevalEqZero_4 z (i - m + 1) (a z))]
      · refine Finset.sum_subset (fun m hm => ?_) (fun m hm hn => ?_)
        · simp only [Finset.mem_Icc, Finset.mem_Ico] at hm ⊢
          omega
        · simp only [Finset.mem_Icc, Finset.mem_Ico, not_and, not_le] at hm hn
          rw [(iffInlAbsurd hO hU P hz L (a z)).1 (Or.inr le_rfl) _ (by omega), mul_zero]
      · intro j hj
        simp only [Finset.mem_Icc] at hj ⊢
        omega
      · intro m hm
        simp only [Finset.mem_Icc] at hm ⊢
        omega
      · intro j _
        ring
      · intro m _
        ring
      · intro j _
        simp only [show i - (i - j + 1) + 1 = j by ring]
        ring
  refine ⟨⟨fun h => h z ((hR k F P z).2 (Or.inr (by omega))), fun hLogLeR_2 f hf => ?_⟩, key⟩
  have rEqZero := (hR k F P f).1 hf
  have ha0 := (hR k F P (a z)).1 hLogLeR_2
  rw [hR, iffInlAbsurd hO hU P hz]
  intro i hi
  rw [key, (iffInlAbsurd hO hU P hz 0 f).1 rEqZero i hi, map_zero, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j < 0
  · rw [(iffInlAbsurd hO hU P hz 0 _).1 ha0 j hj]
    ring
  by_cases hij : i - j + 1 = 0
  · rw [hij]
    simp
  · rw [(iffInlAbsurd hO hU P hz 0 f).1 rEqZero (i - j + 1) (by omega)]
    ring

end Arithmetic.FunctionFieldCurves
