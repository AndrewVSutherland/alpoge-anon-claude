import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms

variable {K : Type} [Field K]

private theorem withTopLeOrderTop_4 {x : K⸨X⸩} {M : ℤ} (h : ∀ m < M, x.coeff m = 0) :
    (M : WithTop ℤ) ≤ x.orderTop :=
  HahnSeries.le_orderTop_iff_forall.2 fun j hj => h j (by exact_mod_cast hj)

private theorem orderTopIdentity {μ : Kˣ} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : CoeffCondition_4 μ Φ) (y : K⸨X⸩) :
    (Φ y).orderTop = y.orderTop := by
  by_cases hy : y = 0
  · simp [hy]
  have h := hΦ y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
  have hc : (Φ y).coeff y.order ≠ 0 := by
    rw [h.2]
    refine mul_ne_zero (Units.ne_zero _) ?_
    rw [← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.2 hy
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hy]
  exact le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero hc) (withTopLeOrderTop_4 h.1)

private theorem xEqZero_44 {x : K⸨X⸩} (h : ∀ M : ℤ, (M : WithTop ℤ) ≤ x.orderTop) : x = 0 := by
  by_contra hx
  have h' := h (x.order + 1)
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx] at h'
  have h'' : x.order + 1 ≤ x.order := by exact_mod_cast h'
  omega

private theorem singleIdentity_155 (n : ℤ) : (single n (1 : K) : K⸨X⸩) = single 1 1 ^ n := by
  have hpos : ∀ k : ℕ, (single (k : ℤ) (1 : K) : K⸨X⸩) = single 1 1 ^ k := fun k => by
    rw [HahnSeries.single_pow]
    simp
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, hpos]
  · rw [zpow_neg, zpow_natCast, ← hpos]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [HahnSeries.single_mul_single]
    simp

private theorem xNeOrder {k : ℕ} {y : K⸨X⸩} (hy : CoeffCondition_2 k y) :
    y ≠ 0 ∧ y.order = -(k : ℤ) ∧ y.leadingCoeff = 1 := by
  have hc : y.coeff (-(k : ℤ)) ≠ 0 := by
    rw [hy.1]
    exact one_ne_zero
  have hy0 : y ≠ 0 := fun h => hc (by simp [h])
  have ho : y.order = -(k : ℤ) :=
    le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc) ((HahnSeries.le_order_iff_forall hy0).2 hy.2)
  refine ⟨hy0, ho, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, ho, hy.1]

private theorem coeffIdentity_344 {u : K⸨X⸩} {c : K} (h1 : u.order = 1) (h2 : u.leadingCoeff = c) :
    u.coeff 1 = c ∧ ∀ n < 1, u.coeff n = 0 := by
  refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [h1]; exact hn)⟩
  have h := HahnSeries.leadingCoeff_eq (x := u)
  rw [h1] at h
  rw [← h, h2]

private theorem tendstoIdentity {Θ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΘ : CoeffCondition_4 (1 : Kˣ) Θ) (z : K⸨X⸩) (M : ℤ) :
    ∃ (s : Finset ℤ) (c : ℤ → K), (M : WithTop ℤ) ≤ (z - ∑ n ∈ s, c n • Θ (single 1 1) ^ n).orderTop := by
  obtain ⟨y, rfl⟩ : ∃ y, z = Θ y := ⟨Θ.symm z, by simp⟩
  refine ⟨Finset.Ico y.order M, fun n => y.coeff n, ?_⟩
  have e : Θ y - ∑ n ∈ Finset.Ico y.order M, y.coeff n • Θ (single 1 1) ^ n =
      Θ (y - ∑ n ∈ Finset.Ico y.order M, single n (y.coeff n)) := by
    rw [map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← map_zpow₀, ← singleIdentity_155, ← mapMulAlgEquivEq]
    congr 1
    ext m
    simp only [HahnSeries.coeff_smul, HahnSeries.coeff_single]
    split_ifs <;> simp
  rw [e]
  refine withTopLeOrderTop_4 (hΘ M _ fun m hm => ?_).1
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_single]
  by_cases hmem : m ∈ Finset.Ico y.order M
  · rw [Finset.sum_eq_single_of_mem m hmem]
    · simp
    · intro n _ hn
      simp only [ite_eq_right_iff]
      exact fun h => absurd h.symm hn
  · rw [Finset.sum_eq_zero, sub_zero]
    · apply HahnSeries.coeff_eq_zero_of_lt_order
      simp only [Finset.mem_Ico, not_and, not_lt] at hmem
      by_contra hle
      exact absurd (hmem (not_lt.1 hle)) (not_le.2 hm)
    · intro n hn
      simp only [ite_eq_right_iff]
      intro h
      exact absurd (h ▸ hn) hmem

private theorem toNatEqSum_3 (x y q : K⸨X⸩) (hx : x ≠ 0) (hy : y ≠ 0) (s : Finset ℤ) (c : ℤ → K) (E E' : ℕ)
    (hs : ∀ n ∈ s, -(E' : ℤ) ≤ n ∧ n ≤ E) :
    x ^ E' * y ^ E * q - ∑ n ∈ s, c n • (x ^ (n + E').toNat * y ^ ((E : ℤ) - n).toNat) =
      x ^ E' * y ^ E * (q - ∑ n ∈ s, c n • (x * y⁻¹) ^ n) := by
  rw [mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨h1, h2⟩ := hs n hn
  have e1 : x ^ (n + E').toNat = x ^ (n + E') := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  have e2 : y ^ ((E : ℤ) - n).toNat = y ^ ((E : ℤ) - n) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  rw [algebraMapIdentity_7, algebraMapIdentity_7, e1, e2, zpow_add₀ hx, zpow_sub₀ hy, mul_zpow, inv_zpow,
    zpow_natCast, zpow_natCast, div_eq_mul_inv]
  ring

private theorem orderTopHahnSeriesEq (A : Subalgebra K K⸨X⸩) (ψ₁ ψ₂ : A →ₐ[K] K⸨X⸩)
    (h₁ : ∀ z, (ψ₁ z).orderTop = (z : K⸨X⸩).orderTop) (h₂ : ∀ z, (ψ₂ z).orderTop = (z : K⸨X⸩).orderTop)
    (a b : A) (ha : (a : K⸨X⸩) ≠ 0) (hb : (b : K⸨X⸩) ≠ 0) (hab : ψ₁ a * ψ₂ b = ψ₂ a * ψ₁ b)
    (orderTopInProof_2 : ∀ (z : K⸨X⸩) (M : ℤ), ∃ (s : Finset ℤ) (c : ℤ → K),
      (M : WithTop ℤ) ≤ (z - ∑ n ∈ s, c n • ((a : K⸨X⸩) * (b : K⸨X⸩)⁻¹) ^ n).orderTop) :
    ψ₁ = ψ₂ := by
  have hNeInProof : ∀ ψ : A →ₐ[K] K⸨X⸩, (∀ z, (ψ z).orderTop = (z : K⸨X⸩).orderTop) →
      ∀ z : A, (z : K⸨X⸩) ≠ 0 → ψ z ≠ 0 := fun ψ hψ z hz h0 => by
    have h := hψ z
    rw [h0, HahnSeries.orderTop_zero] at h
    exact hz (HahnSeries.orderTop_eq_top.1 h.symm)
  have key : ∀ ψ : A →ₐ[K] K⸨X⸩, (∀ z, (ψ z).orderTop = (z : K⸨X⸩).orderTop) →
      ∀ (z : A) (s : Finset ℤ) (c : ℤ → K) (M : ℤ),
      (M : WithTop ℤ) ≤ ((z : K⸨X⸩) - ∑ n ∈ s, c n • ((a : K⸨X⸩) * (b : K⸨X⸩)⁻¹) ^ n).orderTop →
      (M : WithTop ℤ) ≤ (ψ z - ∑ n ∈ s, c n • (ψ a * (ψ b)⁻¹) ^ n).orderTop := by
    intro ψ hψ z s c M hM
    set E : ℕ := s.sup fun n => n.toNat
    set E' : ℕ := s.sup fun n => (-n).toNat
    have hs : ∀ n ∈ s, -(E' : ℤ) ≤ n ∧ n ≤ E := fun n hn => by
      have h1 : (-n).toNat ≤ E' := Finset.le_sup (f := fun n : ℤ => (-n).toNat) hn
      have h2 : n.toNat ≤ E := Finset.le_sup (f := fun n : ℤ => n.toNat) hn
      omega
    set w : A := a ^ E' * b ^ E * z - ∑ n ∈ s, c n • (a ^ (n + E').toNat * b ^ ((E : ℤ) - n).toNat) with starInProof_8
    have hAnalyticAtEqContDiffAtImplicit := hNeInProof ψ hψ a ha
    have hBallMembership_8 := hNeInProof ψ hψ b hb
    have e1 : (w : K⸨X⸩) = (a : K⸨X⸩) ^ E' * (b : K⸨X⸩) ^ E *
        ((z : K⸨X⸩) - ∑ n ∈ s, c n • ((a : K⸨X⸩) * (b : K⸨X⸩)⁻¹) ^ n) := by
      rw [← toNatEqSum_3 _ _ _ ha hb s c E E' hs, starInProof_8]
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow]
      congr 1
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Subalgebra.coe_smul, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_pow]
      rw [Algebra.smul_def, algebraMapIdentity_7]
    have e2 : ψ w = ψ a ^ E' * ψ b ^ E * (ψ z - ∑ n ∈ s, c n • (ψ a * (ψ b)⁻¹) ^ n) := by
      rw [← toNatEqSum_3 _ _ _ hAnalyticAtEqContDiffAtImplicit hBallMembership_8 s c E E' hs, starInProof_8]
      simp only [map_sub, map_mul, map_pow, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Algebra.smul_def, map_mul, AlgHom.commutes, map_mul, map_pow, map_pow, algebraMapIdentity_7]
    set r := (z : K⸨X⸩) - ∑ n ∈ s, c n • ((a : K⸨X⸩) * (b : K⸨X⸩)⁻¹) ^ n
    set r' := ψ z - ∑ n ∈ s, c n • (ψ a * (ψ b)⁻¹) ^ n
    by_cases hr' : r' = 0
    · rw [hr', HahnSeries.orderTop_zero]
      exact le_top
    have hD : (a : K⸨X⸩) ^ E' * (b : K⸨X⸩) ^ E ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)
    have hD' : ψ a ^ E' * ψ b ^ E ≠ 0 := mul_ne_zero (pow_ne_zero _ hAnalyticAtEqContDiffAtImplicit) (pow_ne_zero _ hBallMembership_8)
    have hw' : ψ w ≠ 0 := by
      rw [e2]
      exact mul_ne_zero hD' hr'
    have hw0 : (w : K⸨X⸩) ≠ 0 := by
      intro h
      apply hw'
      have hWEqSubtype_3 : w = 0 := Subtype.ext h
      rw [hWEqSubtype_3, map_zero]
    have hr : r ≠ 0 := by
      intro h
      apply hw0
      rw [e1, h, mul_zero]
    have hwo : (ψ w).order = (w : K⸨X⸩).order := by
      have h := hψ w
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hw', ← HahnSeries.order_eq_orderTop_of_ne_zero hw0] at h
      exact_mod_cast h
    have hIsOpenEqIsOpenBall : (ψ a ^ E' * ψ b ^ E).order = ((a : K⸨X⸩) ^ E' * (b : K⸨X⸩) ^ E).order := by
      have h := hψ (a ^ E' * b ^ E)
      simp only [map_mul, map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow] at h
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hD', ← HahnSeries.order_eq_orderTop_of_ne_zero hD] at h
      exact_mod_cast h
    rw [e2, e1, HahnSeries.order_mul hD' hr', HahnSeries.order_mul hD hr, hIsOpenEqIsOpenBall] at hwo
    have hro : r'.order = r.order := by omega
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hr'] 
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hr] at hM
    rw [hro]
    exact hM
  refine AlgHom.ext fun z => ?_
  have hOrderTop := hNeInProof ψ₁ h₁ b hb
  have hOrderTop_4 := hNeInProof ψ₂ h₂ b hb
  have hτ : ψ₁ a * (ψ₁ b)⁻¹ = ψ₂ a * (ψ₂ b)⁻¹ := by
    field_simp
    linear_combination hab
  apply sub_eq_zero.1
  apply xEqZero_44
  intro M
  obtain ⟨s, c, hM⟩ := orderTopInProof_2 z M
  have k1Impl := key ψ₁ h₁ z s c M hM
  have k2Impl := key ψ₂ h₂ z s c M hM
  rw [hτ] at k1Impl
  have h := (HahnSeries.addVal ℤ K).map_sub (ψ₁ z - ∑ n ∈ s, c n • (ψ₂ a * (ψ₂ b)⁻¹) ^ n)
    (ψ₂ z - ∑ n ∈ s, c n • (ψ₂ a * (ψ₂ b)⁻¹) ^ n)
  simp only [HahnSeries.addVal_apply, sub_sub_sub_cancel_right] at h
  exact le_trans (le_min k1Impl k2Impl) h

private theorem algebraMapIffProdGt {A : Subalgebra K K⸨X⸩} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} {x : K⸨X⸩} :
    x ∈ A.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩) ↔ Φ.symm x ∈ A := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨_, h, by simp⟩

private theorem coeffCondition_25 (hS : NormedAddCommGroupInnerProduct_4) {μ : Kˣ} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : CoeffCondition_4 μ Φ) :
    CoeffCondition_4 μ⁻¹ Φ.symm :=
  (((hS.genusInProof_2 K).2 μ).2 Φ hΦ).1

private theorem coeffCondition_47 (hS : NormedAddCommGroupInnerProduct_4) {μ ν : Kˣ} {Φ Ψ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : CoeffCondition_4 μ Φ)
    (hΨ : CoeffCondition_4 ν Ψ) : CoeffCondition_4 (μ * ν) (Φ.trans Ψ) :=
  (((hS.genusInProof_2 K).2 μ).2 Φ hΦ).2.1 ν Ψ hΨ

private theorem existsIsAdmissibleSubsemiringDep (hS : NormedAddCommGroupInnerProduct_4) {g : ℕ} {C : MvPolynomialPolynomialConstBallData K g} (hC : C.IsAdmissibleImpl) {μ : Kˣ}
    {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : CoeffCondition_4 μ Φ) : ∃ C' : MvPolynomialPolynomialConstBallData K g, C'.IsAdmissibleImpl ∧ C'.ValuationSubringMvPolynomial ∧ C.subsemiringDep C' μ Φ := by
  obtain ⟨hneg, hOrderDistinct, -⟩ := (hS.extensionsInProof K g C.ring).2 C hC rfl
  have hordImpl : ∀ f : K⸨X⸩, (Φ f).order = f.order := fun f => by
    by_cases hf : f = 0
    · simp [hf]
    · have h := orderTopIdentity hΦ f
      have hf' : Φ f ≠ 0 := by simpa using hf
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf', ← HahnSeries.order_eq_orderTop_of_ne_zero hf] at h
      exact_mod_cast h
  have hmem : ∀ y, y ∈ C.ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩) ↔ Φ.symm y ∈ C.ring := fun y => algebraMapIffProdGt
  have h1 : ∀ f ∈ C.ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩), f.order ≤ 0 := by
    intro f hf
    have h := hneg _ ((hmem f).1 hf)
    rwa [← hordImpl, AlgEquiv.apply_symm_apply] at h
  have h2 : {k : ℕ | ∀ f ∈ C.ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩), f.order ≠ -k}.encard = g := by
    convert hOrderDistinct using 2
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h f hf
      have h' := h (Φ f) ((hmem _).2 (by simpa using hf))
      rwa [hordImpl] at h'
    · intro h f hf
      have h' := h _ ((hmem f).1 hf)
      rwa [← hordImpl, AlgEquiv.apply_symm_apply] at h'
  obtain ⟨C', hvImpl, he, hr⟩ := (hS.extensionsInProof K g (C.ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩))).1 h1 h2
  exact ⟨C', hvImpl, he, hΦ, hr.symm⟩

private theorem isUnitSmallEq (hS : NormedAddCommGroupInnerProduct_4) (hN : MvPolynomialHouseExpHouseData) {g : ℕ} {C : MvPolynomialPolynomialConstBallData K g} (hC : C.IsAdmissibleImpl) {μ : Kˣ}
    (hg : 0 < g) (finsuppSingle_53 : (small g : K) ≠ 0) {C' : MvPolynomialPolynomialConstBallData K g} {Φ Ψ : K⸨X⸩ ≃ₐ[K] K⸨X⸩}
    (hΦ : C.subsemiringDep C' μ Φ) (hΨ : C.subsemiringDep C' μ Ψ) : Φ = Ψ := by
  have hu : IsUnit (small g : K) := finsuppSingle_53.isUnit
  obtain ⟨D, hDv, hDe, -, hD⟩ := existsIsAdmissibleSubsemiringDep hS hC (hS.genusInProof_2 K).1
  obtain ⟨-, ⟨b, D', ⟨⟨-, hValueEqZero_35, -, Θ, hΘ, -⟩, hBaseChangeIdentity_4, -⟩, hResidueEqBy⟩, -⟩ := hN K g D hg hu hDv hDe
  have hOrderTop_5 : ∀ x, x ∈ D'.ring ↔ Θ.symm x ∈ C.ring := fun x => by
    rw [← hΘ.2, algebraMapIffProdGt, ← hD, algebraMapIffProdGt]
    rfl
  have hOrderTop_3 : ∀ y, Φ y ∈ C'.ring ↔ y ∈ C.ring := fun y => by
    rw [← hΦ.2, algebraMapIffProdGt, AlgEquiv.symm_apply_apply]
  have hOrderTop_2 : ∀ y, Ψ y ∈ C'.ring ↔ y ∈ C.ring := fun y => by
    rw [← hΨ.2, algebraMapIffProdGt, AlgEquiv.symm_apply_apply]
  set χ := Θ.symm.trans ((Φ.trans Ψ.symm).trans Θ) with linearMapCharpoly
  have hχ : CoeffCondition_4 1 χ := by
    have h := coeffCondition_47 hS (coeffCondition_25 hS hΘ.1)
      (coeffCondition_47 hS (coeffCondition_47 hS hΦ.1 (coeffCondition_25 hS hΨ.1)) hΘ.1)
    simpa using h
  have hAdjoinRootEqCoeff : D'.ring.map (χ : K⸨X⸩ →ₐ[K] K⸨X⸩) = D'.ring := by
    ext x
    rw [algebraMapIffProdGt, hOrderTop_5, hOrderTop_5]
    have h := hOrderTop_3 (Φ.symm (Ψ (Θ.symm x)))
    rw [AlgEquiv.apply_symm_apply, hOrderTop_2] at h
    simpa [linearMapCharpoly] using h.symm
  obtain ⟨-, hOneIdentity_22⟩ := (hN K g D' hg hu hValueEqZero_35 hResidueEqBy).2.2 D' χ hBaseChangeIdentity_4 hValueEqZero_35 hBaseChangeIdentity_4 rfl ⟨hχ, hAdjoinRootEqCoeff⟩
  refine AlgEquiv.ext fun y => ?_
  have h := DFunLike.congr_fun hOneIdentity_22 (Θ y)
  simp only [linearMapCharpoly, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, AlgEquiv.coe_refl, id_eq] at h
  have h' := Θ.injective h
  rw [AlgEquiv.symm_apply_eq] at h'
  exact h'

private theorem coeffConditionIdentity_7 (hS : NormedAddCommGroupInnerProduct_4) {g : ℕ} {C : MvPolynomialPolynomialConstBallData K g} (hC : C.IsAdmissibleImpl) {μ : Kˣ}
    (ι : C.ring →ₐ[K] K⸨X⸩)
    (hι : ∀ f, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = (μ : K) ^ f.1.order * f.1.leadingCoeff) :
    ∃ Φ, CoeffCondition_4 μ Φ ∧ ∀ f, ι f = Φ f.1 := by
  have hmonImpl := (hS.genusInProof K g C hC).2.1
  have hmem : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  set a : C.ring := ⟨C.f (2 * g), hmem _⟩ with ha
  set b : C.ring := ⟨C.f (2 * g + 1), hmem _⟩ with hb
  obtain ⟨ha0, hao, halImpl⟩ := xNeOrder (hmonImpl (2 * g) le_rfl)
  obtain ⟨hb0Impl, hbo, hbl⟩ := xNeOrder (hmonImpl (2 * g + 1) (by omega))
  have hMapNeZeroDistinct_6 : ∀ f : C.ring, f.1 ≠ 0 → ι f ≠ 0 := fun f hf h0 => by
    have h := (hι f).2
    rw [h0, HahnSeries.leadingCoeff_zero] at h
    exact mul_ne_zero (zpow_ne_zero _ μ.ne_zero) (HahnSeries.leadingCoeff_ne_zero.2 hf) h.symm
  have hOrderTopIdentity : ∀ f : C.ring, (ι f).orderTop = f.1.orderTop := fun f => by
    by_cases hf : f.1 = 0
    · have : f = 0 := Subtype.ext hf
      simp [this]
    · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf, ← HahnSeries.order_eq_orderTop_of_ne_zero (hMapNeZeroDistinct_6 f hf),
        (hι f).1]
  have hAlgebraMapEqPowerSeries := hMapNeZeroDistinct_6 a ha0
  have hMapNeZeroIffDistinct := hMapNeZeroDistinct_6 b hb0Impl
  set t := (a : K⸨X⸩) * (b : K⸨X⸩)⁻¹ with ht
  set t' := ι a * (ι b)⁻¹ with ht'
  have ht0Impl : t ≠ 0 := mul_ne_zero ha0 (inv_ne_zero hb0Impl)
  have hMulNeZeroDistinct_3 : t' ≠ 0 := mul_ne_zero hAlgebraMapEqPowerSeries (inv_ne_zero hMapNeZeroIffDistinct)
  have htbImpl : t * b = a := inv_mul_cancel_right₀ hb0Impl _
  have hMulEqInvMulCancelRight : t' * ι b = ι a := inv_mul_cancel_right₀ hMapNeZeroIffDistinct _
  have hto : t.order = 1 := by
    have h := HahnSeries.order_mul ht0Impl hb0Impl
    rw [htbImpl, hao, hbo] at h
    push_cast at h
    omega
  have htlImpl : t.leadingCoeff = 1 := by
    have h := HahnSeries.leadingCoeff_mul t (b : K⸨X⸩)
    rw [htbImpl, halImpl, hbl, mul_one] at h
    exact h.symm
  have hOrderIdentity : t'.order = 1 := by
    have h := HahnSeries.order_mul hMulNeZeroDistinct_3 hMapNeZeroIffDistinct
    rw [hMulEqInvMulCancelRight, (hι a).1, (hι b).1, hao, hbo] at h
    push_cast at h
    omega
  have hLeadingCoeffIdentity_13 : t'.leadingCoeff = μ := by
    have h := HahnSeries.leadingCoeff_mul t' (ι b)
    rw [hMulEqInvMulCancelRight, (hι a).2, (hι b).2, hao, hbo, halImpl, hbl, mul_one, mul_one] at h
    have hμ : (μ : K) ^ (-((2 * g + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ μ.ne_zero
    have e : (μ : K) ^ (-((2 * g : ℕ) : ℤ)) = (μ : K) * (μ : K) ^ (-((2 * g + 1 : ℕ) : ℤ)) := by
      rw [← zpow_one_add₀ μ.ne_zero]
      congr 1
      push_cast
      ring
    rw [e] at h
    exact (mul_right_cancel₀ hμ h).symm
  obtain ⟨ht1Impl, ht2Impl⟩ := coeffIdentity_344 hto htlImpl
  obtain ⟨hByIdentity_33, hCoeffIdentity_107⟩ := coeffIdentity_344 hOrderIdentity hLeadingCoeffIdentity_13
  obtain ⟨Θ, hΘ, hPowIdentity_42⟩ := (hS.extensionsInProof_5 K 1 t (by simpa using ht1Impl) ht2Impl).exists
  obtain ⟨Ψ, hΨ, hExtensions⟩ := (hS.extensionsInProof_5 K μ t' hByIdentity_33 hCoeffIdentity_107).exists
  have hΦ : CoeffCondition_4 μ (Θ.symm.trans Ψ) := by
    simpa using coeffCondition_47 hS (coeffCondition_25 hS hΘ) hΨ
  refine ⟨Θ.symm.trans Ψ, hΦ, ?_⟩
  have hMatrixEqBy_3 : (Θ.symm.trans Ψ) t = t' := by
    rw [AlgEquiv.trans_apply, ← hPowIdentity_42, AlgEquiv.symm_apply_apply, hExtensions]
  have hahnSeries_8 : (Θ.symm.trans Ψ) (b : K⸨X⸩) ≠ 0 := (map_ne_zero_iff _ (AlgEquiv.injective _)).2 hb0Impl
  have hab : ι a * (Θ.symm.trans Ψ) b = (Θ.symm.trans Ψ) a * ι b := by
    rw [ht, map_mul, map_inv₀, ht'] at hMatrixEqBy_3
    field_simp at hMatrixEqBy_3
    linear_combination -hMatrixEqBy_3
  have h := orderTopHahnSeriesEq C.ring ι (((Θ.symm.trans Ψ : K⸨X⸩ ≃ₐ[K] K⸨X⸩) : K⸨X⸩ →ₐ[K] K⸨X⸩).comp C.ring.val)
    hOrderTopIdentity (fun z => by simpa using orderTopIdentity hΦ z) a b ha0 hb0Impl (by simpa using hab)
    (fun z M => by simpa [hPowIdentity_42] using tendstoIdentity hΘ z M)
  intro f
  simpa using DFunLike.congr_fun h f

theorem arithmeticGenus_5 : ArithmeticGenusCondition_24 := by
  intro hS hN K _ g C μ hC
  exact ⟨fun C' Φ Ψ hg hs hΦ hΨ => isUnitSmallEq hS hN hC hg hs hΦ hΨ,
    fun Φ hΦ => existsIsAdmissibleSubsemiringDep hS hC hΦ, fun ι hι => coeffConditionIdentity_7 hS hC ι hι⟩

end Arithmetic.MilnorWood.GenusImpl.NormalForms
