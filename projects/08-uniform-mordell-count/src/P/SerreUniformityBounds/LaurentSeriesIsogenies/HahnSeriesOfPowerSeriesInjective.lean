module
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.CorollariesCondition2

@[expose] public section

namespace Corollaries

open AbcStatement PowerSeries WeierstrassCurve

open Classical in
private lemma icoIdentity_28 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (p : ℕ) (T : W.toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) :
    (weierstrassCurve_4 W p T).c₄ =
      -48 * W.a₄ + 120 * ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + 2 * W.a₄) := by
  simp only [weierstrassCurve_4, icoXRep_2, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, h₁, h₂, h₃]
  ring_nf

open Classical in
private lemma icoIdentity_21 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (p : ℕ) (T : W.toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) :
    (weierstrassCurve_4 W p T).c₆ = -864 * W.a₆ + 3024 * ∑ k ∈ Finset.Ico 1 p,
      (10 * (k • T).xRep 0 ^ 3 + 6 * W.a₄ * (k • T).xRep 0 + 4 * W.a₆) := by
  simp only [weierstrassCurve_4, icoXRep_3, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, h₁, h₂, h₃]
  ring_nf

private noncomputable def corollariesInProof_356 (K : Type) [Field K] (j₀ : ℤ) : K⟦X⟧ :=
  if j₀ = 1728 then -27 else -27 * X

private noncomputable def corollariesInProof_347 (K : Type) [Field K] (j₀ : ℤ) : K⟦X⟧ :=
  if j₀ = 1728 then -54 * X else -54

private lemma hahnSeriesIdentity_17 (K : Type) [Field K] (j₀ : ℤ) :
    (weierstrassCurveLaurentSeries K j₀).a₁ = 0 ∧ (weierstrassCurveLaurentSeries K j₀).a₂ = 0 ∧
      (weierstrassCurveLaurentSeries K j₀).a₃ = 0 ∧
      (weierstrassCurveLaurentSeries K j₀).a₄ = HahnSeries.ofPowerSeries ℤ K (corollariesInProof_356 K j₀) ∧
      (weierstrassCurveLaurentSeries K j₀).a₆ = HahnSeries.ofPowerSeries ℤ K (corollariesInProof_347 K j₀) := by
  unfold weierstrassCurveLaurentSeries weierstrassCurve_2 corollariesInProof_356 corollariesInProof_347
  split_ifs <;> simp [HahnSeries.ofPowerSeries_X, map_ofNat]

private lemma constantCoeffIdentity_12 (K : Type) [Field K] (j₀ : ℤ) :
    (weierstrassCurve_2 j₀ (0 : K)).a₁ = 0 ∧ (weierstrassCurve_2 j₀ (0 : K)).a₂ = 0 ∧
      (weierstrassCurve_2 j₀ (0 : K)).a₃ = 0 ∧
      (weierstrassCurve_2 j₀ (0 : K)).a₄ = constantCoeff (corollariesInProof_356 K j₀) ∧
      (weierstrassCurve_2 j₀ (0 : K)).a₆ = constantCoeff (corollariesInProof_347 K j₀) := by
  unfold weierstrassCurve_2 corollariesInProof_356 corollariesInProof_347
  split_ifs <;> simp [map_ofNat]

open Classical in
private lemma constantCoeffIdentity_18 {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ)
    (T : (weierstrassCurveLaurentSeries K j₀).toAffine.Point) (T₀ : (weierstrassCurve_2 j₀ (0 : K)).toAffine.Point)
    (xs : ℕ → K⟦X⟧)
    (hxs : ∀ k : ℕ, 0 < k → k < p → (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (xs k))
    (icoConstantCoeff : ∀ k : ℕ, 0 < k → k < p → constantCoeff (xs k) = (k • T₀).xRep 0) (C A : K⟦X⟧)
    (hC : (weierstrassCurve_4 (weierstrassCurveLaurentSeries K j₀) p T).c₄ = HahnSeries.ofPowerSeries ℤ K C)
    (hA : (weierstrassCurve_4 (weierstrassCurveLaurentSeries K j₀) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A) :
    constantCoeff C = (weierstrassCurve_4 (weierstrassCurve_2 j₀ (0 : K)) p T₀).c₄ ∧
      constantCoeff A = (weierstrassCurve_4 (weierstrassCurve_2 j₀ (0 : K)) p T₀).c₆ := by
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := hahnSeriesIdentity_17 K j₀
  obtain ⟨g₁, g₂, g₃, g₄, realInProof_135⟩ := constantCoeffIdentity_12 K j₀
  have hC' : C = -48 * corollariesInProof_356 K j₀ + 120 * ∑ k ∈ Finset.Ico 1 p,
      (6 * xs k ^ 2 + 2 * corollariesInProof_356 K j₀) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    have hsum : ∑ k ∈ Finset.Ico 1 p,
        (6 * (k • T).xRep 0 ^ 2 + 2 * HahnSeries.ofPowerSeries ℤ K (corollariesInProof_356 K j₀)) =
        ∑ k ∈ Finset.Ico 1 p, (6 * HahnSeries.ofPowerSeries ℤ K (xs k) ^ 2 +
          2 * HahnSeries.ofPowerSeries ℤ K (corollariesInProof_356 K j₀)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
      rw [hxs k hk₁ hk₂]
    rw [← hC, icoIdentity_28 _ p T h₁ h₂ h₃, h₄, hsum]
    simp only [map_add, map_mul, map_sum, map_pow, map_neg, map_ofNat]
  have hA' : A = -864 * corollariesInProof_347 K j₀ + 3024 * ∑ k ∈ Finset.Ico 1 p,
      (10 * xs k ^ 3 + 6 * corollariesInProof_356 K j₀ * xs k + 4 * corollariesInProof_347 K j₀) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    have hsum : ∑ k ∈ Finset.Ico 1 p, (10 * (k • T).xRep 0 ^ 3 +
        6 * HahnSeries.ofPowerSeries ℤ K (corollariesInProof_356 K j₀) * (k • T).xRep 0 +
        4 * HahnSeries.ofPowerSeries ℤ K (corollariesInProof_347 K j₀)) =
        ∑ k ∈ Finset.Ico 1 p, (10 * HahnSeries.ofPowerSeries ℤ K (xs k) ^ 3 +
          6 * HahnSeries.ofPowerSeries ℤ K (corollariesInProof_356 K j₀) * HahnSeries.ofPowerSeries ℤ K (xs k) +
          4 * HahnSeries.ofPowerSeries ℤ K (corollariesInProof_347 K j₀)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
      rw [hxs k hk₁ hk₂]
    rw [← hA, icoIdentity_21 _ p T h₁ h₂ h₃, h₄, h₆, hsum]
    simp only [map_add, map_mul, map_sum, map_pow, map_neg, map_ofNat]
  have hs₀ : ∀ f : K → K, ∑ k ∈ Finset.Ico 1 p, f (constantCoeff (xs k)) =
      ∑ k ∈ Finset.Ico 1 p, f ((k • T₀).xRep 0) := fun f =>
    Finset.sum_congr rfl fun k hk => by
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
      rw [icoConstantCoeff k hk₁ hk₂]
  refine ⟨?_, ?_⟩
  · rw [hC', icoIdentity_28 _ p T₀ g₁ g₂ g₃, g₄]
    simp only [map_add, map_mul, map_sum, map_pow, map_neg, map_ofNat]
    rw [hs₀ fun x => 6 * x ^ 2 + 2 * constantCoeff (corollariesInProof_356 K j₀)]
  · rw [hA', icoIdentity_21 _ p T₀ g₁ g₂ g₃, g₄, realInProof_135]
    simp only [map_add, map_mul, map_sum, map_pow, map_neg, map_ofNat]
    rw [hs₀ fun x => 10 * x ^ 3 + 6 * constantCoeff (corollariesInProof_356 K j₀) * x +
      4 * constantCoeff (corollariesInProof_347 K j₀)]

private lemma valueNeZero_482 {K : Type} [Field K] {p : ℕ} {j₀ a b : ℤ} {l : ℕ} {θ : K}
    (hp : p.Prime) (h : CorollariesCondition_11 p j₀ a b l θ) : l % p ≠ 0 := by
  intro h0
  have hdvd : (p : ℤ) ∣ (l : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h0)
  have hsq : (p : ℤ) ∣ (l : ℤ) ^ 2 := dvd_pow hdvd two_ne_zero
  have honeImpl : (p : ℤ) ∣ 1 := by
    rcases h.1 with ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
    · exact (dvd_add_right hsq).mp h
    · exact (dvd_add_right (dvd_add hsq hdvd)).mp h
  have : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using honeImpl)
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

open Classical in
theorem hahnSeriesOfPowerSeriesInjective : CorollariesCondition_348 := by
  intro hPBound_14 hPBound_20 hPBound_22 K _ _ p j₀ a b l θ T x₁ toAffinePoint_54 hp hPBound lmulCharpoly_4 hT hx₁ hPBound_18 matrixZMod_46
  obtain ⟨T₀, hT₀, hmul⟩ := hPBound_14 K j₀ p T x₁ hp hPBound hT hx₁
  choose! xs hxs icoConstantCoeff using hmul
  have h1 : xs 1 = x₁ := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    rw [← hxs 1 one_pos hp.one_lt, one_nsmul, hx₁]
  have hk := valueNeZero_482 hp lmulCharpoly_4
  have hk₀ : 0 < l % p := Nat.pos_of_ne_zero hk
  have hkp : l % p < p := Nat.mod_lt l hp.pos
  have hLogBound_42 : l • T = (l % p) • T := by
    have := (mod_addOrderOf_nsmul T l).symm
    rwa [hT] at this
  have hOfPowerSeries : l • T₀ = (l % p) • T₀ := by
    have := (mod_addOrderOf_nsmul T₀ l).symm
    rwa [hT₀] at this
  have hxl : xs (l % p) = toAffinePoint_54 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    rw [← hxs _ hk₀ hkp, ← hLogBound_42, hPBound_18]
  have hXRepIdentity_2 : (l • T₀).xRep 0 = corollariesInProof_9 j₀ θ (T₀.xRep 0) := by
    rw [hOfPowerSeries, ← icoConstantCoeff _ hk₀ hkp, hxl, matrixZMod_46, ← h1, icoConstantCoeff 1 one_pos hp.one_lt, one_nsmul]
  obtain ⟨θ', hIcoMembership⟩ := hPBound_20 K p j₀ a b l θ T₀ hp hPBound lmulCharpoly_4 hT₀ hXRepIdentity_2
  obtain ⟨C, A, hC, hA, h1728, h0⟩ := hPBound_22 K p j₀ a b l θ T x₁ toAffinePoint_54 hp hPBound lmulCharpoly_4 hT hx₁ hPBound_18 matrixZMod_46
    fun k hk hkp => ⟨xs k, hxs k hk hkp⟩
  obtain ⟨hcCImpl, hCNotMemAdjoin⟩ := constantCoeffIdentity_18 j₀ p T T₀ xs hxs icoConstantCoeff C A hC hA
  refine ⟨C, A, θ', hC, hA, ?_⟩
  rcases hIcoMembership with ⟨hj, hOfPowerSeries_3, hc₄, hValueNeZero_19⟩ | ⟨hj, hOfPowerSeries_3, hc₄, hValueNeZero_19⟩
  · exact Or.inl ⟨hj, hOfPowerSeries_3, hcCImpl.trans hc₄, hCNotMemAdjoin.trans hValueNeZero_19, h1728 hj⟩
  · exact Or.inr ⟨hj, hOfPowerSeries_3, hcCImpl.trans hc₄, hCNotMemAdjoin.trans hValueNeZero_19, h0 hj⟩

end Corollaries
