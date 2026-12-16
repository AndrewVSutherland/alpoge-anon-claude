import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms

variable {R : Type} [CommRing R]

private def CoeffCondition_32 (μ : Rˣ) (f : R⸨X⸩ → R⸨X⸩) : Prop :=
  ∀ (n : ℤ) (y : R⸨X⸩), (∀ m < n, y.coeff m = 0) →
    (∀ m < n, (f y).coeff m = 0) ∧ (f y).coeff n = (μ ^ n : Rˣ) * y.coeff n

private theorem yEqSingle {n : ℤ} {y : R⸨X⸩} (hy : ∀ m < n, y.coeff m = 0) :
    y = single n 1 * HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun k => y.coeff (n + k)) := by
  ext m
  rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  split_ifs with h
  · exact hy m (by omega)
  · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (by omega)]
    congr 1
    omega

private def singleCoeff (μ : Rˣ) (f : R⸨X⸩ → R⸨X⸩) (z : R⸨X⸩) (k : ℤ) : ℕ → R⸨X⸩
  | 0 => 0
  | i + 1 => singleCoeff μ f z k i + single (k + i)
      ((((μ ^ (k + i)) ⁻¹ : Rˣ) : R) * (z - f (singleCoeff μ f z k i)).coeff (k + i))

private theorem singleCoeffEqZero_2 (μ : Rˣ) (f : R⸨X⸩ → R⸨X⸩) (z : R⸨X⸩) {k m : ℤ}
    (hm : m < k) (i : ℕ) : (singleCoeff μ f z k i).coeff m = 0 := by
  induction i with
  | zero => simp [singleCoeff]
  | succ i ih =>
    rw [singleCoeff, HahnSeries.coeff_add, ih, HahnSeries.coeff_single_of_ne (by omega), add_zero]

private theorem singleCoeffIdentity (μ : Rˣ) (f : R⸨X⸩ → R⸨X⸩) (z : R⸨X⸩) {k m : ℤ}
    {i j : ℕ} (hij : i ≤ j) (hm : m < k + i) :
    (singleCoeff μ f z k j).coeff m = (singleCoeff μ f z k i).coeff m := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    rw [singleCoeff, HahnSeries.coeff_add, ih, HahnSeries.coeff_single_of_ne (by omega), add_zero]

private theorem singleCoeffEqZero {μ : Rˣ} (f : R⸨X⸩ →+ R⸨X⸩) (hf : CoeffCondition_32 μ f)
    {z : R⸨X⸩} {k : ℤ} (hz : ∀ m < k, z.coeff m = 0) (i : ℕ) :
    ∀ m < k + i, (z - f (singleCoeff μ f z k i)).coeff m = 0 := by
  induction i with
  | zero =>
    intro m hm
    simpa [singleCoeff] using hz m (by simpa using hm)
  | succ i ih =>
    intro m hm
    set c : R := (((μ ^ (k + i)) ⁻¹ : Rˣ) : R) * (z - f (singleCoeff μ f z k i)).coeff (k + i)
    have hs := hf (k + i) (single (k + i) c) fun m hm => by
      exact HahnSeries.coeff_single_of_ne (by omega)
    have hsplit : z - f (singleCoeff μ f z k (i + 1)) =
        (z - f (singleCoeff μ f z k i)) - f (single (k + i) c) := by
      rw [singleCoeff, map_add]
      abel
    rw [hsplit, HahnSeries.coeff_sub]
    rcases lt_or_eq_of_le (show m ≤ k + i by push_cast at hm; omega) with h | h
    · rw [ih m h, hs.1 m h, sub_zero]
    · subst h
      rw [hs.2, HahnSeries.coeff_single_same, ← mul_assoc, Units.mul_inv, one_mul, sub_self]

private theorem bijectiveInProof_18 {μ : Rˣ} (f : R⸨X⸩ →+ R⸨X⸩) (hf : CoeffCondition_32 μ f) :
    Function.Bijective f := by
  refine ⟨(injective_iff_map_eq_zero f).2 fun y hy => ?_, fun z => ?_⟩
  · by_contra hNeInProof
    have h := (hf y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm).2
    rw [hy, HahnSeries.coeff_zero] at h
    exact hNeInProof (HahnSeries.coeff_order_eq_zero.1 ((Units.mul_right_eq_zero _).1 h.symm))
  · set k := z.order
    have hz : ∀ m < k, z.coeff m = 0 := fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
    set y : R⸨X⸩ := single k 1 * HahnSeries.ofPowerSeries ℤ R
      (PowerSeries.mk fun i => (singleCoeff μ f z k (i + 1)).coeff (k + i))
    have hy : ∀ (i : ℕ), ∀ m < k + i, (y - singleCoeff μ f z k i).coeff m = 0 := by
      intro i m hm
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
      split_ifs with h
      · rw [singleCoeffEqZero_2 μ f z (by omega), sub_zero]
      · rw [PowerSeries.coeff_mk]
        have ht' : ((m - k).natAbs : ℤ) = m - k := Int.natAbs_of_nonneg (by omega)
        have ht : k + ((m - k).natAbs : ℤ) = m := by omega
        rw [ht]
        rcases le_total ((m - k).natAbs + 1) i with h' | h'
        · rw [singleCoeffIdentity μ f z h' (by rw [Nat.cast_add, ht']; omega), sub_self]
        · rw [singleCoeffIdentity μ f z h' hm, sub_self]
    refine ⟨y, ?_⟩
    ext m
    have hmi : m < k + (((m - k).toNat + 1 : ℕ) : ℤ) := by push_cast; omega
    have e1 := singleCoeffEqZero f hf hz _ m hmi
    have e2 := (hf _ _ (hy _)).1 m hmi
    rw [map_sub, HahnSeries.coeff_sub] at e2
    rw [HahnSeries.coeff_sub] at e1
    linear_combination e2 - e1

private theorem singleIdentity_177 {Φ Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩}
    (h : Φ (single 1 1) = Ψ (single 1 1)) (n : ℤ) (c : R) : Φ (single n c) = Ψ (single n c) := by
  have e : single (-1 : ℤ) (1 : R) * single 1 1 = 1 := by simp [HahnSeries.single_mul_single]
  have a : Φ (single (-1) 1) * Φ (single 1 1) = 1 := by rw [← map_mul, e, map_one Φ]
  have b : Ψ (single (-1) 1) * Ψ (single 1 1) = 1 := by rw [← map_mul, e, map_one Ψ]
  have hinv : Φ (single (-1) 1) = Ψ (single (-1) 1) :=
    calc Φ (single (-1) 1) = Φ (single (-1) 1) * (Ψ (single (-1) 1) * Ψ (single 1 1)) := by
          rw [b, mul_one]
      _ = (Φ (single (-1) 1) * Φ (single 1 1)) * Ψ (single (-1) 1) := by
          rw [h, mul_comm (Ψ (single (-1) 1)), mul_assoc]
      _ = Ψ (single (-1) 1) := by rw [a, one_mul]
  have honeImpl : ∀ n : ℤ, Φ (single n 1) = Ψ (single n 1) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have hk : single ((k : ℤ) + 1) (1 : R) = single (k : ℤ) 1 * single 1 1 := by
        simp [HahnSeries.single_mul_single]
      rw [hk, map_mul, map_mul, ih, h]
    | pred k ih =>
      have hk : single (-(k : ℤ) - 1) (1 : R) = single (-(k : ℤ)) 1 * single (-1) 1 := by
        rw [HahnSeries.single_mul_single, mul_one, sub_eq_add_neg]
      rw [hk, map_mul, map_mul, ih, hinv]
  have hc : single n c = algebraMap R R⸨X⸩ c * single n 1 := by
    rw [algebraMapEqHahnSeries, HahnSeries.single_mul_single, zero_add, mul_one]
  rw [hc, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, honeImpl]

private theorem algHomIcoEq {μ : Rˣ} (Φ Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩)
    (hΦ : CoeffCondition_32 μ Φ) (hΨ : CoeffCondition_32 μ Ψ) (h : Φ (single 1 1) = Ψ (single 1 1)) :
    Φ = Ψ := by
  refine AlgHom.ext fun y => ?_
  ext m
  set p : R⸨X⸩ := ∑ j ∈ Finset.Ico y.order (m + 1), single j (y.coeff j) with hSpanIdentity
  have hp : Φ p = Ψ p := by
    simp only [hSpanIdentity, map_sum]
    exact Finset.sum_congr rfl fun j _ => singleIdentity_177 h j _
  have hr : ∀ i < m + 1, (y - p).coeff i = 0 := by
    intro i hi
    rw [HahnSeries.coeff_sub, hSpanIdentity, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_single]
    by_cases hki : y.order ≤ i
    · rw [Finset.sum_eq_single_of_mem i (Finset.mem_Ico.2 ⟨hki, hi⟩)
        (fun j _ hj => by simp [Ne.symm hj])]
      simp
    · rw [Finset.sum_eq_zero (fun j hj => by
        have := (Finset.mem_Ico.1 hj).1
        simp [show i ≠ j by omega]), sub_zero]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have hsplit : y = p + (y - p) := by abel
  rw [hsplit, map_add, map_add, HahnSeries.coeff_add, HahnSeries.coeff_add, hp,
    (hΦ _ _ hr).1 m (by omega), (hΨ _ _ hr).1 m (by omega)]

private def singleHahnSeries : (R⸨X⸩)ˣ :=
  ⟨single 1 1, single (-1) 1, by simp [HahnSeries.single_mul_single],
    by simp [HahnSeries.single_mul_single]⟩

private theorem powEqSingle_2 (n : ℤ) : ((singleHahnSeries ^ n : (R⸨X⸩)ˣ) : R⸨X⸩) = single n 1 := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    simp [singleHahnSeries, HahnSeries.single_mul_single]
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    simp [singleHahnSeries, HahnSeries.single_mul_single, sub_eq_add_neg]

private theorem singleEqPowerSeries (n m : ℤ) (w : PowerSeries R) :
    (single n 1 * HahnSeries.ofPowerSeries ℤ R w).coeff m =
      if m < n then 0 else PowerSeries.coeff (m - n).natAbs w := by
  rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  simp only [sub_neg]

private theorem coeffConditionEqU (μ : Rˣ) (u : R⸨X⸩) (h1 : u.coeff 1 = μ)
    (h0 : ∀ n < 1, u.coeff n = 0) :
    ∃ Φ : R⸨X⸩ →ₐ[R] R⸨X⸩, CoeffCondition_32 μ Φ ∧ Φ (single 1 1) = u := by
  set v : PowerSeries R := PowerSeries.mk fun k => u.coeff (1 + k) with hvImpl
  have hu : u = single 1 1 * HahnSeries.ofPowerSeries ℤ R v := yEqSingle h0
  have hv0Impl : PowerSeries.constantCoeff v = μ := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hvImpl, PowerSeries.coeff_mk]
    simpa using h1
  have hvu : IsUnit v := PowerSeries.isUnit_iff_constantCoeff.2 (hv0Impl ▸ μ.isUnit)
  set a : PowerSeries R := PowerSeries.X * v with hAEqAdd_2
  have ha0 : PowerSeries.constantCoeff a = 0 := by simp [hAEqAdd_2]
  have ha : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' ha0
  let g : PowerSeries R →+* R⸨X⸩ := (HahnSeries.ofPowerSeries ℤ R).comp
    (PowerSeries.substAlgHom (R := R) (S := R) ha : PowerSeries R →ₐ[R] PowerSeries R).toRingHom
  have hg : ∀ f, g f = HahnSeries.ofPowerSeries ℤ R (PowerSeries.subst a f) := fun f => by
    simp [g, PowerSeries.coe_substAlgHom]
  have hSubmoduleSubfieldIdentity_2 : g PowerSeries.X = u := by
    rw [hg, PowerSeries.subst_X ha, hAEqAdd_2, map_mul, HahnSeries.ofPowerSeries_X, ← hu]
  have hunit : IsUnit u := by
    rw [hu]
    exact singleHahnSeries.isUnit.mul (hvu.map _)
  have hgu : ∀ y : Submonoid.powers (PowerSeries.X : PowerSeries R), IsUnit (g y) := by
    rintro ⟨_, k, rfl⟩
    simpa [map_pow, hSubmoduleSubfieldIdentity_2] using hunit.pow k
  let isLocalizationLift_2 : R⸨X⸩ →+* R⸨X⸩ := IsLocalization.lift (M := Submonoid.powers PowerSeries.X) hgu
  have hHahnSeriesIdentity_5 : ∀ f, isLocalizationLift_2 (HahnSeries.ofPowerSeries ℤ R f) = g f := fun f =>
    IsLocalization.lift_eq (M := Submonoid.powers PowerSeries.X) (S := R⸨X⸩) hgu f
  let Φ : R⸨X⸩ →ₐ[R] R⸨X⸩ :=
    { isLocalizationLift_2 with
      commutes' := fun r => by
        have hC : algebraMap R R⸨X⸩ r = HahnSeries.ofPowerSeries ℤ R (PowerSeries.C r) := by
          rw [algebraMapEqHahnSeries, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
        change isLocalizationLift_2 (algebraMap R R⸨X⸩ r) = algebraMap R R⸨X⸩ r
        rw [hC, hHahnSeriesIdentity_5, hg, PowerSeries.subst_C]
        rfl }
  have hΦ : ∀ f, Φ (HahnSeries.ofPowerSeries ℤ R f) = g f := hHahnSeriesIdentity_5
  have hSingleEqHahnSeries : Φ (single 1 1) = u := by rw [← HahnSeries.ofPowerSeries_X, hΦ, hSubmoduleSubfieldIdentity_2]
  set V : (PowerSeries R)ˣ := hvu.unit
  have hUnitsIdentity_4 : Units.map (Φ : R⸨X⸩ →* R⸨X⸩) singleHahnSeries =
      singleHahnSeries * Units.map (HahnSeries.ofPowerSeries ℤ R : PowerSeries R →* R⸨X⸩) V := by
    ext
    simp [singleHahnSeries, V, hSingleEqHahnSeries, ← hu]
  have hSingleIdentity_2 : ∀ n : ℤ, Φ (single n 1) =
      single n 1 * HahnSeries.ofPowerSeries ℤ R ((V ^ n : (PowerSeries R)ˣ) : PowerSeries R) := by
    intro n
    have := congrArg Units.val (congrArg (· ^ n) hUnitsIdentity_4)
    simp only [← map_zpow, mul_zpow, Units.val_mul, Units.coe_map, powEqSingle_2] at this
    simpa using this
  have hV : ∀ n : ℤ, PowerSeries.constantCoeff ((V ^ n : (PowerSeries R)ˣ) : PowerSeries R) =
      ((μ ^ n : Rˣ) : R) := by
    intro n
    have hmapImpl : Units.map ((PowerSeries.constantCoeff (R := R) : PowerSeries R →+* R) : PowerSeries R →* R) V = μ := by
      ext
      simp [V, hv0Impl]
    have := congrArg Units.val (congrArg (· ^ n) hmapImpl)
    simpa [← map_zpow] using this
  refine ⟨Φ, fun n y hy => ?_, hSingleEqHahnSeries⟩
  set f : PowerSeries R := PowerSeries.mk fun k => y.coeff (n + k)
  have hy' : y = single n 1 * HahnSeries.ofPowerSeries ℤ R f := yEqSingle hy
  have hSingleIdentity : Φ y = single n 1 * HahnSeries.ofPowerSeries ℤ R
      (((V ^ n : (PowerSeries R)ˣ) : PowerSeries R) * PowerSeries.subst a f) := by
    rw [hy', map_mul, hSingleIdentity_2, hΦ, hg, map_mul, mul_assoc]
  have hc : PowerSeries.constantCoeff (PowerSeries.subst a f) = y.coeff n := by
    have := PowerSeries.constantCoeff_subst_of_constantCoeff_zero ha0 f
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at this
    rw [show PowerSeries.constantCoeff (PowerSeries.subst a f) =
      MvPowerSeries.constantCoeff (PowerSeries.subst a f) from rfl, this,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [f]
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [hSingleIdentity, singleEqPowerSeries]
    simp [hm]
  · rw [hSingleIdentity, singleEqPowerSeries]
    simp only [lt_self_iff_false, ↓reduceIte, sub_self, Int.natAbs_zero]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hV, hc]

theorem bijectiveToRingHom : CoeffCoeffConditionCondition := by
  intro R _ μ u h1 h0
  obtain ⟨Φ, hΦ, hX⟩ := coeffConditionEqU μ u h1 h0
  have hb := bijectiveInProof_18 Φ.toRingHom.toAddMonoidHom hΦ
  refine ⟨AlgEquiv.ofBijective Φ hb, ⟨hΦ, hX⟩, ?_⟩
  rintro Ψ ⟨hΨ, finiteIndexInProof_28⟩
  have := algHomIcoEq (Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩) Φ hΨ hΦ (by simpa [hX] using finiteIndexInProof_28)
  refine AlgEquiv.ext fun y => ?_
  simpa using congrArg (fun F : R⸨X⸩ →ₐ[R] R⸨X⸩ => F y) this

end Arithmetic.MilnorWood.GenusImpl.NormalForms
