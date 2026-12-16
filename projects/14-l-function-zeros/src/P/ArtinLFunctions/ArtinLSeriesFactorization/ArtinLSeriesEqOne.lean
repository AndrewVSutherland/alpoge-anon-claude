module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.ArtinLSeriesCondition

@[expose] public section

namespace ArtinLSeries.FiniteDimensionalSubalgebraCondition

open NumberField

namespace CardTopSubtypeUnivEquivTheory

theorem prodEqSum_31 {ι : Type} (u : ℂ) (hu : u ≠ 0) (k : ι → ℤ) (s : Finset ι) :
    ∏ i ∈ s, u ^ k i = u ^ ∑ i ∈ s, k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hu]

theorem prodEqSum_43 {ι : Type} [Fintype ι] (u : ℂ) (hu : u ≠ 0) (e : ι → ℕ) (n : ι → ℤ) :
    ∏ i, (u ^ e i) ^ n i = u ^ (∑ i, (e i : ℤ) * n i) := by
  rw [← prodEqSum_31 u hu]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← zpow_mul]

end CardTopSubtypeUnivEquivTheory

open CardTopSubtypeUnivEquivTheory

theorem expIdentity_148 {ι : Type} [Fintype ι] (u : ℂ) (hu : u ≠ 0) (e : ι → ℕ) (w : ι → ℂ)
    (n : ι → ℤ) :
    ∏ i, (u ^ e i * Complex.exp (w i)) ^ n i =
      u ^ (∑ i, (e i : ℤ) * n i) * Complex.exp (∑ i, (n i : ℂ) * w i) := by
  simp only [mul_zpow, Finset.prod_mul_distrib]
  rw [prodEqSum_43 u hu, Complex.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.exp_int_mul]

theorem prodEqSum_18 {ι : Type} [Fintype ι] (A B C : ℂ) (hA : A ≠ 0) (hB : B ≠ 0)
    (hC : C ≠ 0) (e a b : ι → ℕ) (y : ι → ℂ) (n : ι → ℤ) :
    ∏ i, (A ^ e i * B ^ a i * C ^ b i * y i) ^ n i =
      A ^ (∑ i, (e i : ℤ) * n i) * B ^ (∑ i, (a i : ℤ) * n i) * C ^ (∑ i, (b i : ℤ) * n i) *
        ∏ i, y i ^ n i := by
  simp only [mul_zpow, Finset.prod_mul_distrib]
  rw [prodEqSum_43 A hA, prodEqSum_43 B hB, prodEqSum_43 C hC]

theorem toNatEqProd {ι : Type} [Fintype ι] (x : ι → ℂ) (hx : ∀ i, x i ≠ 0) (n : ι → ℤ) :
    (∏ i, x i ^ (n i).toNat) / ∏ i, x i ^ (-n i).toNat = ∏ i, x i ^ n i := by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hx i), Int.toNat_sub_toNat_neg]

theorem subgroupEqOne {G : Type*} [Group G] [Fintype G] (g : G) :
    artinLSeries_3 (⊤ : Subgroup G) 1 g = 1 := by
  classical
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp only [artinLSeries_3, subtypeToMonoidHom, Subgroup.mem_top, dite_true, MonoidHom.one_apply, Units.val_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Subgroup.card_top,
    ← Nat.card_eq_fintype_card]
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ : G => trivial)]
  exact inv_mul_cancel₀ hG

theorem artinLSeriesEqOne {H : Type*} [Group H] : artinLSeries_14 (1 : H →* ℂˣ) = 1 := by
  simp [artinLSeries_14]

end ArtinLSeries.FiniteDimensionalSubalgebraCondition
