import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms.OrderTopAddLeMulSingleEqZeroTheory

open Arithmetic.MilnorWood.GenusImpl

def toFunMapOne {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun y := y.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul ρ.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero ρ.toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add ρ.toAddMonoidHom

theorem arithmeticGenusEq_5 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (y : R⸨X⸩) :
    toFunMapOne ρ y = y.map ρ := rfl

theorem hahnSeriesIdentity_9 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (c : R) :
    toFunMapOne ρ (HahnSeries.single 0 c) = HahnSeries.single 0 (ρ c) := by
  ext n
  simp [arithmeticGenusEq_5, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem withTopLeOrderTop_5 {R : Type} [CommRing R] {y : R⸨X⸩} {m : ℤ} (h : ∀ n < m, y.coeff n = 0) :
    (m : WithTop ℤ) ≤ y.orderTop := by
  by_cases hy : y = 0
  · simp [hy]
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hy, WithTop.coe_le_coe]
  by_contra hlt
  exact (mt HahnSeries.coeff_order_eq_zero.mp hy) (h _ (lt_of_not_ge hlt))

theorem coeffCondition_2 {R : Type} [CommRing R] {a b : ℕ} {y z : R⸨X⸩} (hy : CoeffCondition_2 a y) (hz : CoeffCondition_2 b z) :
    CoeffCondition_2 (a + b) (y * z) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  have hy0 : y ≠ 0 := fun h => by simp [h] at hy; exact zero_ne_one hy.1
  have hz0Impl : z ≠ 0 := fun h => by simp [h] at hz; exact zero_ne_one hz.1
  have hyo : y.order = -(a : ℤ) := le_antisymm
    (HahnSeries.order_le_of_coeff_ne_zero (by rw [hy.1]; exact one_ne_zero))
    (by by_contra h; exact (mt HahnSeries.coeff_order_eq_zero.mp hy0) (hy.2 _ (lt_of_not_ge h)))
  have hzo : z.order = -(b : ℤ) := le_antisymm
    (HahnSeries.order_le_of_coeff_ne_zero (by rw [hz.1]; exact one_ne_zero))
    (by by_contra h; exact (mt HahnSeries.coeff_order_eq_zero.mp hz0Impl) (hz.2 _ (lt_of_not_ge h)))
  constructor
  · have := HahnSeries.coeff_mul_order_add_order y z
    rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hyo, hzo, hy.1, hz.1, one_mul] at this
    rw [← this]
    congr 1
    push_cast
    ring
  · intro n hn
    apply HahnSeries.coeff_eq_zero_of_lt_orderTop
    calc (n : WithTop ℤ) < ((-(a : ℤ) + -(b : ℤ) : ℤ) : WithTop ℤ) := by
          rw [WithTop.coe_lt_coe]; push_cast at hn; omega
      _ = ((-(a : ℤ) : ℤ) : WithTop ℤ) + ((-(b : ℤ) : ℤ) : WithTop ℤ) := by push_cast; rfl
      _ ≤ y.orderTop + z.orderTop := add_le_add (withTopLeOrderTop_5 hy.2) (withTopLeOrderTop_5 hz.2)
      _ ≤ (y * z).orderTop := HahnSeries.orderTop_add_le_mul

theorem existsBaseChangeToAffine {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (hρ : Function.Injective ρ)
    {y : S⸨X⸩} (hy : LowStepFtopData ρ.range y) : ∃ y₀ : R⸨X⸩, y₀.map ρ = y := by
  choose c hc using hy
  have hsupp : Function.support c ⊆ y.support := by
    intro n hn h
    apply hn
    apply hρ
    rw [hc n, map_zero]
    exact h
  refine ⟨⟨c, y.isPWO_support.mono hsupp⟩, ?_⟩
  ext n
  exact hc n

variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]

def mvPolynomialValuation (A : Subalgebra K K⸨X⸩) : Subalgebra (ResidueField O) (ResidueField O)⸨X⸩ where
  carrier := {z | ∃ y : O⸨X⸩, y.map (algebraMap O K) ∈ A ∧ y.map (residue O) = z}
  mul_mem' := by
    rintro _ _ ⟨y, hy, rfl⟩ ⟨y', hy', rfl⟩
    refine ⟨y * y', ?_, ?_⟩
    · rw [← arithmeticGenusEq_5, map_mul]
      exact A.mul_mem hy hy'
    · rw [← arithmeticGenusEq_5, map_mul]
      rfl
  add_mem' := by
    rintro _ _ ⟨y, hy, rfl⟩ ⟨y', hy', rfl⟩
    refine ⟨y + y', ?_, ?_⟩
    · rw [← arithmeticGenusEq_5, map_add]
      exact A.add_mem hy hy'
    · rw [← arithmeticGenusEq_5, map_add]
      rfl
  algebraMap_mem' := by
    intro c
    obtain ⟨c, rfl⟩ := residue_surjective c
    refine ⟨HahnSeries.single 0 c, ?_, ?_⟩
    · rw [← arithmeticGenusEq_5, hahnSeriesIdentity_9, ← algebraMapEqHahnSeries]
      exact A.algebraMap_mem _
    · rw [← arithmeticGenusEq_5, hahnSeriesIdentity_9, algebraMapEqHahnSeries]

theorem zMembership_18 {A : Subalgebra K K⸨X⸩} {z : (ResidueField O)⸨X⸩} :
    z ∈ mvPolynomialValuation (O := O) A ↔ ∃ y : O⸨X⸩, y.map (algebraMap O K) ∈ A ∧ y.map (residue O) = z := Iff.rfl

variable [IsFractionRing O K]

theorem monicEqZero_3 {g : ℕ} (C : MvPolynomialPolynomialConstBallData K g) (hg : 0 < g)
    (hy : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, CoeffCondition_2 j y ∧ LowStepFtopData (algebraMap O K).range y)
    (m : ℕ) (hm : 2 * g ≤ m) : ∃ u : O⸨X⸩, u.map (algebraMap O K) ∈ C.ring ∧ CoeffCondition_2 m u := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  by_cases hltInProof_2 : m ≤ 4 * g
  · obtain ⟨y, hyA, hymImpl, hyO⟩ := hy m ⟨hm, hltInProof_2⟩
    obtain ⟨u, rfl⟩ := existsBaseChangeToAffine (algebraMap O K) (IsFractionRing.injective O K) hyO
    refine ⟨u, hyA, ?_, ?_⟩
    · apply IsFractionRing.injective O K
      simpa using hymImpl.1
    · intro n hn
      apply IsFractionRing.injective O K
      simpa using hymImpl.2 n hn
  · obtain ⟨u, hu, hum⟩ := ih (m - 2 * g) (by omega) (by omega)
    obtain ⟨v, hvImpl, hvm⟩ := ih (2 * g) (by omega) le_rfl
    refine ⟨u * v, ?_, ?_⟩
    · rw [← arithmeticGenusEq_5, map_mul]
      exact C.ring.mul_mem hu hvImpl
    · have := coeffCondition_2 hum hvm
      rwa [Nat.sub_add_cancel (by omega)] at this

theorem coeffAlgebraMap {g : ℕ} (C : MvPolynomialPolynomialConstBallData K g) (hg : 0 < g)
    (hy : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, CoeffCondition_2 j y ∧ LowStepFtopData (algebraMap O K).range y)
    {z : (ResidueField O)⸨X⸩} (hz : z ∈ mvPolynomialValuation (O := O) C.ring) (N : ℕ) (hN : 2 * g ≤ N + 1)
    (integerInProof_16 : ∀ n < -(N : ℤ), z.coeff n = 0) :
    ∃ y : O⸨X⸩, y.map (algebraMap O K) ∈ C.ring ∧ y.map (residue O) = z ∧ ∀ n < -(N : ℤ), y.coeff n = 0 := by
  obtain ⟨y₀, hHahnSeries_48, rfl⟩ := hz
  suffices H : ∀ (d : ℕ) (y : O⸨X⸩), y.map (algebraMap O K) ∈ C.ring →
      y.map (residue O) = y₀.map (residue O) → (∀ n < -((N + d : ℕ) : ℤ), y.coeff n = 0) →
      ∃ y' : O⸨X⸩, y'.map (algebraMap O K) ∈ C.ring ∧ y'.map (residue O) = y₀.map (residue O) ∧
        ∀ n < -(N : ℤ), y'.coeff n = 0 by
    obtain ⟨d, hd⟩ : ∃ d : ℕ, ∀ n < -((N + d : ℕ) : ℤ), y₀.coeff n = 0 := by
      refine ⟨(-y₀.order).toNat, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order ?_⟩
      push_cast at hn
      omega
    exact H d y₀ hHahnSeries_48 rfl hd
  intro d
  induction d with
  | zero =>
    intro y hyA hyr distInProof_13
    exact ⟨y, hyA, hyr, by simpa using distInProof_13⟩
  | succ d ih =>
    intro y hyA hyr distInProof_13
    obtain ⟨u, hMem_23, hum⟩ := monicEqZero_3 C hg hy (N + (d + 1)) (by omega)
    have hc : residue O (y.coeff (-((N + (d + 1) : ℕ) : ℤ))) = 0 := by
      have := congrArg (fun w => w.coeff (-((N + (d + 1) : ℕ) : ℤ))) hyr
      simp only [HahnSeries.map_coeff] at this
      rw [this]
      exact integerInProof_16 _ (by push_cast; omega)
    refine ih (y - HahnSeries.single 0 (y.coeff (-((N + (d + 1) : ℕ) : ℤ))) * u) ?_ ?_ ?_
    · rw [← arithmeticGenusEq_5, map_sub, map_mul, hahnSeriesIdentity_9, ← algebraMapEqHahnSeries]
      exact C.ring.sub_mem hyA (C.ring.mul_mem (C.ring.algebraMap_mem _) hMem_23)
    · rw [← arithmeticGenusEq_5, map_sub, map_mul, hahnSeriesIdentity_9, hc, HahnSeries.single_eq_zero,
        zero_mul, sub_zero]
      exact hyr
    · intro n hn
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_zero_mul]
      rcases lt_or_eq_of_le (show n ≤ -((N + (d + 1) : ℕ) : ℤ) by push_cast at hn ⊢; omega) with h | h
      · rw [distInProof_13 n h, hum.2 n h, mul_zero, sub_zero]
      · rw [h, hum.1, mul_one, sub_self]

end Arithmetic.MilnorWood.GenusImpl.NormalForms.OrderTopAddLeMulSingleEqZeroTheory
