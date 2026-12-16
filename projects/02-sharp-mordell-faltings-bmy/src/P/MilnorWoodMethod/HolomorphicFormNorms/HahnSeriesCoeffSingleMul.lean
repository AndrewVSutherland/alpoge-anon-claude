import P.MilnorWoodMethod.HolomorphicFormNorms.MapMulAlgEquivEq
import P.MilnorWoodMethod.HolomorphicFormNorms.Forms

noncomputable section

namespace Arithmetic.MilnorWood.FormsL2Norm

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)

namespace aevalIndicatorIdentity
open HahnSeries (single)

theorem coeffIdentity_177 (x : ℂ⸨X⸩) (n : ℤ) : (aevalEqPolynomial x).coeff n = ((n : ℂ) + 1) * x.coeff (n + 1) := by
  simp [aevalEqPolynomial, LaurentSeries.hasseDeriv_coeff, zsmul_eq_mul]

theorem hahnSeriesEqPowerSeries_5 (p : PowerSeries ℂ) (n : ℤ) :
    (HahnSeries.ofPowerSeries ℤ ℂ p).coeff n =
      if 0 ≤ n then PowerSeries.coeff n.toNat p else 0 := by
  split_ifs with h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp [HahnSeries.ofPowerSeries_apply_coeff]
  · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨m, hm⟩
    simp at hm
    omega

theorem hahnSeriesIdentity_10 (p : PowerSeries ℂ) :
    aevalEqPolynomial (HahnSeries.ofPowerSeries ℤ ℂ p) =
      HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative (R := ℂ) p) := by
  ext n
  rw [coeffIdentity_177, hahnSeriesEqPowerSeries_5, hahnSeriesEqPowerSeries_5]
  by_cases h : 0 ≤ n
  · rw [ite_eq_left (by omega), ite_eq_left h, PowerSeries.coeff_derivative]
    have : (n + 1).toNat = n.toNat + 1 := by omega
    rw [this, mul_comm]
    congr 1
    have h2 : ((n.toNat : ℤ) : ℂ) = (n : ℂ) := by rw [Int.toNat_of_nonneg h]
    rw [← h2]
    push_cast
    ring
  · rw [ite_eq_right h]
    by_cases h' : n = -1
    · subst h'
      simp
    · rw [ite_eq_right (by omega), mul_zero]

theorem hahnSeriesEqAlgebraMap (a : ℤ) (x : ℂ⸨X⸩) :
    aevalEqPolynomial (single a (1 : ℂ) * x) = single (a - 1) (a : ℂ) * x + single a (1 : ℂ) * aevalEqPolynomial x := by
  ext n
  rw [HahnSeries.coeff_add, coeffIdentity_177, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
    HahnSeries.coeff_single_mul, coeffIdentity_177]
  have h1 : n - (a - 1) = n + 1 - a := by ring
  have h2 : n - a + 1 = n + 1 - a := by ring
  rw [h1, h2, show n + 1 - a = n + 1 - a from rfl]
  push_cast
  ring

theorem singleIdentity_120 (m : ℤ) : (single m (1 : ℂ) : ℂ⸨X⸩) = (single 1 (1 : ℂ) : ℂ⸨X⸩) ^ m := by
  rcases m with j | j
  · simp [HahnSeries.single_pow]
  · rw [zpow_negSucc, HahnSeries.single_pow]
    apply eq_inv_of_mul_eq_one_left
    rw [HahnSeries.single_mul_single]
    simp only [one_pow, mul_one, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [Int.negSucc_eq]
    simp

theorem singleNeZero : (single 1 (1 : ℂ) : ℂ⸨X⸩) ≠ 0 := by
  simp

theorem mvPowerSeriesIdentity (x : ℂ⸨X⸩) : x = single x.order (1 : ℂ) *
    HahnSeries.ofPowerSeries ℤ ℂ x.powerSeriesPart := by
  rw [LaurentSeries.ofPowerSeries_powerSeriesPart, ← mul_assoc, HahnSeries.single_mul_single]
  simp

theorem mulEqAdd_23 (x y : ℂ⸨X⸩) : aevalEqPolynomial (x * y) = x * aevalEqPolynomial y + y * aevalEqPolynomial x := by
  obtain ⟨a, P, hx⟩ : ∃ a P, x = single a (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ P :=
    ⟨_, _, mvPowerSeriesIdentity x⟩
  obtain ⟨b, Q, hy⟩ : ∃ b Q, y = single b (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ Q :=
    ⟨_, _, mvPowerSeriesIdentity y⟩
  subst hx hy
  have hPQ : aevalEqPolynomial (HahnSeries.ofPowerSeries ℤ ℂ (P * Q)) = HahnSeries.ofPowerSeries ℤ ℂ P *
      aevalEqPolynomial (HahnSeries.ofPowerSeries ℤ ℂ Q) + HahnSeries.ofPowerSeries ℤ ℂ Q *
      aevalEqPolynomial (HahnSeries.ofPowerSeries ℤ ℂ P) := by
    rw [hahnSeriesIdentity_10, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hahnSeriesIdentity_10,
      hahnSeriesIdentity_10]
  have hs : (single (a + b) (1 : ℂ) : ℂ⸨X⸩) = single a 1 * single b 1 := by
    rw [HahnSeries.single_mul_single, mul_one]
  have hxy : single a (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ P *
      (single b (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ Q) =
      single (a + b) (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ (P * Q) := by
    rw [hs, map_mul]; ring
  rw [hxy, hahnSeriesEqAlgebraMap, hPQ, hahnSeriesEqAlgebraMap, hahnSeriesEqAlgebraMap]
  have e1 : ∀ (m : ℤ) (c : ℂ), (single m c : ℂ⸨X⸩) = HahnSeries.C c * single m (1 : ℂ) := by
    intro m c
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
  rw [e1 (a + b - 1), e1 (a - 1), e1 (b - 1)]
  rw [singleIdentity_120 (a + b - 1), singleIdentity_120 (a - 1), singleIdentity_120 (b - 1),
    singleIdentity_120 (a + b), singleIdentity_120 a, singleIdentity_120 b]
  set t : ℂ⸨X⸩ := single 1 (1 : ℂ)
  have ht : t ≠ 0 := singleNeZero
  have singleIdentity : t ^ a = t * t ^ (a - 1) := by rw [← zpow_one_add₀ ht]; ring_nf
  have evalIdentity : t ^ b = t * t ^ (b - 1) := by rw [← zpow_one_add₀ ht]; ring_nf
  have hPowIdentity_97 : t ^ (a + b - 1) = t * t ^ (a - 1) * t ^ (b - 1) := by
    rw [mul_assoc, ← zpow_add₀ ht, ← zpow_one_add₀ ht]; ring_nf
  have hPowIdentity_906 : t ^ (a + b) = t * t * t ^ (a - 1) * t ^ (b - 1) := by
    rw [mul_assoc, mul_assoc, ← zpow_add₀ ht, ← zpow_one_add₀ ht, ← zpow_one_add₀ ht]; ring_nf
  rw [hPowIdentity_97, hPowIdentity_906, singleIdentity, evalIdentity]
  push_cast
  simp only [map_add]
  ring

def derivationInProof_98 : Derivation ℂ ℂ⸨X⸩ ℂ⸨X⸩ where
  toFun := aevalEqPolynomial
  map_add' x y := map_add (LaurentSeries.derivative ℂ) x y
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [Algebra.smul_def, GenusImpl.algebraMapIdentity_7 c (aevalEqPolynomial x), GenusImpl.algebraMapEqHahnSeries]
    ext n
    rw [coeffIdentity_177, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, coeffIdentity_177]
    simp only [sub_zero]
    ring
  map_one_eq_zero' := by
    ext n
    show (aevalEqPolynomial 1).coeff n = (0 : ℂ⸨X⸩).coeff n
    rw [coeffIdentity_177, HahnSeries.coeff_one, HahnSeries.coeff_zero]
    by_cases h : n = -1
    · subst h; simp
    · rw [ite_eq_right (by omega)]; simp
  leibniz' x y := by
    show aevalEqPolynomial (x * y) = x • aevalEqPolynomial y + y • aevalEqPolynomial x
    rw [smul_eq_mul, smul_eq_mul]; exact mulEqAdd_23 x y

theorem derivationIdentity_82 (x : ℂ⸨X⸩) : derivationInProof_98 x = aevalEqPolynomial x := rfl

end aevalIndicatorIdentity

namespace aevalIndicatorIdentity
open HahnSeries (single)

def nonUnitalSubalgebra (u : ℂ⸨X⸩) : Prop := ∀ m < 0, u.coeff m = 0

theorem orderNonneg_4 {u : ℂ⸨X⸩} (h : nonUnitalSubalgebra u) (hu : u ≠ 0) : 0 ≤ u.order := by
  by_contra h'
  have h2 := HahnSeries.leadingCoeff_ne_zero.mpr hu
  rw [HahnSeries.leadingCoeff_eq] at h2
  exact h2 (h _ (by omega))

theorem hahnSeriesCoeffEqZeroOfLtOrder {u v : ℂ⸨X⸩} (hu : nonUnitalSubalgebra u) (hvImpl : nonUnitalSubalgebra v) : nonUnitalSubalgebra (u * v) := by
  intro m hm
  by_cases hu0 : u = 0
  · simp [hu0]
  by_cases hv0Impl : v = 0
  · simp [hv0Impl]
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul hu0 hv0Impl]
  have := orderNonneg_4 hu hu0
  have := orderNonneg_4 hvImpl hv0Impl
  omega

theorem hahnSeriesCoeffOne : nonUnitalSubalgebra 1 := by
  intro m hm
  rw [HahnSeries.coeff_one, ite_eq_right (by omega)]

theorem succPowSucc_30 {u : ℂ⸨X⸩} (hu : nonUnitalSubalgebra u) (n : ℕ) : nonUnitalSubalgebra (u ^ n) := by
  induction n with
  | zero => simpa using hahnSeriesCoeffOne
  | succ n ih => rw [pow_succ]; exact hahnSeriesCoeffEqZeroOfLtOrder ih hu

theorem coeffIdentityMulZero {u : ℂ⸨X⸩} (hu : nonUnitalSubalgebra u) : nonUnitalSubalgebra (aevalEqPolynomial u) := by
  intro m hm
  rw [coeffIdentity_177]
  by_cases h : m = -1
  · subst h; simp
  · rw [hu _ (by omega), mul_zero]

theorem coeffEqZero_93 (u : ℂ⸨X⸩) : (aevalEqPolynomial u).coeff (-1) = 0 := by
  rw [coeffIdentity_177]; simp

theorem algebraMapEqCoeff_2 (c : ℂ) (u : ℂ⸨X⸩) (n : ℤ) :
    (algebraMap ℂ ℂ⸨X⸩ c * u).coeff n = c * u.coeff n := by
  rw [GenusImpl.algebraMapEqHahnSeries, HahnSeries.coeff_single_mul, sub_zero]

theorem isLocalRingIdentity_2 {τ : ℂ⸨X⸩} (h0 : ∀ n < 1, τ.coeff n = 0) (h1 : τ.coeff 1 = 1) (m : ℤ) :
    (τ ^ m * aevalEqPolynomial τ).coeff (-1) = if m = -1 then 1 else 0 := by
  have hτ : τ ≠ 0 := by
    intro h; rw [h] at h1; simp at h1
  split_ifs with hm
  · subst hm
    set w : ℂ⸨X⸩ := single (-1) (1 : ℂ) * τ with hw
    have hSingleIdentity_8 : τ = single 1 (1 : ℂ) * w := by
      rw [hw, ← mul_assoc, HahnSeries.single_mul_single]; simp
    have hwn : nonUnitalSubalgebra w := by
      intro m hm
      rw [hw, HahnSeries.coeff_single_mul]
      rw [one_mul]; exact h0 (m - -1) (by omega)
    have hw0 : w.coeff 0 = 1 := by
      rw [hw, HahnSeries.coeff_single_mul]; simpa using h1
    have hwne : w ≠ 0 := by
      intro h; rw [h] at hw0; simp at hw0
    have hwo : w.order = 0 := by
      have := HahnSeries.order_le_of_coeff_ne_zero (x := w) (g := 0)
        (by rw [hw0]; exact one_ne_zero)
      have := orderNonneg_4 hwn hwne
      omega
    have hwi : nonUnitalSubalgebra w⁻¹ := by
      have hDivSelfIdentity : w⁻¹ ≠ 0 := inv_ne_zero hwne
      have ho := HahnSeries.order_mul hDivSelfIdentity hwne
      rw [inv_mul_cancel₀ hwne, HahnSeries.order_one, hwo] at ho
      intro m hm
      apply HahnSeries.coeff_eq_zero_of_lt_order
      omega
    have hd : aevalEqPolynomial τ = w + single 1 (1 : ℂ) * aevalEqPolynomial w := by
      rw [hSingleIdentity_8, hahnSeriesEqAlgebraMap]; simp
    have ht : (single 1 (1 : ℂ) : ℂ⸨X⸩) ≠ 0 := singleNeZero
    have key : τ ^ (-1 : ℤ) * aevalEqPolynomial τ = single (-1) (1 : ℂ) + w⁻¹ * aevalEqPolynomial w := by
      rw [hd, zpow_neg_one, hSingleIdentity_8, mul_inv, mul_add]
      have e : (single (-1) (1 : ℂ) : ℂ⸨X⸩) = (single 1 (1 : ℂ))⁻¹ := by
        rw [singleIdentity_120 (-1), zpow_neg_one]
      rw [e]
      field_simp
    rw [key, HahnSeries.coeff_add, hahnSeriesCoeffEqZeroOfLtOrder hwi (coeffIdentityMulZero hwn) _ (by omega)]
    simp
  · have hD := Derivation.leibniz_zpow derivationInProof_98 τ (m + 1)
    rw [derivationIdentity_82, derivationIdentity_82, add_sub_cancel_right] at hD
    have e : aevalEqPolynomial (τ ^ (m + 1)) = algebraMap ℂ ℂ⸨X⸩ ((m : ℂ) + 1) * (τ ^ m * aevalEqPolynomial τ) := by
      rw [hD, zsmul_eq_mul, smul_eq_mul]
      have : ((m + 1 : ℤ) : ℂ⸨X⸩) = algebraMap ℂ ℂ⸨X⸩ ((m : ℂ) + 1) := by
        rw [map_add, map_one, map_intCast]; push_cast; ring
      rw [this]
    have := coeffEqZero_93 (τ ^ (m + 1))
    rw [e, algebraMapEqCoeff_2] at this
    have hm1 : (m : ℂ) + 1 ≠ 0 := by
      intro h
      apply hm
      have : ((m + 1 : ℤ) : ℂ) = 0 := by push_cast; exact h
      have := Int.cast_eq_zero.mp this
      omega
    exact (mul_eq_zero.mp this).resolve_left hm1

end aevalIndicatorIdentity

namespace aevalIndicatorIdentity
open HahnSeries (single)

theorem singleEqAlgebraMap (j : ℤ) (c : ℂ) :
    (single j c : ℂ⸨X⸩) = algebraMap ℂ ℂ⸨X⸩ c * (single 1 (1 : ℂ) : ℂ⸨X⸩) ^ j := by
  rw [← singleIdentity_120, GenusImpl.algebraMapEqHahnSeries, HahnSeries.single_mul_single, zero_add, mul_one]

theorem singleEqCoeff (Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (hΨ : CoeffCondition_4 1 Ψ) (d : ℂ⸨X⸩) (e : ℤ) :
    (Ψ d * Ψ (single 1 (1 : ℂ)) ^ e * aevalEqPolynomial (Ψ (single 1 (1 : ℂ)))).coeff (-1) =
      d.coeff (-1 - e) := by
  set τ := Ψ (single 1 (1 : ℂ)) with matrixInProof_982
  have hs0 : ∀ m < (1 : ℤ), (single 1 (1 : ℂ) : ℂ⸨X⸩).coeff m = 0 := by
    intro m hm; rw [HahnSeries.coeff_single_of_ne (by omega)]
  have inlInProof_57 : ∀ m < (1 : ℤ), τ.coeff m = 0 := (hΨ 1 _ hs0).1
  have hτ1 : τ.coeff 1 = 1 := by
    rw [(hΨ 1 _ hs0).2]; simp
  have hτ : τ ≠ 0 := by
    intro h; rw [h] at hτ1; simp at hτ1
  have hPowNeLeftNeZeroOfMul : nonUnitalSubalgebra τ := fun m hm => inlInProof_57 m (by omega)
  have hImageEqBy : ∀ (j : ℤ) (c : ℂ), Ψ (single j c) = algebraMap ℂ ℂ⸨X⸩ c * τ ^ j := by
    intro j c
    rw [singleEqAlgebraMap, map_mul, AlgEquiv.commutes, map_zpow₀]
  set N : ℕ := (-e).toNat with hN
  set L : ℤ := min d.order (-1 - e) with hL
  set p : ℂ⸨X⸩ := ∑ j ∈ Finset.Ico L (N : ℤ), single j (d.coeff j) with hp
  have hpc : ∀ m, p.coeff m = if m ∈ Finset.Ico L (N : ℤ) then d.coeff m else 0 := by
    intro m
    rw [hp, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_single]
    by_cases hinImpl : m ∈ Finset.Ico L (N : ℤ)
    · rw [if_pos hinImpl, Finset.sum_eq_single m]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd hinImpl h
    · rw [if_neg hinImpl]
      apply Finset.sum_eq_zero
      intro j hj
      have : m ≠ j := fun h => hinImpl (h ▸ hj)
      simp [this]
  set r : ℂ⸨X⸩ := single (-(N : ℤ)) (1 : ℂ) * (d - p) with hr
  have hdr : d = p + single (N : ℤ) (1 : ℂ) * r := by
    rw [hr, ← mul_assoc, HahnSeries.single_mul_single]
    simp
  have hrn : nonUnitalSubalgebra r := by
    intro m hm
    rw [hr, HahnSeries.coeff_single_mul, one_mul, HahnSeries.coeff_sub, hpc]
    by_cases hinImpl : m - -(N : ℤ) ∈ Finset.Ico L (N : ℤ)
    · rw [if_pos hinImpl, sub_self]
    · rw [if_neg hinImpl, sub_zero]
      apply HahnSeries.coeff_eq_zero_of_lt_order
      simp only [Finset.mem_Ico, not_and, not_lt] at hinImpl
      have : m - -(N : ℤ) < N := by omega
      by_contra hc
      push_neg at hc
      have h1 : L ≤ m - -(N : ℤ) := le_trans (min_le_left _ _) hc
      exact absurd (hinImpl h1) (by omega)
  have hHahnSeries_3 : nonUnitalSubalgebra (Ψ r) := fun m hm => (hΨ 0 r (fun m hm => hrn m hm)).1 m hm
  have hIcoIdentity_3 : Ψ d = ∑ j ∈ Finset.Ico L (N : ℤ), algebraMap ℂ ℂ⸨X⸩ (d.coeff j) * τ ^ j +
      τ ^ (N : ℤ) * Ψ r := by
    conv_lhs => rw [hdr]
    rw [map_add, map_mul, hp, map_sum, hImageEqBy, map_one, one_mul]
    simp only [hImageEqBy]
  have hNe : 0 ≤ (N : ℤ) + e := by omega
  have eq : Ψ d * τ ^ e * aevalEqPolynomial τ = ∑ j ∈ Finset.Ico L (N : ℤ), algebraMap ℂ ℂ⸨X⸩ (d.coeff j) *
      (τ ^ (j + e) * aevalEqPolynomial τ) + τ ^ (((N : ℤ) + e).toNat) * (Ψ r * aevalEqPolynomial τ) := by
    rw [hIcoIdentity_3, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      rw [zpow_add₀ hτ]; ring
    · rw [← zpow_natCast, Int.toNat_of_nonneg hNe, zpow_add₀ hτ]; ring
  rw [eq, HahnSeries.coeff_add, hahnSeriesCoeffEqZeroOfLtOrder (succPowSucc_30 hPowNeLeftNeZeroOfMul _) (hahnSeriesCoeffEqZeroOfLtOrder hHahnSeries_3 (coeffIdentityMulZero hPowNeLeftNeZeroOfMul)) _ (by omega),
    add_zero, HahnSeries.coeff_sum]
  simp only [algebraMapEqCoeff_2, isLocalRingIdentity_2 inlInProof_57 hτ1]
  have hcondImpl : ∀ j : ℤ, (j + e = -1) ↔ (j = -1 - e) := fun j => by omega
  simp only [hcondImpl, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  rw [if_pos]
  simp only [Finset.mem_Ico]
  constructor
  · exact min_le_right _ _
  · omega

end aevalIndicatorIdentity

namespace aevalIndicatorIdentity

theorem algebraMapEqAeval_2 {K : Type} [Field K] [Algebra ℂ K] {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} (φ : A)
    (b : Fin k → A) (hb : BijectiveOfRealCondition φ b) (M : Fin k → Fin k → ℂ[X]) (y : A)
    (hM : ∀ a, y * b a = ∑ a', aeval φ (M a a') * b a') (h : Fin k → (A →ₐ[ℂ] K))
    (hinj : Function.Injective h) (t : K) (ht : ∀ j, h j φ = t) :
    aeval t (∑ a, M a a) = ∑ j, h j y := by
  classical
  set V : Matrix (Fin k) (Fin k) K := Matrix.of fun a j => h j (b a) with hV
  have logHeightLeFinrank : ∀ j (P : ℂ[X]), h j (aeval φ P) = aeval t P := by
    intro j P; rw [← Polynomial.aeval_algHom_apply, ht]
  have hdetImpl : V.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0Impl, hvImpl⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hv0Impl
    have hg : Function.Injective (fun j => (h j : A →* K)) := by
      intro i j hij
      apply hinj
      ext z
      exact congrArg (fun f : A →* K => f z) hij
    have hli := (linearIndependent_monoidHom A K).comp _ hg
    have hsum : ∑ j, v j • ((fun f : A →* K => (f : A → K)) ∘ (fun j => (h j : A →* K))) j
        = 0 := by
      funext z
      obtain ⟨q, hq, -⟩ := hb z
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
        Pi.zero_apply, MonoidHom.coe_coe]
      rw [hq]
      simp only [map_sum, map_mul, logHeightLeFinrank, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro a _
      have ha := congrFun hvImpl a
      simp only [Matrix.mulVec, dotProduct, hV, Matrix.of_apply, Pi.zero_apply] at ha
      calc ∑ j, v j * (aeval t (q a) * h j (b a))
          = aeval t (q a) * ∑ j, h j (b a) * v j := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ = 0 := by rw [ha, mul_zero]
    exact funext (Fintype.linearIndependent_iff.mp hli v hsum)
  set M' : Matrix (Fin k) (Fin k) K := Matrix.of fun a a' => aeval t (M a a') with hM'
  have hMV : M' * V = V * Matrix.diagonal (fun j => h j y) := by
    ext a j
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [hM', hV, Matrix.of_apply]
    have := congrArg (h j) (hM a)
    simp only [map_mul, map_sum, logHeightLeFinrank] at this
    rw [← this, mul_comm]
  have hinv : IsUnit V.det := isUnit_iff_ne_zero.mpr hdetImpl
  have hMatrixIdentity_57 : M' = V * Matrix.diagonal (fun j => h j y) * V⁻¹ := by
    rw [← hMV, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hinv, Matrix.mul_one]
  have htrImpl : M'.trace = ∑ j, h j y := by
    rw [hMatrixIdentity_57, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hinv,
      Matrix.one_mul, Matrix.trace_diagonal]
  rw [map_sum, ← htrImpl]
  simp [Matrix.trace, hM']

theorem indicatorIdentity_12 {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} (φ : A) (b : Fin k → A) (hb : BijectiveOfRealCondition φ b)
    (M : Fin k → Fin k → ℂ[X]) (y : A) (hM : ∀ a, y * b a = ∑ a', aeval φ (M a a') * b a')
    (T : ℂ) (hT : (pts φ T).ncard = k) : ∑ᶠ x ∈ pts φ T, x y = (∑ a, M a a).eval T := by
  classical
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exfalso
      obtain ⟨q, hq, -⟩ := hb 1
      simp at hq
    · exact hk
  have hfin : (pts φ T).Finite := Set.finite_of_ncard_pos (by omega)
  set s := hfin.toFinset with hs
  have hcard : s.card = k := by rw [Set.ncard_eq_toFinset_card _ hfin] at hT; exact hT
  let e : Fin k ≃ s := (s.equivFin.trans (finCongr hcard)).symm
  have hmem : ∀ j, (e j).1 ∈ pts φ T := fun j => hfin.mem_toFinset.mp (e j).2
  have hinj : Function.Injective (fun j => (e j).1) := fun i j hij =>
    e.injective (Subtype.ext hij)
  have := algebraMapEqAeval_2 (K := ℂ) φ b hb M y hM (fun j => (e j).1) hinj T (fun j => hmem j)
  rw [Polynomial.coe_aeval_eq_eval] at this
  rw [this, finsum_mem_eq_finite_toFinset_sum _ hfin, ← hs, ← Finset.sum_coe_sort s]
  exact (Equiv.sum_comp e (fun x : s => x.1 y)).symm

end aevalIndicatorIdentity

namespace aevalIndicatorIdentity
open HahnSeries (single)

theorem condImpl (k : ℕ) (hk : 0 < k) (n : ℤ) (j : ℕ) (h : (k : ℤ) * n = (j : ℤ) * k) :
    (j : ℤ) = n := by
  have h2 : (k : ℤ) * (n - j) = 0 := by rw [mul_sub, h]; ring
  rcases mul_eq_zero.mp h2 with h3 | h3 <;> omega

theorem aevalEqCoeff_15 (k : ℕ) (hk : 0 < k) (Q : ℂ[X]) (n : ℤ) :
    (aeval (single (-(k : ℤ)) (1 : ℂ) : ℂ⸨X⸩) Q).coeff (-((k : ℤ) * n)) =
      if 0 ≤ n then Q.coeff n.toNat else 0 := by
  rw [aeval_eq_sum_range, HahnSeries.coeff_sum]
  simp only [HahnSeries.single_pow, one_pow, Algebra.smul_def, algebraMapEqCoeff_2,
    HahnSeries.coeff_single]
  have hc : ∀ i : ℕ, (-((k : ℤ) * n) = i • (-(k : ℤ))) ↔ (i : ℤ) = n := by
    intro i
    rw [nsmul_eq_mul]
    constructor
    · intro h
      have h2 : (k : ℤ) * (n - i) = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h3 | h3
      · omega
      · omega
    · intro h; rw [← h]; ring
  simp only [hc, mul_ite, mul_one, mul_zero]
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    simp only [Nat.cast_inj, Int.toNat_natCast]
    by_cases hm : m ∈ Finset.range (Q.natDegree + 1)
    · rw [Finset.sum_eq_single m]
      · simp [mul_comm]
      · intro j _ hj
        simp [hj]
        intro h
        exact absurd (by exact_mod_cast condImpl k hk _ _ h) hj
      · intro h; exact absurd hm h
    · rw [Finset.sum_eq_zero]
      · rw [Finset.mem_range, not_lt] at hm
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      · intro j hj
        have : j ≠ m := fun h => hm (h ▸ hj)
        simp [this]
        intro h
        exact absurd (by exact_mod_cast condImpl k hk _ _ h) this
  · apply Finset.sum_eq_zero
    intro j _
    have : (j : ℤ) ≠ n := by omega
    simp [this]
    intro h
    exact absurd (condImpl k hk n j h) this

theorem lieSubalgebraLeCard (oneLeExpExp : GenusImpl.SubmonoidMatrixSubmoduleIdealData) (hch : GenusImpl.CoeffConditionAlgEquivCondition) {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ}
    (hk : 0 < k) (φ f : A) (hφ : CoeffCondition_2 k φ.1) (hf : CoeffCondition_2 (k + 1) f.1) (b : Fin k → A)
    (hb : BijectiveOfRealCondition φ b) (M : Fin k → Fin k → ℂ[X]) (y : A)
    (hM : ∀ a, y * b a = ∑ a', aeval φ (M a a') * b a') (n : ℤ) :
    (y.1 * aevalEqPolynomial φ.1 * φ.1 ^ (-n - 1)).coeff (-1) =
      if 0 ≤ n then -(∑ a, M a a).coeff n.toNat else 0 := by
  have hku : IsUnit (k : ℂ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hk.ne')
  obtain ⟨Φ, ⟨hΦ, hHahnSeries_42⟩, -⟩ := oneLeExpExp ℂ k φ.1 hk hku hφ
  have hΨ : CoeffCondition_4 1 Φ.symm := by
    have := (((hch ℂ).2 1).2 Φ hΦ).1
    rwa [inv_one] at this
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / k) with expInProof_161
  have hω : IsPrimitiveRoot ω k := Complex.isPrimitiveRoot_exp k hk.ne'
  have hValueNeZero_18 : ∀ j : ℕ, ω ^ j ≠ 0 := fun j => pow_ne_zero _ (hω.ne_zero hk.ne')
  have hR : ∀ j : Fin k, ∃ R : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩, ∀ z m,
      (R z).coeff m = (ω ^ (j : ℕ)) ^ m * z.coeff m := by
    intro j
    obtain ⟨R, -, hR⟩ := ((hch ℂ).2 (Units.mk0 (ω ^ (j : ℕ)) (hValueNeZero_18 j))).1
    exact ⟨R, fun z m => by rw [hR, Units.val_zpow_eq_zpow_val, Units.val_mk0]⟩
  choose R hR using hR
  let h : Fin k → (A →ₐ[ℂ] ℂ⸨X⸩) := fun j =>
    ((R j : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩).comp (Φ : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩)).comp A.val
  have hh : ∀ j z, h j z = R j (Φ z.1) := fun j z => rfl
  have hMatrixIdentity_108 : ∀ j : ℕ, (ω ^ j) ^ k = 1 := by
    intro j; rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have hPowIdentity_975 : ∀ (j : ℕ) (m : ℤ), (ω ^ j) ^ ((k : ℤ) * m) = 1 := by
    intro j m; rw [zpow_mul, zpow_natCast, hMatrixIdentity_108, one_zpow]
  have ht : ∀ j, h j φ = single (-(k : ℤ)) (1 : ℂ) := by
    intro j
    rw [hh, hHahnSeries_42]
    ext m
    rw [hR, HahnSeries.coeff_single]
    split_ifs with hm
    · subst hm; rw [show -(k : ℤ) = k * (-1) by ring, hPowIdentity_975, one_mul]
    · rw [mul_zero]
  have hCoeffIdentity_2 : (Φ f.1).coeff (-((k : ℤ) + 1)) = 1 := by
    have h1 := (hΦ (-((k : ℤ) + 1)) f.1 (fun m hm => hf.2 m (by push_cast; omega))).2
    rw [h1]
    have h2 := hf.1
    push_cast at h2
    rw [h2]
    simp
  have key : ∀ j : ℕ, (ω ^ j) ^ (-((k : ℤ) + 1)) = (ω ^ j)⁻¹ := by
    intro j
    rw [zpow_neg, show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      pow_succ, hMatrixIdentity_108, one_mul]
  have hinj : Function.Injective h := by
    intro i i' hii
    have e1 := congrArg (fun g : A →ₐ[ℂ] ℂ⸨X⸩ => (g f).coeff (-((k : ℤ) + 1))) hii
    simp only [hh, hR, hCoeffIdentity_2, mul_one, key, inv_inj] at e1
    exact Fin.ext (hω.pow_inj i.2 i'.2 e1)
  have htrImpl := algebraMapEqAeval_2 φ b hb M y hM h hinj _ ht
  set d := Φ y.1 with hd
  have hcoefImpl : (k : ℂ) * d.coeff (-((k : ℤ) * n)) =
      if 0 ≤ n then (∑ a, M a a).coeff n.toNat else 0 := by
    have e2 := congrArg (fun z : ℂ⸨X⸩ => z.coeff (-((k : ℤ) * n))) htrImpl
    rw [aevalEqCoeff_15 k hk, HahnSeries.coeff_sum] at e2
    rw [e2]
    have e3Impl : ∀ j : Fin k, (h j y).coeff (-((k : ℤ) * n)) = d.coeff (-((k : ℤ) * n)) := by
      intro j
      rw [hh, hR, show -((k : ℤ) * n) = (k : ℤ) * (-n) by ring, hPowIdentity_975, one_mul]
    rw [Finset.sum_congr rfl (fun j _ => e3Impl j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  set τ := Φ.symm (single 1 (1 : ℂ)) with matrixInProof_982
  have hτ : τ ≠ 0 := fun h0 => singleNeZero (Φ.symm.injective (h0.trans (map_zero _).symm))
  have hHasStrictFDerivAtIdentity : φ.1 = τ ^ (-(k : ℤ)) := by
    rw [matrixInProof_982, ← map_zpow₀, ← singleIdentity_120, ← hHahnSeries_42, AlgEquiv.symm_apply_apply]
  have distInProof_13 : y.1 = Φ.symm d := (AlgEquiv.symm_apply_apply Φ y.1).symm
  have hderImpl : aevalEqPolynomial (τ ^ (-(k : ℤ))) =
      algebraMap ℂ ℂ⸨X⸩ (-(k : ℂ)) * (τ ^ (-(k : ℤ) - 1) * aevalEqPolynomial τ) := by
    have e4 := Derivation.leibniz_zpow derivationInProof_98 τ (-(k : ℤ))
    rw [derivationIdentity_82, derivationIdentity_82] at e4
    rw [e4, zsmul_eq_mul, smul_eq_mul, map_neg, map_natCast]
    push_cast
    ring
  have hexpr : y.1 * aevalEqPolynomial φ.1 * φ.1 ^ (-n - 1) =
      algebraMap ℂ ℂ⸨X⸩ (-(k : ℂ)) * (Φ.symm d * τ ^ ((k : ℤ) * n - 1) * aevalEqPolynomial τ) := by
    rw [hHasStrictFDerivAtIdentity, hderImpl, distInProof_13, ← zpow_mul,
      show (k : ℤ) * n - 1 = (-(k : ℤ) - 1) + (-(k : ℤ) * (-n - 1)) by ring, zpow_add₀ hτ]
    ring
  rw [hexpr, algebraMapEqCoeff_2, matrixInProof_982, singleEqCoeff _ hΨ,
    show -1 - ((k : ℤ) * n - 1) = -((k : ℤ) * n) by ring, neg_mul, hcoefImpl]
  split_ifs <;> simp

end aevalIndicatorIdentity

theorem aevalIndicatorIdentity : ArithmeticCondition_498 := by
  intro E A γ k φ f y hA hk hφ hf
  obtain ⟨⟨b, hb⟩, -⟩ := E.leadingInProof_2 A γ k φ f hA hk hφ hf
  have hMulEqAeval_2 : ∀ a, ∃ q : Fin k → ℂ[X], y * b a = ∑ a', aeval φ (q a') * b a' :=
    fun a => (hb (y * b a)).exists
  choose M hM using hMulEqAeval_2
  exact ⟨∑ a, M a a, fun T hT => aevalIndicatorIdentity.indicatorIdentity_12 φ b hb M y hM T hT,
    fun n => aevalIndicatorIdentity.lieSubalgebraLeCard E.root E.genusInProof_2 hk φ f hφ hf b hb M y hM n⟩

end Arithmetic.MilnorWood.FormsL2Norm
