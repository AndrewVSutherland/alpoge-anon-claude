import P.NumberFieldAbc.DenominatorBounds.EffectiveFormExplicitInequalities
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Truncated

noncomputable section
namespace Arithmetic.FixedDegree
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V

namespace VerschiebungIterateVerschiebungMulTheory
open UniformlyEncardCondition

section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private theorem gcongrInProof (hL : PrimeCharPCondition_2) {c c' : ℝ} {a : WittVector p S} (h : OfEquivEquivCondition p K n x c a)
    (hc : c ≤ c') : OfEquivEquivCondition p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)

private theorem gcongrInProof_2 (hL : PrimeCharPCondition_2) {c c' : ℕ} {a : WittVector p S} (h : OfEquivEquivCondition p K n x c a)
    (hc : c ≤ c') : OfEquivEquivCondition p K n x c' a :=
  gcongrInProof hL h (Nat.cast_le.2 hc)

omit [CharP K p] in
private theorem wittVector_12 (c : ℝ) : OfEquivEquivCondition p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

private theorem wittVector_27 (hL : PrimeCharPCondition_2) (c : ℕ) (m : ℤ) : OfEquivEquivCondition p K n x c (m : WittVector p S) :=
  gcongrInProof hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)

private theorem arithmeticFixedDegree (hL : PrimeCharPCondition_2) {c : ℕ} {a b : WittVector p S} (ha : OfEquivEquivCondition p K n x c a)
    (hb : OfEquivEquivCondition p K n x c b) : OfEquivEquivCondition p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1

private theorem arithmeticFixedDegree_4 (hL : PrimeCharPCondition_2) {c : ℕ} {a : WittVector p S} (ha : OfEquivEquivCondition p K n x c a) :
    OfEquivEquivCondition p K n x c (-a) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a a ha ha).2

private theorem lenInProof (hL : PrimeCharPCondition_2) {c c' : ℕ} {a b : WittVector p S} (ha : OfEquivEquivCondition p K n x c a)
    (hb : OfEquivEquivCondition p K n x c' b) : OfEquivEquivCondition p K n x (c + c' : ℕ) (a * b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb

private theorem sumMembership_4 (hL : PrimeCharPCondition_2) {c : ℕ} {ι : Type} (s : Finset ι) (f : ι → WittVector p S)
    (h : ∀ i ∈ s, OfEquivEquivCondition p K n x c (f i)) : OfEquivEquivCondition p K n x c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (OfEquivEquivCondition p K n x c) (fun _ _ => arithmeticFixedDegree hL) (wittVector_12 _) h

private theorem wittVectorSucc (hL : PrimeCharPCondition_2) {c : ℕ} {a : WittVector p S} (ha : OfEquivEquivCondition p K n x c a) (m : ℕ) :
    OfEquivEquivCondition p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using wittVector_27 hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact lenInProof hL ih ha

end Laws

section Verschiebung
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem wittVectorEqCoeff_4 (b z : WittVector p R) {n j : ℕ} (hj : j < n) :
    (b + WittVector.verschiebung^[n] z).coeff j = b.coeff j := by
  have h0 : WittVector.truncate n (WittVector.verschiebung^[n] z) = 0 := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.iterate_verschiebung_coeff_eq_zero _ i.2,
      TruncatedWittVector.coeff_zero]
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩)
    (show WittVector.truncate n (b + WittVector.verschiebung^[n] z) = WittVector.truncate n b by
      rw [map_add, h0, add_zero])
  simpa only [WittVector.coeff_truncate] using h

private theorem powEqWittVector_4 [CharP R p] {d : WittVector p R} (hd : d.coeff 0 = 0) (m : ℕ) :
    ∃ z, d ^ m = WittVector.verschiebung^[m] z := by
  have he : d = WittVector.verschiebung^[1] (d.shift 1) :=
    WittVector.eq_iterate_verschiebung fun i hi => by rwa [Nat.lt_one_iff.1 hi]
  induction m with
  | zero => exact ⟨1, by simp⟩
  | succ m ih =>
    obtain ⟨z, hz⟩ := ih
    exact ⟨_, by rw [pow_succ, hz, he, WittVector.iterate_verschiebung_mul]⟩

end Verschiebung
end VerschiebungIterateVerschiebungMulTheory

open VerschiebungIterateVerschiebungMulTheory in
theorem subsingletonOrNontrivial_3 (hL : UniformlyEncardCondition.PrimeCharPCondition_2) {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) {c c₀ : ℕ} {u a : WittVector p S}
    (hu : UniformlyEncardCondition.OfEquivEquivCondition p K n x c u) (ha : a.coeff 0 ∈ UniformlyEncardCondition.submoduleInProof_17 p K n x ((c₀ : ℝ) * p / p ^ n))
    (hua : u * a = 1) : UniformlyEncardCondition.OfEquivEquivCondition p K n x ((n * (c + c₀) : ℕ) : ℝ) a := by
  intro j hj
  rcases subsingleton_or_nontrivial S with hS | hS
  · rw [Subsingleton.elim (a.coeff j) 0]; exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = WittVector.teichmuller p (a.coeff 0) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 1 - u * τ := ⟨_, rfl⟩
  have hd0Impl : d.coeff 0 = 0 := by
    have h0 : d.coeff 0 = WittVector.constantCoeff d := rfl
    rw [h0, hd, map_sub, map_one, map_mul]
    change 1 - u.coeff 0 * τ.coeff 0 = 0
    rw [hτ, WittVector.teichmuller_coeff_zero, ← WittVector.mul_coeff_zero, hua, WittVector.one_coeff_zero,
      sub_self]
  have key : a = τ * ∑ i ∈ Finset.range (m + 1), d ^ i + a * d ^ (m + 1) := by
    have hud : u * τ = 1 - d := by rw [hd]; ring
    calc a = a * ((1 - d) * ∑ i ∈ Finset.range (m + 1), d ^ i) + a * d ^ (m + 1) := by
          rw [mul_neg_geom_sum]; ring
      _ = (u * a) * τ * ∑ i ∈ Finset.range (m + 1), d ^ i + a * d ^ (m + 1) := by rw [← hud]; ring
      _ = τ * ∑ i ∈ Finset.range (m + 1), d ^ i + a * d ^ (m + 1) := by rw [hua]; ring
  obtain ⟨z, hz⟩ := powEqWittVector_4 hd0Impl (m + 1)
  rw [key, hz, mul_comm a, WittVector.iterate_verschiebung_mul_left, wittVectorEqCoeff_4 _ _ hj]
  have tendstoAtTop_25 : UniformlyEncardCondition.OfEquivEquivCondition p K (m + 1) x (c₀ : ℕ) τ := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hi0Impl
    · rw [hτ, WittVector.teichmuller_coeff_zero]; simpa using ha
    · rw [hτ, WittVector.teichmuller_coeff_pos _ _ _ hi0Impl]; exact Submodule.zero_mem _
  have hds : UniformlyEncardCondition.OfEquivEquivCondition p K (m + 1) x (c + c₀ : ℕ) d := by
    have h1 := wittVector_27 hL (K := K) (x := x) (n := m + 1) (c + c₀) 1
    rw [Int.cast_one] at h1
    rw [hd, sub_eq_add_neg]
    exact arithmeticFixedDegree hL h1 (arithmeticFixedDegree_4 hL (lenInProof hL hu tendstoAtTop_25))
  have hsum : UniformlyEncardCondition.OfEquivEquivCondition p K (m + 1) x (m * (c + c₀) : ℕ) (∑ i ∈ Finset.range (m + 1), d ^ i) :=
    sumMembership_4 hL _ _ fun i hi => gcongrInProof_2 hL (wittVectorSucc hL hds i)
      (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  have hle : c₀ + m * (c + c₀) ≤ (m + 1) * (c + c₀) := by
    rw [Nat.succ_mul, Nat.add_comm c₀]; exact Nat.add_le_add_left (Nat.le_add_left _ _) _
  exact gcongrInProof_2 hL (lenInProof hL tendstoAtTop_25 hsum) hle j hj

end Arithmetic.FixedDegree
