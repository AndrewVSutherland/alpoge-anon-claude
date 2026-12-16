import P.CurvesOverFunctionFields.FieldOfModuli.TrdegFrame
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli.EquivDerivationTheory

open Arithmetic.FunctionFieldCurves

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

theorem valueEqZero_454 (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    {m n : ℕ} (hmn : m.Coprime n) (hxm : P.valuationIdentity x = -m) (hynImpl : P.valuationIdentity y = -n) (e : ℕ × ℕ → k)
    (he : ∑ p ∈ finitePlaceEqFinrank m n, algebraMap k F (e p) * x ^ p.1 * y ^ p.2 = 0) :
    ∀ p ∈ finitePlaceEqFinrank m n, e p = 0 := by
  classical
  have hM := hL.unfoldVAdd
  have hA := hL.addValuationWithTop
  have hC := hL.ratFunc
  have hinj : ∀ p ∈ finitePlaceEqFinrank m n, ∀ q ∈ finitePlaceEqFinrank m n,
      m * p.1 + n * p.2 = m * q.1 + n * q.2 → p = q := by
    intro p hp q hq h
    simp only [finitePlaceEqFinrank, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp hq
    have hcoImpl : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr hmn
    have h' : (m : ℤ) * p.1 + n * p.2 = m * q.1 + n * q.2 := by exact_mod_cast h
    have hd : (m : ℤ) ∣ (n : ℤ) * ((q.2 : ℤ) - p.2) := ⟨(p.1 : ℤ) - q.1, by linear_combination -h'⟩
    have hd' : (m : ℤ) ∣ (q.2 : ℤ) - p.2 := hcoImpl.dvd_of_dvd_mul_left hd
    obtain ⟨t, ht⟩ := hd'
    have hp2 : p.2 < m := hp.1.2
    have hq2Impl : q.2 < m := hq.1.2
    have ht0Impl : t = 0 := by
      by_contra ht0Impl
      rcases lt_or_gt_of_ne ht0Impl with hlt | hgt
      · have : (m : ℤ) * t ≤ -(m : ℤ) := by nlinarith
        omega
      · have : (m : ℤ) ≤ (m : ℤ) * t := by nlinarith
        omega
    subst ht0Impl
    have h2 : q.2 = p.2 := by omega
    have hm : 0 < m := by omega
    have h1 : p.1 = q.1 := by
      rw [h2] at h
      exact Nat.eq_of_mul_eq_mul_left hm (by omega)
    exact Prod.ext h1 h2.symm
  have hordImpl : ∀ p ∈ finitePlaceEqFinrank m n, e p ≠ 0 →
      P.valuationIdentity (algebraMap k F (e p) * x ^ p.1 * y ^ p.2) = -((m * p.1 + n * p.2 : ℕ) : ℤ) := by
    intro p _ hp
    rw [mul_assoc, P.valuationIdentityIdentity_7 hM hC hp, hM k F P _ _ (pow_ne_zero _ hx) (pow_ne_zero _ hy),
      P.orderIdentity_3 hM hx, P.orderIdentity_3 hM hy, hxm, hynImpl]
    push_cast
    ring
  intro p hp
  by_contra hNeInProof
  have hSneImpl : ((finitePlaceEqFinrank m n).filter (fun q => e q ≠ 0)).Nonempty :=
    ⟨p, Finset.mem_filter.mpr ⟨hp, hNeInProof⟩⟩
  obtain ⟨p0, hEmb, hmax⟩ :=
    ((finitePlaceEqFinrank m n).filter (fun q => e q ≠ 0)).exists_max_image (fun q => m * q.1 + n * q.2) hSneImpl
  obtain ⟨hp0, hne0⟩ := Finset.mem_filter.mp hEmb
  have hrestImpl : P.oneLeFinrank (-((m * p0.1 + n * p0.2 : ℕ) : ℤ) + 1)
      (∑ q ∈ (finitePlaceEqFinrank m n).erase p0, algebraMap k F (e q) * x ^ q.1 * y ^ q.2) := by
    apply P.sumMembership hA
    intro q hq
    obtain ⟨hMemErase, hq⟩ := Finset.mem_erase.mp hq
    by_cases hq0Impl : e q = 0
    · left
      simp [hq0Impl]
    · right
      rw [hordImpl q hq hq0Impl]
      have hle := hmax q (Finset.mem_filter.mpr ⟨hq, hq0Impl⟩)
      have hne' : m * q.1 + n * q.2 ≠ m * p0.1 + n * p0.2 := fun h => hMemErase (hinj q hq p0 hp0 h)
      have hlt : m * q.1 + n * q.2 < m * p0.1 + n * p0.2 := lt_of_le_of_ne hle hne'
      push_cast at hlt ⊢
      omega
  rw [← Finset.add_sum_erase (finitePlaceEqFinrank m n) _ hp0] at he
  have hmainImpl := eq_neg_of_add_eq_zero_left he
  have hgeImpl := P.unfoldMapNeg hM hrestImpl
  rw [← hmainImpl] at hgeImpl
  have rEqZero : algebraMap k F (e p0) * x ^ p0.1 * y ^ p0.2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr hne0) (pow_ne_zero _ hx)) (pow_ne_zero _ hy)
  rcases hgeImpl with h | h
  · exact rEqZero h
  · rw [hordImpl p0 hp0 hne0] at h
    omega

omit [IrreducibleSubmoduleCondition k F] in
theorem algebraMapEqZero_16 {d : Derivation ℤ k k} {a : Derivation ℤ F F} (hl : RedAlgebraMapMapAlgebraMapOnFunData d a) {m n : ℕ}
    {c : ℕ × ℕ → k} {x y : F} (heq : MvPolynomial.aeval ![x, y] (finsuppEqAdd m n c) = 0)
    (hax : a x = 0) (hay : a y = 0) :
    ∑ p ∈ finitePlaceEqFinrank m n, algebraMap k F (d (c p)) * x ^ p.1 * y ^ p.2 = 0 := by
  have hpowImpl : ∀ z : F, a z = 0 → ∀ r : ℕ, a (z ^ r) = 0 := by
    intro z hz r
    rw [Derivation.leibniz_pow, hz, smul_zero, smul_zero]
  have h0 : a (MvPolynomial.aeval ![x, y] (finsuppEqAdd m n c)) = 0 := by rw [heq, map_zero]
  simp only [finsuppEqAdd, map_add, map_sum, map_mul, map_pow, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C] at h0
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h0
  rw [hpowImpl y hay, zero_add] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz, hpowImpl x hax, hpowImpl y hay, hl]
  simp only [smul_eq_mul]
  ring

end Arithmetic.FunctionFieldCurves.FieldOfModuli.EquivDerivationTheory
