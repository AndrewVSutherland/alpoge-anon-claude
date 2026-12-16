module
public import P.EllipticGaloisImages.TorsionQExpansions.PowerSeries2

@[expose] public section

namespace Corollaries

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime]

private theorem isPrimitiveRoot_3 : IsPrimitiveRoot (zModStdAddChar p) p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h := ZMod.stdAddChar_coe (N := p) 1
  simp only [Int.cast_one] at h
  rw [zModStdAddChar, h]
  convert Complex.isPrimitiveRoot_exp p hp using 2
  ring

private theorem subringMembership_32 : zModStdAddChar p ∈ subringInProof_6 p := by
  unfold subringInProof_6 zModStdAddChar
  exact Subring.subset_closure rfl

private theorem subringMembership_49 {μ : ℂ} (hμ : IsPrimitiveRoot μ p) :
    μ ∈ subringInProof_6 p := by
  obtain ⟨i, -, rfl⟩ := isPrimitiveRoot_3.eq_pow_of_pow_eq_one hμ.pow_eq_one
  exact Subring.pow_mem _ subringMembership_32 i

private theorem powMemSubring_3 (m : ℕ) : (zModStdAddChar p ^ m)⁻¹ ∈ subringInProof_6 p := by
  have hle : m ≤ p * m := Nat.le_mul_of_pos_left m (Fact.out : p.Prime).pos
  rw [inv_eq_of_mul_eq_one_right (b := zModStdAddChar p ^ (p * m - m))]
  · exact Subring.pow_mem _ subringMembership_32 _
  · rw [pow_mul_pow_sub _ hle, pow_mul, isPrimitiveRoot_3.pow_eq_one, one_pow]

private theorem isPrimitiveRoot_11 {v : Fin 2 → ZMod p} (hvImpl : v ≠ 0) (h1 : (v 1).val = 0) :
    IsPrimitiveRoot (zModStdAddChar p ^ (v 0).val)⁻¹ p := by
  have hp := (Fact.out : p.Prime)
  have h0 : v 0 ≠ 0 := by
    intro h0
    apply hvImpl
    funext i
    fin_cases i
    · simpa using h0
    · simpa using (ZMod.val_eq_zero _).1 h1
  have hm : (v 0).val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  have hcop : (v 0).val.Coprime p := Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2
    fun hd => hm (Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt _)))
  exact (isPrimitiveRoot_3.pow_of_coprime _ hcop).inv

private theorem powMemSubring_7 {w : ℂ} (hw : IsPrimitiveRoot w p) (hp2 : p ≠ 2) :
    (p : ℂ) * (w / (1 - w) ^ 2) ∈ subringInProof_6 p := by
  have hp := (Fact.out : p.Prime)
  have hpos := hp.pos
  have hw1 : 1 - w ≠ 0 := sub_ne_zero.2 (hw.ne_one hp.one_lt).symm
  have hw2Impl : IsPrimitiveRoot (w ^ 2) p :=
    hw.pow_of_coprime 2 ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
  have hNeInProof : w ^ 2 ≠ w := by
    intro h
    exact hw.ne_one hp.one_lt (mul_left_cancel₀ (hw.ne_zero hp.ne_zero) (by rw [← sq, h, mul_one]))
  have hprodImpl : ∏ μ ∈ primitiveRoots p ℂ, (1 - μ) = p := by
    have h := Polynomial.eval_one_cyclotomic_prime (R := ℂ) (p := p)
    rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hw] at h
    simpa [Polynomial.eval_prod] using h
  have hwS : w ∈ primitiveRoots p ℂ := (mem_primitiveRoots hpos).2 hw
  have hPrimitiveRootsIdentity : w ^ 2 ∈ (primitiveRoots p ℂ).erase w :=
    Finset.mem_erase.2 ⟨hNeInProof, (mem_primitiveRoots hpos).2 hw2Impl⟩
  have hsplit : (p : ℂ) = (1 - w) * ((1 - w ^ 2) *
      ∏ μ ∈ ((primitiveRoots p ℂ).erase w).erase (w ^ 2), (1 - μ)) := by
    rw [← hprodImpl, ← Finset.mul_prod_erase (primitiveRoots p ℂ) (fun μ => 1 - μ) hwS,
      ← Finset.mul_prod_erase ((primitiveRoots p ℂ).erase w) (fun μ => 1 - μ) hPrimitiveRootsIdentity]
  have heq : (p : ℂ) * (w / (1 - w) ^ 2) =
      w * (1 + w) * ∏ μ ∈ ((primitiveRoots p ℂ).erase w).erase (w ^ 2), (1 - μ) := by
    rw [hsplit]
    field_simp
    ring
  rw [heq]
  refine Subring.mul_mem _ (Subring.mul_mem _ (subringMembership_49 hw)
    (Subring.add_mem _ (Subring.one_mem _) (subringMembership_49 hw))) ?_
  refine Subring.prod_mem _ fun μ hμ => Subring.sub_mem _ (Subring.one_mem _) ?_
  exact subringMembership_49
    ((mem_primitiveRoots hpos).1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hμ)))

private theorem powMemSubring_9 {w : ℂ} (hw : IsPrimitiveRoot w p) :
    (2 * p : ℂ) * (w / (1 - w) ^ 2) ∈ subringInProof_6 p := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [hw.eq_neg_one_of_two_right]
    have e : (2 * ((2 : ℕ) : ℂ)) * (-1 / (1 - -1) ^ 2) = -1 := by norm_num
    rw [e]
    exact Subring.neg_mem _ (Subring.one_mem _)
  · rw [mul_assoc]
    exact Subring.mul_mem _ (by exact_mod_cast natCast_mem (subringInProof_6 p) 2)
      (powMemSubring_7 hw hp2)

private theorem powMemSubring_4 {w : ℂ} (hw : IsPrimitiveRoot w p) :
    (p : ℂ) ^ 2 * (w / (1 - w) ^ 2) ∈ subringInProof_6 p := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [hw.eq_neg_one_of_two_right]
    have e : ((2 : ℕ) : ℂ) ^ 2 * (-1 / (1 - -1) ^ 2) = -1 := by norm_num
    rw [e]
    exact Subring.neg_mem _ (Subring.one_mem _)
  · rw [sq, mul_assoc]
    exact Subring.mul_mem _ (natCast_mem (subringInProof_6 p) p) (powMemSubring_7 hw hp2)

omit [Fact p.Prime] in
private theorem powerSeriesMemR {R : Subring ℂ} (a N : ℕ) {w : ℂ} (hw : w ∈ R)
    (hw' : w⁻¹ ∈ R) :
    PowerSeries.coeff N (powerSeries_4 p a w) -
      (if N = 0 then 1 / 12 + (if a = 0 then w / (1 - w) ^ 2 else 0) else 0) ∈ R := by
  simp only [powerSeries_4, PowerSeries.coeff_mk]
  rw [add_assoc, add_sub_cancel_left]
  refine R.add_mem ?_ (R.sum_mem fun n _ => R.sum_mem fun k _ => R.mul_mem (natCast_mem R k) ?_)
  · split_ifs
    · exact R.mul_mem (natCast_mem R _) (R.pow_mem hw _)
    · exact R.zero_mem
  · have h2 : (2 : ℂ) ∈ R := by exact_mod_cast natCast_mem R 2
    refine R.sub_mem (R.add_mem ?_ ?_) ?_ <;> split_ifs <;>
      first | exact R.pow_mem hw _ | exact R.pow_mem hw' _ | exact h2 | exact R.zero_mem

private theorem powMemSubring_5 (m : ℕ) : (zModStdAddChar p ^ m)⁻¹⁻¹ ∈ subringInProof_6 p := by
  rw [inv_inv]
  exact Subring.pow_mem _ subringMembership_32 _

private theorem mulMemR {R : Subring ℂ} {k x c : ℂ} (hk : k ∈ R) (hx : x - c ∈ R)
    (hc : k * c ∈ R) : k * x ∈ R := by
  have e : k * x = k * (x - c) + k * c := by ring
  rw [e]
  exact R.add_mem (R.mul_mem hk hx) hc

theorem powerSeriesMemSubring (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p) (hvImpl : v ≠ 0)
    (N : ℕ) : (12 * p : ℂ) * PowerSeries.coeff N (powerSeries_2 p v) ∈ subringInProof_6 p := by
  unfold powerSeries_2
  have hk : (12 * p : ℂ) ∈ subringInProof_6 p := by
    exact_mod_cast natCast_mem (subringInProof_6 p) (12 * p)
  refine mulMemR hk
    (powerSeriesMemR (v 1).val N (powMemSubring_3 (v 0).val) (powMemSubring_5 (v 0).val)) ?_
  split_ifs with hN ha
  · have e : (12 * p : ℂ) * (1 / 12 + (zModStdAddChar p ^ (v 0).val)⁻¹ /
        (1 - (zModStdAddChar p ^ (v 0).val)⁻¹) ^ 2) = p + 6 * ((2 * p : ℂ) *
        ((zModStdAddChar p ^ (v 0).val)⁻¹ / (1 - (zModStdAddChar p ^ (v 0).val)⁻¹) ^ 2)) := by ring
    rw [e]
    exact Subring.add_mem _ (natCast_mem (subringInProof_6 p) p) (Subring.mul_mem _
      (by exact_mod_cast natCast_mem (subringInProof_6 p) 6)
      (powMemSubring_9 (isPrimitiveRoot_11 hvImpl ha)))
  · have e : (12 * p : ℂ) * (1 / 12 + 0) = p := by ring
    rw [e]
    exact natCast_mem (subringInProof_6 p) p
  · rw [mul_zero]
    exact Subring.zero_mem _

private theorem powerSeriesMemSubring_4 {k : ℂ} (hk : k ∈ subringInProof_6 p)
    (valuationWithZero_4 : ∀ w : ℂ, IsPrimitiveRoot w p → k * (w / (1 - w) ^ 2) ∈ subringInProof_6 p)
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (N : ℕ) :
    k * PowerSeries.coeff N (powerSeries_2 p a - powerSeries_2 p b) ∈ subringInProof_6 p := by
  have key : ∀ v : Fin 2 → ZMod p, v ≠ 0 → k * (PowerSeries.coeff N (powerSeries_2 p v) -
      (if N = 0 then 1 / 12 else 0)) ∈ subringInProof_6 p := by
    intro v hvImpl
    unfold powerSeries_2
    have e : k * (PowerSeries.coeff N (powerSeries_4 p (v 1).val (zModStdAddChar p ^ (v 0).val)⁻¹) -
        (if N = 0 then 1 / 12 else 0)) =
        k * (PowerSeries.coeff N (powerSeries_4 p (v 1).val (zModStdAddChar p ^ (v 0).val)⁻¹) -
          (if N = 0 then 1 / 12 + (if (v 1).val = 0 then (zModStdAddChar p ^ (v 0).val)⁻¹ /
            (1 - (zModStdAddChar p ^ (v 0).val)⁻¹) ^ 2 else 0) else 0)) +
        k * ((if N = 0 then 1 / 12 + (if (v 1).val = 0 then (zModStdAddChar p ^ (v 0).val)⁻¹ /
            (1 - (zModStdAddChar p ^ (v 0).val)⁻¹) ^ 2 else 0) else 0) -
          (if N = 0 then 1 / 12 else 0)) := by ring
    rw [e]
    refine Subring.add_mem _ (Subring.mul_mem _ hk
      (powerSeriesMemR (v 1).val N (powMemSubring_3 (v 0).val) (powMemSubring_5 (v 0).val))) ?_
    split_ifs with hN h1
    · rw [add_sub_cancel_left]
      exact valuationWithZero_4 _ (isPrimitiveRoot_11 hvImpl h1)
    · rw [add_zero, sub_self, mul_zero]
      exact Subring.zero_mem _
    · rw [sub_self, mul_zero]
      exact Subring.zero_mem _
  have e : k * PowerSeries.coeff N (powerSeries_2 p a - powerSeries_2 p b) =
      k * (PowerSeries.coeff N (powerSeries_2 p a) - (if N = 0 then 1 / 12 else 0)) -
        k * (PowerSeries.coeff N (powerSeries_2 p b) - (if N = 0 then 1 / 12 else 0)) := by
    rw [map_sub]
    ring
  rw [e]
  exact Subring.sub_mem _ (key a ha) (key b hb)

theorem powerSeriesMemSubring_2 (p : ℕ) [Fact p.Prime] (a b : Fin 2 → ZMod p) (ha : a ≠ 0)
    (hb : b ≠ 0) (N : ℕ) :
    (p : ℂ) ^ 2 * PowerSeries.coeff N (powerSeries_2 p a - powerSeries_2 p b) ∈
      subringInProof_6 p :=
  powerSeriesMemSubring_4 (Subring.pow_mem _ (natCast_mem (subringInProof_6 p) p) 2)
    (fun _ hw => powMemSubring_4 hw) a b ha hb N

end Corollaries
