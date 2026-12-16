module
public import P.SerreUniformityBounds.WeilRepresentationForms.ArithmeticVariantsCondition4

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Finset

private theorem valueNeZero_366 {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {ψ : AddChar (ZMod p) K} (hψ : ψ ≠ 1) : (p : K) ≠ 0 := by
  intro hp
  have hchar : ringChar K = p := by
    have hdvd : ringChar K ∣ p := (CharP.cast_eq_zero_iff K (ringChar K) p).mp hp
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd with h | h
    · exact absurd h CharP.ringChar_ne_one
    · exact h
  have : CharP K p := ringChar.of_eq hchar
  apply hψ
  ext x
  have hpowImpl : ψ x ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  have hzeroImpl : (ψ x - 1) ^ p = 0 := by rw [sub_pow_char, hpowImpl, one_pow, sub_self]
  rw [AddChar.one_apply]
  exact sub_eq_zero.mp ((pow_eq_zero_iff (Fact.out : p.Prime).ne_zero).mp hzeroImpl)

private theorem zModIdentity_210 {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {ψ : AddChar (ZMod p) K} (hψ : ψ ≠ 1) (k : ZMod p) :
    ∑ s : ZMod p, ψ (s * k) = if k = 0 then (p : K) else 0 := by
  rw [AddChar.sum_mulShift k (AddChar.IsPrimitive.of_ne_one hψ)]
  split_ifs <;> simp [ZMod.card]

private theorem sumEqPow_23 {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {ψ : AddChar (ZMod p) K} (hψ : ψ ≠ 1) {ι : Type} (S : Finset ι) (f a b : ι → ZMod p)
    (c : ι → K) (hsum : ∀ s t : ZMod p, ∑ i ∈ S, c i * ψ (f i * s + a i * t ^ 2 + b i * t) = 0)
    (z t : ZMod p) :
    (p : K) * ∑ i ∈ S with f i = z, c i * ψ (a i * t ^ 2 + b i * t) = 0 := by
  classical
  have hshift : ∀ i s, ψ (-z * s) * ψ (f i * s + a i * t ^ 2 + b i * t) =
      ψ (s * (f i - z)) * ψ (a i * t ^ 2 + b i * t) := by
    intro i s
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  calc (p : K) * ∑ i ∈ S with f i = z, c i * ψ (a i * t ^ 2 + b i * t)
      = ∑ i ∈ S, c i * ψ (a i * t ^ 2 + b i * t) * ∑ s : ZMod p, ψ (s * (f i - z)) := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [zModIdentity_210 hψ]
        simp only [sub_eq_zero]
        split_ifs <;> ring
    _ = ∑ s : ZMod p, ψ (-z * s) * ∑ i ∈ S, c i * ψ (f i * s + a i * t ^ 2 + b i * t) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
        linear_combination (c i) * (hshift i s).symm
    _ = 0 := by simp [hsum]

theorem hcardFilter : ArithmeticVariantsCondition_65 := by
  intro argumentInProof_54 p _ K _ ψ ι S f a b c R hψ hR hcardInProof_18 hcard hsum i hi
  classical
  set T := S.filter fun j => f j = f i
  have hiTImpl : i ∈ T := Finset.mem_filter.mpr ⟨hi, rfl⟩
  have hinj : Set.InjOn (fun j => (a j, b j)) T := by
    intro j hj k hk hjk
    rw [Finset.mem_coe, Finset.mem_filter] at hj hk
    simp only [Prod.mk.injEq] at hjk
    exact hcardInProof_18 j hj.1 k hk.1 (hj.2.trans hk.2.symm) hjk.1 hjk.2
  let coeff : ZMod p × ZMod p → K := fun w => ∑ j ∈ T with (a j, b j) = w, c j
  have hcoeff : ∀ j ∈ T, coeff (a j, b j) = c j := by
    intro j hj
    have hsingle : T.filter (fun k => (a k, b k) = (a j, b j)) = {j} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hk, hkj⟩
        exact hinj hk hj hkj
      · rintro rfl
        exact ⟨hj, rfl⟩
    simp only [coeff, hsingle, Finset.sum_singleton]
  set W := T.image fun j => (a j, b j) with hW
  have hCardEqCardImageLe_3 : W.card ≤ R := Finset.card_image_le.trans (hcard (f i))
  have hbound : (W.card + 1) ^ 2 ^ W.card < p :=
    lt_of_le_of_lt ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) hCardEqCardImageLe_3))) hR
  have hLogBound_36 : ∀ t : ZMod p, ∑ w ∈ W, coeff w * ψ (w.1 * t ^ 2 + w.2 * t) = 0 := by
    intro t
    rw [hW, Finset.sum_image hinj]
    rw [Finset.sum_congr rfl fun j hj => by rw [hcoeff j hj]]
    exact (mul_eq_zero.mp (sumEqPow_23 hψ S f a b c hsum (f i) t)).resolve_left
      (valueNeZero_366 hψ)
  have hzeroImpl := argumentInProof_54 p K ψ W coeff hψ hbound hLogBound_36 (a i, b i) (Finset.mem_image_of_mem _ hiTImpl)
  rwa [hcoeff i hiTImpl] at hzeroImpl

end Arithmetic.Variants.ModularFormHeights
