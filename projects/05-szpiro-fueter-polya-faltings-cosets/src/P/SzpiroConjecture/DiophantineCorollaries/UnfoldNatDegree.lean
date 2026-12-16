module
public import P.SzpiroConjecture.DiophantineCorollaries.CorollariesCondition3

@[expose] public section

namespace Corollaries

open Polynomial PowerFreeValues Finset

open scoped Classical in
private lemma iccBound_16 (f : ℤ[X]) {M N : ℕ} (hMN : 2 * M ≤ N) :
    powerFreeCountIoc f 2 M M ≤
      ((Finset.Icc 1 N).filter fun n : ℕ => IsPowerFree 2 (f.eval (n : ℤ))).card := by
  unfold powerFreeCountIoc
  refine card_le_card_of_injOn Int.toNat ?_ ?_
  · intro m hm
    rw [mem_coe, mem_filter, mem_Ioc] at hm
    rw [mem_coe, mem_filter, mem_Icc]
    have h0 : 0 ≤ m := by omega
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Int.toNat_of_nonneg h0]
    exact hm.2
  · intro a ha b hb hab
    rw [mem_coe, mem_filter, mem_Ioc] at ha hb
    omega

private lemma mulLeX {t c M N x : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (hc : 1 / (2 * t) ≤ c) (hN : N ≤ 4 * M) (hx : c * M - M / (4 * t + 1) ≤ x) :
    N / (16 * t) ≤ x := by
  have h1 : M / (4 * t + 1) ≤ M / (4 * t) :=
    div_le_div_of_nonneg_left hM (by positivity) (by linarith)
  have h2 : 1 / (2 * t) * M ≤ c * M := mul_le_mul_of_nonneg_right hc hM
  have h3 : 1 / (2 * t) * M - M / (4 * t) = M / (4 * t) := by
    field_simp
    ring
  have h4 : N / (16 * t) ≤ M / (4 * t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

open scoped Classical in
theorem unfoldNatDegree : CorollariesCondition_334 := by
  intro K hI hD f hf H hH hfix N hN
  unfold corollariesInProof_98 at hN
  have hG : powerFreeShortIntervalThreshold K f.natDegree H 2 0
      (4 * 4 ^ (2 * corollariesUpdateCondition_9 f.natDegree H)) ≤ N / 2 := by
    have : powerFreeDyadicThreshold K f.natDegree H 2 = powerFreeShortIntervalThreshold K f.natDegree H 2 0
        (4 * 4 ^ (2 * corollariesUpdateCondition_9 f.natDegree H)) := rfl
    omega
  have hcountImpl := hI f hf H hH 2 le_rfl 0 _ (N / 2) (N / 2) hG (by simp) le_rfl
  have hc := hD f hf H hH 2 le_rfl hfix
  have hle := iccBound_16 f (M := N / 2) (N := N) (by omega)
  have h4 : (N : ℝ) ≤ 4 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 4 * (N / 2))
  unfold corollariesUpdateCondition_13 at hc
  unfold corollariesInProof_87
  generalize N / 2 = M at hcountImpl hle h4
  generalize corollariesUpdateCondition_9 f.natDegree H = B at hcountImpl hc ⊢
  have hle' : (powerFreeCountIoc f 2 M M : ℝ) ≤
      (((Finset.Icc 1 N).filter fun n : ℕ => IsPowerFree 2 (f.eval (n : ℤ))).card : ℝ) := by
    exact_mod_cast hle
  push_cast at hcountImpl ⊢
  have hx := (abs_le.mp hcountImpl).1
  refine le_trans (mulLeX (t := (4 : ℝ) ^ (2 * B)) (M := (M : ℝ))
    (by positivity) (by positivity) hc h4 ?_) hle'
  linarith

end Corollaries
