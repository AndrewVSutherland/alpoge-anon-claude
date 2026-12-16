module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.PrimeDiscr

@[expose] public section

namespace ArtinLSeries.GalIsDedekindDomainTheory.PadicAlgClCondition_2

open NumberField IsDedekindDomain

noncomputable def artinLSeries_57 {ι : Type} (S : Finset ι) (N : ι → ℕ) (a : ι → ℂ) (s : ℂ) : ℂ :=
  ∏ i ∈ S, (1 - a i * (N i : ℂ) ^ (-s))

variable {ι : Type} (S : Finset ι) (N : ι → ℕ) (a : ι → ℂ)

private lemma normLePow_39 {n : ℕ} (hn : 2 ≤ n) {b : ℂ} (hb : ‖b‖ ≤ 1) (s : ℂ) :
    ‖b * (n : ℂ) ^ (-s)‖ ≤ (n : ℝ) ^ (-s.re) := by
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
  exact mul_le_of_le_one_left (by positivity) hb

private lemma powLtOne_23 {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x) : (n : ℝ) ^ (-x) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < n)) (by linarith)

private lemma powBoundInProof_1163 {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 2 ≤ x) :
    (n : ℝ) ^ (-x) ≤ 1 / 4 := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  calc (n : ℝ) ^ (-x) ≤ (n : ℝ) ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    _ = ((n : ℝ) ^ 2)⁻¹ := by rw [Real.rpow_neg (by positivity), Real.rpow_two]
    _ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)

private lemma powNeZero_36 {n : ℕ} (hn : 2 ≤ n) {b : ℂ} (hb : ‖b‖ ≤ 1) {s : ℂ}
    (hs : 0 < s.re) : 1 - b * (n : ℂ) ^ (-s) ≠ 0 := by
  have h := (normLePow_39 hn hb s).trans_lt (powLtOne_23 hn hs)
  intro h0
  rw [← (sub_eq_zero.mp h0), norm_one] at h
  exact lt_irrefl _ h

theorem differentiableInProof_13 (hN : ∀ i ∈ S, 2 ≤ N i) : Differentiable ℂ (artinLSeries_57 S N a) := by
  have h : ∀ i ∈ S, Differentiable ℂ (fun s : ℂ => 1 - a i * (N i : ℂ) ^ (-s)) := by
    intro i hi
    have inlInr : (N i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hN i hi; omega)
    exact (differentiable_const _).sub ((differentiable_const _).mul
      (differentiable_id.neg.const_cpow (Or.inl inlInr)))
  exact Differentiable.fun_finsetProd h

theorem valueNeZero_254 (hN : ∀ i ∈ S, 2 ≤ N i) (ha : ∀ i ∈ S, ‖a i‖ ≤ 1) {s : ℂ}
    (hs : 0 < s.re) : artinLSeries_57 S N a s ≠ 0 := by
  unfold artinLSeries_57
  rw [Finset.prod_ne_zero_iff]
  exact fun i hi => powNeZero_36 (hN i hi) (ha i hi) hs

theorem normLeC_16 (hN : ∀ i ∈ S, 2 ≤ N i) (ha : ∀ i ∈ S, ‖a i‖ ≤ 1) :
    ∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → ‖artinLSeries_57 S N a s‖ ≤ C := by
  refine ⟨2 ^ S.card, fun s hs => ?_⟩
  unfold artinLSeries_57
  rw [norm_prod]
  calc ∏ i ∈ S, ‖1 - a i * (N i : ℂ) ^ (-s)‖ ≤ ∏ _i ∈ S, (2 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i hi => ?_)
        have h := normLePow_39 (hN i hi) (ha i hi) s
        have h1 : (N i : ℝ) ^ (-s.re) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos
            (by exact_mod_cast (by have := hN i hi; omega : 1 ≤ N i)) (by linarith)
        calc ‖1 - a i * (N i : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖a i * (N i : ℂ) ^ (-s)‖ :=
              norm_sub_le _ _
          _ ≤ 2 := by rw [norm_one]; linarith
    _ = 2 ^ S.card := Finset.prod_const _

theorem cLeNorm_2 (hN : ∀ i ∈ S, 2 ≤ N i) (ha : ∀ i ∈ S, ‖a i‖ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ s.re → c ≤ ‖artinLSeries_57 S N a s‖ := by
  refine ⟨(3 / 4) ^ S.card, by positivity, fun s hs => ?_⟩
  unfold artinLSeries_57
  rw [norm_prod]
  calc (3 / 4 : ℝ) ^ S.card = ∏ _i ∈ S, (3 / 4 : ℝ) := (Finset.prod_const _).symm
    _ ≤ ∏ i ∈ S, ‖1 - a i * (N i : ℂ) ^ (-s)‖ := by
        refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i hi => ?_)
        have h := (normLePow_39 (hN i hi) (ha i hi) s).trans
          (powBoundInProof_1163 (hN i hi) hs)
        have h2 := norm_sub_norm_le (1 : ℂ) (a i * (N i : ℂ) ^ (-s))
        rw [norm_one] at h2
        linarith

theorem hasSumGtLog_3 (hN : ∀ i ∈ S, 2 ≤ N i) (ha : ∀ i ∈ S, ‖a i‖ ≤ 1) {s : ℂ}
    (hs : 0 < s.re) :
    HasSum (fun ijImpl : S × ℕ => a ijImpl.1 ^ (ijImpl.2 + 1) * Complex.log (N ijImpl.1 : ℂ) *
        (N ijImpl.1 : ℂ) ^ (-(((ijImpl.2 : ℂ) + 1) * s)))
      (deriv (artinLSeries_57 S N a) s / artinLSeries_57 S N a s) := by
  classical
  have inlInr : ∀ i ∈ S, (N i : ℂ) ≠ 0 := fun i hi =>
    Nat.cast_ne_zero.mpr (by have := hN i hi; omega)
  have hE : artinLSeries_57 S N a = ∏ i ∈ S, (fun z : ℂ => 1 - a i * (N i : ℂ) ^ (-z)) := by
    funext z
    simp only [artinLSeries_57, Finset.prod_apply]
  have hderiv : ∀ i ∈ S, HasDerivAt (fun z : ℂ => 1 - a i * (N i : ℂ) ^ (-z))
      (a i * (N i : ℂ) ^ (-s) * Complex.log (N i : ℂ)) s := by
    intro i hi
    have h := (((hasDerivAt_neg s).const_cpow (c := (N i : ℂ)) (Or.inl (inlInr i hi))).const_mul
      (a i)).const_sub 1
    convert h using 1
    ring
  have hL : deriv (artinLSeries_57 S N a) s / artinLSeries_57 S N a s = ∑ i ∈ S,
      a i * (N i : ℂ) ^ (-s) * Complex.log (N i : ℂ) / (1 - a i * (N i : ℂ) ^ (-s)) := by
    rw [← logDeriv_apply, hE, logDeriv_prod
      (fun i hi => powNeZero_36 (hN i hi) (ha i hi) hs)
      (fun i hi => (hderiv i hi).differentiableAt)]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [logDeriv_apply, (hderiv i hi).deriv]
  have mulLeAdd : ∀ i ∈ S, HasSum (fun j : ℕ => a i ^ (j + 1) * Complex.log (N i : ℂ) *
      (N i : ℂ) ^ (-(((j : ℂ) + 1) * s)))
      (a i * (N i : ℂ) ^ (-s) * Complex.log (N i : ℂ) / (1 - a i * (N i : ℂ) ^ (-s))) := by
    intro i hi
    have hw := (normLePow_39 (hN i hi) (ha i hi) s).trans_lt (powLtOne_23 (hN i hi) hs)
    have hg := (hasSum_geometric_of_norm_lt_one hw).mul_left
      (a i * (N i : ℂ) ^ (-s) * Complex.log (N i : ℂ))
    rw [← div_eq_mul_inv] at hg
    convert hg using 1
    funext j
    rw [show -(((j : ℂ) + 1) * s) = ((j + 1 : ℕ) : ℂ) * (-s) by push_cast; ring,
      Complex.cpow_nat_mul]
    ring
  have hcell : ∀ i : S, HasSum (fun ijImpl : S × ℕ => if ijImpl.1 = i then
      a ijImpl.1 ^ (ijImpl.2 + 1) * Complex.log (N ijImpl.1 : ℂ) * (N ijImpl.1 : ℂ) ^ (-(((ijImpl.2 : ℂ) + 1) * s))
      else 0)
      (a i * (N i : ℂ) ^ (-s) * Complex.log (N i : ℂ) / (1 - a i * (N i : ℂ) ^ (-s))) := by
    intro i
    have hinj : Function.Injective (fun j : ℕ => (i, j)) := fun j k h => (Prod.mk.inj h).2
    rw [← hinj.hasSum_iff]
    · simpa [Function.comp_def] using mulLeAdd i i.2
    · rintro ⟨i', j⟩ hij
      rw [if_neg]
      rintro rfl
      exact hij ⟨j, rfl⟩
  have coeffInProof_52 := hasSum_sum (s := Finset.univ) (fun i _ => hcell i)
  rw [hL, ← Finset.sum_coe_sort S]
  convert coeffInProof_52 using 1
  funext ijImpl
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

end ArtinLSeries.GalIsDedekindDomainTheory.PadicAlgClCondition_2
