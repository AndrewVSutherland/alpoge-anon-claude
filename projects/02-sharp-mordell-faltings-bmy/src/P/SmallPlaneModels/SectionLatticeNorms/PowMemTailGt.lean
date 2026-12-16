module
public import P.SmallPlaneModels.SectionLatticeNorms.TrivFrame
public import P.SmallPlaneModels.SectionLatticeNorms.OneBound

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem asIdealNeValuation {c : 𝓞 F} (hc : c ≠ 0) (l : HeightOneSpectrum (𝓞 F)) :
    ∃ a : 𝓞 F, a ∉ l.asIdeal ∧ ∀ l' : HeightOneSpectrum (𝓞 F), l' ≠ l →
      l'.valuation F (algebraMap (𝓞 F) F a / algebraMap (𝓞 F) F c) ≤ 1 := by
  classical
  have hI : Ideal.span {c} ≠ ⊥ := by simpa using hc
  obtain ⟨Q, hQ, hBoundedDegreeIdentity_3⟩ := Ideal.eq_prime_pow_mul_coprime hI l.asIdeal
  have hQl : ¬ Q ≤ l.asIdeal := fun h => l.isMaximal.ne_top (by rwa [sup_eq_left.mpr h] at hQ)
  obtain ⟨a, fixInProof_2, halImpl⟩ := SetLike.not_le_iff_exists.mp hQl
  refine ⟨a, halImpl, fun l' hl' => ?_⟩
  have hle : ¬ l.asIdeal ^ Multiset.count l.asIdeal
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {c})) ≤ l'.asIdeal := fun h =>
    hl' (HeightOneSpectrum.ext (l.isMaximal.eq_of_le l'.isPrime.ne_top (l'.isPrime.le_of_pow_le h)).symm)
  obtain ⟨p, hpe, hLogEqPosLogEqZeroIff⟩ := SetLike.not_le_iff_exists.mp hle
  obtain ⟨d, hd⟩ : c ∣ a * p := by
    rw [← Ideal.mem_span_singleton, hBoundedDegreeIdentity_3, mul_comm a]
    exact Ideal.mul_mem_mul hpe fixInProof_2
  have hc' : l'.valuation F (algebraMap (𝓞 F) F c) ≠ 0 := by simpa using hc
  have hp : l'.valuation F (algebraMap (𝓞 F) F p) = 1 := (l'.valuation_eq_one_iff_notMem).mpr hLogEqPosLogEqZeroIff
  have hvImpl := congrArg (fun x => l'.valuation F (algebraMap (𝓞 F) F x)) hd
  simp only [map_mul, hp, mul_one] at hvImpl
  rw [map_div₀, hvImpl, mul_div_cancel_left₀ _ hc']
  exact l'.valuation_le_one d

theorem aNotMemAsIdeal_2 (A : HeightOneSpectrum (𝓞 F) → Submodule (𝓞 F) K)
    (hA : ∀ l (c : F), l.valuation F c ≤ 1 → ∀ s ∈ A l, c • s ∈ A l) {l : HeightOneSpectrum (𝓞 F)} {s : K}
    (hs : s ∈ A l) {c : 𝓞 F} (hc : c ≠ 0) (hcs : c • s ∈ ⨅ l, A l) :
    ∃ a : 𝓞 F, a ∉ l.asIdeal ∧ a • s ∈ ⨅ l, A l := by
  obtain ⟨a, halImpl, ha⟩ := asIdealNeValuation hc l
  refine ⟨a, halImpl, (Submodule.mem_iInf _).mpr fun l' => ?_⟩
  rw [← algebraMap_smul F a s]
  by_cases hl' : l' = l
  · subst hl'
    exact hA _ _ (l'.valuation_le_one a) s hs
  · have hc' : algebraMap (𝓞 F) F c ≠ 0 := by simpa using hc
    rw [← div_mul_cancel₀ (algebraMap (𝓞 F) F a) hc', mul_smul, algebraMap_smul]
    exact hA _ _ (ha l' hl') _ ((Submodule.mem_iInf _).mp hcs l')

private theorem modularFormLeZMod {x y : WithZero (Multiplicative ℤ)} (hx : x < 1) (hy : y ≠ 0) :
    ∃ n : ℕ, x ^ n ≤ y := by
  by_cases h0 : x = 0
  · exact ⟨1, by simp [h0]⟩
  obtain ⟨n, hn⟩ := exists_pow_lt (a := Units.mk0 x h0) (by rw [← Units.val_lt_val]; simpa using hx)
    (Units.mk0 y hy)
  exact ⟨n, by rw [← Units.val_lt_val] at hn; simpa using hn.le⟩

namespace FrameFrameHeightOneSpectrumTrivData

variable {Φ : Type} {S : FrameFrameHeightOneSpectrumTrivData F K Φ} {E : Submodule F K} {l : HeightOneSpectrum (𝓞 F)} {k m N₀ : ℕ}
  {f : Fin m → K}

private theorem algebraMapIdentity_349 (x : Fin m → F) : ∃ c : 𝓞 F, c ≠ 0 ∧ ∃ y : Fin m → 𝓞 F,
    ∀ a, algebraMap (𝓞 F) F (y a) = algebraMap (𝓞 F) F c * x a := by
  obtain ⟨⟨c, hc0⟩, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 F)) x
  choose y hy using hc
  exact ⟨c, nonZeroDivisors.ne_zero hc0, y, fun a => by rw [hy a, Algebra.smul_def]⟩

theorem aNotMemAsIdeal (hE : Submodule.span F (Set.range f) = E) (hf : ∀ a, f a ∈ S.iffLinearIndependentSubmodule E k) {s : K}
    (hs : s ∈ S.tailGt E k l) : ∃ a : 𝓞 F, a ∉ l.asIdeal ∧ a • s ∈ S.iffLinearIndependentSubmodule E k := by
  have insertInProof_7 := hs.1
  rw [← hE, Submodule.mem_span_range_iff_exists_fun] at insertInProof_7
  obtain ⟨x, rfl⟩ := insertInProof_7
  obtain ⟨c, hc, y, hy⟩ := algebraMapIdentity_349 x
  refine aNotMemAsIdeal_2 (S.tailGt E k) (fun l c hc s hs => tailGtMembership hc hs) hs hc ?_
  have : c • ∑ a, x a • f a = ∑ a, y a • f a := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← algebraMap_smul F (y a), hy, mul_smul, algebraMap_smul]
  rw [this]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hf a)

theorem valuationEqSum (hE : Submodule.span F (Set.range f) = E) (hf : ∀ a, f a ∈ S.iffLinearIndependentSubmodule E k)
    (hN : ∀ s ∈ S.iffLinearIndependentSubmodule E k, ∃ c : Fin m → 𝓞 F, (N₀ : F) • s = ∑ a, (c a : F) • f a) {s : K}
    (hs : s ∈ S.tailGt E k l) :
    ∃ c : Fin m → F, (∀ a, l.valuation F (c a) ≤ 1) ∧ (N₀ : F) • s = ∑ a, c a • f a := by
  obtain ⟨a, halImpl, hasImpl⟩ := aNotMemAsIdeal hE hf hs
  obtain ⟨c, hc⟩ := hN _ hasImpl
  have ha1Impl : l.valuation F (algebraMap (𝓞 F) F a) = 1 := (l.valuation_eq_one_iff_notMem).mpr halImpl
  have ha : algebraMap (𝓞 F) F a ≠ 0 := fun h => by simp [h] at ha1Impl
  refine ⟨fun i => (c i : F) / algebraMap (𝓞 F) F a, fun i => ?_, ?_⟩
  · rw [map_div₀, ha1Impl, div_one]
    exact l.valuation_le_one (c i)
  · calc (N₀ : F) • s = (algebraMap (𝓞 F) F a)⁻¹ • ((N₀ : F) • a • s) := by
          rw [← algebraMap_smul F a s, smul_comm (N₀ : F), inv_smul_smul₀ ha]
      _ = _ := by
          rw [hc, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => by simp only [smul_smul, div_eq_inv_mul]

theorem powMemTailGt (hE : Submodule.span F (Set.range f) = E) (hf : ∀ a, f a ∈ S.iffLinearIndependentSubmodule E k)
    {r : F} (hr : l.valuation F r < 1) {s : K} (hs : s ∈ E) : ∃ t : ℕ, r ^ t • s ∈ S.tailGt E k l := by
  rw [← hE, Submodule.mem_span_range_iff_exists_fun] at hs
  obtain ⟨x, rfl⟩ := hs
  obtain ⟨d, hd, y, hy⟩ := algebraMapIdentity_349 x
  have hd' : l.valuation F (algebraMap (𝓞 F) F d) ≠ 0 := by simpa using hd
  obtain ⟨t, ht⟩ := modularFormLeZMod hr hd'
  refine ⟨t, ?_⟩
  rw [Finset.smul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [smul_smul]
  refine tailGtMembership ?_ (tailGtIff.mp (hf i) l)
  have hx : l.valuation F (algebraMap (𝓞 F) F d) * l.valuation F (x i) ≤ 1 := by
    rw [← map_mul, ← hy]
    exact l.valuation_le_one (y i)
  calc l.valuation F (r ^ t * x i) = l.valuation F r ^ t * l.valuation F (x i) := by rw [map_mul, map_pow]
    _ ≤ l.valuation F (algebraMap (𝓞 F) F d) * l.valuation F (x i) := mul_le_mul_left ht _
    _ ≤ 1 := hx

end FrameFrameHeightOneSpectrumTrivData

end Arithmetic.CurveReduction
