module
public import P.SmallPlaneModels.SectionLatticeNorms.FrameCarrier
public import P.SmallPlaneModels.SectionLatticeNorms.AbcAndLogarithmicRadicalBound
public import P.SmallPlaneModels.SectionLatticeNorms.PowMemTailGt

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

namespace FrameFrameHeightOneSpectrumTrivData

variable {S : FrameFrameHeightOneSpectrumTrivData F K Φ} {E : Submodule F K} {l : HeightOneSpectrum (𝓞 F)} {v : InfinitePlace F}
  {n D B k m N₀ : ℕ}
  {f : Fin m → K}

theorem factorialMemTailGt_2 (hE : S.SubmoduleDegreeLeFrameTrivData E k n D)
    (hspImpl : Submodule.span F (Set.range f) = E) (hf : ∀ a, f a ∈ S.iffLinearIndependentSubmodule E k) (hN₀ : N₀ ≠ 0)
    (hN : ∀ s ∈ S.iffLinearIndependentSubmodule E k, ∃ c : Fin m → 𝓞 F, (N₀ : F) • s = ∑ a, (c a : F) • f a)
    {r : F} (hr0 : r ≠ 0) (hr : l.valuation F r < 1) {s : K} (hs : s ∈ E)
    (h : ∀ c ∈ S.heightOneSpectrum_8 l, ∀ γ : Fin m → ℕ, ∑ a, γ a < n → ∀ i ≤ n * D,
      l.valuation F ((S.frame c).modularFormInProof_2 k f γ i s) ≤ 1) :
    ((n.factorial : F) * (N₀ : F) ^ (n - 1) * r ^ (n - 1)) • s ∈ S.tailGt E k l := by
  set U : F := (n.factorial : F) * (N₀ : F) ^ (n - 1) * r ^ (n - 1) with hU
  have hfE : ∀ a, f a ∈ E := fun a => hspImpl ▸ Submodule.subset_span ⟨a, rfl⟩
  have hCastNeZeroDistinct_11 : (N₀ : F) ≠ 0 := Nat.cast_ne_zero.2 hN₀
  have hValuationEqValuationLeOne_3 : l.valuation F (N₀ : F) ≤ 1 := by simpa using l.valuation_le_one (N₀ : 𝓞 F)
  have key : ∀ t : ℕ, r ^ (t + 1) • U • s ∈ S.tailGt E k l → r ^ t • U • s ∈ S.tailGt E k l := by
    intro t h1
    rw [show r ^ t • U • s = r⁻¹ • r ^ (t + 1) • U • s by
      rw [smul_smul r⁻¹, pow_succ', inv_mul_cancel_left₀ hr0]]
    obtain ⟨hE1, hint⟩ := tailGtIffFrame.1 h1
    obtain ⟨x, hx, hxs⟩ := valuationEqSum hspImpl hf hN h1
    refine tailGtIffFrame.2 ⟨E.smul_mem _ hE1, fun c hc => ?_⟩
    have hu := hint c hc
    rw [map_smul]
    refine Frame.abcAndLogarithmicRadicalBound_3 hu hr0 hr.le (hE.degree_le c) fun j hj => ?_
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt (hj.trans_le (hE.degree_le c))
    have hw : (S.frame c).AddSubmonoidTotalDegreeCondition D ((S.frame c).triv k s) := hE.isBounded c s hs
    have hg : ∀ a, (S.frame c).AddSubmonoidTotalDegreeCondition D ((S.frame c).triv k (f a)) := fun a => hE.isBounded c _ (hfE a)
    have e1 : (S.frame c).triv k (r ^ (t + 1) • U • s) = (r ^ (t + 1) * U) • (S.frame c).triv k s := by
      rw [map_smul, map_smul, smul_smul]
    have hX : (S.frame c).triv k (∑ a, x a • f a) = (N₀ : F) • (S.frame c).triv k (r ^ (t + 1) • U • s) := by
      rw [← hxs, map_smul]
    have hAlgebraMapIdentity_10 : (S.frame c).RelIndexCondition ((S.frame c).triv k (∑ a, x a • f a)) := by
      rw [hX]; exact IsIntegral.smul _ (Frame.subringInclusion hu)
    have hpowImpl : (S.frame c).triv k (r ^ (t + 1) • U • s) ^ (j + 1) = (((N₀ : F) ^ j)⁻¹ * (r ^ (t + 1) * U)) •
        ((S.frame c).triv k s * (S.frame c).triv k (∑ a, x a • f a) ^ j) := by
      rw [hX, e1]
      simp only [_root_.smul_pow, mul_smul_comm, smul_smul, ← pow_succ']
      congr 1
      field_simp
      ring
    rw [hpowImpl, Frame.aevalAevalCEq (IsIntegral.mul hw.1 (IsIntegral.pow hAlgebraMapIdentity_10 j)), smul_smul]
    intro i
    rw [Polynomial.coeff_smul, smul_eq_mul]
    have hfac : ((j + q + 1).factorial : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hc' : (((j + q + 1).factorial : F) * r ^ (j + q + 1))⁻¹ * (((N₀ : F) ^ j)⁻¹ * (r ^ (t + 1) * U)) =
        r ^ t * (N₀ : F) ^ q := by
      rw [hU, show j + q + 1 - 1 = j + q by omega]
      field_simp
      ring
    rw [hc', map_mul, map_mul, map_pow, map_pow]
    refine mul_le_one' (mul_le_one' (pow_le_one' hr.le _) (pow_le_one' hValuationEqValuationLeOne_3 _)) ?_
    obtain ⟨γ, hγ, hcoefImpl⟩ := Frame.existsTrivCoeff (fun a => (hg a).1) hw.1 x j i
    rw [hcoefImpl]
    refine Valuation.map_sum_le _ fun τ _ => ?_
    rw [map_mul, map_prod]
    refine mul_le_one' (Finset.prod_le_one fun b _ => hx _) ?_
    by_cases hi : i ≤ (j + q + 1) * D
    · exact h c hc (γ τ) (by rw [hγ τ]; omega) i hi
    · rw [Frame.modularFormEqZero (n := j + q + 1) hg hw (by rw [hγ τ]; omega) (not_le.1 hi), map_zero]
      exact zero_le
  obtain ⟨t, ht⟩ := powMemTailGt hspImpl hf hr (E.smul_mem U hs)
  induction t with
  | zero => simpa using ht
  | succ t ih => exact ih (key t ht)

end FrameFrameHeightOneSpectrumTrivData

end Arithmetic.CurveReduction
