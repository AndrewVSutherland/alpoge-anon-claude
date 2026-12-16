module
public import P.SmallPlaneModels.SectionLatticeNorms.FrameCarrier
public import P.SmallPlaneModels.SectionLatticeNorms.AbcAndLogarithmicRadicalBound
public import P.SmallPlaneModels.SectionLatticeNorms.UnivSupLePow

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

namespace FrameFrameHeightOneSpectrumTrivData

variable {S : FrameFrameHeightOneSpectrumTrivData F K Φ} {E : Submodule F K} {l : HeightOneSpectrum (𝓞 F)} {v : InfinitePlace F}
  {n D B k m N₀ : ℕ}
  {b : Fin m → K}

private theorem valuationLeOne_3 (N : ℕ) : l.valuation F (N : F) ≤ 1 := by
  simpa using l.valuation_le_one (N : 𝓞 F)

theorem factorialMemTailGt (hE : S.SubmoduleDegreeLeFrameTrivData E k n D) {s : K} (hs : s ∈ E) {N : ℕ}
    (h : ∀ c j i, j < n →
      l.valuation F (N * ((S.frame c).aevalIdentityTrace ((S.frame c).triv k s ^ (j + 1))).coeff i) ≤ 1) :
    ((n.factorial * N : ℕ) : F) • s ∈ S.tailGt E k l := by
  refine tailGtIffFrame.2 ⟨E.smul_mem _ hs, fun c _ => ?_⟩
  have hu := (hE.isBounded c s hs).1
  have hf : (n.factorial : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  rw [map_smul]
  refine Frame.uMemAbcAndLogarithmicRadicalBound_2 (IsIntegral.smul _ hu) (hE.degree_le c) fun j hj i => ?_
  have key : ∀ x : F, (n.factorial : F)⁻¹ * (((n.factorial * N : ℕ) : F) ^ (j + 1) * x) =
      ((n.factorial * N : ℕ) : F) ^ j * (N * x) := fun x => by push_cast; field_simp; ring
  rw [_root_.smul_pow, Frame.aevalAevalCEq (hu.pow _), coeff_smul, coeff_smul, smul_eq_mul, smul_eq_mul, key,
    map_mul, map_pow]
  exact mul_le_one' (pow_le_one' (valuationLeOne_3 _) _) (h c j i (hj.trans_le (hE.degree_le c)))

theorem normLeMax_5 [Finite Φ] (hE : S.SubmoduleDegreeLeFrameTrivData E k n D) {s : K} (hs : s ∈ E) {A : ℝ}
    (h : ∀ c j i, j < n → v (((S.frame c).aevalIdentityTrace ((S.frame c).triv k s ^ (j + 1))).coeff i) ≤ A) :
    S.norm B k v s ≤ max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * A)) := by
  obtain ⟨c, hc, heq⟩ := normEqFrame (S := S) (B := B) (k := k) (v := v) s
  rw [heq]
  exact Frame.univSupLeMax (hE.isBounded c s hs) (hE.degree_le c)
    fun j hj i => h c j i (hj.trans_le (hE.degree_le c))

theorem valuationLeOne_50 {N : ℕ} (hb : ∀ a, (N : F) • b a ∈ S.tailGt E k l) {c : Φ}
    (hc : c ∈ S.heightOneSpectrum_8 l) {s : K} (hs : s ∈ S.tailGt E k l) (hN : N ≠ 0) {γ : Fin m → ℕ} (hγ : ∑ a, γ a < n)
    (i : ℕ) : l.valuation F ((N : F) ^ (n - 1) * (S.frame c).modularFormInProof_2 k b γ i s) ≤ 1 := by
  classical
  have hscImpl := (tailGtIffFrame.1 hs).2 c hc
  have hN' : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hy : ∀ a, (N : F) • (S.frame c).triv k (b a) ∈ (S.frame c).abc_and_logarithmicRadicalBound l := fun a => by
    rw [← map_smul]; exact (tailGtIffFrame.1 (hb a)).2 c hc
  have hxi : (S.frame c).triv k s * ∏ a, ((N : F) • (S.frame c).triv k (b a)) ^ γ a ∈ (S.frame c).abc_and_logarithmicRadicalBound l :=
    mul_mem hscImpl (prod_mem fun a _ => pow_mem (hy a) _)
  have hxw : (S.frame c).triv k s * ∏ a, (S.frame c).triv k (b a) ^ γ a =
      ((N : F) ^ ∑ a, γ a)⁻¹ • ((S.frame c).triv k s * ∏ a, ((N : F) • (S.frame c).triv k (b a)) ^ γ a) := by
    rw [eq_inv_smul_iff₀ (pow_ne_zero _ hN')]
    simp only [Algebra.smul_def, map_pow, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  rw [Frame.modularFormInProof_2, hxw, Frame.aevalAevalCEq (Frame.subringInclusion hxi), coeff_smul, smul_eq_mul,
    ← mul_assoc, ← pow_sub₀ _ hN' (by omega : ∑ a, γ a ≤ n - 1), map_mul, map_pow]
  exact mul_le_one' (pow_le_one' (valuationLeOne_3 _) _) (Frame.aevalEvalIsIntegral hxi i)

theorem frameLeRangeLagrange [Finite Φ] (hE : S.SubmoduleDegreeLeFrameTrivData E k n D) (hB : n * D ≤ B) (hEMembership : ∀ a, b a ∈ E) {A : ℝ}
    (hA : 1 ≤ A) (hb : ∀ a, S.norm B k v (b a) ≤ A) {c : Φ} (hc : c ∈ S.infinitePlaceInProof_4 v) {s : K} (hs : s ∈ E)
    {γ : Fin m → ℕ} (hγ : ∑ a, γ a < n) (i : ℕ) :
    v ((S.frame c).modularFormInProof_2 k b γ i s) ≤ rangeLagrange B * n * A ^ (n - 1) * S.norm B k v s := by
  classical
  have hbdImpl : ∀ a, (S.frame c).AddSubmonoidTotalDegreeCondition D ((S.frame c).triv k (b a)) := fun a => hE.isBounded c _ (hEMembership a)
  have hu : (S.frame c).AddSubmonoidTotalDegreeCondition B ((S.frame c).triv k s * ∏ a, (S.frame c).triv k (b a) ^ γ a) :=
    ((hE.isBounded c s hs).mul (Frame.sumMulUniv hbdImpl γ)).mono
      (by nlinarith [Nat.mul_le_mul_right D (show ∑ a, γ a + 1 ≤ n by omega)])
  have hprodImpl : (S.frame c).univSup v B (∏ a, (S.frame c).triv k (b a) ^ γ a) ≤ A ^ (n - 1) := by
    refine (Frame.univSupBound_2 _ _).trans ?_
    calc ∏ a, (S.frame c).univSup v B ((S.frame c).triv k (b a) ^ γ a) ≤ ∏ a, A ^ γ a := by
          refine Finset.prod_le_prod₀ (fun a _ => Frame.univSupNonneg _) fun a _ => ?_
          rw [Frame.univSupIdentity_2]
          exact pow_le_pow_left₀ (Frame.univSupNonneg _) ((frameLeNorm hc _).trans (hb a)) _
      _ = A ^ ∑ a, γ a := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ A ^ (n - 1) := pow_le_pow_right₀ hA (by omega)
  have hsup : (S.frame c).univSup v B ((S.frame c).triv k s * ∏ a, (S.frame c).triv k (b a) ^ γ a) ≤
      S.norm B k v s * A ^ (n - 1) :=
    (Frame.univSupBound_3 _ _).trans
      (mul_le_mul (frameLeNorm hc s) hprodImpl (Frame.univSupNonneg _) (normNonneg s))
  have h0 : 0 ≤ rangeLagrange B := zero_le_one.trans (oneLeRangeLagrange B)
  have hdegImpl : ((S.frame c).transcendentalEqFinrank : ℝ) ≤ n := by exact_mod_cast hE.degree_le c
  refine (hu.coeffLeRangeLagrange i).trans ?_
  calc rangeLagrange B * (S.frame c).transcendentalEqFinrank * (S.frame c).univSup v B
        ((S.frame c).triv k s * ∏ a, (S.frame c).triv k (b a) ^ γ a)
      ≤ rangeLagrange B * n * (S.norm B k v s * A ^ (n - 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdegImpl h0) hsup (Frame.univSupNonneg _)
          (mul_nonneg h0 (Nat.cast_nonneg _))
    _ = _ := by ring

end FrameFrameHeightOneSpectrumTrivData

end Arithmetic.CurveReduction
