module
public import P.SmallPlaneModels.SectionLatticeNorms.FrameCarrier
public import P.SmallPlaneModels.SectionLatticeNorms.UnivSupLePow
public import P.SmallPlaneModels.SectionLatticeNorms.LogPos2
public import P.SmallPlaneModels.SectionLatticeNorms.SubmoduleInfinitePlaceLamNormLeData

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

namespace FrameFrameHeightOneSpectrumTrivData

variable {S : FrameFrameHeightOneSpectrumTrivData F K Φ} {E : Submodule F K} {l : HeightOneSpectrum (𝓞 F)} {v : InfinitePlace F}
  {n D B k m N₀ : ℕ}
  {f : Fin m → K} {lam : Fin m → ℝ} {Λ : Submodule (𝓞 F) K} {Q : ℝ} {t : Fin m → F} [Finite Φ]

omit [NumberField F] [Finite Φ] in
private theorem oneLeQ_2 (hf : SubmoduleInfinitePlaceLamNormLeData E Λ (S.norm B k) Q f lam) : 1 ≤ Q := by
  obtain ⟨N₀, h0, hN, -⟩ := hf.index
  exact le_trans (Nat.one_le_cast.mpr h0) hN

omit [NumberField F] [Finite Φ] in
private theorem eMembership_14 (hf : SubmoduleInfinitePlaceLamNormLeData E Λ (S.norm B k) Q f lam) (a : Fin m) : f a ∈ E := by
  rw [← hf.span_eq]
  exact Submodule.subset_span ⟨a, rfl⟩

omit [NumberField F] [Finite Φ] in
theorem normLeOneInProof_34 (hf : SubmoduleInfinitePlaceLamNormLeData E Λ (S.norm B k) Q f lam) (ht : ∀ a, lam a ≤ v (t a)) (a : Fin m) :
    S.norm B k v ((t a)⁻¹ • f a) ≤ 1 := by
  rw [normIdentity_16, map_inv₀]
  rcases eq_or_ne (t a) 0 with h0 | h0
  · simp [h0]
  · have hpos : 0 < v (t a) := v.pos_iff.mpr h0
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact (hf.norm_le v a).trans (ht a)

theorem normLePow_26 (hE : S.SubmoduleDegreeLeFrameTrivData E k n D) (hf : SubmoduleInfinitePlaceLamNormLeData E Λ (S.norm B k) Q f lam)
    (ht0Impl : ∀ a, t a ≠ 0) (ht : ∀ a, v (t a) ≤ 2 * lam a) {s : K} (hs : s ∈ E)
    (h : ∀ c ∈ S.infinitePlaceInProof_4 v, ∀ γ : Fin m → ℕ, ∑ a, γ a < n → ∀ i ≤ n * D,
      v ((S.frame c).modularFormInProof_2 k (fun a => (t a)⁻¹ • f a) γ i s) ≤ 1) :
    S.norm B k v s ≤ (n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * (2 * (m + 1) * Q) ^ (n - 1)) := by
  classical
  set g : Fin m → K := fun a => (t a)⁻¹ • f a with finitePlaceLog_9
  have hQ := oneLeQ_2 hf
  obtain ⟨y, hy⟩ : ∃ y : Fin m → F, ∑ a, y a • f a = s := by
    rw [← hf.span_eq, Submodule.mem_span_range_iff_exists_fun] at hs
    exact hs
  set x : Fin m → F := fun a => y a * t a with gramSchmidtNormedInProof
  have hsx : ∑ a, x a • g a = s := by
    rw [← hy]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [x, g, smul_smul, mul_assoc, mul_inv_cancel₀ (ht0Impl a), mul_one]
  set N := S.norm B k v s with denInProof_14
  have inlInr : 0 ≤ N := S.normNonneg s
  have hx : ∀ a, v (x a) ≤ 2 * Q * N := by
    intro a
    have h1 := hf.sumBound_7 v y a
    rw [hy] at h1
    calc v (x a) = v (y a) * v (t a) := map_mul _ _ _
      _ ≤ v (y a) * (2 * lam a) := mul_le_mul_of_nonneg_left (ht a) (AbsoluteValue.nonneg _ _)
      _ = 2 * (v (y a) * lam a) := by ring
      _ ≤ 2 * (Q * N) := by gcongr
      _ = 2 * Q * N := by ring
  obtain ⟨c, hc, hnorm⟩ := S.normEqFrame (B := B) (k := k) (v := v) s
  have hgb : ∀ a, (S.frame c).AddSubmonoidTotalDegreeCondition D ((S.frame c).triv k (g a)) := fun a =>
    hE.isBounded c _ (E.smul_mem _ (eMembership_14 hf a))
  have hsbImpl : (S.frame c).AddSubmonoidTotalDegreeCondition D ((S.frame c).triv k s) := hE.isBounded c s hs
  rw [denInProof_14, hnorm]
  refine (S.frame c).univSupLePow hsbImpl (hE.degree_le c) (fun j hj i => ?_)
  rw [← hnorm, ← denInProof_14]
  have hjn : j < n := lt_of_lt_of_le hj (hE.degree_le c)
  obtain ⟨γ, hγ, hcoImpl⟩ := (S.frame c).existsTrivCoeff (fun a => (hgb a).1) hsbImpl.1 x j i
  rw [hsx] at hcoImpl
  rw [pow_succ', hcoImpl]
  have hform : ∀ τ : Fin j → Fin m, v ((S.frame c).modularFormInProof_2 k g (γ τ) i s) ≤ 1 := by
    intro τ
    have hSumIdentity_4 : ∑ a, γ τ a < n := by rw [hγ τ]; exact hjn
    by_cases hi : i ≤ n * D
    · exact h c hc (γ τ) hSumIdentity_4 i hi
    · rw [Frame.modularFormEqZero hgb hsbImpl hSumIdentity_4 (by omega)]
      simp
  have htermImpl : ∀ τ : Fin j → Fin m,
      v ((∏ r, x (τ r)) * (S.frame c).modularFormInProof_2 k g (γ τ) i s) ≤ (2 * Q * N) ^ j := by
    intro τ
    show v.1 _ ≤ _
    rw [map_mul, map_prod]
    calc (∏ r, v.1 (x (τ r))) * v.1 ((S.frame c).modularFormInProof_2 k g (γ τ) i s)
        ≤ (∏ _r : Fin j, 2 * Q * N) * 1 := by
          refine mul_le_mul (Finset.prod_le_prod₀ (fun r _ => AbsoluteValue.nonneg _ _) fun r _ => hx _)
            (hform τ) (AbsoluteValue.nonneg _ _) (Finset.prod_nonneg fun _ _ => ?_)
          exact mul_nonneg (by linarith) inlInr
      _ = (2 * Q * N) ^ j := by simp
  calc v (∑ τ : Fin j → Fin m, (∏ r, x (τ r)) * (S.frame c).modularFormInProof_2 k g (γ τ) i s)
      ≤ ∑ τ : Fin j → Fin m, v ((∏ r, x (τ r)) * (S.frame c).modularFormInProof_2 k g (γ τ) i s) :=
        AbsoluteValue.sum_le v.1 _ _
    _ ≤ ∑ sumLeSum : Fin j → Fin m, (2 * Q * N) ^ j := Finset.sum_le_sum fun τ _ => htermImpl τ
    _ = ((m : ℝ) * (2 * Q)) ^ j * N ^ j := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    _ ≤ (2 * (m + 1) * Q) ^ (n - 1) * N ^ j := by
      gcongr
      calc ((m : ℝ) * (2 * Q)) ^ j ≤ (2 * (m + 1) * Q) ^ j :=
            pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by nlinarith) j
        _ ≤ (2 * (m + 1) * Q) ^ (n - 1) := by
            apply pow_le_pow_right₀ _ (by omega)
            have : (1 : ℝ) ≤ m + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
            nlinarith

theorem matrixEqLam_2 (hE : S.SubmoduleDegreeLeFrameTrivData E k n D) (hf : SubmoduleInfinitePlaceLamNormLeData E Λ (S.norm B k) Q f lam)
    (ht0Impl : ∀ a, t a ≠ 0) (ht : ∀ a, v (t a) ≤ 2 * lam a) :
    ∃ (c : Fin m → Φ) (γ : Fin m → Fin m → ℕ) (i : Fin m → ℕ) (M : Matrix (Fin m) (Fin m) F),
      (∀ e, c e ∈ S.infinitePlaceInProof_4 v ∧ ∑ a, γ e a < n ∧ i e ≤ n * D) ∧
      M * (Matrix.of fun e a => (S.frame (c e)).modularFormInProof_2 k (fun a => (t a)⁻¹ • f a) (γ e) (i e) (f a)) = 1 ∧
      ∀ a e, v (M a e) * lam a ≤
        Q * ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * (2 * (m + 1) * Q) ^ (n - 1))) := by
  classical
  set g : Fin m → K := fun a => (t a)⁻¹ • f a with finitePlaceLog_9
  have hQ := oneLeQ_2 hf
  have hgb : ∀ c a, (S.frame c).AddSubmonoidTotalDegreeCondition D ((S.frame c).triv k (g a)) := fun c a =>
    hE.isBounded c _ (E.smul_mem _ (eMembership_14 hf a))
  have hfg : ∀ b, f b ∈ Submodule.span F (Set.range g) := fun b => by
    have hb : f b = t b • g b := by simp only [g, smul_smul, mul_inv_cancel₀ (ht0Impl b), one_smul]
    rw [hb]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  let A : Matrix (S.infinitePlaceInProof_4 v × Frame.FrameCarrier m n D) (Fin m) F :=
    Matrix.of fun p b => (S.frame p.1).modularFormInProof_2 k g p.2.1.1 p.2.1.2 (f b)
  obtain ⟨c0, hc0⟩ := S.infinitePlaceInProof_15 v
  have hA : LinearIndependent F A.col := by
    have h0 := (S.frame c0).linearIndependentGtModularForm (D := D) (hE.degree_le c0) (hgb c0)
      hf.linearIndependent hfg
    exact LinearIndependent.of_comp (LinearMap.funLeft F F (Prod.mk ⟨c0, hc0⟩)) h0
  obtain ⟨I, M, hMI, phiInProof_4⟩ := matrixEqMul_40 v.1 A hA
  refine ⟨fun e => (I e).1, fun e => (I e).2.1.1, fun e => (I e).2.1.2, M,
    fun e => ⟨(I e).1.2, (I e).2.2.1, (I e).2.2.2⟩, hMI, fun a e => ?_⟩
  have insertInProof_7 : ∑ b, M b e • f b ∈ E :=
    Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (eMembership_14 hf b)
  have idealSpan_48 : ∀ c ∈ S.infinitePlaceInProof_4 v, ∀ γ : Fin m → ℕ, ∑ a, γ a < n → ∀ i ≤ n * D,
      v ((S.frame c).modularFormInProof_2 k g γ i (∑ b, M b e • f b)) ≤ 1 := by
    intro c hc γ hγ i hi
    rw [Frame.modularFormIdentity_3 (fun a => (hgb c a).1)
      (fun b => (hE.isBounded c _ (eMembership_14 hf b)).1)]
    show v.1 _ ≤ 1
    convert phiInProof_4 (⟨c, hc⟩, ⟨(γ, i), hγ, hi⟩) e using 2
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  calc v (M a e) * lam a ≤ Q * S.norm B k v (∑ b, M b e • f b) := hf.sumBound_7 v (fun b => M b e) a
    _ ≤ _ := mul_le_mul_of_nonneg_left (normLePow_26 hE hf ht0Impl ht insertInProof_7 idealSpan_48) (by linarith)

end FrameFrameHeightOneSpectrumTrivData

end Arithmetic.CurveReduction
