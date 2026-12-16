module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.IntegralAt
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.ExistsPointLogHeight
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.FinitePlaceBound

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height MvPolynomial AbcStatement Arithmetic.V IsDedekindDomain Module

namespace CorollariesLogCotangentCondition_19

theorem oneBound_13 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (R : ℕ) :
    w (R : F) ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply, FinitePlace.norm_embedding]
  exact NumberField.HeightOneSpectrum.adicAbv_natCast_le_one (K := F) (v := w.maximalIdeal) (n := R)

open Classical in
theorem logHeightIdentity_26 {F : Type} [Field F] [NumberField F] (R : ℕ) (hR : 0 < R) :
    ∃ K₁ : ℝ, ∀ {B κ η : Type} [Finite B] [Finite κ] [Finite η] (y : η → F) (i₀ : η), y i₀ ≠ 0 →
      ∀ (j : B → F) (u : B → κ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B),
        (∀ v, j (a v) ≠ 0) → (∀ w, j (b w) ≠ 0) → (∀ w t, u (b w) t ≠ 0) →
        (∀ (v : InfinitePlace F) i, v (y i) ≤ R * v (j (a v))) →
        (∀ (w : FinitePlace F) i, w (R * y i) ≤ w (j (b w))) →
        (∀ w : FinitePlace F, w (R : F) = 1 → ∀ t, w (u (b w) t) = 1) →
        logHeight y ≤ infinitePlaceMult j u a b + K₁ := by
  have injectiveAlgebraMap_26 : (R : F) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  have hfin : (Function.mulSupport fun w : FinitePlace F => w (R : F)).Finite :=
    FinitePlace.hasFiniteMulSupport injectiveAlgebraMap_26
  refine ⟨∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log R + ∑ᶠ w : FinitePlace F, Real.log (w (R : F))⁻¹ +
    ∑ w ∈ hfin.toFinset, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal), ?_⟩
  intro B κ η _ _ _ y i₀ hy j u a b hjaImpl hjb hu0 hinf hfin' hunit
  have hLogLeR : ∀ w : FinitePlace F, 0 < w (R : F) := fun w => FinitePlace.pos_iff.2 injectiveAlgebraMap_26
  have hle := AevalMvPowerSeriesTheory.logHeightNeLog y i₀ hy j u a b hjaImpl hjb hu0 (fun _ => (R : ℝ))
    (fun _ => by exact_mod_cast hR) (fun v i => hinf v i) (fun w => (w (R : F))⁻¹)
    (fun w => (one_le_inv₀ (hLogLeR w)).2 (oneBound_13 w R))
    (hfin.subset fun w hw h => hw (by simp [h])) (fun w i => by
      have h := hfin' w i
      rw [map_mul] at h
      rw [inv_mul_eq_div, le_div_iff₀ (hLogLeR w), mul_comm]
      exact h)
  beta_reduce at hle
  have hc : (∑ᶠ w : FinitePlace F,
      if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      ∑ w ∈ hfin.toFinset, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ (fun w hw => by
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_mulSupport]
      intro h
      exact hw (by simp [hunit w h]))]
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs
    · exact le_rfl
    · exact Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
  linarith

def FramesImpl (P : Pair) (U : Finset P.K) : Type :=
  {t : Fin P.n → U // (∀ i, (t i : P.K) ≠ 0) ∧ P.matrixDet (fun i => (t i : P.K)) ≠ 0}

noncomputable instance (P : Pair) (U : Finset P.K) : Fintype (FramesImpl P U) := by
  classical
  unfold FramesImpl
  infer_instance

theorem valueNeZero_190 (P : Pair) {u : Fin P.n → P.K} (h : P.matrixDet u ≠ 0) (i : Fin P.n) :
    u i ≠ 0 := by
  intro hi
  apply h
  refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
  simp [hi]

end CorollariesLogCotangentCondition_19

open CorollariesLogCotangentCondition_19 in
theorem succTranscendental : CorollariesLogCotangentCondition_19 := by
  intro logHeightInProof_9 P f hn hind U R hR F _ _
  classical
  set ρ : Fin P.n → P.K := fun i => f i.succ / f 0 with hMaxSqrtEqMax
  set j₀ : Fin P.n := ⟨0, hn⟩
  have rEqZero : f 0 ≠ 0 := fun h => by
    have := hind.transcendental j₀
    rw [show ρ j₀ = 0 by simp [hMaxSqrtEqMax, h]] at this
    exact this isAlgebraic_zero
  obtain ⟨G₀, E, C₃, hE, hcoord⟩ := existsPointLogHeight P hind F
  obtain ⟨K₁, hK₁⟩ := logHeightIdentity_26 (F := F) R hR
  set hComapEqHB : FramesImpl P U → Fin P.n → P.K := fun β i => (β.1 i : P.K)
  set ε : ℝ := 1 / (2 * (E + 1)) with univErase_21
  have hε : 0 < ε := by positivity
  have isAlgebraicInProof_153 : ε * E ≤ 1 / 2 := by
    rw [univErase_21, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨G₁, hG₁⟩ := logHeightInProof_9 (finrank ℚ F) P (FramesImpl P U) hComapEqHB (fun β => β.2.1) (fun β => β.2.2) ε hε
  obtain ⟨C₁, hC₁⟩ := hG₁ (finrank ℚ F) (Set.mem_singleton _)
  set H₀ : ℝ := 2 * (K₁ + C₁ * (1 + Real.log |(discr F : ℝ)|) + ε * C₃) with logDiscr_24
  have hS := Northcott.finite_le (h := (logHeight₁ : F → ℝ)) H₀
  set hQBound_5 : MvPolynomial (Fin P.n) ℚ := ∏ a ∈ hS.toFinset, Polynomial.aeval (X j₀) (minpoly ℚ a)
  have hqv : ∀ (L : Type) [Field L] [Algebra ℚ L] (x : Fin P.n → L),
      aeval x hQBound_5 = ∏ a ∈ hS.toFinset, Polynomial.aeval (x j₀) (minpoly ℚ a) := fun L _ _ x => by
    rw [map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Polynomial.aeval_algHom_apply, aeval_X]
  have hq : aeval ρ hQBound_5 ≠ 0 := by
    rw [hqv]
    exact Finset.prod_ne_zero_iff.2 fun a _ h => hind.transcendental j₀
      ⟨minpoly ℚ a, minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := ℚ) a), h⟩
  refine ⟨G₀ ∪ G₁ ∪ Finset.univ.image f ∪ Finset.univ.image ρ ∪ U ∪ U.image (·⁻¹) ∪
    {(f 0)⁻¹, (aeval ρ hQBound_5)⁻¹}, fun z hzG hzQ hinf hallImpl => ?_⟩
  have hfA : ∀ i, f i ∈ z.A := fun i => hzG _ (by simp)
  have hMem_27 : ∀ i, ρ i ∈ z.A := fun i => hzG _ (by simp)
  have hZeroLeLogHeight_2 : (f 0)⁻¹ ∈ z.A := hzG _ (by simp)
  have hSuppLogBound : ∀ c ∈ U, c ∈ z.A := fun c hc => hzG _ (by simp [hc])
  have hMemUnion : ∀ c ∈ U, c⁻¹ ∈ z.A := fun c hc => hzG _ (by simp [hc])
  have hHmono_4 : z.val (f 0) ≠ 0 := (eqOrNeInvZeroEq z (hfA 0) hZeroLeLogHeight_2 rEqZero).1
  have hcons : (Fin.cons 1 (fun i => z.val (ρ i)) : Fin (P.n + 1) → F) =
      (z.val (f 0))⁻¹ • fun i => z.val (f i) := by
    funext i
    induction i using Fin.cases with
    | zero => simp [hHmono_4]
    | succ k =>
      simp only [Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
      show z.val (f k.succ / f 0) = (z.val (f 0))⁻¹ * z.val (f k.succ)
      rw [div_eq_mul_inv, z.algebraMapInProof_2 (hfA _) hZeroLeLogHeight_2, (eqOrNeInvZeroEq z (hfA 0) hZeroLeLogHeight_2 rEqZero).2, mul_comm]
  have hLogHeightCons : logHeight (Fin.cons 1 (fun i => z.val (ρ i)) : Fin (P.n + 1) → F) =
      logHeight fun i => z.val (f i) := by
    rw [hcons, logHeight_smul_eq_logHeight _ (inv_ne_zero hHmono_4)]
  choose ta addBoundCls using hinf
  choose tb htbImpl using hallImpl
  have hframe : ∀ u : Fin P.n → P.K, z.val (P.matrixDet u) ≠ 0 →
      (∀ i, u i ≠ 0) ∧ P.matrixDet u ≠ 0 := fun u hu => by
    have hJImpl : P.matrixDet u ≠ 0 := fun h => hu (by rw [h, z.valueEqZero_2])
    exact ⟨valueNeZero_190 P hJImpl, hJImpl⟩
  have hva : ∀ v, z.val (P.matrixDet (ta v)) ≠ 0 := fun v h => by
    have h' := (addBoundCls v).2 0
    rw [h, map_zero, mul_zero] at h'
    exact (not_le.2 ((InfinitePlace.pos_iff (w := v)).2 hHmono_4)) h'
  have hwb : ∀ w, z.val (P.matrixDet (tb w)) ≠ 0 := fun w h => by
    have h' := (htbImpl w).2.1 0
    rw [h, map_zero] at h'
    exact (not_le.2 ((FinitePlace.pos_iff (w := w)).2
      (mul_ne_zero (Nat.cast_ne_zero.2 hR.ne') hHmono_4))) h'
  let a : InfinitePlace F → FramesImpl P U := fun v => ⟨fun i => ⟨ta v i, (addBoundCls v).1 i⟩, hframe _ (hva v)⟩
  let b : FinitePlace F → FramesImpl P U := fun w => ⟨fun i => ⟨tb w i, (htbImpl w).1 i⟩, hframe _ (hwb w)⟩
  have hu0 : ∀ w t, z.val (hComapEqHB (b w) t) ≠ 0 := fun w t =>
    (eqOrNeInvZeroEq z (hSuppLogBound _ ((htbImpl w).1 t)) (hMemUnion _ ((htbImpl w).1 t)) ((hframe _ (hwb w)).1 t)).1
  have hlowImpl := hK₁ (fun i => z.val (f i)) 0 hHmono_4 (fun β => z.val (P.matrixDet (hComapEqHB β)))
    (fun β t => z.val (hComapEqHB β t)) a b hva hwb hu0 (fun v i => (addBoundCls v).2 i) (fun w i => (htbImpl w).2.1 i)
    (fun w h t => (htbImpl w).2.2 h t)
  have hupImpl := hC₁ F rfl z (fun g hg => hzG g (by simp [hg])) hzQ a b
  beta_reduce at hupImpl
  have hx := hcoord z (fun g hg => hzG g (by simp [hg])) hzQ hMem_27
  rw [hLogHeightCons] at hx
  have listHeightLog := logHeight_nonneg fun i => z.val (f i)
  have hPowBound_109 := mul_le_mul_of_nonneg_left hx hε.le
  have hLogHeightIdentity_19 : ε * E * logHeight (fun i => z.val (f i)) ≤ 1 / 2 * logHeight (fun i => z.val (f i)) :=
    mul_le_mul_of_nonneg_right isAlgebraicInProof_153 listHeightLog
  have hH : logHeight (fun i => z.val (f i)) ≤ H₀ := by
    rw [logDiscr_24]
    nlinarith
  have hmem : z.val (ρ j₀) ∈ hS.toFinset := by
    rw [Set.Finite.mem_toFinset]
    have h := LastSumUnivCastSuccTheory.logHeightCons (fun i => z.val (ρ i)) j₀
    rw [hLogHeightCons] at h
    exact h.trans hH
  have hqA := aevalIdentity_276 z hzQ ρ hMem_27 hQBound_5
  refine (eqOrNeInvZeroEq z hqA.1 (hzG _ (by simp)) hq).1 ?_
  rw [hqA.2, hqv]
  exact Finset.prod_eq_zero hmem (minpoly.aeval ℚ _)

end Corollaries.LogCotangent
