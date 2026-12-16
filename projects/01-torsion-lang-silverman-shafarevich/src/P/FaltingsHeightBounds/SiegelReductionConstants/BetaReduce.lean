module
public import P.FaltingsHeightBounds.SiegelReductionConstants.MaxCondition
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

section Helpers

variable {g : ℕ}

private def arithmeticAbelianHeights_88 (n : ℕ) (t : Fin g → ZMod n) : Fin g → ℤ := fun j => ((t j).val : ℤ)

private def zMod_22 (n : ℕ) (s : Fin g → ℤ) : Fin g → ZMod n := fun j => (s j : ZMod n)

private lemma zModEqT_3 (n : ℕ) [NeZero n] (t : Fin g → ZMod n) :
    zMod_22 n (arithmeticAbelianHeights_88 n t) = t := by
  funext j
  simp [zMod_22, arithmeticAbelianHeights_88]

private lemma expIdentity_120 (n : ℕ) (hn : 0 < n) (τ : Matrix (Fin g) (Fin g) ℂ)
    (s k : Fin g → ℤ) : expInProof_32 n τ (s + (n : ℤ) • k) = expInProof_32 n τ s := by
  funext z
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let T : (Fin g → ℂ) → ℂ := fun w =>
    exp (Real.pi * I * n * (w ⬝ᵥ τ *ᵥ w) + 2 * Real.pi * I * n * (w ⬝ᵥ z))
  change ∑' m : Fin g → ℤ, T (fun j => (m j : ℂ) + (((s + (n : ℤ) • k) j : ℤ) : ℂ) / n) =
    ∑' m : Fin g → ℤ, T (fun j => (m j : ℂ) + ((s j : ℤ) : ℂ) / n)
  rw [← (Equiv.addRight k).tsum_eq (fun m : Fin g → ℤ => T (fun j => (m j : ℂ) + (s j : ℂ) / n))]
  congr 1
  funext m
  congr 1
  funext j
  simp only [Equiv.coe_addRight, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

private lemma expIdentity_126 (n : ℕ) (hn : 0 < n) (τ : Matrix (Fin g) (Fin g) ℂ)
    (s : Fin g → ℤ) : expInProof_32 n τ (arithmeticAbelianHeights_88 n (zMod_22 n s)) = expInProof_32 n τ s := by
  have : NeZero n := ⟨hn.ne'⟩
  have h : s = arithmeticAbelianHeights_88 n (zMod_22 n s) + (n : ℤ) • fun j => s j / n := by
    funext j
    simp only [arithmeticAbelianHeights_88, zMod_22, ZMod.val_intCast, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (Int.emod_add_mul_ediv (s j) n).symm
  conv_rhs => rw [h]
  rw [expIdentity_120 n hn]

private def roundInProof_2 (a b : ℕ) (s : Fin g → ℤ) : Fin g → ℤ :=
  fun j => round ((a : ℝ) * s j / (a + b))

private lemma roundHa (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (s : Fin g → ℤ) (j : Fin g) :
    |((roundInProof_2 a b s j : ℤ) : ℝ) / a - (((s - roundInProof_2 a b s) j : ℤ) : ℝ) / b| ≤
      1 / (2 * ((a * b : ℝ) / (a + b))) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set x : ℝ := (a : ℝ) * s j / (a + b) with hx
  have hu : ((roundInProof_2 a b s j : ℤ) : ℝ) = ((round x : ℤ) : ℝ) := rfl
  have key : ((roundInProof_2 a b s j : ℤ) : ℝ) / a - (((s - roundInProof_2 a b s) j : ℤ) : ℝ) / b =
      ((a + b) / (a * b)) * (((round x : ℤ) : ℝ) - x) := by
    simp only [Pi.sub_apply, Int.cast_sub]
    rw [hu, hx]
    field_simp
    ring
  rw [key, abs_mul, abs_of_pos (by positivity), abs_sub_comm]
  calc (a + b) / (a * b) * |x - ((round x : ℤ) : ℝ)| ≤ (a + b) / (a * b) * (1 / 2) := by
        gcongr
        exact abs_sub_round x
    _ = 1 / (2 * ((a * b : ℝ) / (a + b))) := by
        field_simp

private lemma expIdentity_116 (a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u v d : Fin g → ℤ) :
    ‖expInProof_47 a b τ u v d‖ = Real.exp (-(Real.pi * ((a * b : ℝ) / (a + b)) *
      ((fun j => (d j : ℝ) + ((u j : ℝ) / a - (v j : ℝ) / b)) ⬝ᵥ τ.map Complex.im *ᵥ
        fun j => (d j : ℝ) + ((u j : ℝ) / a - (v j : ℝ) / b)))) := by
  set w : Fin g → ℝ := fun j => (d j : ℝ) + ((u j : ℝ) / a - (v j : ℝ) / b) with hw
  have hwc : (fun j => (d j : ℂ) + (u j : ℂ) / a - (v j : ℂ) / b) = fun j => ((w j : ℝ) : ℂ) := by
    funext j
    simp only [hw]
    push_cast
    ring
  have himImpl : ((fun j => ((w j : ℝ) : ℂ)) ⬝ᵥ τ *ᵥ fun j => ((w j : ℝ) : ℂ)).im =
      w ⬝ᵥ τ.map Complex.im *ᵥ w := by
    simp only [dotProduct, mulVec, Complex.im_sum, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.im_ofReal_mul, Complex.im_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.im_mul_ofReal]
  have hκ : (Real.pi : ℂ) * I * ((a * b : ℕ) : ℂ) / ((a + b : ℕ) : ℂ) =
      I * ((Real.pi * ((a * b : ℝ) / (a + b)) : ℝ) : ℂ) := by
    push_cast
    ring
  unfold expInProof_47
  dsimp only
  rw [hwc, Complex.norm_exp]
  congr 1
  rw [hκ, mul_assoc, Complex.I_mul_re, Complex.im_ofReal_mul, himImpl]

private lemma expIdentity_111 (a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℤ) :
    ‖expInProof_47 a b τ u v 0‖ = Real.exp (-(Real.pi * ((a * b : ℝ) / (a + b)) *
      ((fun j => (u j : ℝ) / a - (v j : ℝ) / b) ⬝ᵥ τ.map Complex.im *ᵥ
        fun j => (u j : ℝ) / a - (v j : ℝ) / b))) := by
  rw [expIdentity_116]
  simp only [Pi.zero_apply, Int.cast_zero, zero_add]

private lemma clsIdentity_6 {S : Type*} [Fintype S] [DecidableEq S]
    (cls : (Fin g → ℤ) → S) (c : (Fin g → ℤ) → ℂ) (hc : Summable fun d => ‖c d‖) (Φ : S → ℂ) :
    ∑' d, c d * Φ (cls d) = ∑ t, (∑' d, if cls d = t then c d else 0) * Φ t := by
  have hs : ∀ t, Summable fun d => if cls d = t then c d else 0 := fun t =>
    Summable.of_norm_bounded hc fun d => by split_ifs <;> simp
  have h1 : ∀ d, c d * Φ (cls d) = ∑ t, (if cls d = t then c d else 0) * Φ t := by
    intro d
    simp [ite_mul, Finset.sum_ite_eq]
  simp only [h1]
  rw [Summable.tsum_finsetSum fun t _ => (hs t).mul_right (Φ t)]
  exact Finset.sum_congr rfl fun t _ => Summable.tsum_mul_right (Φ t) (hs t)

private lemma univEqCls_2 {S : Type*} [Fintype S] [DecidableEq S]
    (cls : (Fin g → ℤ) → S) (c : (Fin g → ℤ) → ℂ) (t : S) (h0 : cls 0 = t)
    (hc : Summable fun d => ‖c d‖)
    (hdom : 2 * ∑' d : {d : Fin g → ℤ // d ≠ 0}, ‖c d.1‖ < ‖c 0‖) :
    ∑ t' ∈ Finset.univ.erase t, ‖∑' d, if cls d = t' then c d else 0‖ <
      ‖∑' d, if cls d = t then c d else 0‖ := by
  set R : ℝ := ∑' d, if d = 0 then (0 : ℝ) else ‖c d‖ with hR
  have hRs : Summable fun d => if d = (0 : Fin g → ℤ) then (0 : ℝ) else ‖c d‖ :=
    Summable.of_nonneg_of_le (fun d => by split_ifs <;> simp) (fun d => by split_ifs <;> simp) hc
  have hreImpl : ∀ t', Summable fun d => if cls d = t' then ‖c d‖ else 0 := fun t' =>
    Summable.of_nonneg_of_le (fun d => by split_ifs <;> simp) (fun d => by split_ifs <;> simp) hc
  have hs : ∀ t', Summable fun d => if cls d = t' then c d else 0 := fun t' =>
    Summable.of_norm_bounded hc fun d => by split_ifs <;> simp
  have hClosedBallEqClosedBallSubsetBall : ∑' d : {d : Fin g → ℤ // d ≠ 0}, ‖c d.1‖ = R := by
    refine (tsum_subtype {d : Fin g → ℤ | d ≠ 0} fun d => ‖c d‖).trans ?_
    congr 1
    funext d
    by_cases hd : d = 0 <;> simp [hd]
  have hR0Impl : 0 ≤ R := tsum_nonneg fun d => by split_ifs <;> simp
  have hA : ‖(∑' d, if cls d = t then c d else 0) - c 0‖ ≤ R := by
    rw [(hs t).tsum_eq_add_tsum_ite 0]
    simp only [h0, ↓reduceIte, add_sub_cancel_left]
    have hn : Summable fun d => ‖if d = 0 then 0 else if cls d = t then c d else 0‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun d => by split_ifs <;> simp) hRs
    refine (norm_tsum_le_tsum_norm hn).trans ?_
    exact Summable.tsum_le_tsum (fun d => by split_ifs <;> simp) hn hRs
  have hB : ∑ t' ∈ Finset.univ.erase t, ‖∑' d, if cls d = t' then c d else 0‖ ≤ R := by
    calc ∑ t' ∈ Finset.univ.erase t, ‖∑' d, if cls d = t' then c d else 0‖
        ≤ ∑ t' ∈ Finset.univ.erase t, ∑' d, (if cls d = t' then ‖c d‖ else 0) := by
          refine Finset.sum_le_sum fun t' _ => ?_
          have hn : Summable fun d => ‖if cls d = t' then c d else 0‖ :=
            Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
              (fun d => by split_ifs <;> simp) (hreImpl t')
          exact (norm_tsum_le_tsum_norm hn).trans
            (Summable.tsum_le_tsum (fun d => by split_ifs <;> simp) hn (hreImpl t'))
      _ = ∑' d, ∑ t' ∈ Finset.univ.erase t, (if cls d = t' then ‖c d‖ else 0) :=
          (Summable.tsum_finsetSum fun t' _ => hreImpl t').symm
      _ ≤ R := by
          refine Summable.tsum_le_tsum (fun d => ?_) (summable_sum fun t' _ => hreImpl t') hRs
          rw [Finset.sum_ite_eq]
          by_cases hd : d = 0
          · subst hd
            simp [h0]
          · simp only [hd, ↓reduceIte]
            split_ifs <;> simp
  have hdiag : ‖c 0‖ - R ≤ ‖∑' d, if cls d = t then c d else 0‖ := by
    have := norm_sub_norm_le (c 0) (∑' d, if cls d = t then c d else 0)
    rw [norm_sub_rev] at this
    linarith
  rw [hClosedBallEqClosedBallSubsetBall] at hdom
  linarith

private lemma expMemSubmodule_2 (hMem : MatrixSiegelCondition_42) (clsInProof_10 : MatrixSiegelCondition_73)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    (u : (Fin g → ZMod (a + b)) → Fin g → ℤ)
    (hsum : ∀ t, Summable fun d =>
      ‖expInProof_47 a b τ (u t) (arithmeticAbelianHeights_88 (a + b) t - u t) d‖)
    (hdom : ∀ t, 2 * ∑' d : {d : Fin g → ℤ // d ≠ 0},
      ‖expInProof_47 a b τ (u t) (arithmeticAbelianHeights_88 (a + b) t - u t) d.1‖ <
        ‖expInProof_47 a b τ (u t) (arithmeticAbelianHeights_88 (a + b) t - u t) 0‖)
    (t : Fin g → ZMod (a + b)) :
    expInProof_32 (a + b) τ (arithmeticAbelianHeights_88 (a + b) t) ∈ submoduleInProof_142 a b τ := by
  have hn : 0 < a + b := by omega
  have : NeZero (a + b) := ⟨hn.ne'⟩
  set M : Matrix (Fin g → ZMod (a + b)) (Fin g → ZMod (a + b)) ℂ := fun t t' =>
    ∑' d, if zMod_22 (a + b) (arithmeticAbelianHeights_88 (a + b) t + (a : ℤ) • d) = t' then
      expInProof_47 a b τ (u t) (arithmeticAbelianHeights_88 (a + b) t - u t) d else 0 with hM
  have hdetImpl : M.det ≠ 0 := by
    refine det_ne_zero_of_sum_row_lt_diag fun k => ?_
    exact univEqCls_2 (fun d => zMod_22 (a + b) (arithmeticAbelianHeights_88 (a + b) k + (a : ℤ) • d))
      (fun d => expInProof_47 a b τ (u k) (arithmeticAbelianHeights_88 (a + b) k - u k) d) k
      (by simp [zModEqT_3]) (hsum k) (hdom k)
  have hexpImpl : ∀ z, (fun t => expInProof_32 a τ (u t) z * expInProof_32 b τ (arithmeticAbelianHeights_88 (a + b) t - u t) z)
      = M *ᵥ fun t' => expInProof_32 (a + b) τ (arithmeticAbelianHeights_88 (a + b) t') z := by
    intro z
    funext t
    have hs : u t + (arithmeticAbelianHeights_88 (a + b) t - u t) = arithmeticAbelianHeights_88 (a + b) t := by abel
    rw [clsInProof_10 g a b τ ha hb hτ (u t) _ z, hs]
    have hper : ∀ d, expInProof_32 (a + b) τ (arithmeticAbelianHeights_88 (a + b) t + (a : ℤ) • d) z =
        expInProof_32 (a + b) τ (arithmeticAbelianHeights_88 (a + b)
          (zMod_22 (a + b) (arithmeticAbelianHeights_88 (a + b) t + (a : ℤ) • d))) z := fun d => by
      rw [expIdentity_126 _ hn]
    simp only [hper]
    exact clsIdentity_6 (fun d => zMod_22 (a + b) (arithmeticAbelianHeights_88 (a + b) t + (a : ℤ) • d))
      (fun d => expInProof_47 a b τ (u t) (arithmeticAbelianHeights_88 (a + b) t - u t) d) (hsum t)
      (fun t' => expInProof_32 (a + b) τ (arithmeticAbelianHeights_88 (a + b) t') z)
  have hinv : expInProof_32 (a + b) τ (arithmeticAbelianHeights_88 (a + b) t) = ∑ t', M⁻¹ t t' •
      (expInProof_32 a τ (u t') * expInProof_32 b τ (arithmeticAbelianHeights_88 (a + b) t' - u t')) := by
    funext z
    have h1 := congrArg (fun w => (M⁻¹ *ᵥ w) t) (hexpImpl z)
    simp only [mulVec_mulVec, nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdetImpl), one_mulVec] at h1
    rw [← h1]
    simp [mulVec, dotProduct, Finset.sum_apply]
  rw [hinv]
  refine Submodule.sum_mem _ fun t' _ => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨_, _, hMem g a τ ha hτ (u t'), hMem g b τ hb hτ _, rfl⟩

private lemma kLeAdd (K : ℝ) {a b : ℕ} (ha : ⌈2 * K⌉₊ + 1 ≤ a) (hb : ⌈2 * K⌉₊ + 1 ≤ b) :
    K ≤ (a * b : ℝ) / (a + b) := by
  have hN : 2 * K ≤ (⌈2 * K⌉₊ : ℝ) := Nat.le_ceil _
  have inlInr : (0 : ℝ) ≤ (⌈2 * K⌉₊ : ℝ) := Nat.cast_nonneg _
  have haR : (⌈2 * K⌉₊ : ℝ) + 1 ≤ a := by exact_mod_cast ha
  have finiteIndexInProof_16 : (⌈2 * K⌉₊ : ℝ) + 1 ≤ b := by exact_mod_cast hb
  have hpos : (0 : ℝ) < a + b := by linarith
  rw [le_div_iff₀ hpos]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a - ⌈2 * K⌉₊) (by linarith : (0 : ℝ) ≤ b),
    mul_nonneg (by linarith : (0 : ℝ) ≤ b - ⌈2 * K⌉₊) (by linarith : (0 : ℝ) ≤ a)]

end Helpers

theorem betaReduceInProof : ThetaEmbeddingBounds.ArithmeticAbelianHeightsCondition_117 := by
  intro K₀ hMem spanInProof_20 clsInProof_10 symplecticGroupInProof_20 g c hc
  have hK := symplecticGroupInProof_20 g c hc
  beta_reduce
  generalize K₀ g c = K at hK ⊢
  intro a b ha hb τ hτ hred F hF
  have ha0 : 0 < a := by omega
  have hb0Impl : 0 < b := by omega
  have hn0Impl : 0 < a + b := by omega
  have hκ : K ≤ (a * b : ℝ) / (a + b) := kLeAdd K ha hb
  have hclImpl : ∀ t : Fin g → ZMod (a + b),
      (Summable fun d => ‖expInProof_47 a b τ (roundInProof_2 a b (arithmeticAbelianHeights_88 (a + b) t))
        (arithmeticAbelianHeights_88 (a + b) t - roundInProof_2 a b (arithmeticAbelianHeights_88 (a + b) t)) d‖) ∧
      2 * ∑' d : {d : Fin g → ℤ // d ≠ 0}, ‖expInProof_47 a b τ
        (roundInProof_2 a b (arithmeticAbelianHeights_88 (a + b) t))
        (arithmeticAbelianHeights_88 (a + b) t - roundInProof_2 a b (arithmeticAbelianHeights_88 (a + b) t)) d.1‖ <
        ‖expInProof_47 a b τ (roundInProof_2 a b (arithmeticAbelianHeights_88 (a + b) t))
          (arithmeticAbelianHeights_88 (a + b) t - roundInProof_2 a b (arithmeticAbelianHeights_88 (a + b) t)) 0‖ := by
    intro t
    obtain ⟨h1, h2⟩ := hK τ hτ hred _ hκ _
      (roundHa a b ha0 hb0Impl (arithmeticAbelianHeights_88 (a + b) t))
    refine ⟨?_, ?_⟩
    · simp only [expIdentity_116]
      exact h1
    · rw [expIdentity_111]
      simp only [expIdentity_116]
      exact h2
  refine Submodule.span_le.mpr ?_ (spanInProof_20 g (a + b) τ hn0Impl hτ F hF)
  rintro _ ⟨s, rfl⟩
  rw [← expIdentity_126 (a + b) hn0Impl τ s]
  exact expMemSubmodule_2 hMem clsInProof_10 ha0 hb0Impl hτ
    (fun t => roundInProof_2 a b (arithmeticAbelianHeights_88 (a + b) t)) (fun t => (hclImpl t).1) (fun t => (hclImpl t).2)
    (zMod_22 (a + b) s)

end Arithmetic.AbelianHeights
