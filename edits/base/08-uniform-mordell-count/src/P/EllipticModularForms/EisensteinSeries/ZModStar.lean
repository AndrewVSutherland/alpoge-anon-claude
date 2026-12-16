module
public import P.EllipticModularForms.EisensteinSeries.QuadraticFormZMod2

@[expose] public section

namespace CorollariesImpl

open Matrix Real UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

namespace CorollariesCondition_23

open valuationInProof BilinMapToQuadraticMapTheory

namespace UnivGcdCondition

variable {p : ℕ} [Fact p.Prime]


noncomputable def starApply (κ : (Fin 3 → ℤ) → ℤ) (c : Fin 3 → ZMod 48) : ℂ := (κ fun i => ((c i).val : ℤ) : ℂ)

/-- `starIdentity_36` for an arbitrary finite residue type `Z` in place of `ZMod 48`, with the weights `W` and the theta functions
`θ` as parameters; `starIdentity_36` instantiates it by plain substitution. Stated at `ZMod 48`, the same proof makes con-leche and
con-ron exhaust their reduction budget ("fuel exhausted: whnfCore"), as for `SumMulLeSqrtMulSqrtMatrixGroupsTheory.conjIdentityZMod_2`. -/
theorem starIdentity_36_gen {Z : Type} [Fintype Z] (W : (Fin 3 → Z) → ℂ) (hs : ∀ c, star (W c) = W c) (θ : Z → ℍ → ZMod p → ℂ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g : SL(2, ZMod p)) (τ : ℍ) :
    star (fun x : Fin 3 → ZMod p => ∑ c, W c * ∏ i, θ (c i) τ (x i)) ⬝ᵥ
      (fun x : Fin 3 → ZMod p => ∑ c, W c * ∏ i, (ρ g *ᵥ fun x : ZMod p => θ (c i) τ x) (x i)) =
      ∑ c, ∑ c', W c * W c' *
        ∏ i, star (fun x : ZMod p => θ (c' i) τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => θ (c i) τ x) := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', hs, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => ?_
  have := zModEqStar (fun i => ρ g *ᵥ fun x : ZMod p => θ (c i) τ x)
    (fun i => fun x : ZMod p => θ (c' i) τ x)
  simp only [dotProduct, Pi.star_apply] at this
  rw [← this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_prod]
  ring

/-- The action of `ρ g` on a theta-type sum over an arbitrary finite residue type (`hW` in `starIdentity_36`). -/
theorem starIdentity_36_hW_gen {Z : Type} [Fintype Z] (W : (Fin 3 → Z) → ℂ) (θ : Z → ℍ → ZMod p → ℂ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g : SL(2, ZMod p)) (τ : ℍ) :
    zMod_13 ρ g (fun x : Fin 3 → ZMod p => ∑ c, W c * ∏ i, θ (c i) τ (x i)) = fun x => ∑ c, W c *
      ∏ i, (ρ g *ᵥ fun x : ZMod p => θ (c i) τ x) (x i) := by
    funext x
    calc _ = ∑ c, W c * zMod_13 ρ g (fun y => ∏ i, (fun x : ZMod p => θ (c i) τ x) (y i)) x := by
          simp only [zMod_13, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun y _ => by ring
      _ = _ := by simp only [zModEqProd]

theorem starIdentity_36 {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : ZMODIsCoprimeCondition n κ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g : SL(2, ZMod p)) (τ : ℍ) :
    star (expInProof_4 κ τ) ⬝ᵥ zMod_13 ρ g (expInProof_4 κ τ) =
      ∑ c, ∑ c', starApply κ c * starApply κ c' *
        ∏ i, star (fun x : ZMod p => zModExp_2 (c' i) τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => zModExp_2 (c i) τ x) := by
  have hθ : expInProof_4 κ τ = fun x : Fin 3 → ZMod p =>
      ∑ c, starApply κ c * ∏ i, zModExp_2 (c i) τ (x i) := funext (zModGtProd hκ τ)
  have hs : ∀ c, star (starApply κ c) = starApply κ c := fun c => by simp [starApply]
  rw [hθ, starIdentity_36_hW_gen (starApply κ) (zModExp_2 (p := p)) ρ g τ]
  exact starIdentity_36_gen (starApply κ) hs (zModExp_2 (p := p)) ρ g τ

/-- `rangeLeExp` for an arbitrary finite residue type `Z`, with `N` the number of triples. Its callers apply it to
functions given by lambdas; at `ZMod 48` the resulting sums over `Fin 3 → ZMod 48` agree with the goals only up to
β-reduction, and con-leche and con-ron then exhaust their reduction budget, so the callers' sum manipulations are also
stated over an arbitrary finite type (`zModGt_63_gen`, `zModGt_53_gen`, `zModLeSum_2_gen`). -/
theorem rangeLeExp_gen {Z : Type} [Fintype Z] (N : ℝ) (hN : ∑ _c : Fin 3 → Z, (1 : ℝ) = N) (w : (Fin 3 → Z) → ℝ) (hw : ∀ c, 0 ≤ w c) (hw2Impl : ∀ c, w c ^ 2 = w c)
    (m : Z → ℝ) (E : (Fin 3 → Z) → (Fin 3 → Z) → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hE : ∀ c c', w c ≠ 0 → w c' ≠ 0 → E c c' ≤ δ * ((∏ i, m (c i)) * ∏ i, m (c' i))) :
    ∑ c, ∑ c', w c * w c' * E c c' ≤ δ * N * ∑ c, w c * ∏ i, m (c i) ^ 2 := by
  set X : (Fin 3 → Z) → ℝ := fun c => ∏ i, m (c i) with hX
  have h1 : ∑ c, ∑ c', w c * w c' * E c c' ≤ δ * (∑ c, w c * X c) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c' _ => ?_
    by_cases hc : w c = 0
    · simp [hc]
    by_cases hc' : w c' = 0
    · simp [hc']
    calc w c * w c' * E c c' ≤ w c * w c' * (δ * (X c * X c')) :=
          mul_le_mul_of_nonneg_left (hE c c' hc hc') (mul_nonneg (hw c) (hw c'))
      _ = δ * (w c * X c * (w c' * X c')) := by ring
  have hle : ∀ c, w c ≤ 1 := fun c => by
    have h := hw2Impl c
    have h0 := hw c
    nlinarith
  have h2 : (∑ c, w c * X c) ^ 2 ≤ N * ∑ c, w c * X c ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun c => w c * X c)
    have e1 : ∑ c, w c * (w c * X c) = ∑ c, w c * X c :=
      Finset.sum_congr rfl fun c _ => by rw [← mul_assoc, ← sq, hw2Impl]
    have e2 : ∑ c, (w c * X c) ^ 2 = ∑ c, w c * X c ^ 2 :=
      Finset.sum_congr rfl fun c _ => by rw [mul_pow, hw2Impl]
    have e3Impl : ∑ c, w c ^ 2 ≤ N := by
      calc ∑ c, w c ^ 2 = ∑ c, w c := Finset.sum_congr rfl fun c _ => hw2Impl c
        _ ≤ ∑ _c : Fin 3 → Z, (1 : ℝ) := Finset.sum_le_sum fun c _ => hle c
        _ = N := hN
    rw [e1, e2] at hcs
    have h0 : 0 ≤ ∑ c, w c * X c ^ 2 := Finset.sum_nonneg fun c _ => mul_nonneg (hw c) (sq_nonneg _)
    nlinarith
  have e4 : ∀ c, X c ^ 2 = ∏ i, m (c i) ^ 2 := fun c => by rw [hX, Finset.prod_pow]
  calc ∑ c, ∑ c', w c * w c' * E c c' ≤ δ * (∑ c, w c * X c) ^ 2 := h1
    _ ≤ δ * (N * ∑ c, w c * X c ^ 2) := mul_le_mul_of_nonneg_left h2 hδ
    _ = δ * N * ∑ c, w c * ∏ i, m (c i) ^ 2 := by simp only [e4]; ring


theorem rangeLeExp (w : (Fin 3 → ZMod 48) → ℝ) (hw : ∀ c, 0 ≤ w c) (hw2Impl : ∀ c, w c ^ 2 = w c)
    (m : ZMod 48 → ℝ) (E : (Fin 3 → ZMod 48) → (Fin 3 → ZMod 48) → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hE : ∀ c c', w c ≠ 0 → w c' ≠ 0 → E c c' ≤ δ * ((∏ i, m (c i)) * ∏ i, m (c' i))) :
    ∑ c, ∑ c', w c * w c' * E c c' ≤ δ * 48 ^ 3 * ∑ c, w c * ∏ i, m (c i) ^ 2 :=
  rangeLeExp_gen (48 ^ 3) (by simp; norm_num) w hw hw2Impl m E hδ hE

theorem normIdentity_99 {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : ZMODIsCoprimeCondition n κ) (c : Fin 3 → ZMod 48) :
    ‖starApply κ c‖ ^ 2 = ‖starApply κ c‖ ∧ starApply κ c * starApply κ c = (‖starApply κ c‖ : ℂ) := by
  have h := hκ.1 fun i => ((c i).val : ℤ)
  set k := κ fun i => ((c i).val : ℤ) with hk
  have hk' : k = 0 ∨ k = 1 ∨ k = -1 := by
    split_ifs at h
    · have : (k - 1) * (k + 1) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.mp this with h1 | h1
      · right; left; linarith
      · right; right; linarith
    · left; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
  simp only [starApply, ← hk]
  rcases hk' with h0 | h0 | h0 <;> simp [h0]

theorem valueEqZero_840 {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : ZMODIsCoprimeCondition n κ) (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) :
    starApply κ 0 = 0 := by
  have h := hκ.1 0
  have hc : ¬ ((6 : ℤ) ∣ ∑ i, (0 : Fin 3 → ℤ) i ∧ (0 : Fin 3 → ℤ) ⬝ᵥ (0 : Fin 3 → ℤ) ≡ 2 * n [ZMOD 48]) := by
    rintro ⟨-, h2⟩
    simp only [zero_dotProduct] at h2
    rcases hn with rfl | rfl | rfl | rfl <;> revert h2 <;> decide
  rw [ite_eq_right_iff.mpr (fun h' => absurd h' hc)] at h
  have h0 : κ 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
  have h1 : (fun _ : Fin 3 => (0 : ℤ)) = 0 := rfl
  simp only [starApply, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero]
  rw [h1, h0]
  simp

theorem starLeMul_2 {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ‖star u ⬝ᵥ v‖ ≤ √(arithmeticInProof_14 u) * √(arithmeticInProof_14 v) := by
  calc ‖star u ⬝ᵥ v‖ ≤ ∑ x, ‖u x‖ * ‖v x‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
        simp [Pi.star_apply]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem prodBound_31 {a b : Fin 3 → ℝ} {δ : ℝ} (i : Fin 3) (ha : ∀ j, 0 ≤ a j) (hab : ∀ j, a j ≤ b j)
    (hi : a i ≤ δ * b i) : ∏ j, a j ≤ δ * ∏ j, b j := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ b (Finset.mem_univ i)]
  have h1 : ∏ j ∈ Finset.univ.erase i, a j ≤ ∏ j ∈ Finset.univ.erase i, b j :=
    Finset.prod_le_prod₀ (fun j _ => ha j) fun j _ => hab j
  have h2 : 0 ≤ ∏ j ∈ Finset.univ.erase i, a j := Finset.prod_nonneg fun j _ => ha j
  calc a i * ∏ j ∈ Finset.univ.erase i, a j ≤ (δ * b i) * ∏ j ∈ Finset.univ.erase i, b j :=
        mul_le_mul hi h1 h2 ((ha i).trans hi)
    _ = _ := by ring

theorem zModIdentity_353 (g : SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) :
    zMod_13 (1 : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) g φ = φ := by
  funext x
  have h : ∀ y : Fin 3 → ZMod p,
      (∏ i, (1 : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) g (x i) (y i)) = if x = y then 1 else 0 := by
    intro y
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' hxy)]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp only [zMod_13, h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- `zModLeSum_2` over an arbitrary finite residue type (see `rangeLeExp_gen`), with the bound for one pair of distinct
residues as the hypothesis `hoff`; `zModLeSum_2` proves that bound at `ZMod 48` and instantiates this. -/
theorem zModLeSum_2_gen {Z : Type} [Fintype Z] [DecidableEq Z] (N : ℝ) (hN : ∑ _c : Fin 3 → Z, (1 : ℝ) = N)
    (W : (Fin 3 → Z) → ℂ) (hW1 : ∀ c, ‖W c‖ ^ 2 = ‖W c‖) (hW2 : ∀ c, W c * W c = (‖W c‖ : ℂ))
    (hWs : ∀ c, star (W c) = W c) (th : Z → ℍ → ZMod p → ℂ) (τ : ℍ)
    (hMs : ∀ d : Z, Real.exp (-(200 * π * τ.im / p)) / 4 ≤ arithmeticInProof_14 (fun x : ZMod p => th d τ x))
    (F : (Fin 3 → ZMod p) → ℂ) (hF : F = fun x : Fin 3 → ZMod p => ∑ c, W c * ∏ i, th (c i) τ (x i))
    (hoff : ∀ d d' : Z, d ≠ d' → ‖star (fun x : ZMod p => th d' τ x) ⬝ᵥ (fun x : ZMod p => th d τ x)‖ ≤
      Real.exp (-(π * τ.im * ((p : ℝ) ^ 2 / 2) / (48 * p))) * (40 * p) ^ 2 / (Real.exp (-(200 * π * τ.im / p)) / 4) *
        (√(arithmeticInProof_14 (fun x : ZMod p => th d τ x)) * √(arithmeticInProof_14 (fun x : ZMod p => th d' τ x)))) :
    (1 - N * (Real.exp (-(π * τ.im * ((p : ℝ) ^ 2 / 2) / (48 * p))) * (40 * p) ^ 2 / (Real.exp (-(200 * π * τ.im / p)) / 4))) *
      ∑ c : Fin 3 → Z, ‖W c‖ * ∏ i, arithmeticInProof_14 (fun x : ZMod p => th (c i) τ x) ≤
    ∑ x, ‖F x‖ ^ 2 := by
  set t : Z → ZMod p → ℂ := fun d x => th d τ x with ht
  set s : Z → ℝ := fun d => arithmeticInProof_14 (t d) with hs
  set M : ℝ := Real.exp (-(200 * π * τ.im / p)) / 4 with hM
  set δ : ℝ := Real.exp (-(π * τ.im * ((p : ℝ) ^ 2 / 2) / (48 * p))) * (40 * p) ^ 2 / M with hδ
  set θ := F with hθ
  set S : ℝ := ∑ c : Fin 3 → Z, ‖W c‖ * ∏ i, s (c i) with hS
  have hs0 : ∀ d, 0 ≤ s d := fun d => Finset.sum_nonneg fun x _ => sq_nonneg _
  have hMs : ∀ d, M ≤ s d := fun d => hMs d
  have hM0Impl : 0 < M := by positivity
  have hValueNonneg : 0 ≤ δ := by positivity
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set D : (Fin 3 → Z) → (Fin 3 → Z) → ℂ := fun c c' => ∏ i, star (t (c' i)) ⬝ᵥ t (c i) with hD
  have hk1Impl : ((∑ x, ‖θ x‖ ^ 2 : ℝ) : ℂ) = ∑ c, ∑ c', W c * W c' * D c c' := by
    have := starIdentity_36_gen W hWs th (1 : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) 1 τ
    simp only [map_one, one_mulVec] at this
    rw [← this, hF]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_sum,
      Complex.ofReal_pow]
  have hdiag : ∀ d, star (t d) ⬝ᵥ t d = (s d : ℂ) := fun d => by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul', hs, arithmeticInProof_14, Complex.ofReal_sum,
      Complex.ofReal_pow]
  have hSc : ((S : ℝ) : ℂ) = ∑ c, ∑ c', W c * W c' * (if c = c' then D c c' else 0) := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hS, hD, hdiag,
      hW2 _, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod]
  have hdiff : ‖((∑ x, ‖θ x‖ ^ 2 : ℝ) : ℂ) - (S : ℂ)‖ ≤ δ * N * ∑ c, ‖W c‖ * ∏ i, √(s (c i)) ^ 2 := by
    rw [hk1Impl, hSc, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun c _ => (by
      rw [← Finset.sum_sub_distrib]
      exact norm_sum_le _ _ : _ ≤ ∑ c', ‖W c * W c' * D c c' -
        W c * W c' * (if c = c' then D c c' else 0)‖)) ?_
    have heq : ∀ c c', ‖W c * W c' * D c c' -
        W c * W c' * (if c = c' then D c c' else 0)‖ =
        ‖W c‖ * ‖W c'‖ * (if c = c' then 0 else ‖D c c'‖) := by
      intro c c'
      split_ifs <;> simp
    simp only [heq]
    refine rangeLeExp_gen N hN (fun c => ‖W c‖) (fun c => norm_nonneg _) hW1
      (fun d => √(s d)) _ hValueNonneg ?_
    intro c c' _ _
    split_ifs with hcc
    · exact mul_nonneg hValueNonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
        (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hcc
    simp only [hD, norm_prod, ← Finset.prod_mul_distrib]
    refine prodBound_31 i (fun j => norm_nonneg _) (fun j => ?_) ?_
    · exact (starLeMul_2 _ _).trans (le_of_eq (mul_comm _ _))
    · exact hoff (c i) (c' i) hi
  have hsq : ∀ c : Fin 3 → Z, ∏ i, √(s (c i)) ^ 2 = ∏ i, s (c i) := fun c =>
    Finset.prod_congr rfl fun i _ => Real.sq_sqrt (hs0 _)
  simp only [hsq] at hdiff
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hdiff
  have := (abs_le.mp hdiff).1
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun c _ => mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ => hs0 _)
  nlinarith

theorem zModLeSum_2 {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : ZMODIsCoprimeCondition n κ) (τ : ℍ) (hy : 1 ≤ τ.im) (hp : 10 ^ 4 ≤ p) :
    (1 - 48 ^ 3 * (Real.exp (-(π * τ.im * ((p : ℝ) ^ 2 / 2) / (48 * p))) * (40 * p) ^ 2 /
        (Real.exp (-(200 * π * τ.im / p)) / 4))) *
      ∑ c : Fin 3 → ZMod 48, ‖starApply κ c‖ * ∏ i, arithmeticInProof_14 (fun x : ZMod p => zModExp_2 (c i) τ x) ≤
    ∑ x, ‖expInProof_4 (p := p) κ τ x‖ ^ 2 := by
  have hoff : ∀ d d' : ZMod 48, d ≠ d' →
      ‖star (fun x : ZMod p => zModExp_2 d' τ x) ⬝ᵥ (fun x : ZMod p => zModExp_2 d τ x)‖ ≤
        Real.exp (-(π * τ.im * ((p : ℝ) ^ 2 / 2) / (48 * p))) * (40 * p) ^ 2 / (Real.exp (-(200 * π * τ.im / p)) / 4) *
          (√(arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d τ x)) * √(arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d' τ x))) := by
    intro d d' hi
    set t : ZMod 48 → ZMod p → ℂ := fun d x => zModExp_2 d τ x with ht
    set s : ZMod 48 → ℝ := fun d => arithmeticInProof_14 (t d) with hs
    set M : ℝ := Real.exp (-(200 * π * τ.im / p)) / 4 with hM
    set δ : ℝ := Real.exp (-(π * τ.im * ((p : ℝ) ^ 2 / 2) / (48 * p))) * (40 * p) ^ 2 / M with hδ
    have hs0 : ∀ d, 0 ≤ s d := fun d => Finset.sum_nonneg fun x _ => sq_nonneg _
    have hMs : ∀ d, M ≤ s d := fun d => expLeZMod d τ hy hp
    have hM0Impl : 0 < M := by positivity
    have hValueNonneg : 0 ≤ δ := by positivity
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    show ‖star (t d') ⬝ᵥ t d‖ ≤ δ * (√(s d) * √(s d'))
    have pairInProof_27 := finitePlaceBound_3 τ 1 d d' ((p : ℝ) ^ 2 / 2) (by
      intro m m' hm hm' hmm
      have hmm' : (m : ZMod p) = m' := hmm.trans (one_mul _)
      have hNeInProof : m ≠ m' := by rintro rfl; exact hi (hm.symm.trans hm')
      have hdvd : (p : ℤ) ∣ m - m' := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hmm', sub_self]
      have hle : (p : ℤ) ≤ |m - m'| := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hNeInProof)) ((dvd_abs _ _).mpr hdvd)
      have hle' : (p : ℝ) ≤ |(m : ℝ) - m'| := by exact_mod_cast hle
      have hsq : (p : ℝ) ^ 2 ≤ ((m : ℝ) - m') ^ 2 := by
        rw [← sq_abs ((m : ℝ) - m')]; exact pow_le_pow_left₀ hp0.le hle' 2
      nlinarith [sq_nonneg ((m : ℝ) + m')])
    have hG := expLeMul_4 (p := p) τ hy
    have hG0Impl : 0 ≤ expInProof_77 p τ := tsum_nonneg fun m => (Real.exp_pos _).le
    have hmm : M ≤ √(s d) * √(s d') := by
      rw [← Real.sqrt_mul (hs0 _)]
      exact Real.le_sqrt_of_sq_le (by nlinarith [hMs d, hMs d', hM0Impl])
    have h1 : ‖star (t d') ⬝ᵥ t d‖ ≤ ∑ x : ZMod p, ‖zModExp_2 d τ ((1 : ZMod p) * x)‖ * ‖zModExp_2 d' τ x‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
      simp [ht, Pi.star_apply, mul_comm]
    calc ‖star (t d') ⬝ᵥ t d‖
        ≤ Real.exp (-(π * τ.im * ((p : ℝ) ^ 2 / 2) / (48 * p))) * expInProof_77 p τ ^ 2 := h1.trans pairInProof_27
      _ ≤ Real.exp (-(π * τ.im * ((p : ℝ) ^ 2 / 2) / (48 * p))) * (40 * p) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG0Impl hG 2) (Real.exp_pos _).le
      _ = δ * M := by rw [hδ]; field_simp
      _ ≤ δ * (√(s d) * √(s d')) := mul_le_mul_of_nonneg_left hmm hValueNonneg
  exact zModLeSum_2_gen (48 ^ 3) (by simp; norm_num) (starApply κ) (fun c => (normIdentity_99 hκ c).1) (fun c => (normIdentity_99 hκ c).2)
    (fun c => by simp [starApply]) (zModExp_2 (p := p)) τ (fun d => expLeZMod d τ hy hp) (expInProof_4 (p := p) κ τ)
    (funext (zModGtProd hκ τ)) hoff

private theorem starLeSum_3 {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : SubringZModCondition ρ)
    {g : SL(2, ZMod p)} (h10Impl : g 1 0 = 0) (φ φ' : ZMod p → ℂ) :
    ‖star φ' ⬝ᵥ (ρ g *ᵥ φ)‖ ≤ ∑ x, ‖φ (g 0 0 * x)‖ * ‖φ' x‖ := by
  unfold dotProduct
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_mul, Pi.star_apply, norm_star, normIdentity_65 hρ h10Impl, mul_comm]

private theorem sumLeMul_16 {a : ZMod p} (ha : a ≠ 0) (φ φ' : ZMod p → ℂ) :
    ∑ x, ‖φ (a * x)‖ * ‖φ' x‖ ≤ √(arithmeticInProof_14 φ) * √(arithmeticInProof_14 φ') := by
  have h1 : ∑ x, ‖φ (a * x)‖ ^ 2 = arithmeticInProof_14 φ := by
    unfold arithmeticInProof_14
    exact Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ fun x => rfl
  rw [← h1]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

private theorem powBoundInProof_1644 {a : ZMod p} (ha : a ^ 2 = -1) {d d' : ZMod 48} (hd : d ≠ 0) (m m' : ℤ)
    (hm : (m : ZMod 48) = d) (zMod_286 : (m' : ZMod 48) = d') (hmm : (m : ZMod p) = a * m') :
    (p : ℝ) ≤ (m : ℝ) ^ 2 + (m' : ℝ) ^ 2 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero] at hm
    exact hd hm.symm
  have hdvd : (p : ℤ) ∣ m ^ 2 + m' ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hmm, mul_pow, ha]
    ring
  have hpos : 0 < m ^ 2 + m' ^ 2 := by
    have := pow_pos (abs_pos.mpr hm0) 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg m']
  have := Int.le_of_dvd hpos hdvd
  exact_mod_cast this

private theorem prodBound_40 {f g : Fin 3 → ℝ} (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) {δ : ℝ} (i0 : Fin 3)
    (h0 : f i0 ≤ δ * g i0) : ∏ i, f i ≤ δ * ∏ i, g i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i0),
    ← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i0)]
  calc f i0 * ∏ i ∈ Finset.univ.erase i0, f i ≤ (δ * g i0) * ∏ i ∈ Finset.univ.erase i0, g i :=
        mul_le_mul h0 (Finset.prod_le_prod₀ (fun i _ => hf i) fun i _ => hfg i)
          (Finset.prod_nonneg fun i _ => hf i) ((hf i0).trans h0)
    _ = δ * (g i0 * ∏ i ∈ Finset.univ.erase i0, g i) := by ring

/-- The sum manipulation in `zModGt_53`, over an arbitrary finite residue type (see `rangeLeExp_gen`). -/
theorem zModGt_53_gen {Z : Type} [Fintype Z] [Zero Z] (N : ℝ) (hN : ∑ _c : Fin 3 → Z, (1 : ℝ) = N)
    (W : (Fin 3 → Z) → ℂ) (hW : ∀ c, ‖W c‖ ^ 2 = ‖W c‖) (hW0 : W 0 = 0) (th : Z → ℍ → ZMod p → ℂ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (τ : ℍ) (g : SL(2, ZMod p)) (δ : ℝ) (hδ : 0 ≤ δ)
    (h1 : ∀ d d' : Z,
      ‖star (fun x : ZMod p => th d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => th d τ x)‖ ≤
        √(arithmeticInProof_14 (fun x : ZMod p => th d τ x)) * √(arithmeticInProof_14 (fun x : ZMod p => th d' τ x)))
    (h2 : ∀ d d' : Z, d ≠ 0 →
      ‖star (fun x : ZMod p => th d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => th d τ x)‖ ≤
        δ * (√(arithmeticInProof_14 (fun x : ZMod p => th d τ x)) * √(arithmeticInProof_14 (fun x : ZMod p => th d' τ x))))
    (hsq : ∀ d : Z, √(arithmeticInProof_14 (fun x : ZMod p => th d τ x)) ^ 2 = arithmeticInProof_14 (fun x : ZMod p => th d τ x)) :
    ‖∑ c, ∑ c', W c * W c' *
        ∏ i, star (fun x : ZMod p => th (c' i) τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => th (c i) τ x)‖ ≤
      N * δ * ∑ c : Fin 3 → Z, ‖W c‖ * ∏ i, arithmeticInProof_14 (fun x : ZMod p => th (c i) τ x) := by
  calc _ ≤ ∑ c : Fin 3 → Z, ∑ c' : Fin 3 → Z, ‖W c‖ * ‖W c'‖ *
        ∏ i, ‖star (fun x : ZMod p => th (c' i) τ x) ⬝ᵥ
          (ρ g *ᵥ fun x : ZMod p => th (c i) τ x)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun c' _ => ?_))
        rw [norm_mul, norm_mul, norm_prod]
    _ ≤ δ * N * ∑ c : Fin 3 → Z, ‖W c‖ *
        ∏ i, √(arithmeticInProof_14 (fun x : ZMod p => th (c i) τ x)) ^ 2 := by
      refine rangeLeExp_gen N hN _ (fun c => norm_nonneg _) hW
        (fun d => √(arithmeticInProof_14 (fun x : ZMod p => th d τ x))) _ hδ ?_
      intro c c' hc _
      have hc0 : c ≠ 0 := by
        rintro rfl
        exact hc (by rw [hW0, norm_zero])
      obtain ⟨i0, hi0Impl⟩ : ∃ i, c i ≠ 0 := by
        by_contra h
        exact hc0 (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
      rw [← Finset.prod_mul_distrib]
      exact prodBound_40 (fun i => norm_nonneg _) (fun i => h1 _ _) i0 (h2 _ _ hi0Impl)
    _ = _ := by
      simp only [hsq]
      ring



theorem zModGt_53 {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : ZMODIsCoprimeCondition n κ) (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : SubringZModCondition ρ) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hJImpl : TraceZModCondition J) (τ : ℍ) (hy : 1 ≤ τ.im) (hp : 10 ^ 4 ≤ p) {g : SL(2, ZMod p)} (hg : g ∈ zMod_21 J)
    (h10Impl : g 1 0 = 0) (h1 : g ≠ 1) (h2 : g ≠ -1) :
    ‖star (expInProof_4 κ τ) ⬝ᵥ zMod_13 ρ g (expInProof_4 κ τ)‖ ≤
      48 ^ 3 * (Real.exp (-(π * τ.im * p / (48 * p))) * (40 * p) ^ 2 / (Real.exp (-(200 * π * τ.im / p)) / 4)) *
        ∑ c : Fin 3 → ZMod 48, ‖starApply κ c‖ * ∏ i, arithmeticInProof_14 (fun x : ZMod p => zModExp_2 (c i) τ x) := by
  have ha := powIdentity_328 hJImpl hg h10Impl h1 h2
  have ha0 : g 0 0 ≠ 0 := by
    intro h
    rw [h] at ha
    have h' : (1 : ZMod p) = 0 := by linear_combination ha
    exact one_ne_zero h'
  set M := Real.exp (-(200 * π * τ.im / p)) / 4 with hM
  have hMPos : 0 < M := by positivity
  have hs : ∀ d : ZMod 48, M ≤ arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d τ x) :=
    fun d => expLeZMod d τ hy hp
  set δ := Real.exp (-(π * τ.im * p / (48 * p))) * (40 * p) ^ 2 / M with hδ
  have hValueNonneg : 0 ≤ δ := by positivity
  have hG := expLeMul_4 (p := p) τ hy
  have hG0Impl : 0 ≤ expInProof_77 p τ := tsum_nonneg fun m => (Real.exp_pos _).le
  have hfac1 : ∀ d d' : ZMod 48,
      ‖star (fun x : ZMod p => zModExp_2 d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => zModExp_2 d τ x)‖ ≤
        √(arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d τ x)) * √(arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d' τ x)) :=
    fun d d' => (starLeSum_3 hρ h10Impl _ _).trans (sumLeMul_16 ha0 _ _)
  have hfac2 : ∀ d d' : ZMod 48, d ≠ 0 →
      ‖star (fun x : ZMod p => zModExp_2 d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => zModExp_2 d τ x)‖ ≤
        δ * (√(arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d τ x)) *
          √(arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d' τ x))) := by
    intro d d' hd
    refine (starLeSum_3 hρ h10Impl _ _).trans ?_
    have pairInProof_27 := finitePlaceBound_3 τ (g 0 0) d d' (p : ℝ) (powBoundInProof_1644 ha hd)
    have hMle : M ≤ √(arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d τ x)) *
        √(arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d' τ x)) := by
      rw [← Real.sqrt_mul (hMPos.le.trans (hs d))]
      calc M = √(M * M) := (Real.sqrt_mul_self hMPos.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt (mul_le_mul (hs d) (hs d') hMPos.le (hMPos.le.trans (hs d)))
    calc _ ≤ Real.exp (-(π * τ.im * p / (48 * p))) * expInProof_77 p τ ^ 2 := pairInProof_27
      _ ≤ Real.exp (-(π * τ.im * p / (48 * p))) * (40 * p) ^ 2 := by gcongr
      _ = δ * M := by rw [hδ]; field_simp
      _ ≤ _ := by gcongr
  have hsq : ∀ d : ZMod 48, √(arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d τ x)) ^ 2 =
      arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d τ x) :=
    fun d => Real.sq_sqrt (Finset.sum_nonneg fun x _ => by positivity)
  rw [starIdentity_36 hκ ρ g τ]
  exact zModGt_53_gen (48 ^ 3) (by simp; norm_num) (starApply κ) (fun c => (normIdentity_99 hκ c).1) (valueEqZero_840 hκ hn)
    (zModExp_2 (p := p)) ρ τ g δ hValueNonneg hfac1 hfac2 hsq

noncomputable def zModStar (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (τ : ℍ) (g : SL(2, ZMod p)) : ℝ :=
  √(∑ d : ZMod 48, ∑ d' : ZMod 48,
    ‖star (fun x : ZMod p => zModExp_2 d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => zModExp_2 d τ x)‖ ^ 2 /
      (arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d τ x) * arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d' τ x)))

private theorem valueNonneg_322 {ι : Type*} [Fintype ι] (φ : ι → ℂ) : 0 ≤ arithmeticInProof_14 φ :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem powEqZMod_6 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (τ : ℍ) (g : SL(2, ZMod p)) :
    zModStar ρ τ g ^ 2 = ∑ d : ZMod 48, ∑ d' : ZMod 48,
      ‖star (fun x : ZMod p => zModExp_2 d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => zModExp_2 d τ x)‖ ^ 2 /
        (arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d τ x) * arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d' τ x)) := by
  rw [zModStar, Real.sq_sqrt]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (by positivity) (mul_nonneg (valueNonneg_322 _) (valueNonneg_322 _))

private theorem powBoundInProof_1381 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (τ : ℍ) (g : SL(2, ZMod p))
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ d d' : ZMod 48,
      ‖star (fun x : ZMod p => zModExp_2 d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => zModExp_2 d τ x)‖ ^ 2 ≤
        b * (arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d τ x) * arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d' τ x))) :
    zModStar ρ τ g ^ 2 ≤ 48 ^ 2 * b := by
  rw [powEqZMod_6]
  calc _ ≤ ∑ _d : ZMod 48, ∑ zMod_296 : ZMod 48, b :=
        Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun d' _ =>
          div_le_of_le_mul₀ (mul_nonneg (valueNonneg_322 _) (valueNonneg_322 _)) hb (h d d')
    _ = 48 ^ 2 * b := by simp [Finset.sum_const, ZMod.card]; ring

private theorem starLeZMod_2 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (τ : ℍ) (g : SL(2, ZMod p))
    (d d' : ZMod 48) (hd : 0 < arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d τ x))
    (hd' : 0 < arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d' τ x)) :
    ‖star (fun x : ZMod p => zModExp_2 d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => zModExp_2 d τ x)‖ ≤
      zModStar ρ τ g * (√(arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d τ x)) *
        √(arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d' τ x))) := by
  set F : ZMod 48 → ZMod 48 → ℝ := fun a b =>
    ‖star (fun x : ZMod p => zModExp_2 b τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => zModExp_2 a τ x)‖ ^ 2 /
      (arithmeticInProof_14 (fun x : ZMod p => zModExp_2 a τ x) * arithmeticInProof_14 (fun x : ZMod p => zModExp_2 b τ x)) with hF
  have hF0 : ∀ a b, 0 ≤ F a b := fun a b =>
    div_nonneg (by positivity) (mul_nonneg (valueNonneg_322 _) (valueNonneg_322 _))
  have htermImpl : F d d' ≤ zModStar ρ τ g ^ 2 := by
    rw [powEqZMod_6]
    calc F d d' ≤ ∑ b, F d b := Finset.single_le_sum (fun b _ => hF0 d b) (Finset.mem_univ d')
      _ ≤ ∑ a, ∑ b, F a b :=
        Finset.single_le_sum (f := fun a => ∑ b, F a b) (fun a _ => Finset.sum_nonneg fun b _ => hF0 a b)
          (Finset.mem_univ d)
  rw [hF] at htermImpl
  simp only at htermImpl
  rw [div_le_iff₀ (mul_pos hd hd')] at htermImpl
  have hε : 0 ≤ zModStar ρ τ g := Real.sqrt_nonneg _
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hd.le, Real.sq_sqrt hd'.le]
  exact htermImpl

/-- The sum manipulation in `zModGt_63`, over an arbitrary finite residue type (see `rangeLeExp_gen`). -/
theorem zModGt_63_gen {Z : Type} [Fintype Z] (N : ℝ) (hN : ∑ _c : Fin 3 → Z, (1 : ℝ) = N)
    (W : (Fin 3 → Z) → ℂ) (hW : ∀ c, ‖W c‖ ^ 2 = ‖W c‖) (th : Z → ℍ → ZMod p → ℂ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (τ : ℍ) (g : SL(2, ZMod p)) (ε : ℝ) (hε : 0 ≤ ε)
    (hpos : ∀ d : Z, 0 < arithmeticInProof_14 (fun x : ZMod p => th d τ x))
    (hb : ∀ d d' : Z, 0 < arithmeticInProof_14 (fun x : ZMod p => th d τ x) → 0 < arithmeticInProof_14 (fun x : ZMod p => th d' τ x) →
      ‖star (fun x : ZMod p => th d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => th d τ x)‖ ≤
        ε * (√(arithmeticInProof_14 (fun x : ZMod p => th d τ x)) * √(arithmeticInProof_14 (fun x : ZMod p => th d' τ x)))) :
    ‖∑ c, ∑ c', W c * W c' *
        ∏ i, star (fun x : ZMod p => th (c' i) τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => th (c i) τ x)‖ ≤
      ε ^ 3 * N * ∑ c : Fin 3 → Z, ‖W c‖ * ∏ i, arithmeticInProof_14 (fun x : ZMod p => th (c i) τ x) := by
  set E : Z → Z → ℂ := fun a b =>
    star (fun x : ZMod p => th b τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => th a τ x) with hE
  set m : Z → ℝ := fun d => √(arithmeticInProof_14 (fun x : ZMod p => th d τ x)) with hm
  have key := rangeLeExp_gen N hN (fun c => ‖W c‖) (fun c => norm_nonneg _)
    hW m
    (fun c c' => ∏ i, ‖E (c i) (c' i)‖) (pow_nonneg hε 3) (by
      intro c c' _ _
      calc ∏ i, ‖E (c i) (c' i)‖ ≤ ∏ i, (ε * (m (c i) * m (c' i))) :=
            Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
              (fun i _ => hb (c i) (c' i) (hpos _) (hpos _))
        _ = ε ^ 3 * ((∏ i, m (c i)) * ∏ i, m (c' i)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin])
  calc ‖∑ c, ∑ c', W c * W c' * ∏ i, E (c i) (c' i)‖
      ≤ ∑ c, ∑ c', ‖W c‖ * ‖W c'‖ * ∏ i, ‖E (c i) (c' i)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => (norm_sum_le _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun c' _ => ?_)))
        rw [norm_mul, norm_mul, norm_prod]
    _ ≤ ε ^ 3 * N * ∑ c, ‖W c‖ * ∏ i, m (c i) ^ 2 := key
    _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hm]
        exact Real.sq_sqrt (hpos _).le


theorem zModGt_63 {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : ZMODIsCoprimeCondition n κ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (τ : ℍ) (hy : 1 ≤ τ.im) (hp : 10 ^ 4 ≤ p) (g : SL(2, ZMod p)) :
    ‖star (expInProof_4 κ τ) ⬝ᵥ zMod_13 ρ g (expInProof_4 κ τ)‖ ≤
      zModStar ρ τ g ^ 3 * 48 ^ 3 *
        ∑ c : Fin 3 → ZMod 48, ‖starApply κ c‖ * ∏ i, arithmeticInProof_14 (fun x : ZMod p => zModExp_2 (c i) τ x) := by
  have hpos : ∀ d : ZMod 48, 0 < arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d τ x) := fun d =>
    lt_of_lt_of_le (by positivity) (expLeZMod d τ hy hp)
  have hε : 0 ≤ zModStar ρ τ g := Real.sqrt_nonneg _
  rw [starIdentity_36 hκ ρ g τ]
  exact zModGt_63_gen (48 ^ 3) (by simp; norm_num) (starApply κ) (fun c => (normIdentity_99 hκ c).1) (zModExp_2 (p := p)) ρ τ g
    (zModStar ρ τ g) hε hpos (fun d d' => starLeZMod_2 ρ τ g d d')

theorem powBoundInProof_829 (hU : PrimeZModCondition_8) (hp : corollariesInProof_4 ≤ p)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : SubringZModCondition ρ) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    {g : SL(2, ZMod p)} (h10Impl : g 1 0 ≠ 0) :
    zModStar ρ τ g ^ 2 ≤ 48 ^ 2 * (10 ^ 4 * (1 + √(p / τ.im)) ^ 2 / p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine powBoundInProof_1381 ρ τ g (by positivity) fun d d' => ?_
  have h1 := (hU p d τ hp hτ).1
  have h2 := (hU p d' τ hp hτ).1
  have hElim := starLeSum_2 hρ h10Impl (fun x : ZMod p => zModExp_2 d τ x) (fun x : ZMod p => zModExp_2 d' τ x)
  set a := ∑ x : ZMod p, ‖zModExp_2 d τ x‖
  set b := ∑ x : ZMod p, ‖zModExp_2 d' τ x‖
  set u := 1 + √(p / τ.im)
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsq : ‖star (fun x : ZMod p => zModExp_2 d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => zModExp_2 d τ x)‖ ^ 2 ≤
      a ^ 2 * b ^ 2 / p := by
    calc _ ≤ (a * b / √p) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hElim 2
      _ = a ^ 2 * b ^ 2 / p := by rw [div_pow, Real.sq_sqrt hp0.le]; ring
  have hs1 : a ^ 2 ≤ 100 * u * arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d τ x) := h1
  have hs2Impl : b ^ 2 ≤ 100 * u * arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d' τ x) := h2
  have hu : 0 ≤ u := by positivity
  calc _ ≤ a ^ 2 * b ^ 2 / p := hsq
    _ ≤ (100 * u * arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d τ x)) *
          (100 * u * arithmeticInProof_14 (fun x : ZMod p => zModExp_2 d' τ x)) / p := by
        gcongr
        · exact mul_nonneg (by positivity) (valueNonneg_322 _)
    _ = _ := by ring

theorem powLeLog_22 (hW : PrimeZModCondition_10) (hU : PrimeZModCondition_8) (hp : corollariesInProof_4 ≤ p)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : SubringZModCondition ρ) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    (hy' : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)) (g : SL(2, ZMod p)) :
    zModStar ρ τ g ^ 2 ≤ 48 ^ 2 * ((2 * (p : ℝ) ^ 2 / (p : ℝ) ^ 9 +
      ((elimInrDep_7 p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊).filter
          fun v => g.1 *ᵥ v ∈ elimInrDep_7 p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊).card) / p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine powBoundInProof_1381 ρ τ g (by positivity) fun d d' => ?_
  have h := starLeZMod hW hU hp hρ hτ hy' d d' g
  rw [div_mul_eq_mul_div, le_div_iff₀ hp0]
  linarith


end UnivGcdCondition

end CorollariesCondition_23

end CorollariesImpl
