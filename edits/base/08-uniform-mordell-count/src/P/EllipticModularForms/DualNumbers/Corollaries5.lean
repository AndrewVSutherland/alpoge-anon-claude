module
public import P.EllipticModularForms.DualNumbers.CorollariesCondition21

@[expose] public section

namespace CorollariesImpl.SumMulLeSqrtMulSqrtMatrixGroupsTheory

open Real UpperHalfPlane Matrix
open scoped MatrixGroups

theorem summableInProof_10 : ∀ (n : ℕ) (f : Fin n → ℤ → ℂ), (∀ i, Summable fun m => ‖f i m‖) →
    Summable (fun v : Fin n → ℤ => ‖∏ i, f i (v i)‖) ∧
      ∏ i, ∑' m, f i m = ∑' v : Fin n → ℤ, ∏ i, f i (v i)
  | 0, f, _ => by
    refine ⟨Summable.of_finite, ?_⟩
    simp [tsum_fintype]
  | n + 1, f, hf => by
    obtain ⟨h1, h2⟩ := summableInProof_10 n (fun i => f i.succ) (fun i => hf i.succ)
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)
    have key : ∀ q : ℤ × (Fin n → ℤ), ∏ i, f i (e q i) = f 0 q.1 * ∏ i : Fin n, f i.succ (q.2 i) := by
      intro q
      simp [e, Fin.prod_univ_succ, Fin.consEquiv]
    refine ⟨?_, ?_⟩
    · rw [← e.summable_iff]
      have hs := summable_mul_of_summable_norm (f := fun m => ‖f 0 m‖)
        (g := fun w : Fin n → ℤ => ‖∏ i : Fin n, f i.succ (w i)‖) (by simpa using hf 0) (by simpa using h1)
      refine hs.congr fun q => ?_
      simp only [Function.comp_apply, key, norm_mul]
    · rw [Fin.prod_univ_succ, h2, tsum_mul_tsum_of_summable_norm (hf 0) h1, ← e.tsum_eq]
      exact tsum_congr fun q => (key q).symm

theorem expGt_10 (p : ℕ) [Fact p.Prime] (τ : ℍ) :
    Summable fun m : ℤ => ‖Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))‖ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set s : ℝ := (24 * p)⁻¹
  have hs : 0 < s := by positivity
  have himImpl : 0 < ((s : ℂ) * τ).im := by
    rw [Complex.im_ofReal_mul]; exact mul_pos hs τ.im_pos
  have h := summable_norm_iff.2 ((summable_jacobiTheta₂_term_iff 0 ((s : ℂ) * τ)).2 himImpl)
  refine h.congr fun m => ?_
  simp only [jacobiTheta₂_term, s]
  congr 2
  push_cast
  field_simp
  ring

noncomputable def dualNumber_7 (κ : (Fin 3 → ℤ) → ℤ) (c : Fin 3 → ZMod 48) : ℤ :=
  κ fun i => ((c i).val : ℤ)

theorem dualNumberIdentity_3 {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : ZMODIsCoprimeCondition n κ) (v : Fin 3 → ℤ) :
    dualNumber_7 κ (fun i => (v i : ZMod 48)) = κ v := by
  unfold dualNumber_7
  have h : (fun i => (((v i : ZMod 48)).val : ℤ)) = v + 24 • (fun i => -2 * (v i / 48)) := by
    funext i
    simp only [ZMod.val_intCast, Pi.add_apply, Pi.smul_apply]
    rw [Int.emod_def]
    push_cast
    ring
  rw [h, hκ.2.1]

theorem zModDualNumber {p : ℕ} [Fact p.Prime] {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : ZMODIsCoprimeCondition n κ) (τ : ℍ) (x : Fin 3 → ZMod p) :
    expInProof_4 κ τ x = ∑ c : Fin 3 → ZMod 48, (dualNumber_7 κ c : ℂ) * ∏ i, zModExp_2 (c i) τ (x i) := by
  set e : ℤ → ℂ := fun m => Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))
  set F : (Fin 3 → ZMod 48) → Fin 3 → ℤ → ℂ := fun c i m =>
    if (m : ZMod 48) = c i ∧ (m : ZMod p) = x i then e m else 0
  have hF : ∀ c i, Summable fun m => ‖F c i m‖ := by
    intro c i
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (expGt_10 p τ)
    simp only [F]
    split_ifs <;> simp [e]
  have hprodImpl : ∀ c, ∏ i, zModExp_2 (c i) τ (x i) = ∑' v : Fin 3 → ℤ, ∏ i, F c i (v i) :=
    fun c => (summableInProof_10 3 (F c) (hF c)).2
  have hsum : ∀ c, Summable fun v : Fin 3 → ℤ => (dualNumber_7 κ c : ℂ) * ∏ i, F c i (v i) :=
    fun c => ((summableInProof_10 3 (F c) (hF c)).1.of_norm).mul_left _
  simp_rw [hprodImpl, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun c _ => hsum c)]
  unfold expInProof_4
  refine tsum_congr fun v => ?_
  have hcondImpl : ∀ c : Fin 3 → ZMod 48, ∏ i, F c i (v i) =
      if (fun i => (v i : ZMod 48)) = c ∧ (fun i => (v i : ZMod p)) = x then
        Complex.exp (2 * π * Complex.I * τ * (v ⬝ᵥ v : ℤ) / (48 * p)) else 0 := by
    intro c
    simp only [F]
    rw [Finset.prod_ite_zero]
    have hiff : (∀ i ∈ Finset.univ, (v i : ZMod 48) = c i ∧ (v i : ZMod p) = x i) ↔
        (fun i => (v i : ZMod 48)) = c ∧ (fun i => (v i : ZMod p)) = x := by
      simp only [Finset.mem_univ, true_implies, funext_iff, forall_and]
    by_cases h1 : ∀ i ∈ Finset.univ, (v i : ZMod 48) = c i ∧ (v i : ZMod p) = x i
    · rw [if_pos h1, if_pos (hiff.1 h1)]
      simp only [e, Fin.prod_univ_three, dotProduct, Fin.sum_univ_three, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · rw [if_neg h1, if_neg fun h => h1 (hiff.2 h)]
  simp_rw [hcondImpl]
  by_cases hx : (fun i => (v i : ZMod p)) = x
  · simp only [hx, and_true, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [dualNumberIdentity_3 hκ]
  · simp [hx]

def conjIdentity {α : Type} [Fintype α] (f g : α → ℂ) : ℂ := ∑ x, f x * (starRingEnd ℂ) (g x)

noncomputable def corollariesInProof_162 {α : Type} [Fintype α] (f : α → ℂ) : ℝ := √(∑ x, ‖f x‖ ^ 2)

theorem conjIdentityLeMul {α : Type} [Fintype α] (f g : α → ℂ) : ‖conjIdentity f g‖ ≤ corollariesInProof_162 f * corollariesInProof_162 g := by
  unfold conjIdentity corollariesInProof_162
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_conj]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem matrixEqPow {α : Type} [Fintype α] (f : α → ℂ) : conjIdentity f f = ((corollariesInProof_162 f ^ 2 : ℝ) : ℂ) := by
  unfold conjIdentity corollariesInProof_162
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
  push_cast
  exact Finset.sum_congr rfl fun x _ => Complex.mul_conj' (f x)

theorem zModEqConjIdentity {p : ℕ} (f h : Fin 3 → ZMod p → ℂ) [NeZero p] :
    conjIdentity (fun x : Fin 3 → ZMod p => ∏ i, f i (x i)) (fun x => ∏ i, h i (x i)) =
      ∏ i, conjIdentity (f i) (h i) := by
  unfold conjIdentity
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_prod, ← Finset.prod_mul_distrib]

theorem zModEqProd_2 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (g : SL(2, ZMod p)) (f : Fin 3 → ZMod p → ℂ) (x : Fin 3 → ZMod p) :
    zMod_13 ρ g (fun y => ∏ i, f i (y i)) x = ∏ i, (ρ g *ᵥ f i) (x i) := by
  simp only [zMod_13, mulVec, dotProduct]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]

theorem zModIdentity_128 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (g : SL(2, ZMod p)) {ι : Type} (s : Finset ι) (a : ι → ℂ) (φ : ι → (Fin 3 → ZMod p) → ℂ)
    (x : Fin 3 → ZMod p) :
    zMod_13 ρ g (fun y => ∑ j ∈ s, a j * φ j y) x = ∑ j ∈ s, a j * zMod_13 ρ g (φ j) x := by
  simp only [zMod_13, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => by ring

theorem zModIdentity_28 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (φ : (Fin 3 → ZMod p) → ℂ) : zMod_13 ρ 1 φ = φ := by
  funext x
  have h : ∀ y : Fin 3 → ZMod p, ∏ i, (ρ 1) (x i) (y i) = if x = y then 1 else 0 := by
    intro y
    simp only [map_one, one_apply]
    rw [Finset.prod_ite_zero]
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [hxy]
      simpa using Function.ne_iff.mp hxy
  simp only [zMod_13, h, ite_mul, one_mul, zero_mul]
  simp

/-- The computation in `conjIdentityZMod_2` for an arbitrary finite residue type `Z` in place of `ZMod 48`, with the weights `W`
and the theta functions `θ` as parameters. `conjIdentityZMod_2` instantiates it by plain substitution. Stated at `ZMod 48` itself, the
same proof makes con-leche and con-ron exhaust their reduction budget ("fuel exhausted: whnfCore"): comparing two sums over
the 110592-element type `Fin 3 → ZMod 48` whose summands agree only up to β-reduction, they unfold the sums. -/
theorem conjIdentityZMod_2_gen {p : ℕ} [Fact p.Prime] {Z : Type} [Fintype Z] (W : (Fin 3 → Z) → ℤ) (θ : Z → ℍ → ZMod p → ℂ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g : SL(2, ZMod p)) (τ : ℍ) :
    conjIdentity (fun (x : Fin 3 → ZMod p) => ∑ c : Fin 3 → Z, (W c : ℂ) * ∏ i, (ρ g *ᵥ θ (c i) τ) (x i))
        (fun (y : Fin 3 → ZMod p) => ∑ c : Fin 3 → Z, (W c : ℂ) * ∏ i, θ (c i) τ (y i)) =
      ∑ c : Fin 3 → Z, ∑ c' : Fin 3 → Z, (W c : ℂ) * (W c' : ℂ) *
        ∏ i, conjIdentity (ρ g *ᵥ θ (c i) τ) (θ (c' i) τ) := by
  unfold conjIdentity
  simp only [map_sum, map_mul, map_intCast]
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => ?_
  have h := zModEqConjIdentity (fun i => ρ g *ᵥ θ (c i) τ) (fun i => θ (c' i) τ)
  unfold conjIdentity at h
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem conjIdentityZMod_2 {p : ℕ} [Fact p.Prime] {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : ZMODIsCoprimeCondition n κ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g : SL(2, ZMod p)) (τ : ℍ) :
    conjIdentity (zMod_13 ρ g (expInProof_4 κ τ)) (expInProof_4 κ τ) =
      ∑ c : Fin 3 → ZMod 48, ∑ c' : Fin 3 → ZMod 48, (dualNumber_7 κ c : ℂ) * (dualNumber_7 κ c' : ℂ) *
        ∏ i, conjIdentity (ρ g *ᵥ zModExp_2 (c i) τ) (zModExp_2 (c' i) τ) := by
  have hθ : expInProof_4 κ τ =
      fun y => ∑ c : Fin 3 → ZMod 48, (dualNumber_7 κ c : ℂ) * ∏ i, zModExp_2 (c i) τ (y i) :=
    funext (zModDualNumber (p := p) hκ τ)
  have hM : zMod_13 ρ g (expInProof_4 κ τ) = fun x => ∑ c : Fin 3 → ZMod 48,
      (dualNumber_7 κ c : ℂ) * ∏ i, (ρ g *ᵥ zModExp_2 (c i) τ) (x i) := by
    funext x
    have h := zModIdentity_128 ρ g Finset.univ (fun c => (dualNumber_7 κ c : ℂ))
      (fun c y => ∏ i, zModExp_2 (c i) τ (y i)) x
    rw [hθ, h]
    simp only [zModEqProd_2]
  rw [hM, hθ]
  exact conjIdentityZMod_2_gen (dualNumber_7 κ) zModExp_2 ρ g τ

theorem normEqOne_8 {p : ℕ} [Fact p.Prime] (t : ZMod p) : ‖zModStdAddChar_4 t‖ = 1 := by
  simp [zModStdAddChar_4, ZMod.stdAddChar_apply]

theorem sumEqOne_13 {p : ℕ} [Fact p.Prime] {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}
    (hρ : SubringZModCondition ρ) (g : SL(2, ZMod p)) (x : ZMod p) : ∑ y, ‖ρ g x y‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (hρ.1 g) x) x
  rw [mul_apply, one_apply_eq] at h
  have h' : ((∑ y, ‖ρ g x y‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]
    push_cast
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [conjTranspose_apply, ← starRingEnd_apply, Complex.mul_conj']
  exact_mod_cast h'

theorem conjIdentityLeSum {p : ℕ} [Fact p.Prime] {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}
    (hρ : SubringZModCondition ρ) (g : SL(2, ZMod p)) (hg : g 1 0 ≠ 0) (u u' : ZMod p → ℂ) :
    ‖conjIdentity (ρ g *ᵥ u) u'‖ * √p ≤ (∑ x, ‖u x‖) * ∑ x, ‖u' x‖ := by
  obtain ⟨C, hC⟩ := hρ.2.2.1 g hg
  have hnorm : ∀ x y, ‖ρ g x y‖ = ‖C‖ := fun x y => by rw [hC, norm_mul, normEqOne_8, mul_one]
  have hAddIdentity_11 : ‖C‖ * √p = 1 := by
    have h := sumEqOne_13 hρ g 0
    simp only [hnorm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h
    have h0 : 0 ≤ ‖C‖ * √p := by positivity
    have h1 : (‖C‖ * √p) ^ 2 = 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; linarith
    exact (pow_left_inj₀ h0 zero_le_one two_ne_zero).1 h1
  have hvImpl : ∀ x, ‖(ρ g *ᵥ u) x‖ ≤ ‖C‖ * ∑ y, ‖u y‖ := by
    intro x
    simp only [mulVec, dotProduct]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => by rw [norm_mul, hnorm]
  have hs : ‖conjIdentity (ρ g *ᵥ u) u'‖ ≤ ‖C‖ * (∑ x, ‖u x‖) * ∑ x, ‖u' x‖ := by
    unfold conjIdentity
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_conj]
    calc ∑ x, ‖(ρ g *ᵥ u) x‖ * ‖u' x‖ ≤ ∑ x, (‖C‖ * ∑ y, ‖u y‖) * ‖u' x‖ :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hvImpl x) (norm_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]
  calc ‖conjIdentity (ρ g *ᵥ u) u'‖ * √p ≤ ‖C‖ * (∑ x, ‖u x‖) * (∑ x, ‖u' x‖) * √p :=
        mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
    _ = (‖C‖ * √p) * ((∑ x, ‖u x‖) * ∑ x, ‖u' x‖) := by ring
    _ = _ := by rw [hAddIdentity_11, one_mul]

theorem powBoundInProof_179 {α : Type} [Fintype α] (u : α → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (h : (∑ x, ‖u x‖) ^ 2 ≤ K * ∑ x, ‖u x‖ ^ 2) : ∑ x, ‖u x‖ ≤ √K * corollariesInProof_162 u := by
  unfold corollariesInProof_162
  rw [← Real.sqrt_mul hK]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

theorem zModEqPow_19 {p : ℕ} [Fact p.Prime]
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : SubringZModCondition ρ) (g : SL(2, ZMod p))
    (hg : g 1 0 = 0) : ∃ C : ℂ, ‖C‖ = 1 ∧ ∀ (u : ZMod p → ℂ) (x : ZMod p),
      (ρ g *ᵥ u) x = C * zModStdAddChar_4 (g 0 0 * g 0 1 * x ^ 2) * u (g 0 0 * x) := by
  obtain ⟨C, -, hC⟩ := hρ.2.2.2 g hg
  refine ⟨C, ?_, fun u x => ?_⟩
  · have h := sumEqOne_13 hρ g 0
    simp only [hC] at h
    rw [Finset.sum_eq_single (g 0 0 * 0)] at h
    · simp only [if_true, norm_mul, normEqOne_8, mul_one] at h
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by rw [h, one_pow])
    · intro b _ hb
      rw [mul_zero] at hb
      simp [hb]
    · simp
  · simp [mulVec, dotProduct, hC, mul_assoc]

theorem conjIdentityLeSum_2 {p : ℕ} [Fact p.Prime]
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : SubringZModCondition ρ) (g : SL(2, ZMod p))
    (hg : g 1 0 = 0) (u u' : ZMod p → ℂ) :
    ‖conjIdentity (ρ g *ᵥ u) u'‖ ≤ ∑ x, ‖u (g 0 0 * x)‖ * ‖u' x‖ := by
  obtain ⟨C, hcomapImpl, hC⟩ := zModEqPow_19 hρ g hg
  unfold conjIdentity
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
  rw [norm_mul, Complex.norm_conj, hC, norm_mul, norm_mul, hcomapImpl, normEqOne_8, one_mul, one_mul]

theorem sumLeMul_9 {p : ℕ} [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) (u u' : ZMod p → ℂ) :
    ∑ x, ‖u (a * x)‖ * ‖u' x‖ ≤ corollariesInProof_162 u * corollariesInProof_162 u' := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_)
  unfold corollariesInProof_162
  congr 2
  exact Fintype.sum_bijective (a * ·) (mulLeft_bijective₀ a ha) _ _ fun x => rfl

theorem zModDistinct_5 {p : ℕ} (hp : 3 ≤ p) : (1 : SL(2, ZMod p)) ≠ -1 := by
  intro h
  have h' := congrArg (fun g : SL(2, ZMod p) => g 0 0) h
  simp only [SpecialLinearGroup.coe_one, SpecialLinearGroup.coe_neg, neg_apply, one_apply_eq] at h'
  have : Fact (2 < p) := ⟨by omega⟩
  exact ZMod.neg_one_ne_one h'.symm

end CorollariesImpl.SumMulLeSqrtMulSqrtMatrixGroupsTheory
