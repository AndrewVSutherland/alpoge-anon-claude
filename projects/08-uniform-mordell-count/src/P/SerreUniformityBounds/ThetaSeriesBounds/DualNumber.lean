module
public import P.SerreUniformityBounds.ThetaSeriesBounds.QuadraticFormZMod
public import P.SerreUniformityBounds.ThetaSeriesBounds.Corollaries2
public import P.SerreUniformityBounds.ThetaSeriesBounds.CorollariesCondition

@[expose] public section

namespace Corollaries.SumMulLeSqrtMulSqrtMatrixGroupsTheory

open Real UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem normLePow_38 (φ : ZMod p → ℂ) (s t : ZMod p) : ‖starRingEndInProof_2 φ s t‖ ≤ corollariesInProof_162 φ ^ 2 := by
  unfold starRingEndInProof_2
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ x, ‖φ (x + s) * (starRingEnd ℂ) (φ x) * zModStdAddChar_4 (-(2 * x + s) * t)‖ =
      ‖φ (x + s)‖ * ‖φ x‖ := by
    intro x
    rw [norm_mul, norm_mul, Complex.norm_conj, normEqOne_8, mul_one]
  simp only [h1]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_)
  have hs : ∑ x : ZMod p, ‖φ (x + s)‖ ^ 2 = ∑ x, ‖φ x‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight s) _ _ fun x => rfl
  rw [hs, corollariesInProof_162, sq]

theorem conjIdentity_14 (hW : PrimeZModCondition_10) (hU : PrimeZModCondition_8)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : SubringZModCondition ρ) (hp : corollariesInProof_4 ≤ p)
    {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) (hy : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)) (g : SL(2, ZMod p))
    (c c' : ZMod 48) :
    ‖conjIdentity (ρ g *ᵥ zModExp_2 (p := p) c τ) (zModExp_2 (p := p) c' τ)‖ ^ 2 ≤
      ((univFilter_34 τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) / p *
        (corollariesInProof_162 (zModExp_2 (p := p) c τ) ^ 2 * corollariesInProof_162 (zModExp_2 (p := p) c' τ) ^ 2) := by
  classical
  set u := zModExp_2 (p := p) c τ with hu
  set u' := zModExp_2 (p := p) c' τ with hu'
  have hPBound : 5 ≤ p := mBound hp
  have hA : ∀ φ : ZMod p → ℂ, (∑ x, ‖φ x‖ ^ 2) = corollariesInProof_162 φ ^ 2 := fun φ =>
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)).symm
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hTotalDegreeLeG := hW p ρ hPBound hρ g u u'
  have heq : conjIdentity (ρ g *ᵥ u) u' = star u' ⬝ᵥ (ρ g *ᵥ u) := by
    unfold conjIdentity dotProduct
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.star_apply, Complex.star_def, mul_comm]
  have hA0Impl : 0 ≤ corollariesInProof_162 u ^ 2 := by positivity
  have hLtOfLtOfLeDistinct : 0 ≤ corollariesInProof_162 u' ^ 2 := by positivity
  have hIntegrableGtMul_2 : 0 ≤ corollariesInProof_162 u ^ 2 * corollariesInProof_162 u' ^ 2 := mul_nonneg hA0Impl hLtOfLtOfLeDistinct
  have hq : (0 : ℝ) < (p : ℝ) ^ 9 := by positivity
  have finsuppSingle_53 : corollariesInProof_162 u ^ 2 * corollariesInProof_162 u' ^ 2 * (1 / (p : ℝ) ^ 9) ≤
      corollariesInProof_162 u ^ 2 * corollariesInProof_162 u' ^ 2 * (2 / (p : ℝ) ^ 9) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) hq.le) hIntegrableGtMul_2
  have hMulEqValuation : (0 : ℝ) ≤ 2 / (p : ℝ) ^ 9 := by positivity
  have htermImpl : ∀ v : Fin 2 → ZMod p,
      ‖starRingEndInProof_2 u (v 1) (v 0)‖ * ‖starRingEndInProof_2 u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ ≤
        corollariesInProof_162 u ^ 2 * corollariesInProof_162 u' ^ 2 *
          ((if CoeffCondition_16 p τ.im v ∧ CoeffCondition_16 p τ.im (g.1 *ᵥ v) then 1 else 0) + 2 / (p : ℝ) ^ 9) := by
    intro v
    have hb1 := (hU p c τ hp hτ).2 hy (v 1) (v 0)
    have hb2 := (hU p c' τ hp hτ).2 hy ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)
    rw [hA u] at hb1
    rw [hA u'] at hb2
    have w1Impl := normLePow_38 u (v 1) (v 0)
    have w2Impl := normLePow_38 u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)
    have n1 := norm_nonneg (starRingEndInProof_2 u (v 1) (v 0))
    have n2Impl := norm_nonneg (starRingEndInProof_2 u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0))
    by_cases h : CoeffCondition_16 p τ.im v ∧ CoeffCondition_16 p τ.im (g.1 *ᵥ v)
    · rw [if_pos h]
      calc _ ≤ corollariesInProof_162 u ^ 2 * corollariesInProof_162 u' ^ 2 := mul_le_mul w1Impl w2Impl n2Impl hA0Impl
        _ ≤ _ := le_mul_of_one_le_right hIntegrableGtMul_2 (by linarith)
    · rw [if_neg h, zero_add]
      rcases not_and_or.1 h with h1 | h1
      · have hIfPosIdentity : ‖starRingEndInProof_2 u (v 1) (v 0)‖ ≤ corollariesInProof_162 u ^ 2 / (p : ℝ) ^ 9 := hb1.resolve_right h1
        calc _ ≤ corollariesInProof_162 u ^ 2 / (p : ℝ) ^ 9 * corollariesInProof_162 u' ^ 2 := mul_le_mul hIfPosIdentity w2Impl n2Impl (by positivity)
          _ = corollariesInProof_162 u ^ 2 * corollariesInProof_162 u' ^ 2 * (1 / (p : ℝ) ^ 9) := by ring
          _ ≤ _ := finsuppSingle_53
      · have hb2' : ‖starRingEndInProof_2 u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ ≤ corollariesInProof_162 u' ^ 2 / (p : ℝ) ^ 9 :=
          hb2.resolve_right h1
        calc _ ≤ corollariesInProof_162 u ^ 2 * (corollariesInProof_162 u' ^ 2 / (p : ℝ) ^ 9) := mul_le_mul w1Impl hb2' n2Impl hA0Impl
          _ = corollariesInProof_162 u ^ 2 * corollariesInProof_162 u' ^ 2 * (1 / (p : ℝ) ^ 9) := by ring
          _ ≤ _ := finsuppSingle_53
  have hsum : ∑ v : Fin 2 → ZMod p,
      ‖starRingEndInProof_2 u (v 1) (v 0)‖ * ‖starRingEndInProof_2 u' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖ ≤
        corollariesInProof_162 u ^ 2 * corollariesInProof_162 u' ^ 2 * ((univFilter_34 τ.im g : ℝ) + 2 / (p : ℝ) ^ 7) := by
    refine (Finset.sum_le_sum fun v _ => htermImpl v).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    congr 2
    · rw [univFilter_34, Finset.card_filter]
      push_cast
      rfl
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      field_simp
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, heq]
  calc ‖star u' ⬝ᵥ (ρ g *ᵥ u)‖ ^ 2 * p = p * ‖star u' ⬝ᵥ (ρ g *ᵥ u)‖ ^ 2 := by ring
    _ ≤ _ := hTotalDegreeLeG.trans hsum
    _ = _ := by ring

theorem conjIdentity_9 (hU : PrimeZModCondition_8) {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}
    (hρ : SubringZModCondition ρ) (hp : corollariesInProof_4 ≤ p) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    (g : SL(2, ZMod p)) (hg : g 1 0 ≠ 0) (c c' : ZMod 48) :
    ‖conjIdentity (ρ g *ᵥ zModExp_2 (p := p) c τ) (zModExp_2 (p := p) c' τ)‖ ≤
      100 * (1 + √(p / τ.im)) / √p * (corollariesInProof_162 (zModExp_2 (p := p) c τ) * corollariesInProof_162 (zModExp_2 (p := p) c' τ)) := by
  set K : ℝ := 100 * (1 + √(p / τ.im)) with hLogIdentity_4
  have hK : 0 ≤ K := by positivity
  have h1 := powBoundInProof_179 (zModExp_2 (p := p) c τ) K hK ((hU p c τ hp hτ).1)
  have h2 := powBoundInProof_179 (zModExp_2 (p := p) c' τ) K hK ((hU p c' τ hp hτ).1)
  have h3 := conjIdentityLeSum hρ g hg (zModExp_2 (p := p) c τ) (zModExp_2 (p := p) c' τ)
  have hp0 : 0 < √(p : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
  have hl2Impl : 0 ≤ corollariesInProof_162 (zModExp_2 (p := p) c' τ) := Real.sqrt_nonneg _
  have hs1 : 0 ≤ ∑ x, ‖zModExp_2 (p := p) c' τ x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h4 : (∑ x, ‖zModExp_2 (p := p) c τ x‖) * ∑ x, ‖zModExp_2 (p := p) c' τ x‖ ≤
      K * (corollariesInProof_162 (zModExp_2 (p := p) c τ) * corollariesInProof_162 (zModExp_2 (p := p) c' τ)) := by
    calc _ ≤ (√K * corollariesInProof_162 (zModExp_2 (p := p) c τ)) * (√K * corollariesInProof_162 (zModExp_2 (p := p) c' τ)) :=
          mul_le_mul h1 h2 hs1 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (√K * √K) * (corollariesInProof_162 (zModExp_2 (p := p) c τ) * corollariesInProof_162 (zModExp_2 (p := p) c' τ)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hK]
  rw [div_mul_eq_mul_div, le_div_iff₀ hp0]
  linarith


theorem dualNumberIdentity_4 {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : ZMODIsCoprimeCondition n κ) (c : Fin 3 → ZMod 48) :
    dualNumber_7 κ c ^ 2 = 0 ∨ dualNumber_7 κ c ^ 2 = 1 := by
  unfold dualNumber_7
  rw [hκ.1]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem dualNumberPowEqZeroIff {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : ZMODIsCoprimeCondition n κ) (c : Fin 3 → ZMod 48) :
    |(dualNumber_7 κ c : ℝ)| = (dualNumber_7 κ c : ℝ) ^ 2 := by
  rcases dualNumberIdentity_4 hκ c with h | h
  · have h0 : dualNumber_7 κ c = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    simp [h0]
  · have h1 : (dualNumber_7 κ c : ℝ) ^ 2 = 1 := by exact_mod_cast h
    rw [h1]
    have : |(dualNumber_7 κ c : ℝ)| ^ 2 = 1 := by rw [sq_abs, h1]
    nlinarith [abs_nonneg (dualNumber_7 κ c : ℝ)]

theorem dualNumberEqZero_2 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : ZMODIsCoprimeCondition n κ) : dualNumber_7 κ 0 = 0 := by
  have h := hκ.1 (fun _ => 0)
  have hNeInProof : ¬ ((6 : ℤ) ∣ ∑ i, (fun _ : Fin 3 => (0 : ℤ)) i ∧
      (fun _ : Fin 3 => (0 : ℤ)) ⬝ᵥ (fun _ => 0) ≡ 2 * n [ZMOD 48]) := by
    rintro ⟨-, h2⟩
    simp only [dotProduct, mul_zero, Finset.sum_const_zero] at h2
    rcases hn with rfl | rfl | rfl | rfl <;> revert h2 <;> decide
  rw [if_neg hNeInProof] at h
  have h0 : κ (fun _ => 0) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
  unfold dualNumber_7
  simpa using h0

theorem dualNumberNeZero {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : ZMODIsCoprimeCondition n κ) : ∃ c, dualNumber_7 κ c ≠ 0 := by
  have key : ∀ v : Fin 3 → ℤ, (6 : ℤ) ∣ ∑ i, v i → v ⬝ᵥ v ≡ 2 * n [ZMOD 48] →
      ∃ c, dualNumber_7 κ c ≠ 0 := by
    intro v h1 h2
    refine ⟨fun i => (v i : ZMod 48), ?_⟩
    rw [dualNumberIdentity_3 hκ]
    intro h0
    have h := hκ.1 v
    rw [if_pos ⟨h1, h2⟩, h0] at h
    norm_num at h
  rcases hn with rfl | rfl | rfl | rfl
  · exact key ![1, -1, 0] (by decide) (by decide)
  · exact key ![3, 2, 1] (by decide) (by decide)
  · exact key ![-4, 3, 1] (by decide) (by decide)
  · exact key ![-5, 3, 2] (by decide) (by decide)

theorem normBoundInProof_24 {z : Fin 3 → ℂ} {m x x' : Fin 3 → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, 0 ≤ x' i) (h : ∀ i, ‖z i‖ ≤ m i * (x i * x' i)) :
    ‖∏ i, z i‖ ≤ (∏ i, m i) * ((∏ i, x i) * ∏ i, x' i) := by
  rw [norm_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => h i

theorem conjIdentityEqZMod (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (φ ψ : (Fin 3 → ZMod p) → ℂ) :
    conjIdentity (zMod_28 ρ J φ) ψ = ∑ g ∈ zMod_21 J, conjIdentity (zMod_13 ρ g φ) ψ := by
  unfold conjIdentity zMod_28
  simp only [Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- `conjIdentityZMod` for an arbitrary finite residue type `Z` in place of `ZMod 48` (see `conjIdentityZMod_2_gen`), with the weights `W`, the
theta functions `θ` and the theta series `F` as parameters. `conjIdentityZMod` instantiates it by plain substitution. -/
theorem conjIdentityZMod_gen {Z : Type} [Fintype Z] (W : (Fin 3 → Z) → ℤ) (θ : Z → ℍ → ZMod p → ℂ) (F : (Fin 3 → ZMod p) → ℂ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g : SL(2, ZMod p)) (τ : ℍ) (M : ℝ)
    (hF : F = fun (y : Fin 3 → ZMod p) => ∑ c : Fin 3 → Z, (W c : ℂ) * ∏ i, θ (c i) τ (y i))
    (hGF : zMod_13 ρ g F = fun (x : Fin 3 → ZMod p) => ∑ c : Fin 3 → Z, (W c : ℂ) * ∏ i, (ρ g *ᵥ θ (c i) τ) (x i))
    (hM : ∀ c c' : Fin 3 → Z, W c ≠ 0 → W c' ≠ 0 →
      ‖∏ i, conjIdentity (ρ g *ᵥ θ (c i) τ) (θ (c' i) τ)‖ ≤
        M * ((∏ i, corollariesInProof_162 (θ (c i) τ)) * ∏ i, corollariesInProof_162 (θ (c' i) τ))) :
    ‖conjIdentity (zMod_13 ρ g F) F‖ ≤ M * (∑ c, |(W c : ℝ)| * ∏ i, corollariesInProof_162 (θ (c i) τ)) ^ 2 := by
  rw [hGF, hF, conjIdentityZMod_2_gen W θ ρ g τ, sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c' _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast]
  by_cases h0 : W c = 0
  · simp [h0]
  by_cases h0Impl : W c' = 0
  · simp [h0Impl]
  calc |(W c : ℝ)| * |(W c' : ℝ)| *
        ‖∏ i, conjIdentity (ρ g *ᵥ θ (c i) τ) (θ (c' i) τ)‖ ≤
      |(W c : ℝ)| * |(W c' : ℝ)| *
        (M * ((∏ i, corollariesInProof_162 (θ (c i) τ)) * ∏ i, corollariesInProof_162 (θ (c' i) τ))) :=
        mul_le_mul_of_nonneg_left (hM c c' h0 h0Impl) (by positivity)
    _ = _ := by ring

/-- The action of `ρ g` on the theta series, as in `conjIdentityZMod_2`. -/
theorem conjIdentityZMod_hGF {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : ZMODIsCoprimeCondition n κ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g : SL(2, ZMod p)) (τ : ℍ) :
    zMod_13 ρ g (expInProof_4 κ τ) = fun x => ∑ c : Fin 3 → ZMod 48,
      (dualNumber_7 κ c : ℂ) * ∏ i, (ρ g *ᵥ zModExp_2 (c i) τ) (x i) := by
  funext x
  have h := zModIdentity_128 ρ g Finset.univ (fun c => (dualNumber_7 κ c : ℂ))
    (fun c y => ∏ i, zModExp_2 (c i) τ (y i)) x
  rw [funext (zModDualNumber (p := p) hκ τ), h]
  simp only [zModEqProd_2]

theorem conjIdentityZMod {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : ZMODIsCoprimeCondition n κ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g : SL(2, ZMod p)) (τ : ℍ) (M : ℝ)
    (hM : ∀ c c' : Fin 3 → ZMod 48, dualNumber_7 κ c ≠ 0 → dualNumber_7 κ c' ≠ 0 →
      ‖∏ i, conjIdentity (ρ g *ᵥ zModExp_2 (c i) τ) (zModExp_2 (c' i) τ)‖ ≤
        M * ((∏ i, corollariesInProof_162 (zModExp_2 (p := p) (c i) τ)) * ∏ i, corollariesInProof_162 (zModExp_2 (p := p) (c' i) τ))) :
    ‖conjIdentity (zMod_13 ρ g (expInProof_4 κ τ)) (expInProof_4 κ τ)‖ ≤
      M * (∑ c, |(dualNumber_7 κ c : ℝ)| * ∏ i, corollariesInProof_162 (zModExp_2 (p := p) (c i) τ)) ^ 2 :=
  conjIdentityZMod_gen (dualNumber_7 κ) (zModExp_2 (p := p)) (expInProof_4 κ τ) ρ g τ M (funext (zModDualNumber hκ τ)) (conjIdentityZMod_hGF hκ ρ g τ) hM
/-- `dualNumber_17` for an arbitrary finite residue type `Z` in place of `ZMod 48`, with the weights `W`, the theta functions `θ`
and the theta series `F` as parameters, and the hypothesis on `θ` that the proof uses. `dualNumber_17` instantiates it by plain
substitution. Stated at `ZMod 48`, the same proof makes con-leche and con-ron exhaust their reduction budget ("fuel
exhausted: whnfCore"), as for `conjIdentityZMod_2`. -/
theorem dualNumber_17_gen {Z : Type} [Fintype Z] [DecidableEq Z] (W : (Fin 3 → Z) → ℤ) (θ : Z → ℍ → ZMod p → ℂ)
    (F : (Fin 3 → ZMod p) → ℂ) (τ : ℍ) (hF : F = fun y => ∑ c : Fin 3 → Z, (W c : ℂ) * ∏ i, θ (c i) τ (y i))
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (hθ : ∀ c c' : Z, c ≠ c' →
        ‖∑ x : ZMod p, θ c τ x * (starRingEnd ℂ) (θ c' τ x)‖ ≤
          (p : ℝ)⁻¹ * √(∑ x : ZMod p, ‖θ c τ x‖ ^ 2) * √(∑ x : ZMod p, ‖θ c' τ x‖ ^ 2)) :
    (∑ c, (W c : ℝ) ^ 2 * (∏ i, corollariesInProof_162 (θ (c i) τ)) ^ 2) -
        (p : ℝ)⁻¹ * (∑ c, |(W c : ℝ)| * ∏ i, corollariesInProof_162 (θ (c i) τ)) ^ 2 ≤
      corollariesInProof_162 F ^ 2 := by
  set IsOpenIsConnectedCondition : (Fin 3 → Z) → ℝ := fun c => ∏ i, corollariesInProof_162 (θ (c i) τ)
  set T : (Fin 3 → Z) → (Fin 3 → Z) → ℂ := fun c c' =>
    (W c : ℂ) * (W c' : ℂ) * ∏ i, conjIdentity (θ (c i) τ) (θ (c' i) τ)
  have hexpImpl : conjIdentity F F = ∑ c, ∑ c', T c c' := by
    have h := conjIdentityZMod_2_gen W θ ρ 1 τ
    simp only [map_one, one_mulVec] at h
    rw [hF, h]
  have hdiag : ∀ c, T c c = (((W c : ℝ) ^ 2 * IsOpenIsConnectedCondition c ^ 2 : ℝ) : ℂ) := by
    intro c
    simp only [T, IsOpenIsConnectedCondition, matrixEqPow]
    push_cast
    rw [Finset.prod_pow]
    ring
  have hoff : ∀ c c', c' ≠ c → ‖T c c'‖ ≤ (p : ℝ)⁻¹ * (|(W c : ℝ)| * IsOpenIsConnectedCondition c * (|(W c' : ℝ)| * IsOpenIsConnectedCondition c')) := by
    intro c c' hNeInProof
    obtain ⟨i0, hi0Impl⟩ : ∃ i0, c i0 ≠ c' i0 := by
      by_contra h
      push_neg at h
      exact hNeInProof (funext h).symm
    have hb : ∀ i, ‖conjIdentity (θ (c i) τ) (θ (c' i) τ)‖ ≤
        (if i = i0 then (p : ℝ)⁻¹ else 1) *
          (corollariesInProof_162 (θ (c i) τ) * corollariesInProof_162 (θ (c' i) τ)) := by
      intro i
      split_ifs with hi
      · subst hi
        have := hθ (c i) (c' i) hi0Impl
        unfold conjIdentity corollariesInProof_162
        calc _ ≤ _ := this
          _ = _ := by ring
      · rw [one_mul]; exact conjIdentityLeMul _ _
    have hprodImpl := normBoundInProof_24 (fun i => by split_ifs <;> positivity)
      (fun i => Real.sqrt_nonneg _) (fun i => Real.sqrt_nonneg _) hb
    rw [Finset.prod_ite_eq' Finset.univ i0 (fun _ => (p : ℝ)⁻¹)] at hprodImpl
    simp only [Finset.mem_univ, if_true] at hprodImpl
    simp only [T, norm_mul, Complex.norm_intCast, IsOpenIsConnectedCondition]
    calc |(W c : ℝ)| * |(W c' : ℝ)| *
          ‖∏ i, conjIdentity (θ (c i) τ) (θ (c' i) τ)‖ ≤
        |(W c : ℝ)| * |(W c' : ℝ)| * ((p : ℝ)⁻¹ *
          ((∏ i, corollariesInProof_162 (θ (c i) τ)) * ∏ i, corollariesInProof_162 (θ (c' i) τ))) :=
          mul_le_mul_of_nonneg_left hprodImpl (by positivity)
      _ = _ := by ring
  set R : (Fin 3 → Z) → (Fin 3 → Z) → ℂ := fun c c' => if c' = c then 0 else T c c'
  have hsplit : ∑ c, ∑ c', T c c' = ∑ c, T c c + ∑ c, ∑ c', R c c' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have : ∀ c', T c c' = (if c' = c then T c c else 0) + R c c' := by
      intro c'
      simp only [R]
      split_ifs with h
      · subst h; ring
      · ring
    rw [Finset.sum_congr rfl fun c' _ => this c', Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hR : ‖∑ c, ∑ c', R c c'‖ ≤ (p : ℝ)⁻¹ * (∑ c, |(W c : ℝ)| * IsOpenIsConnectedCondition c) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c' _ => ?_
    simp only [R]
    split_ifs with h
    · have : 0 ≤ IsOpenIsConnectedCondition c := Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
      have : 0 ≤ IsOpenIsConnectedCondition c' := Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
      rw [norm_zero]
      positivity
    · exact hoff c c' h
  have hreImpl : corollariesInProof_162 (F) ^ 2 = (conjIdentity (F) (F)).re := by
    rw [matrixEqPow, Complex.ofReal_re]
  have hd : (∑ c, T c c).re = ∑ c, (W c : ℝ) ^ 2 * IsOpenIsConnectedCondition c ^ 2 := by
    simp only [hdiag]
    rw [← Complex.ofReal_sum, Complex.ofReal_re]
  rw [hreImpl, hexpImpl, hsplit, Complex.add_re, hd]
  have h2 := Complex.abs_re_le_norm (∑ c, ∑ c', R c c')
  have h3 := neg_abs_le (∑ c, ∑ c', R c c').re
  simp only [IsOpenIsConnectedCondition] at hR ⊢
  linarith

theorem dualNumber_17 (hG : PrimeModularGroupCondition) (hp : corollariesInProof_4 ≤ p) {n : ℕ}
    {κ : (Fin 3 → ℤ) → ℤ} (hκ : ZMODIsCoprimeCondition n κ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) (hy : log p ^ 20 ≤ τ.im) :
    (∑ c, (dualNumber_7 κ c : ℝ) ^ 2 * (∏ i, corollariesInProof_162 (zModExp_2 (p := p) (c i) τ)) ^ 2) -
        (p : ℝ)⁻¹ * (∑ c, |(dualNumber_7 κ c : ℝ)| * ∏ i, corollariesInProof_162 (zModExp_2 (p := p) (c i) τ)) ^ 2 ≤
      corollariesInProof_162 (expInProof_4 (p := p) κ τ) ^ 2 :=
  dualNumber_17_gen (dualNumber_7 κ) (zModExp_2 (p := p)) (expInProof_4 (p := p) κ τ) τ (funext (zModDualNumber hκ τ)) ρ ((hG p τ hp hτ hy).2)

end Corollaries.SumMulLeSqrtMulSqrtMatrixGroupsTheory
