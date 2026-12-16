module
public import P.SerreUniformityBounds.WeilRepresentationForms.CorollariesCondition
public import P.SerreUniformityBounds.WeilRepresentationForms.VAddLeFinrank
public import P.SerreUniformityBounds.WeilRepresentationForms.AlgebraicClosureLeAlgebraMap
public import P.SerreUniformityBounds.WeilRepresentationForms.FlatLeCard

@[expose] public section

namespace Corollaries
namespace CorollariesCondition_90
open IsDedekindDomain NumberField WeierstrassCurve Module Matrix
open scoped Classical

private def dimInProof_4 {p : ℕ} (x y : Fin 2 → ZMod p) : ZMod p := x 0 * y 1 - x 1 * y 0

private theorem zModNatCastZmodSurjectiveEq {p : ℕ} [Fact p.Prime] (f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (k : ZMod p) (x : Fin 2 → ZMod p) : f (k • x) = k • f x := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective k
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

private theorem xEqDim_2 {p : ℕ} [Fact p.Prime] {a b : Fin 2 → ZMod p} (h : dimInProof_4 a b ≠ 0)
    (x : Fin 2 → ZMod p) :
    x = (dimInProof_4 x b / dimInProof_4 a b) • a + (dimInProof_4 a x / dimInProof_4 a b) • b := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
  fin_cases i <;> simp [dimInProof_4] <;> ring

private theorem yIdentity_93 {p : ℕ} [Fact p.Prime] {a y : Fin 2 → ZMod p} (ha : a ≠ 0)
    (h : dimInProof_4 a y = 0) : ∃ μ : ZMod p, y = μ • a := by
  unfold dimInProof_4 at h
  by_cases h0 : a 0 = 0
  · have h1 : a 1 ≠ 0 := by
      intro h1; apply ha; funext i; fin_cases i <;> simp [h0, h1]
    refine ⟨y 1 / a 1, ?_⟩
    funext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, h0, mul_zero]
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h1
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ h1]
  · refine ⟨y 0 / a 0, ?_⟩
    funext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ h0]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h0]; linear_combination h

private theorem detIdentity_80 {p : ℕ} (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (htrImpl : J.trace = 0) (x : Fin 2 → ZMod p) : (x ᵥ* J) ᵥ* J = (-J.det) • x := by
  rw [Matrix.trace_fin_two] at htrImpl
  funext i; fin_cases i
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    linear_combination (x 1 * J 1 0 + x 0 * J 0 0) * htrImpl
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    linear_combination (x 0 * J 0 1 + x 1 * J 1 1) * htrImpl

private theorem dimNeZero {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hJImpl : TraceZModCondition J) {x : Fin 2 → ZMod p} (hx : x ≠ 0) : dimInProof_4 x (x ᵥ* J) ≠ 0 := by
  intro h
  obtain ⟨μ, hμ⟩ := yIdentity_93 hx h
  have h2 := detIdentity_80 J hJImpl.1 x
  rw [hμ, Matrix.smul_vecMul, hμ, smul_smul] at h2
  have h3 : (μ * μ + J.det) • x = 0 := by
    rw [add_smul, h2]; simp
  rcases smul_eq_zero.mp h3 with h4 | h4
  · exact hJImpl.2 μ (by linear_combination h4)
  · exact hx h4

private theorem dimIdentity_35 {p : ℕ} (x y : Fin 2 → ZMod p) (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    dimInProof_4 (x ᵥ* M) (y ᵥ* M) = dimInProof_4 x y * M.det := by
  simp [dimInProof_4, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring

private theorem dimDistinct_4 {p : ℕ} [Fact p.Prime] (h : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (hinj : Function.Injective h) : ∃ δ : ZMod p, δ ≠ 0 ∧ ∀ x y, dimInProof_4 (h x) (h y) = δ * dimInProof_4 x y := by
  set e₀ : Fin 2 → ZMod p := ![1, 0]
  set e₁ : Fin 2 → ZMod p := ![0, 1]
  have hx : ∀ x : Fin 2 → ZMod p, h x = x 0 • h e₀ + x 1 • h e₁ := by
    intro x
    have : x = x 0 • e₀ + x 1 • e₁ := by funext i; fin_cases i <;> simp [e₀, e₁]
    conv_lhs => rw [this]
    rw [map_add, zModNatCastZmodSurjectiveEq, zModNatCastZmodSurjectiveEq]
  refine ⟨dimInProof_4 (h e₀) (h e₁), ?_, ?_⟩
  · intro h0
    have hNeInProof : h e₀ ≠ 0 := by
      intro h1
      have := hinj (h1.trans (map_zero h).symm)
      have := congrFun this 0
      simp [e₀] at this
    obtain ⟨μ, hμ⟩ := yIdentity_93 hNeInProof h0
    rw [← zModNatCastZmodSurjectiveEq] at hμ
    have := congrFun (hinj hμ) 1
    simp [e₀, e₁] at this
  · intro x y
    rw [hx x, hx y]
    simp only [dimInProof_4, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private theorem tIdentity_28 {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hJImpl : TraceZModCondition J) (f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p)) (s : ℤˣ)
    (loopInProof : ∀ a, f (a ᵥ* J) = (s : ℤ) • (f a ᵥ* J)) (S : AddSubgroup (Fin 2 → ZMod p)) (hS : S ≠ ⊤)
    (hfSImpl : ∀ a ∈ S, f a ∈ S) (hpmImpl : ∀ a, f a - a ∈ S ∨ f a + a ∈ S) (t : ZMod p)
    (ht : ∀ a b, dimInProof_4 (f a) (f b) = t * dimInProof_4 a b) : t = 1 ∨ t = -1 := by
  have hsmImpl : ∀ (k : ZMod p) (a : Fin 2 → ZMod p), a ∈ S → k • a ∈ S := by
    intro k a ha
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective k
    rw [Nat.cast_smul_eq_nsmul]; exact S.nsmul_mem ha n
  have htop : ∀ a b, a ∈ S → b ∈ S → dimInProof_4 a b = 0 := by
    intro a b ha hb
    by_contra h
    apply hS
    rw [eq_top_iff]
    intro x _
    rw [xEqDim_2 h x]
    exact S.add_mem (hsmImpl _ _ ha) (hsmImpl _ _ hb)
  obtain ⟨c, hc, μ, hμ, hkill⟩ : ∃ c : Fin 2 → ZMod p, c ≠ 0 ∧ ∃ μ : ZMod p, f c = μ • c ∧
      ∀ k : ZMod p, k • (c ᵥ* J) ∈ S → k = 0 := by
    by_cases hS0 : ∃ c ∈ S, c ≠ 0
    · obtain ⟨c, hcSImpl, hc⟩ := hS0
      obtain ⟨μ, hμ⟩ := yIdentity_93 hc (htop c (f c) hcSImpl (hfSImpl c hcSImpl))
      refine ⟨c, hc, μ, hμ, fun k hk => ?_⟩
      by_contra hk0Impl
      have : c ᵥ* J ∈ S := by
        have := hsmImpl k⁻¹ _ hk
        rwa [smul_smul, inv_mul_cancel₀ hk0Impl, one_smul] at this
      exact dimNeZero hJImpl hc (htop c _ hcSImpl this)
    · push Not at hS0
      have hc : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := by
        intro h; have := congrFun h 0; simp at this
      have hd : (![1, 0] : Fin 2 → ZMod p) ᵥ* J ≠ 0 := by
        intro h; apply dimNeZero hJImpl hc; rw [h]; simp [dimInProof_4]
      refine ⟨![1, 0], hc, ?_⟩
      rcases hpmImpl ![1, 0] with h | h
      · refine ⟨1, ?_, ?_⟩
        · have := hS0 _ h; rw [one_smul]; exact sub_eq_zero.mp this
        · intro k hk; have := hS0 _ hk; exact (smul_eq_zero.mp this).resolve_right hd
      · refine ⟨-1, ?_, ?_⟩
        · have := hS0 _ h; rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left this
        · intro k hk; have := hS0 _ hk; exact (smul_eq_zero.mp this).resolve_right hd
  set d := c ᵥ* J with hd
  set σ : ZMod p := ((s : ℤ) : ZMod p) * μ
  have hfd : f d = σ • d := by
    rw [hd, loopInProof, hμ, Matrix.smul_vecMul, ← Int.cast_smul_eq_zsmul (ZMod p), smul_smul]
  have hσ : σ = 1 ∨ σ = -1 := by
    rcases hpmImpl d with h | h
    · left
      have : (σ - 1) • d ∈ S := by rwa [sub_smul, one_smul, ← hfd]
      exact sub_eq_zero.mp (hkill _ this)
    · right
      have : (σ + 1) • d ∈ S := by rwa [add_smul, one_smul, ← hfd]
      exact eq_neg_of_add_eq_zero_left (hkill _ this)
  have hcd := dimNeZero hJImpl hc
  have htμ : t = μ * σ := by
    have := ht c d
    rw [hμ, hfd] at this
    unfold dimInProof_4 at this hcd
    simp only [Pi.smul_apply, smul_eq_mul] at this
    apply mul_right_cancel₀ hcd
    linear_combination -this
  have hs2Impl : ((s : ℤ) : ZMod p) * ((s : ℤ) : ZMod p) = 1 := by
    rcases Int.units_eq_one_or s with h | h <;> simp [h]
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> simp [h]
  have coeffFinsupp_4 : μ * μ = 1 := by
    have : σ * σ = (((s : ℤ) : ZMod p) * ((s : ℤ) : ZMod p)) * (μ * μ) := by simp only [σ]; ring
    rw [hs2Impl, one_mul, hσ2] at this; exact this.symm
  have : t = (s : ℤ) := by
    rw [htμ]; simp only [σ]; linear_combination ((s : ℤ) : ZMod p) * coeffFinsupp_4
  rcases Int.units_eq_one_or s with h | h <;> simp [h] at this <;> simp [this]


private theorem dimIdentity_22 {p : ℕ} (t : ZMod p) (x y : Fin 2 → ZMod p)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    dimInProof_4 (![x 0, t * x 1] ᵥ* M) (![y 0, t * y 1] ᵥ* M) = t * dimInProof_4 x y * M.det := by
  simp [dimInProof_4, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring

private theorem exists_liftImpl {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]
    (e₁ : (Fin 2 → ZMod p) →+ G) (h₁ : Function.Injective e₁)
    (h₁' : ∀ T : G, p • T = 0 → T ∈ e₁.range) (e₂ : (Fin 2 → ZMod p) →+ G) (φ : G →+ G) :
    ∃ f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p), ∀ a, e₁ (f a) = φ (e₂ a) := by
  have hmem : ∀ a, ∃ b, e₁ b = φ (e₂ a) := by
    intro a
    apply h₁'
    have : p • a = 0 := by funext i; simp
    rw [← map_nsmul, ← map_nsmul, this, map_zero, map_zero]
  choose g hg using hmem
  refine ⟨{ toFun := g, map_zero' := h₁ ?_, map_add' := fun a b => h₁ ?_ }, hg⟩
  · rw [hg, map_zero, map_zero, map_zero]
  · rw [hg, map_add e₂, map_add φ, map_add e₁, hg, hg]

private theorem existsEqOneOrSelfOfDvdDvdOfModEqZero (p : ℕ) (hp : p.Prime) (memComplSingletonIff : 20 ≤ p) :
    ∃ n s k, CorollariesCondition_3 p n s k := by
  have h2 : p % 2 = 1 := by
    by_contra h
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  unfold CorollariesCondition_3
  have h8Impl : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have h3Impl : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h3Impl with h3Impl | h3Impl
  · rcases h8Impl with h8Impl | h8Impl | h8Impl | h8Impl
    · exact ⟨7, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨13, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨19, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨1, 17, 10, by omega, by omega, by omega⟩
  · rcases h8Impl with h8Impl | h8Impl | h8Impl | h8Impl
    · exact ⟨7, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨13, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨19, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨1, 1, 2, by omega, by omega, by omega⟩

section Loop

variable {K : Type} [Field K] (v : AbsoluteValue K ℝ) (addCasesSym : WeierstrassCurve K)

private theorem maxMinEqOne (h : CorollariesCondition_8 v addCasesSym) : maxMin v addCasesSym 0 = 1 := by
  have : √(v addCasesSym.b₈) ≤ 1 := Real.sqrt_le_one.mpr h.2.2.2.1.le
  simp [maxMin, this]

private theorem maxMinBound_5 (h : CorollariesCondition_8 v addCasesSym) (P : addCasesSym.toAffine.Point) :
    √(v addCasesSym.b₈) ≤ maxMin v addCasesSym P ∧ maxMin v addCasesSym P ≤ 1 ∧ 0 < maxMin v addCasesSym P := by
  have h8Impl : 0 < v addCasesSym.b₈ := (v.pos_iff).mpr h.2.2.2.2
  have hs : √(v addCasesSym.b₈) ≤ 1 := Real.sqrt_le_one.mpr h.2.2.2.1.le
  refine ⟨le_max_right _ _, max_le (min_le_right _ _) hs, ?_⟩
  exact (Real.sqrt_pos.mpr h8Impl).trans_le (le_max_right _ _)

variable (hL : AbsoluteValueWeierstrassCurve) (hvImpl : IsNonarchimedean v) (h : CorollariesCondition_8 v addCasesSym)
include hL hvImpl h

private theorem maxMinIdentity_5 (P Q : addCasesSym.toAffine.Point) (hQ : maxMin v addCasesSym Q = 1) :
    maxMin v addCasesSym (P + Q) = maxMin v addCasesSym P := by
  obtain ⟨hs, hs1, hs0⟩ := maxMinBound_5 v addCasesSym h P
  have hPowEqMatrix := hL K v addCasesSym hvImpl h P Q _ 1 rfl hQ.symm
  have h8Impl : v addCasesSym.b₈ / (maxMin v addCasesSym P * 1) ≤ maxMin v addCasesSym P * 1 := by
    rw [mul_one, div_le_iff₀ hs0]
    have := mul_le_mul hs hs (Real.sqrt_nonneg _) hs0.le
    rwa [Real.mul_self_sqrt (v.nonneg _)] at this
  rw [min_eq_left hs1, max_eq_right hs1, div_one, max_eq_left h8Impl, mul_one] at hPowEqMatrix
  have hm : maxMin v addCasesSym (P + Q) ∈
      ({maxMin v addCasesSym (P + Q), maxMin v addCasesSym (P - Q)} : Multiset ℝ) := by simp
  rw [hPowEqMatrix] at hm
  simpa using hm

private theorem affinePointEq (Q : addCasesSym.toAffine.Point) :
    maxMin v addCasesSym (-Q) = maxMin v addCasesSym Q := by
  obtain ⟨hs, hs1, hs0⟩ := maxMinBound_5 v addCasesSym h Q
  have hPowEqMatrix := hL K v addCasesSym hvImpl h 0 Q 1 _ (maxMinEqOne v addCasesSym h).symm rfl
  have h8Impl : v addCasesSym.b₈ / (1 * maxMin v addCasesSym Q) ≤ 1 * maxMin v addCasesSym Q := by
    rw [one_mul, div_le_iff₀ hs0]
    have := mul_le_mul hs hs (Real.sqrt_nonneg _) hs0.le
    rwa [Real.mul_self_sqrt (v.nonneg _)] at this
  rw [min_eq_right hs1, max_eq_left hs1, div_one, max_eq_left h8Impl, one_mul] at hPowEqMatrix
  have hm : maxMin v addCasesSym (0 - Q) ∈
      ({maxMin v addCasesSym (0 + Q), maxMin v addCasesSym (0 - Q)} : Multiset ℝ) := by simp
  rw [hPowEqMatrix] at hm
  simpa using hm

private theorem maxMinEqMax_2 (P Q : addCasesSym.toAffine.Point) (hPQ : maxMin v addCasesSym P = maxMin v addCasesSym Q) :
    maxMin v addCasesSym (P + Q) = 1 ∨ maxMin v addCasesSym (P - Q) = 1 := by
  obtain ⟨-, -, hs0⟩ := maxMinBound_5 v addCasesSym h P
  have hPowEqMatrix := hL K v addCasesSym hvImpl h P Q _ _ rfl rfl
  rw [← hPQ, min_self, max_self, div_self hs0.ne'] at hPowEqMatrix
  have hm : (1 : ℝ) ∈ ({1, max (maxMin v addCasesSym P * maxMin v addCasesSym P)
      (v addCasesSym.b₈ / (maxMin v addCasesSym P * maxMin v addCasesSym P))} : Multiset ℝ) := by simp
  rw [← hPowEqMatrix] at hm
  simp at hm
  rcases hm with hm | hm
  · exact Or.inl hm.symm
  · exact Or.inr hm.symm

end Loop

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem xRepIdentity (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : AlgebraMapCarrier W) :
    (pointsAlgebraicClosure W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero =>
    rw [show (Affine.Point.zero : AlgebraMapCarrier W) = 0 from rfl, map_zero]
    simp
  | some h => simp [pointsAlgebraicClosure, WeierstrassCurve.Affine.Point.map_some]

end CorollariesCondition_90

open IsDedekindDomain NumberField WeierstrassCurve Module Matrix
open scoped Classical

open CorollariesCondition_90 in
theorem primeCastNeZero : CorollariesCondition_90 := by
  intro hL hVC hTB schemeInProof_20 argumentInProof_28 finrankInProof_25 hMod F _ _ W p w hΔ hp hPBound_4 hd hN hw
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hVAddEqBy : 0 < vAdd w (p : F) := by
    have h1 : w.valuation F (p : F) ≠ 0 := by simpa using hp0
    have h2 := hw
    rw [← WithZero.exp_log h1, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h2
    unfold vAdd; omega
  have hp1 : (0 : ℤ) ≤ (p : ℤ) ^ 2 - 1 := by nlinarith [hp.one_lt]
  by_cases hj : 0 ≤ vAdd w (jInv W)
  · nlinarith
  push Not at hj
  obtain ⟨v, hvImpl, hFInProof_2, isDedekindDomainHeightOneSpectrum_8⟩ := ToNontriviallyNormedFieldZpowMulTheory_2.subLeVAdd w p hp hw
  set N : ℝ := (Ideal.absNorm w.asIdeal : ℝ) with hXIdentity_2
  have hN1 : 1 < N := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm w
    rw [hXIdentity_2]; exact_mod_cast this
  have hj0 : jInv W ≠ 0 := by
    intro h; rw [h] at hj; simp [vAdd] at hj
  have hvj : v (algebraMap F _ (jInv W)) = N ^ (-vAdd w (jInv W)) := hFInProof_2 _ hj0
  have hvp : v (p : AlgebraicClosure F) = N ^ (-vAdd w (p : F)) := by
    rw [← hFInProof_2 _ hp0, map_natCast (algebraMap F (AlgebraicClosure F))]
  have hAlgebraMapEqOneLtZpow : 1 < v (algebraMap F _ (jInv W)) := by rw [hvj]; exact one_lt_zpow₀ hN1 (by omega)
  by_contra hcon
  push Not at hcon
  obtain ⟨submoduleInProof_24, primrecGtUnpair, r, hValueNonneg_26, hu2, elimNode, hMvPolynomialDistinct_5, e, he⟩ := ExistsVariableChangeOfJEqNodeTheory_2.flatLeCard hVC v hvImpl W hΔ hAlgebraMapEqOneLtZpow
  have hoff : ∃ T : AlgebraMapCarrier submoduleInProof_24, p • T = 0 ∧
      maxMin v (submoduleInProof_24.baseChange (AlgebraicClosure F)) T ≠ 1 := by
    by_contra hallImpl
    push Not at hallImpl
    have h := AddXSelfOfYNeDenDuplicationEqZeroTheory_2.algebraicClosureLeAlgebraMap hTB v hvImpl submoduleInProof_24 hValueNonneg_26 elimNode p (by omega) hallImpl
    have hValuationEqWithZero : v (algebraMap F (AlgebraicClosure F) submoduleInProof_24.Δ) = N ^ (vAdd w (jInv W)) := by
      rw [eq_inv_of_mul_eq_one_left hMvPolynomialDistinct_5, hvj, _root_.zpow_neg, inv_inv]
    rw [hvp, hValuationEqWithZero, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul,
      zpow_le_zpow_iff_right₀ hN1] at h
    have e1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have e2 : ((p ^ 2 - 1 : ℕ) : ℤ) = (p : ℤ) ^ 2 - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)]; simp
    push_cast [Nat.cast_mul, e1, e2] at h
    have hpos : (0 : ℤ) < (p : ℤ) - 1 := by have := hp.one_lt; omega
    nlinarith
  obtain ⟨powerSeries, hPowerSeries_14, hT0Impl⟩ := hoff
  set addCasesSym := submoduleInProof_24.baseChange (AlgebraicClosure F) with maximalIdealValuation_2
  have hx : ∀ X : AlgebraMapCarrier W, X ≠ 0 → (e.symm X).xRep 0 =
      (X.xRep 0 - algebraMap F _ r) / algebraMap F _ primrecGtUnpair := by
    intro X hX
    have h := he (e.symm X) (by simpa using hX)
    rw [e.apply_symm_apply] at h
    have hu : algebraMap F (AlgebraicClosure F) primrecGtUnpair ≠ 0 := by simpa using hu2
    rw [h]; field_simp; ring
  have hinv : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, (∀ y, v (σ y) = v y) →
      ∀ P, maxMin v addCasesSym (e.symm (pointsAlgebraicClosure W σ P)) = maxMin v addCasesSym (e.symm P) := by
    intro σ hσ P
    by_cases hP : P = 0
    · rw [hP, map_zero]
    have hCardIdentity_12 : pointsAlgebraicClosure W σ P ≠ 0 := by
      intro h
      apply hP
      cases P with
      | zero => rfl
      | some hP' => simp [pointsAlgebraicClosure, WeierstrassCurve.Affine.Point.map_some] at h
    have aevalInProof_84 : (e.symm (pointsAlgebraicClosure W σ P)).xRep 0 = σ ((e.symm P).xRep 0) := by
      rw [hx _ hCardIdentity_12, hx _ hP, xRepIdentity, map_div₀, map_sub, σ.commutes, σ.commutes]
    unfold maxMin
    rw [aevalInProof_84, hσ]
  obtain ⟨matrixInProof_52, J, isIntegralAdjoin_72, hJImpl, hcomm⟩ := hN
  obtain ⟨n, s, k, placeInProof_30⟩ := existsEqOneOrSelfOfDvdDvdOfModEqZero p hp hPBound_4
  obtain ⟨κ, hκ⟩ := argumentInProof_28 n placeInProof_30.1
  obtain ⟨ρ, hρ⟩ := finrankInProof_25 p (by omega)
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  let ι : AlgebraicClosure F →+* ℂ := (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure F)).toRingHom
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have hrel := congrArg (fun x => ι (algebraMap F (AlgebraicClosure F) x)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
    rw [h, sub_self, mul_eq_zero] at hrel
    rcases hrel with h' | h'
    · norm_num at h'
    · exact hΔ (by simpa using h')
  obtain ⟨τ, μ, -, hmodImpl, -⟩ := hMod _ _ hc
  obtain ⟨eg, pairIdentity, ζ, hbg, -, hζ, hact⟩ := schemeInProof_20 F W p n s k κ ρ ι τ μ hΔ (by omega) placeInProof_30 hκ hρ hmodImpl
  have rpowLeRpowOfExponentLe : ζ ^ p = 1 := by
    apply ι.injective
    rw [map_pow, hζ, ← AddChar.map_nsmul_eq_pow, map_one ι]
    simp
  have : NeZero p := ⟨hp.ne_zero⟩
  have hζ1 : ζ ≠ 1 := by
    intro h
    have h' := hζ
    rw [h, map_one, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at h'
    exact one_ne_zero (ZMod.injective_stdAddChar h').symm
  have hpm1 : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, (∀ y, v (σ y) = v y) →
      σ ζ = ζ ∨ σ ζ * ζ = 1 := by
    intro σ hσ
    obtain ⟨t, g, hDim, hg, -⟩ := hact σ
    obtain ⟨f, hf⟩ := exists_liftImpl matrixInProof_52 isIntegralAdjoin_72.1 isIntegralAdjoin_72.2 matrixInProof_52 (pointsAlgebraicClosure W σ)
    obtain ⟨h, hh⟩ := exists_liftImpl eg hbg.1 hbg.2 matrixInProof_52 (AddMonoidHom.id _)
    have hInjectiveIdentity_52 : Function.Injective h := fun a b hab => isIntegralAdjoin_72.1 (by
      have h1 := hh a; have h2 := hh b; simp only [AddMonoidHom.id_apply] at h1 h2
      rw [← h1, ← h2, hab])
    obtain ⟨δ, hδ, hInlIdentity_4⟩ := dimDistinct_4 h hInjectiveIdentity_52
    have hhf : ∀ a, h (f a) = ![h a 0, t * h a 1] ᵥ* g.1 := by
      intro a
      apply hbg.1
      have h1 := hh (f a); have h2 := hh a; simp only [AddMonoidHom.id_apply] at h1 h2
      rw [h1, hf, ← h2, hg]
    have ht : ∀ a b, dimInProof_4 (f a) (f b) = t * dimInProof_4 a b := by
      intro a b
      have h1 := hInlIdentity_4 (f a) (f b)
      rw [hhf, hhf, dimIdentity_22, hInlIdentity_4 a b, Matrix.SpecialLinearGroup.det_coe, mul_one] at h1
      apply mul_left_cancel₀ hδ
      linear_combination -h1
    obtain ⟨sg, hsg⟩ := hcomm σ
    have loopInProof : ∀ a, f (a ᵥ* J) = (sg : ℤ) • (f a ᵥ* J) := by
      intro a
      apply isIntegralAdjoin_72.1
      rw [hf, map_zsmul]
      exact hsg a (f a) (hf a).symm
    let S : AddSubgroup (Fin 2 → ZMod p) :=
      { carrier := {a | maxMin v addCasesSym (e.symm (matrixInProof_52 a)) = 1}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq, map_add] at *
          rw [maxMinIdentity_5 v addCasesSym hL hvImpl elimNode _ _ hb, ha]
        zero_mem' := by simp [maxMinEqOne v addCasesSym elimNode]
        neg_mem' := fun {a} ha => by
          simp only [Set.mem_ofPred_eq, map_neg] at *
          rw [affinePointEq v addCasesSym hL hvImpl elimNode, ha] }
    have hmemS : ∀ a, a ∈ S ↔ maxMin v addCasesSym (e.symm (matrixInProof_52 a)) = 1 := fun a => Iff.rfl
    have hS : S ≠ ⊤ := by
      obtain ⟨a, ha⟩ := isIntegralAdjoin_72.2 (e powerSeries) (by rw [← map_nsmul, hPowerSeries_14, map_zero])
      intro htop
      have : a ∈ S := htop ▸ AddSubgroup.mem_top a
      rw [hmemS, ha, e.symm_apply_apply] at this
      exact hT0Impl this
    have hfSImpl : ∀ a ∈ S, f a ∈ S := by
      intro a ha
      rw [hmemS] at ha ⊢
      rw [hf, hinv σ hσ, ha]
    have hpmImpl : ∀ a, f a - a ∈ S ∨ f a + a ∈ S := by
      intro a
      have heq : maxMin v addCasesSym (e.symm (matrixInProof_52 (f a))) = maxMin v addCasesSym (e.symm (matrixInProof_52 a)) := by
        rw [hf, hinv σ hσ]
      rcases maxMinEqMax_2 v addCasesSym hL hvImpl elimNode _ _ heq with h1 | h1
      · right; rw [hmemS, map_add, map_add]; exact h1
      · left; rw [hmemS, map_sub, map_sub]; exact h1
    rcases tIdentity_28 hJImpl f sg loopInProof S hS hfSImpl hpmImpl t ht with rfl | rfl
    · left; rw [hDim, ZMod.val_one, pow_one]
    · right
      rw [hDim, ← pow_succ]
      have hdvd : p ∣ (-1 : ZMod p).val + 1 := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast [ZMod.natCast_val, ZMod.cast_id', id]
        ring
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, pow_mul, rpowLeRpowOfExponentLe, one_pow]
  have h1 := isDedekindDomainHeightOneSpectrum_8 ζ rpowLeRpowOfExponentLe hζ1 hpm1
  have h2 := ToNontriviallyNormedFieldZpowMulTheory_2.vAddLeFinrank w p hp
  omega

end Corollaries
