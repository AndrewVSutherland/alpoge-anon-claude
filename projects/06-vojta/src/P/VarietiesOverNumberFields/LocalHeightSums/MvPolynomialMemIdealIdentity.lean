module
public import P.BombieriLangHeights.IdealSheafHeights.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.IdealSheafHeights.ArithmeticConditionCondition_14
open NumberField Module TopologicalSpace Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Variety

theorem algOfSize {τ R : Type} [CommRing R] {g g' : ℕ} {y : τ → R} {x : R} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem algOfSize_2 {τ R : Type} [CommRing R] {g : ℕ} (y : τ → R) (hg : 1 ≤ g) : AlgOfSize g y 0 := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]
    exact hg
  · rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
    simpa using Nat.one_le_two_pow

theorem existsRangeBoundRange {ι : Type} [Fintype ι] (b : ι → ℕ) : ∃ g, ∀ i, b i ≤ g :=
  ⟨Finset.univ.sup b, fun i ↦ Finset.le_sup (Finset.mem_univ i)⟩

theorem logBound_366 (hL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (w : Place F) {N₁ N₂ : ℕ+}
    (h : N₁ ∣ N₂) : Real.log (w.bound N₁) ≤ Real.log (w.bound N₂) := by
  obtain ⟨c, rfl⟩ := h
  have h₁ := (hL F).2.1 w N₁ c
  have h₂ := ((hL F).2.1 w c N₁).1
  rw [h₁.2.1]
  exact Real.log_le_log (by linarith [h₁.1]) (le_mul_of_one_le_right (by linarith [h₁.1]) h₂)

theorem logIdentity_53 (hL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (w : Place F) (N : ℕ+) (M : ℕ) :
    Real.log (w.bound (N ^ M)) = M * Real.log (w.bound N) := by
  have hpos : ∀ N' : ℕ+, 0 < w.bound N' := fun N' ↦ lt_of_lt_of_le one_pos ((hL F).2.1 w N' 1).1
  induction M with
  | zero =>
    have h := ((hL F).2.1 w 1 1).2.1
    rw [mul_one] at h
    have h1 : w.bound 1 = 1 := by
      have := hpos 1
      nlinarith
    simp [h1]
  | succ M ih =>
    rw [pow_succ, ((hL F).2.1 w _ _).2.1, Real.log_mul (hpos _).ne' (hpos _).ne', ih]
    push_cast
    ring

theorem boundBound_3 (hL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (w : Place F) {ι : Type}
    [Fintype ι] [DecidableEq ι] (M : ι → ℕ+) (i : ι) : w.bound (M i) ≤ w.bound (∏ j, M j) := by
  have hB := (hL F).2.1 w
  rw [← Finset.mul_prod_erase Finset.univ M (Finset.mem_univ i), (hB _ _).2.1]
  have h1 := (hB (M i) 1).1
  have h2 := (hB (∏ j ∈ Finset.univ.erase i, M j) 1).1
  nlinarith

theorem normLeBound_2 (hL : NumberFieldPlaceCondition) (hW : NumberFieldAffineOpensCondition) {k : Type} [Field k] [NumberField k]
    {V : Variety k} {q s : ℕ} (𝒜 : V.Atlas q s) (Y : V.X.IdealSheafData) (l : V.LocalHeight) {n : ℕ}
    (h : Fin (q + 1) → Fin n → V.K) (hl : AffineOpensEqnConditionCondition Y l) (hh : ∀ i, RegAtCondition_2 Y (𝒜.U i) (h i))
    (N : ℕ+) : ∃ N' : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (w : Place F)
      (i : Fin (q + 1)), P.pt ∈ (𝒜.U i).1 → P.pt ∉ Y.support → (∀ j, w.norm (P.value (𝒜.t i j)) ≤ w.bound N) →
        |l F P w + Real.log (⨆ j, w.norm (P.value (h i j)))| ≤ Real.log (w.bound N') := by
  classical
  choose M hM using fun i ↦ hW k V Y l (𝒜.U i) n (h i) s (𝒜.t i) hl (hh i) (𝒜.coordinates i) N
  refine ⟨∏ i, M i, fun F _ _ _ P w i hU hY hb ↦ ?_⟩
  refine (hM i F P w hU hY hb).trans (Real.log_le_log ?_ (boundBound_3 hL w M i))
  exact lt_of_lt_of_le one_pos ((hL F).2.1 w (M i) 1).1

theorem mvPolynomialMemIdealIdentity (hG : IdealSheafDataSupportCondition) {k : Type} [Field k] [NumberField k] {V : Variety k} {q s : ℕ} (𝒜 : V.Atlas q s)
    (Y : V.X.IdealSheafData) : ∃ (n : ℕ) (h : Fin (q + 1) → ℕ → V.K), (∀ a, ∀ i ≥ n, h a i = 0) ∧
      ∀ a, ∀ m ≥ n, RegAtCondition_2 Y (𝒜.U a) fun i : Fin m ↦ h a i := by
  choose n h h0 hgen using fun a ↦ (hG k V Y).2 (𝒜.U a)
  obtain ⟨n₀, hn₀⟩ := existsRangeBoundRange n
  exact ⟨n₀, h, fun a i hi ↦ h0 a i ((hn₀ a).trans hi), fun a m hm ↦ hgen a m ((hn₀ a).trans hm)⟩

end Arithmetic.CompleteVarieties.IdealSheafHeights.ArithmeticConditionCondition_14
