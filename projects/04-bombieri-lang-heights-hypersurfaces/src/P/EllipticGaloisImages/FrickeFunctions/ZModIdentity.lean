module
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition
public import P.EllipticGaloisImages.FrickeFunctions.MIdentity
public import P.EllipticGaloisImages.FrickeFunctions.PeriodPairNeZero

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

section Reduction

variable {p : ℕ} [Fact p.Prime]

private lemma zMod_136 (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map ((↑) : ℤ → ZMod p) * h.1.map ((↑) : ℤ → ZMod p) := by
  exact Matrix.map_mul (L := g.1) (M := h.1) (f := Int.castRingHom (ZMod p))

private lemma zModEqOne_22 : (1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = 1 := by simp

private lemma zModEqOne_15 (g : SL(2, ℤ)) :
    (g⁻¹).1.map ((↑) : ℤ → ZMod p) * g.1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [← zMod_136, inv_mul_cancel, zModEqOne_22]

private lemma zModEqOne_21 (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [← zMod_136, mul_inv_cancel, zModEqOne_22]

private lemma xEqY_52 (g : SL(2, ℤ)) {x y : Fin 2 → ZMod p}
    (h : g.1.map ((↑) : ℤ → ZMod p) *ᵥ x = g.1.map ((↑) : ℤ → ZMod p) *ᵥ y) : x = y := by
  have := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ ·) h
  simpa only [mulVec_mulVec, zModEqOne_15, one_mulVec] using this

private lemma zModNeZero_28 (g : SL(2, ℤ)) {v : Fin 2 → ZMod p} (hvImpl : v ≠ 0) :
    g.1.map ((↑) : ℤ → ZMod p) *ᵥ v ≠ 0 :=
  fun h0 => hvImpl (xEqY_52 g (h0.trans (mulVec_zero _).symm))

private lemma zMod_120 (h₀ T : SL(2, ℤ)) (w : Fin 2 → ZMod p) :
    (h₀ * T * h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w =
      h₀.1.map ((↑) : ℤ → ZMod p) *ᵥ
        (T.1.map ((↑) : ℤ → ZMod p) *ᵥ ((h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w)) := by
  simp only [zMod_136, mulVec_mulVec, Matrix.mul_assoc]

private lemma zModDistinct_8 (h₀ T : SL(2, ℤ))
    (hT : ∀ u : Fin 2 → ZMod p, u ≠ 0 →
      T.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ u ∧ T.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ -u)
    {w : Fin 2 → ZMod p} (hw : w ≠ 0) :
    (h₀ * T * h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w ≠ w ∧
      (h₀ * T * h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w ≠ -w := by
  have hu := zModNeZero_28 h₀⁻¹ hw
  have hw' : w = h₀.1.map ((↑) : ℤ → ZMod p) *ᵥ ((h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w) := by
    rw [mulVec_mulVec, zModEqOne_21, one_mulVec]
  rw [zMod_120]
  refine ⟨fun h => (hT _ hu).1 (xEqY_52 h₀ (h.trans hw')), fun h => (hT _ hu).2 ?_⟩
  exact xEqY_52 h₀ (h.trans (by rw [mulVec_neg, ← hw']))

private lemma zModNeZero_8 {n : ℕ} (hn0Impl : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd hn0Impl h) (by omega)

end Reduction

section Algebra

private lemma powEqZero_16 {a b : ℂ} (hab : a ≠ b) (h : b ^ 3 = a ^ 3) :
    a ^ 2 + a * b + b ^ 2 = 0 := by
  have : (a - b) * (a ^ 2 + a * b + b ^ 2) = 0 := by linear_combination -h
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hab)

private lemma yIdentity_33 {a b c y : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hb : b ^ 3 = a ^ 3) (hc : c ^ 3 = a ^ 3) (hy : y ^ 3 = a ^ 3) : y = a ∨ y = b ∨ y = c := by
  by_contra hNeInProof
  push Not at hNeInProof
  have h1 := powEqZero_16 hab hb
  have h2 := powEqZero_16 hac hc
  have h3 := powEqZero_16 (Ne.symm hNeInProof.1) hy
  have e1 : (b - c) * (a + b + c) = 0 := by linear_combination h1 - h2
  have e2 : (b - y) * (a + b + y) = 0 := by linear_combination h1 - h3
  have s1 := (mul_eq_zero.1 e1).resolve_left (sub_ne_zero.2 hbc)
  have s2 := (mul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 (Ne.symm hNeInProof.2.1))
  exact hNeInProof.2.2 (by linear_combination s2 - s1)

private lemma aEqOne {a b y : ℂ} (hab : a ≠ b) (hb : b ^ 2 = a ^ 2) (hy : y ^ 2 = a ^ 2) :
    y = a ∨ y = b := by
  have s1 := (mul_eq_zero.1 (show (a - b) * (a + b) = 0 by linear_combination -hb)).resolve_left
    (sub_ne_zero.2 hab)
  rcases mul_eq_zero.1 (show (y - a) * (y + a) = 0 by linear_combination hy) with h | h
  · exact Or.inl (by linear_combination h)
  · exact Or.inr (by linear_combination h - s1)

private lemma xEqY_44 {c d x y : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (h : c * x / d = c * y / d) :
    x = y :=
  mul_left_cancel₀ hc ((div_left_inj' hd).1 h)

end Algebra

section Elliptic

private noncomputable def matrixZMod : ℍ :=
  mk ((-1 + ((√3 : ℝ) : ℂ) * Complex.I) / 2) (by
    have : ((-1 + ((√3 : ℝ) : ℂ) * Complex.I) / 2).im = √3 / 2 := by simp
    rw [this]; positivity)

private lemma matrixZModIdentity_37 : (matrixZMod : ℂ) ^ 2 = -1 - matrixZMod := by
  have hs : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  change ((-1 + ((√3 : ℝ) : ℂ) * Complex.I) / 2) ^ 2 = -1 - (-1 + ((√3 : ℝ) : ℂ) * Complex.I) / 2
  linear_combination (((√3 : ℝ) : ℂ) ^ 2 / 4) * Complex.I_sq - (1 / 4) * hs

private lemma matrixZModNeZ {z : ℂ} (hz : z.im = 0) : (matrixZMod : ℂ) ≠ z := by
  intro h
  have := matrixZMod.im_pos
  rw [← UpperHalfPlane.coe_im, h, hz] at this
  exact lt_irrefl _ this

private def matrixDetFinTwoOf : SL(2, ℤ) := ⟨!![0, -1; 1, 1], by norm_num [Matrix.det_fin_two_of]⟩

private lemma matrixZModIdentity_32 : matrixDetFinTwoOf • matrixZMod = matrixZMod := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  have hNeInProof : (matrixZMod : ℂ) + 1 ≠ 0 := by
    intro h
    exact matrixZModNeZ (z := -1) (by simp) (by linear_combination h)
  simp [matrixDetFinTwoOf]
  field_simp
  linear_combination -matrixZModIdentity_37

private lemma mulMemLattice_3 {L : PeriodPair} {α : ℂ} (h₁ : α * L.ω₁ ∈ L.lattice)
    (h₂ : α * L.ω₂ ∈ L.lattice) {l : ℂ} (hl : l ∈ L.lattice) : α * l ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hl
  have : α * (m * L.ω₁ + n * L.ω₂) = m • (α * L.ω₁) + n • (α * L.ω₂) := by
    simp only [zsmul_eq_mul]; ring
  rw [this]
  exact add_mem (Submodule.smul_mem _ _ h₁) (Submodule.smul_mem _ _ h₂)

private lemma valueEqZero_530 {L : PeriodPair} {α β : ℂ} (n : ℕ) (hαβ : α * β = 1)
    (hα : ∀ l ∈ L.lattice, α * l ∈ L.lattice) (hβ : ∀ l ∈ L.lattice, β * l ∈ L.lattice)
    (hn : α ^ n ≠ 1) : L.G n = 0 := by
  let e : L.lattice ≃ L.lattice :=
    { toFun := fun l => ⟨α * l, hα l l.2⟩
      invFun := fun l => ⟨β * l, hβ l l.2⟩
      left_inv := fun l => Subtype.ext (by
        change β * (α * l) = l; rw [← mul_assoc, mul_comm β, hαβ, one_mul])
      right_inv := fun l => Subtype.ext (by
        change α * (β * l) = l; rw [← mul_assoc, hαβ, one_mul]) }
  have hG : L.G n = (α ^ n)⁻¹ * L.G n := by
    unfold PeriodPair.G
    rw [← tsum_mul_left]
    conv_lhs => rw [← e.tsum_eq]
    refine tsum_congr fun l => ?_
    change ((α * l) ^ n)⁻¹ = _
    rw [mul_pow, mul_inv]
  have h1 : 1 - (α ^ n)⁻¹ ≠ 0 := sub_ne_zero.2 fun h => hn (inv_eq_one.1 h.symm)
  exact (mul_eq_zero.1 (show (1 - (α ^ n)⁻¹) * L.G n = 0 by linear_combination hG)).resolve_left h1

private lemma periodPairEqZero_3 : periodPair_6 matrixZMod = 0 := by
  have m1 : (1 : ℂ) ∈ (periodPair_3 matrixZMod).lattice := (periodPair_3 matrixZMod).ω₁_mem_lattice
  have prodEqMul : (matrixZMod : ℂ) ∈ (periodPair_3 matrixZMod).lattice := (periodPair_3 matrixZMod).ω₂_mem_lattice
  have hr3Impl : (matrixZMod : ℂ) ^ 3 = 1 := by linear_combination ((matrixZMod : ℂ) - 1) * matrixZModIdentity_37
  have a1 : (matrixZMod : ℂ) * (periodPair_3 matrixZMod).ω₁ ∈ (periodPair_3 matrixZMod).lattice := by
    change (matrixZMod : ℂ) * 1 ∈ _; rw [mul_one]; exact prodEqMul
  have a2 : (matrixZMod : ℂ) * (periodPair_3 matrixZMod).ω₂ ∈ (periodPair_3 matrixZMod).lattice := by
    change (matrixZMod : ℂ) * matrixZMod ∈ _; rw [← sq, matrixZModIdentity_37]; exact sub_mem (neg_mem m1) prodEqMul
  have b1Impl : (-1 - matrixZMod : ℂ) * (periodPair_3 matrixZMod).ω₁ ∈ (periodPair_3 matrixZMod).lattice := by
    change (-1 - matrixZMod : ℂ) * 1 ∈ _; rw [mul_one]; exact sub_mem (neg_mem m1) prodEqMul
  have b2Impl : (-1 - matrixZMod : ℂ) * (periodPair_3 matrixZMod).ω₂ ∈ (periodPair_3 matrixZMod).lattice := by
    change (-1 - matrixZMod : ℂ) * matrixZMod ∈ _
    rw [show (-1 - matrixZMod : ℂ) * matrixZMod = 1 by linear_combination -matrixZModIdentity_37]; exact m1
  have h4 : (matrixZMod : ℂ) ^ 4 ≠ 1 := by
    rw [show (matrixZMod : ℂ) ^ 4 = matrixZMod by linear_combination (matrixZMod : ℂ) * hr3Impl]
    exact matrixZModNeZ (by simp)
  have hG := valueEqZero_530 4 (by linear_combination -matrixZModIdentity_37)
    (fun l hl => mulMemLattice_3 a1 a2 hl) (fun l hl => mulMemLattice_3 b1Impl b2Impl hl) h4
  simp [periodPair_6, PeriodPair.g₂, hG]

private lemma periodPairEqZero : periodPair_8 I = 0 := by
  have m1 : (1 : ℂ) ∈ (periodPair_3 I).lattice := (periodPair_3 I).ω₁_mem_lattice
  have prodEqMul : Complex.I ∈ (periodPair_3 I).lattice := (periodPair_3 I).ω₂_mem_lattice
  have a1 : Complex.I * (periodPair_3 I).ω₁ ∈ (periodPair_3 I).lattice := by
    change Complex.I * 1 ∈ _; rw [mul_one]; exact prodEqMul
  have a2 : Complex.I * (periodPair_3 I).ω₂ ∈ (periodPair_3 I).lattice := by
    change Complex.I * Complex.I ∈ _; rw [Complex.I_mul_I]; exact neg_mem m1
  have b1Impl : -Complex.I * (periodPair_3 I).ω₁ ∈ (periodPair_3 I).lattice := by
    change -Complex.I * 1 ∈ _; rw [mul_one]; exact neg_mem prodEqMul
  have b2Impl : -Complex.I * (periodPair_3 I).ω₂ ∈ (periodPair_3 I).lattice := by
    change -Complex.I * Complex.I ∈ _; rw [neg_mul, Complex.I_mul_I, neg_neg]; exact m1
  have h6Impl : Complex.I ^ 6 ≠ 1 := by
    rw [show Complex.I ^ 6 = -1 by rw [show 6 = 2 * 3 by rfl, pow_mul, Complex.I_sq]; norm_num]
    norm_num
  have hG := valueEqZero_530 6 (by rw [mul_neg, Complex.I_mul_I, neg_neg])
    (fun l hl => mulMemLattice_3 a1 a2 hl) (fun l hl => mulMemLattice_3 b1Impl b2Impl hl) h6Impl
  simp [periodPair_8, PeriodPair.g₃, hG]

private lemma periodPairEqZero_7 {τ : ℍ} (h4 : periodPair_6 τ = 0) : periodPair_7 τ = 0 := by
  simp [periodPair_7, h4]

private lemma periodPairIdentity_10 {τ : ℍ} (hΔ : periodPair_5 τ ≠ 0) (h6Impl : periodPair_8 τ = 0) :
    periodPair_7 τ = 1728 := by
  have hD : periodPair_5 τ = periodPair_6 τ ^ 3 / 1728 := by simp [periodPair_5, h6Impl]
  have h4 : periodPair_6 τ ^ 3 ≠ 0 := fun h => hΔ (by rw [hD, h, zero_div])
  have h4Impl : periodPair_6 τ ≠ 0 := fun h => h4 (by rw [h]; ring)
  rw [periodPair_7, hD]
  field_simp

private lemma modularGroupEqI : ModularGroup.S • I = I := by
  rw [modular_S_smul]
  apply UpperHalfPlane.ext
  simp [Complex.inv_I]

end Elliptic

section Fixed

variable {p : ℕ} [Fact p.Prime]

private lemma zModEqAdd_11 (u : Fin 2 → ZMod p) :
    matrixDetFinTwoOf.1.map ((↑) : ℤ → ZMod p) *ᵥ u = ![-u 1, u 0 + u 1] := by
  ext i; fin_cases i <;> simp [matrixDetFinTwoOf, mulVec, dotProduct, Fin.sum_univ_two]

private lemma zModIdentity_182 (u : Fin 2 → ZMod p) :
    ModularGroup.S.1.map ((↑) : ℤ → ZMod p) *ᵥ u = ![-u 1, u 0] := by
  ext i; fin_cases i <;> simp [ModularGroup.S, mulVec, dotProduct, Fin.sum_univ_two]

private lemma uEqZero_3 {u : Fin 2 → ZMod p} (h0 : u 0 = 0) (h1 : u 1 = 0) : u = 0 := by
  ext i; fin_cases i <;> simp [h0, h1]

private lemma zModDistinct_6 (hp : 5 ≤ p) (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    matrixDetFinTwoOf.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ u ∧ matrixDetFinTwoOf.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ -u := by
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast zModNeZero_8 (n := 3) (by norm_num) (by omega)
  rw [zModEqAdd_11]
  refine ⟨fun h => hu ?_, fun h => hu ?_⟩
  · have h0 : -u 1 = u 0 := congrFun h 0
    have h1 : u 0 + u 1 = u 1 := congrFun h 1
    have hu0 : u 0 = 0 := by linear_combination h1
    exact uEqZero_3 hu0 (by linear_combination -h0 - hu0)
  · have h0 : -u 1 = -u 0 := congrFun h 0
    have h1 : u 0 + u 1 = -u 1 := congrFun h 1
    have hu0 : u 0 = 0 :=
      (mul_eq_zero.1 (show 3 * u 0 = 0 by linear_combination 2 * h0 + h1)).resolve_left h3
    exact uEqZero_3 hu0 (by linear_combination -h0 + hu0)

private lemma zModDistinct_7 (hp : 5 ≤ p) (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    (matrixDetFinTwoOf * matrixDetFinTwoOf).1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ u ∧
      (matrixDetFinTwoOf * matrixDetFinTwoOf).1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ -u := by
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast zModNeZero_8 (n := 3) (by norm_num) (by omega)
  rw [zMod_136, ← mulVec_mulVec, zModEqAdd_11, zModEqAdd_11]
  refine ⟨fun h => hu ?_, fun h => hu ?_⟩
  · have h0 : -(u 0 + u 1) = u 0 := congrFun h 0
    have h1 : -u 1 + (u 0 + u 1) = u 1 := congrFun h 1
    have hu0 : u 0 = 0 :=
      (mul_eq_zero.1 (show 3 * u 0 = 0 by linear_combination -h0 + h1)).resolve_left h3
    exact uEqZero_3 hu0 (by linear_combination -h1 + hu0)
  · have h0 : -(u 0 + u 1) = -u 0 := congrFun h 0
    have h1 : -u 1 + (u 0 + u 1) = -u 1 := congrFun h 1
    have hu1 : u 1 = 0 := by linear_combination -h0
    exact uEqZero_3 (by linear_combination h1 - hu1) hu1

private lemma zModDistinct_3 (hp : 5 ≤ p) (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    ModularGroup.S.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ u ∧
      ModularGroup.S.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ -u := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast zModNeZero_8 (n := 2) (by norm_num) (by omega)
  rw [zModIdentity_182]
  refine ⟨fun h => hu ?_, fun h => hu ?_⟩
  · have h0 : -u 1 = u 0 := congrFun h 0
    have h1 : u 0 = u 1 := congrFun h 1
    have hu1 : u 1 = 0 :=
      (mul_eq_zero.1 (show 2 * u 1 = 0 by linear_combination -h0 - h1)).resolve_left h2
    exact uEqZero_3 (by linear_combination h1 + hu1) hu1
  · have h0 : -u 1 = -u 0 := congrFun h 0
    have h1 : u 0 = -u 1 := congrFun h 1
    have hu0 : u 0 = 0 :=
      (mul_eq_zero.1 (show 2 * u 0 = 0 by linear_combination h0 + h1)).resolve_left h2
    exact uEqZero_3 hu0 (by linear_combination h1 - hu0)

private lemma mulIdentity_647 {h₀ T : SL(2, ℤ)} {σ τ : ℍ} (hh : h₀ • σ = τ) (hT : T • σ = σ) :
    (h₀ * T * h₀⁻¹) • τ = τ := by
  rw [mul_smul, mul_smul, inv_smul_eq_iff.2 hh.symm, hT, hh]

private lemma zModIdentity_164 (hp : 1000 ≤ p) (τ : ℍ) (g : SL(2, ℤ))
    (ValuationSubringOverCondition : Finset SL(2, ℤ)) (hcard : ValuationSubringOverCondition.card ≤ 3) (hfix : ∀ R ∈ ValuationSubringOverCondition, R • τ = τ)
    (hvImpl : ∀ v : Fin 2 → ZMod p, v ≠ 0 → ∃ R ∈ ValuationSubringOverCondition,
      g.1.map ((↑) : ℤ → ZMod p) *ᵥ v = R.1.map ((↑) : ℤ → ZMod p) *ᵥ v ∨
        g.1.map ((↑) : ℤ → ZMod p) *ᵥ v = -(R.1.map ((↑) : ℤ → ZMod p) *ᵥ v)) :
    ∃ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 ∧ γ • τ = g⁻¹ • τ := by
  classical
  set S := ValuationSubringOverCondition.image fun R : SL(2, ℤ) => R.1.map ((↑) : ℤ → ZMod p) with hS
  have hSc : S.card ≤ 3 := Finset.card_image_le.trans hcard
  have hc : 2 * S.card * p + ({0} : Finset (Fin 2 → ZMod p)).card < p ^ 2 := by
    rw [Finset.card_singleton]
    have := Nat.mul_le_mul_right p hSc
    nlinarith
  obtain ⟨M, hM, hGLeM⟩ := mIdentity_12 _ S _ hc fun v hv0Impl => by
    obtain ⟨R, hR, h⟩ := hvImpl v (by simpa using hv0Impl)
    exact ⟨_, Finset.mem_image_of_mem _ hR, h⟩
  obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hM
  have hsmImpl : (g⁻¹ * R) • τ = g⁻¹ • τ := by rw [mul_smul, hfix R hR]
  have hinv := zModEqOne_15 (p := p) g
  rcases hGLeM with hg | hg
  · exact ⟨g⁻¹ * R, by rw [zMod_136, ← hg, hinv], hsmImpl⟩
  · refine ⟨-(g⁻¹ * R), ?_, by rw [ModularGroup.SL_neg_smul, hsmImpl]⟩
    have : (-(g⁻¹ * R)).1.map ((↑) : ℤ → ZMod p) = -((g⁻¹ * R).1.map ((↑) : ℤ → ZMod p)) := by
      ext i j; simp
    rw [this, zMod_136, show R.1.map _ = -(g.1.map _) by rw [hg, neg_neg], mul_neg, neg_neg, hinv]

end Fixed

private lemma aIdentity_65 {p : ℕ} [Fact p.Prime] (iSupConstZero : PrimeZModCondition_3)
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) {τ : ℍ} (h : periodPairWeierstrassP p a τ = periodPairWeierstrassP p b τ) :
    a = b ∨ a = -b := by
  by_contra hNeInProof
  push Not at hNeInProof
  exact (iSupConstZero p a b ha hb hNeInProof.1 hNeInProof.2).1 τ h

private lemma negNegNe {p : ℕ} [Fact p.Prime] (iSupConstZero : PrimeZModCondition_3) {a b : Fin 2 → ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : b ≠ a ∧ b ≠ -a) (τ : ℍ) : periodPairWeierstrassP p a τ ≠ periodPairWeierstrassP p b τ :=
  (iSupConstZero p a b ha hb (Ne.symm h.1) fun e => h.2 (by rw [e, neg_neg])).1 τ

private lemma zModEqPeriodPair_4 {p : ℕ} [Fact p.Prime] (fieldRangeInProof_4 : PrimeZModCondition_2) (k : Fin 3)
    {R : SL(2, ℤ)} {τ : ℍ} (hR : R • τ = τ) (v : Fin 2 → ZMod p) :
    periodPair_2 k p (R.1.map ((↑) : ℤ → ZMod p) *ᵥ v) τ = periodPair_2 k p v τ := by
  have := fieldRangeInProof_4 k p R v τ
  rwa [hR] at this

theorem zModIdentity_51 (fieldRangeInProof_4 : PrimeZModCondition_2) (iSupConstZero : PrimeZModCondition_3) (hJImpl : CorollariesCondition)
    (fieldRangeInProof_3 : PeriodPairCondition) (hF : PeriodPairLatticeCondition) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) (τ : ℍ)
    (g : SL(2, ℤ))
    (h : ∀ k v, v ≠ 0 →
      periodPair_2 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) τ = periodPair_2 k p v τ) :
    ∃ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 ∧ γ • τ = g⁻¹ • τ := by
  classical
  have hΔ := periodPairNeZero_2 hF τ
  have hPBound : 5 ≤ p := by omega
  by_cases h4 : periodPair_6 τ = 0
  ·
    have h6Impl : periodPair_8 τ ≠ 0 := fun h6Impl => hΔ (by simp [periodPair_5, h4, h6Impl])
    obtain ⟨h₀, hh₀⟩ := (hJImpl.2 matrixZMod τ).1 (by
      rw [← fieldRangeInProof_3, ← fieldRangeInProof_3, periodPairEqZero_7 h4, periodPairEqZero_7 periodPairEqZero_3])
    obtain ⟨R, hSubmoduleConditionEqMaxSubmodule⟩ : ∃ R, R = h₀ * matrixDetFinTwoOf * h₀⁻¹ := ⟨_, rfl⟩
    obtain ⟨R', resCoeff⟩ : ∃ R', R' = h₀ * (matrixDetFinTwoOf * matrixDetFinTwoOf) * h₀⁻¹ := ⟨_, rfl⟩
    have hR : R • τ = τ := hSubmoduleConditionEqMaxSubmodule ▸ mulIdentity_647 hh₀ matrixZModIdentity_32
    have hR' : R' • τ = τ :=
      resCoeff ▸ mulIdentity_647 hh₀ (by rw [mul_smul, matrixZModIdentity_32, matrixZModIdentity_32])
    have hCardLeR : R'.1.map ((↑) : ℤ → ZMod p) =
        R.1.map ((↑) : ℤ → ZMod p) * R.1.map ((↑) : ℤ → ZMod p) := by
      rw [← zMod_136, hSubmoduleConditionEqMaxSubmodule, resCoeff]; congr 1; group
    refine zModIdentity_164 hp τ g {1, R, R'} Finset.card_le_three ?_ ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro S (rfl | rfl | rfl)
      exacts [one_smul _ _, hR, hR']
    intro v hvImpl
    have hA := zModDistinct_8 h₀ matrixDetFinTwoOf (zModDistinct_6 hPBound) hvImpl
    have hB := zModDistinct_8 h₀ (matrixDetFinTwoOf * matrixDetFinTwoOf) (zModDistinct_7 hPBound) hvImpl
    rw [← hSubmoduleConditionEqMaxSubmodule] at hA
    rw [← resCoeff] at hB
    have hAv : R.1.map ((↑) : ℤ → ZMod p) *ᵥ v ≠ 0 := zModNeZero_28 R hvImpl
    have hOneBound_30 : R'.1.map ((↑) : ℤ → ZMod p) *ᵥ v ≠ 0 := zModNeZero_28 R' hvImpl
    have hAB := zModDistinct_8 h₀ matrixDetFinTwoOf (zModDistinct_6 hPBound) hAv
    rw [← hSubmoduleConditionEqMaxSubmodule, mulVec_mulVec, ← hCardLeR] at hAB
    have expIdentity : ∀ w : Fin 2 → ZMod p, ∀ T : SL(2, ℤ), T • τ = τ →
        periodPairWeierstrassP p (T.1.map ((↑) : ℤ → ZMod p) *ᵥ w) τ ^ 3 = periodPairWeierstrassP p w τ ^ 3 := fun w T hT =>
      xEqY_44 h6Impl hΔ (zModEqPeriodPair_4 fieldRangeInProof_4 2 hT w)
    have hx := yIdentity_33 (negNegNe iSupConstZero hvImpl hAv hA τ) (negNegNe iSupConstZero hvImpl hOneBound_30 hB τ)
      (negNegNe iSupConstZero hAv hOneBound_30 hAB τ) (expIdentity v R hR) (expIdentity v R' hR')
      (xEqY_44 h6Impl hΔ (h 2 v hvImpl))
    have hgvImpl := zModNeZero_28 g hvImpl
    rcases hx with hx | hx | hx
    · refine ⟨1, by simp, ?_⟩
      rw [zModEqOne_22, one_mulVec]
      exact aIdentity_65 iSupConstZero hgvImpl hvImpl hx
    · exact ⟨R, by simp, aIdentity_65 iSupConstZero hgvImpl hAv hx⟩
    · exact ⟨R', by simp, aIdentity_65 iSupConstZero hgvImpl hOneBound_30 hx⟩
  by_cases h6Impl : periodPair_8 τ = 0
  ·
    obtain ⟨h₀, hh₀⟩ := (hJImpl.2 I τ).1 (by
      rw [← fieldRangeInProof_3, ← fieldRangeInProof_3, periodPairIdentity_10 hΔ h6Impl,
        periodPairIdentity_10 (periodPairNeZero_2 hF I) periodPairEqZero])
    obtain ⟨R, hSubmoduleConditionEqMaxSubmodule⟩ : ∃ R, R = h₀ * ModularGroup.S * h₀⁻¹ := ⟨_, rfl⟩
    have hR : R • τ = τ := hSubmoduleConditionEqMaxSubmodule ▸ mulIdentity_647 hh₀ modularGroupEqI
    refine zModIdentity_164 hp τ g {1, R} (Finset.card_le_two.trans (by norm_num)) ?_ ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro S (rfl | rfl)
      exacts [one_smul _ _, hR]
    intro v hvImpl
    have hA := zModDistinct_8 h₀ ModularGroup.S (zModDistinct_3 hPBound) hvImpl
    rw [← hSubmoduleConditionEqMaxSubmodule] at hA
    have hAv : R.1.map ((↑) : ℤ → ZMod p) *ᵥ v ≠ 0 := zModNeZero_28 R hvImpl
    have h4Impl : periodPair_6 τ ^ 2 ≠ 0 := pow_ne_zero 2 h4
    have hx := aEqOne (negNegNe iSupConstZero hvImpl hAv hA τ)
      (xEqY_44 h4Impl hΔ (zModEqPeriodPair_4 fieldRangeInProof_4 1 hR v)) (xEqY_44 h4Impl hΔ (h 1 v hvImpl))
    have hgvImpl := zModNeZero_28 g hvImpl
    rcases hx with hx | hx
    · refine ⟨1, by simp, ?_⟩
      rw [zModEqOne_22, one_mulVec]
      exact aIdentity_65 iSupConstZero hgvImpl hvImpl hx
    · exact ⟨R, by simp, aIdentity_65 iSupConstZero hgvImpl hAv hx⟩
  ·
    refine zModIdentity_164 hp τ g {1} (by simp) (by simp) fun v hvImpl => ⟨1, by simp, ?_⟩
    rw [zModEqOne_22, one_mulVec]
    exact aIdentity_65 iSupConstZero (zModNeZero_28 g hvImpl) hvImpl
      (xEqY_44 (mul_ne_zero h4 h6Impl) hΔ (h 0 v hvImpl))

end Corollaries
