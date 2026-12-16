module
public import P.SerreUniformityBounds.WeierstrassPFunction.CorollariesCondition2
public import P.SerreUniformityBounds.WeierstrassPFunction.Corollaries3
public import P.SerreUniformityBounds.WeierstrassPFunction.WeierstrassPIdentity
public import P.SerreUniformityBounds.WeierstrassPFunction.DerivWeierstrassPDerivWeierstrass

@[expose] public section

namespace Corollaries

open PeriodPair

private lemma mulEqAdd_106 (p : ℕ) (hp : p.Prime) (e : ℤ) (τ₀ : ℂ)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (hValueNeZero_47 : τ₀.im ≠ 0) (β u v : ℤ)
    (hN : u ^ 2 - e * u * v + v ^ 2 = p) (h₁ : (p : ℤ) ∣ u - β * v)
    (h₂ : (p : ℤ) ∣ v + (u - e * v) * β) :
    ∃ a' b' c' d' : ℤ, a' * d' - b' * c' = 1 ∧
      corollariesInProof_18 a' b' c' d' ((τ₀ + β) / p) = τ₀ := by
  obtain ⟨d', hd⟩ := h₁
  obtain ⟨q, hq⟩ := h₂
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hPowLeJ_6 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hvImpl : v ≠ 0 := by
    rintro rfl
    have hu : u ^ 2 = (p : ℤ) := by linear_combination hN
    have h2 : u.natAbs ^ 2 = p := by
      have := congrArg Int.natAbs hu
      simpa [Int.natAbs_pow] using this
    have hdvd : u.natAbs ∣ p := ⟨u.natAbs, by rw [← h2]; ring⟩
    have hEquivEqBy := hp.two_le
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h
    · rw [h] at h2
      omega
    · rw [h] at h2
      nlinarith
  refine ⟨u - e * v, -q, v, d', ?_, ?_⟩
  · apply mul_left_cancel₀ hp0
    linear_combination -(u - e * v) * hd - v * hq + hN
  · unfold corollariesInProof_18
    generalize matrixInProof_983 : (τ₀ + β) / (p : ℂ) = τ'
    have hτ' : (p : ℂ) * τ' = τ₀ + β := by
      rw [← matrixInProof_983]
      field_simp
    have hMvPolynomialIdentity_5 : (u : ℂ) - β * v = p * d' := by exact_mod_cast hd
    have hqCImpl : (v : ℂ) + (u - e * v) * β = p * q := by exact_mod_cast hq
    have hden : (v : ℂ) * τ' + d' ≠ 0 := by
      intro h0
      have h1 : (v : ℂ) * (τ₀ + β) + p * d' = 0 := by
        linear_combination (p : ℂ) * h0 - (v : ℂ) * hτ'
      have := congrArg Complex.im h1
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        add_zero, Complex.add_re, zero_mul, Complex.natCast_re, mul_zero, Complex.natCast_im,
        Complex.zero_im, mul_eq_zero, Int.cast_eq_zero] at this
      rcases this with h | h
      · exact hvImpl (by exact_mod_cast h)
      · exact hValueNeZero_47 h
    push_cast
    rw [div_eq_iff hden]
    apply mul_left_cancel₀ hPowLeJ_6
    linear_combination (u - e * v - τ₀ * v) * hτ' + hqCImpl + τ₀ * hMvPolynomialIdentity_5 - v * hτ

private lemma zModIdentity_263 (L : PeriodPair) {p : ℕ} (hp : p ≠ 0) (P Q : ℤ)
    (h : ((P : ℂ) * L.ω₁ + Q * L.ω₂) / p ∈ L.lattice) :
    (P : ZMod p) = 0 ∧ (Q : ZMod p) = 0 := by
  obtain ⟨m, n, hmn⟩ := mem_lattice.mp h
  have hPowLeJ_6 : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  rw [eq_div_iff hPowLeJ_6] at hmn
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.mp L.indep ((p * m - P : ℤ) : ℝ)
    ((p * n - Q : ℤ) : ℝ) (by
      simp only [Complex.real_smul]
      push_cast
      linear_combination hmn)
  have h1Impl : (p : ℤ) * m - P = 0 := by exact_mod_cast h1
  have h2' : (p : ℤ) * n - Q = 0 := by exact_mod_cast h2
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨m, by linarith⟩,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨n, by linarith⟩⟩

private lemma addIdentity_923 (e : ℤ) {τ₀ ω₁ ω₂ : ℂ} (hω : ω₁ = τ₀ * ω₂)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (A B : ℤ) :
    τ₀ * (A * ω₁ + B * ω₂) = ((B - e * A : ℤ) : ℂ) * ω₁ + ((-A : ℤ) : ℂ) * ω₂ := by
  subst hω
  push_cast
  linear_combination (A * ω₂) * hτ

private lemma addIdentity_761 (e : ℤ) {τ₀ ω₁ ω₂ : ℂ} (hω : ω₁ = τ₀ * ω₂)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (A B : ℤ) :
    (-e - τ₀) * (A * ω₁ + B * ω₂) = ((-B : ℤ) : ℂ) * ω₁ + ((A - e * B : ℤ) : ℂ) * ω₂ := by
  subst hω
  push_cast
  linear_combination (-A * ω₂) * hτ

private lemma subIdentity_339 {e : ℤ} {τ₀ θ : ℂ} (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0)
    (hθ : θ ^ 2 + e * θ + 1 = 0) : θ = τ₀ ∨ θ = -e - τ₀ := by
  have : (θ - τ₀) * (θ - (-e - τ₀)) = 0 := by linear_combination hθ - hτ
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

private lemma mulMemLattice_3 (L : PeriodPair) (e : ℤ) {τ₀ ζ : ℂ} (hω : L.ω₁ = τ₀ * L.ω₂)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (hζ : ζ = τ₀ ∨ ζ = -e - τ₀) {v : ℂ}
    (hvImpl : v ∈ L.lattice) : ζ * v ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := mem_lattice.mp hvImpl
  rcases hζ with rfl | rfl
  · rw [addIdentity_923 e hω hτ]
    exact mem_lattice.mpr ⟨_, _, rfl⟩
  · rw [addIdentity_761 e hω hτ]
    exact mem_lattice.mpr ⟨_, _, rfl⟩

private lemma subIdentity_252 {e : ℤ} {τ₀ θ : ℂ} (hPolynomialEqZero_3 : θ = τ₀ ∨ θ = -e - τ₀) :
    -e - θ = τ₀ ∨ -e - θ = -e - τ₀ := by
  rcases hPolynomialEqZero_3 with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (by ring)

private lemma latticeIff_11 (L : PeriodPair) (e : ℤ) {τ₀ θ : ℂ} (hω : L.ω₁ = τ₀ * L.ω₂)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (hθ : θ ^ 2 + e * θ + 1 = 0) (w : ℂ) :
    w ∈ L.lattice ↔ ∃ v ∈ L.lattice, w = θ * v := by
  have hPolynomialEqZero_3 := subIdentity_339 hτ hθ
  constructor
  · intro hw
    refine ⟨(-e - θ) * w, mulMemLattice_3 L e hω hτ (subIdentity_252 hPolynomialEqZero_3) hw, ?_⟩
    linear_combination w * hθ
  · rintro ⟨v, hvImpl, rfl⟩
    exact mulMemLattice_3 L e hω hτ hPolynomialEqZero_3 hvImpl

private lemma powEqZMod_8 (L : PeriodPair) {p : ℕ} (hp : p ≠ 0) (θ : ℂ) (A B A' B' X Y : ℤ)
    (hX : θ * (A * L.ω₁ + B * L.ω₂) = X * L.ω₁ + Y * L.ω₂)
    (h : (A' * L.ω₁ + B' * L.ω₂) / p - θ * ((A * L.ω₁ + B * L.ω₂) / p) ∈ L.lattice ∨
      (A' * L.ω₁ + B' * L.ω₂) / p + θ * ((A * L.ω₁ + B * L.ω₂) / p) ∈ L.lattice) :
    ∃ s : ZMod p, s ^ 2 = 1 ∧ (A' : ZMod p) = s * X ∧ (B' : ZMod p) = s * Y := by
  rw [← mul_div_assoc, hX] at h
  rcases h with h | h
  · have h' : (((A' - X : ℤ) : ℂ) * L.ω₁ + ((B' - Y : ℤ) : ℂ) * L.ω₂) / p ∈ L.lattice := by
      convert h using 1
      push_cast
      ring
    obtain ⟨h1, h2⟩ := zModIdentity_263 L hp _ _ h'
    push_cast at h1 h2
    exact ⟨1, one_pow _, by linear_combination h1, by linear_combination h2⟩
  · have h' : (((A' + X : ℤ) : ℂ) * L.ω₁ + ((B' + Y : ℤ) : ℂ) * L.ω₂) / p ∈ L.lattice := by
      convert h using 1
      push_cast
      ring
    obtain ⟨h1, h2⟩ := zModIdentity_263 L hp _ _ h'
    push_cast at h1 h2
    exact ⟨-1, by ring, by linear_combination h1, by linear_combination h2⟩

private lemma powDistinct_31 (L : PeriodPair) (p : ℕ) [Fact p.Prime] (e : ℤ) (τ₀ θ : ℂ)
    (hω : L.ω₁ = τ₀ * L.ω₂) (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (hθ : θ ^ 2 + e * θ + 1 = 0)
    (l : ℕ) (hl : (l : ZMod p) ≠ 0) {a₀ : Fin 2 → ZMod p} (ha₀ : a₀ ≠ 0)
    (weierstrassPInProof_12 : L.weierstrassP (elimCexp_2 L p (l • a₀)) =
      L.weierstrassP (θ * elimCexp_2 L p a₀)) :
    a₀ 0 ≠ 0 ∧ (a₀ 1 / a₀ 0) ^ 2 - e * (a₀ 1 / a₀ 0) + 1 = 0 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hdivImpl : ∀ c : Fin 2 → ZMod p, elimCexp_2 L p c =
      ((((c 0).val : ℤ) : ℂ) * L.ω₁ + (((c 1).val : ℤ) : ℂ) * L.ω₂) / p := by
    intro c
    simp [elimCexp_2]
  have hcast : ∀ u : ZMod p, (((u.val : ℤ)) : ZMod p) = u := by
    intro u
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hsmImpl : ∀ i, (l • a₀) i = (l : ZMod p) * a₀ i := by
    intro i
    simp [nsmul_eq_mul]
  have hnot : ∀ c : Fin 2 → ZMod p, c ≠ 0 → elimCexp_2 L p c ∉ L.lattice := by
    intro c hc hmem
    rw [hdivImpl] at hmem
    obtain ⟨h1, h2⟩ := zModIdentity_263 L hp0 _ _ hmem
    rw [hcast] at h1 h2
    exact hc (funext fun i ↦ by fin_cases i <;> simp [h1, h2])
  have hla : l • a₀ ≠ 0 := by
    intro h
    apply ha₀
    funext i
    have := congrFun h i
    rw [hsmImpl] at this
    simpa [hl] using this
  have hPolynomialEqZero_3 := subIdentity_339 hτ hθ
  have hElimCexpEqBy : θ * elimCexp_2 L p a₀ ∉ L.lattice := by
    intro hmem
    apply hnot a₀ ha₀
    have := mulMemLattice_3 L e hω hτ (subIdentity_252 hPolynomialEqZero_3) hmem
    have hinv : (-(e : ℂ) - θ) * θ = 1 := by linear_combination -hθ
    rwa [← mul_assoc, hinv, one_mul] at this
  have hSLeUniv := (derivWeierstrassPDerivWeierstrass L).2 _ (hnot _ hla) _ hElimCexpEqBy weierstrassPInProof_12
  rw [hdivImpl, hdivImpl] at hSLeUniv
  have hQ : a₀ 0 ^ 2 - (e : ZMod p) * a₀ 0 * a₀ 1 + a₀ 1 ^ 2 = 0 := by
    rcases hPolynomialEqZero_3 with rfl | rfl
    · obtain ⟨s, hs, h1, h2⟩ := powEqZMod_8 L hp0 _ _ _ _ _ _ _ (addIdentity_923 e hω hτ _ _) hSLeUniv
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_sub, Int.cast_mul,
        Int.cast_neg, hsmImpl] at h1 h2
      linear_combination (-s * a₀ 1) * h1 + (s * a₀ 0) * h2 -
        (a₀ 0 ^ 2 - (e : ZMod p) * a₀ 0 * a₀ 1 + a₀ 1 ^ 2) * hs
    · obtain ⟨s, hs, h1, h2⟩ := powEqZMod_8 L hp0 _ _ _ _ _ _ _ (addIdentity_761 e hω hτ _ _) hSLeUniv
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_sub, Int.cast_mul,
        Int.cast_neg, hsmImpl] at h1 h2
      linear_combination (s * a₀ 1) * h1 - (s * a₀ 0) * h2 -
        (a₀ 0 ^ 2 - (e : ZMod p) * a₀ 0 * a₀ 1 + a₀ 1 ^ 2) * hs
  have hx : a₀ 0 ≠ 0 := by
    intro hx0
    have hy : a₀ 1 = 0 := by
      rw [hx0] at hQ
      simpa using hQ
    apply ha₀
    funext i
    fin_cases i <;> simp [hx0, hy]
  refine ⟨hx, ?_⟩
  generalize hb : a₀ 1 / a₀ 0 = β
  have hy : a₀ 1 = β * a₀ 0 := by rw [← hb, div_mul_cancel₀ _ hx]
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  linear_combination hQ - (a₀ 1 + β * a₀ 0 - e * a₀ 0) * hy

private lemma mulIdentity_900 (p : ℕ) [hp : Fact p.Prime] (e : ℤ) (τ₀ θ : ℂ)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (hValueNeZero_47 : τ₀.im ≠ 0) (hθ : θ ^ 2 + e * θ + 1 = 0) (a b : ℤ)
    (l : ℕ) (hN : a ^ 2 - e * a * b + b ^ 2 = p) (hl : (p : ℤ) ∣ (l : ℤ) ^ 2 + e * l + 1)
    (hab : (p : ℤ) ∣ a + b * l) (L : PeriodPair) (hω : L.ω₁ = τ₀ * L.ω₂)
    {a₀ : Fin 2 → ZMod p} (ha₀ : a₀ ≠ 0)
    (weierstrassPInProof_12 : L.weierstrassP (elimCexp_2 L p (l • a₀)) =
      L.weierstrassP (θ * elimCexp_2 L p a₀)) :
    ∃ a' b' c' d' : ℤ, a' * d' - b' * c' = 1 ∧
      corollariesInProof_18 a' b' c' d' (corollariesInProof_18 (corollariesInProof_138 p (corollariesInProof_146 a₀))
        (corollariesInProof_149 p (corollariesInProof_146 a₀)) 0 (corollariesInProof_129 p (corollariesInProof_146 a₀)) τ₀) = τ₀ := by
  have hNormStrictBound : (l : ZMod p) ^ 2 + e * l + 1 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hl
    push_cast at this
    exact this
  have hZModIdentity_39 : (a : ZMod p) + b * l = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hab
    push_cast at this
    exact this
  have hAlgebraMapNeZero : (l : ZMod p) ≠ 0 := by
    intro h
    rw [h] at hNormStrictBound
    simp at hNormStrictBound
  obtain ⟨hx, hβ⟩ := powDistinct_31 L p e τ₀ θ hω hτ hθ l hAlgebraMapNeZero ha₀ weierstrassPInProof_12
  have hidx : corollariesInProof_146 a₀ = (a₀ 1 / a₀ 0).val := by simp [corollariesInProof_146, hx]
  have hlt : corollariesInProof_146 a₀ < p := hidx ▸ ZMod.val_lt _
  have hHasStrictDerivAtSmulIdentity : corollariesInProof_18 (corollariesInProof_138 p (corollariesInProof_146 a₀)) (corollariesInProof_149 p (corollariesInProof_146 a₀)) 0
      (corollariesInProof_129 p (corollariesInProof_146 a₀)) τ₀ = (τ₀ + ((corollariesInProof_146 a₀ : ℤ) : ℂ)) / (p : ℂ) := by
    simp [corollariesInProof_18, corollariesInProof_138, corollariesInProof_149, corollariesInProof_129, hlt]
  rw [hHasStrictDerivAtSmulIdentity]
  have hZModIdentity_78 : ((corollariesInProof_146 a₀ : ℕ) : ZMod p) = a₀ 1 / a₀ 0 := by
    rw [hidx]
    exact ZMod.natCast_zmod_val _
  generalize a₀ 1 / a₀ 0 = β at hβ hZModIdentity_78
  have hfac : (β + l) * (β - e - l) = 0 := by linear_combination hβ - hNormStrictBound
  rcases mul_eq_zero.mp hfac with hc | hc
  · refine mulEqAdd_106 p hp.out e τ₀ hτ hValueNeZero_47 _ a b hN ?_ ?_
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [hZModIdentity_78]
      linear_combination hZModIdentity_39 - b * hc
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [hZModIdentity_78]
      linear_combination b * hβ + β * (hZModIdentity_39 - b * hc)
  · refine mulEqAdd_106 p hp.out e τ₀ hτ hValueNeZero_47 _ (a - e * b) (-b)
      (by linear_combination hN) ?_ ?_
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [hZModIdentity_78]
      linear_combination hZModIdentity_39 + b * hc
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [hZModIdentity_78]
      linear_combination β * hZModIdentity_39 - b * hNormStrictBound - b * l * hc

private lemma powEqZero_42 (ρ : ℂ) (hρ : ρ = Complex.exp (2 * Real.pi * Complex.I / 3)) :
    ρ ^ 2 + (1 : ℤ) * ρ + 1 = 0 := by
  have h := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat] at h
  rw [hρ]
  push_cast
  linear_combination h

private lemma valueNeZero_447 {e : ℤ} (he : e = 0 ∨ e = 1) {τ₀ : ℂ}
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) : τ₀.im ≠ 0 := by
  intro himImpl
  have hreImpl := congrArg Complex.re hτ
  simp [pow_two, himImpl] at hreImpl
  rcases he with rfl | rfl
  · simp at hreImpl
    nlinarith [sq_nonneg τ₀.re]
  · simp at hreImpl
    nlinarith [sq_nonneg (τ₀.re + 1 / 2)]

theorem mulEqExp_3 (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (p : ℕ) [Fact p.Prime]
    (a b : ℤ) (l : ℕ) (θ : ℂ) (hab : CorollariesCondition_11 p j₀ a b l θ) {μ₀ : ℂ}
    (L : PeriodPair) (hL₁ : L.ω₁ = 2 * Real.pi / μ₀ * expInProof_69 j₀)
    (hL₂ : L.ω₂ = 2 * Real.pi / μ₀) {a₀ : Fin 2 → ZMod p} (ha₀ : a₀ ≠ 0)
    (weierstrassPInProof_12 : L.weierstrassP (elimCexp_2 L p (l • a₀)) =
      corollariesInProof_9 j₀ θ (L.weierstrassP (elimCexp_2 L p a₀))) :
    ∃ a' b' c' d' : ℤ, a' * d' - b' * c' = 1 ∧
      corollariesInProof_18 a' b' c' d' (corollariesInProof_18 (corollariesInProof_138 p (corollariesInProof_146 a₀))
        (corollariesInProof_149 p (corollariesInProof_146 a₀)) 0 (corollariesInProof_129 p (corollariesInProof_146 a₀)) (expInProof_69 j₀)) =
        expInProof_69 j₀ := by
  have hω : L.ω₁ = expInProof_69 j₀ * L.ω₂ := by
    rw [hL₁, hL₂]
    ring
  obtain ⟨hcaseImpl, hAbsLeIdentity_6⟩ := hab
  rcases hj with rfl | rfl
  · rcases hcaseImpl with ⟨h, -⟩ | ⟨-, hθ, hN, hl⟩
    · norm_num at h
    have hτ : expInProof_69 0 ^ 2 + (1 : ℤ) * expInProof_69 0 + 1 = 0 :=
      powEqZero_42 _ (by simp [expInProof_69])
    have hIcoMembership : θ ^ 2 + ((1 : ℤ) : ℂ) * θ + 1 = 0 := by
      push_cast
      linear_combination hθ
    have hPowEqPowMul_2 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
    have matrixZMod_46 := weierstrassPIdentity_8 L θ hPowEqPowMul_2
      (latticeIff_11 L 1 hω hτ hIcoMembership) (elimCexp_2 L p a₀)
    refine mulIdentity_900 p 1 _ θ hτ (valueNeZero_447 (Or.inr rfl) hτ) hIcoMembership a b l
      (by linear_combination hN) (by simpa using hl) hAbsLeIdentity_6 L hω ha₀ ?_
    rw [weierstrassPInProof_12, matrixZMod_46]
    simp [corollariesInProof_9]
  · rcases hcaseImpl with ⟨-, hθ, hN, hl⟩ | ⟨h, -⟩
    swap
    · norm_num at h
    have hτ : expInProof_69 1728 ^ 2 + (0 : ℤ) * expInProof_69 1728 + 1 = 0 := by
      simp [expInProof_69]
    have hIcoMembership : θ ^ 2 + ((0 : ℤ) : ℂ) * θ + 1 = 0 := by
      push_cast
      linear_combination hθ
    have hIsNonarchimedeanBound : θ ^ 2 = -1 := by linear_combination hθ
    have matrixZMod_46 := weierstrassPIdentity_14 L θ hIsNonarchimedeanBound
      (latticeIff_11 L 0 hω hτ hIcoMembership) (elimCexp_2 L p a₀)
    refine mulIdentity_900 p 0 _ θ hτ (valueNeZero_447 (Or.inl rfl) hτ) hIcoMembership a b l
      (by linear_combination hN) (by simpa using hl) hAbsLeIdentity_6 L hω ha₀ ?_
    rw [weierstrassPInProof_12, matrixZMod_46]
    simp [corollariesInProof_9]

end Corollaries
