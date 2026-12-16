import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SubIffIdeal

namespace ChartsAndUniformization.NatCastPosMemZmultiplesIffTheory

open Matrix MvPolynomial ThetaCharacteristics.K
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r m : ℕ} {e : ℚ → k} {θ : ZmultiplesCarrier n → k}
  {a b c l : ZmultiplesCarrier n}

omit [Fintype n] [DecidableEq n] in
theorem zModIff : a ∈ submoduleInProof_19 n ↔ (∀ i, ∃ z : ℤ, a.1 i = z) ∧ ∀ i, ∃ z : ℤ, a.2 i = z := by
  simp [submoduleInProof_19, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff, eq_comm]

omit [DecidableEq n] in
theorem zIdentity_25 {u v : n → ℚ} (hu : ∀ i, ∃ z : ℤ, u i = z) (hvImpl : ∀ i, ∃ z : ℤ, v i = z) :
    ∃ z : ℤ, u ⬝ᵥ v = z := by
  choose s hs using hu
  choose t ht using hvImpl
  exact ⟨∑ i, s i * t i, by simp [dotProduct, hs, ht]⟩

omit [DecidableEq n] in
theorem zIdentity_10 (ha : a ∈ submoduleInProof_19 n) (hb : b ∈ submoduleInProof_19 n) : ∃ z : ℤ, subIsSymm a b = z := by
  obtain ⟨s, hs⟩ := zIdentity_25 (zModIff.1 ha).1 (zModIff.1 hb).2
  obtain ⟨t, ht⟩ := zIdentity_25 (zModIff.1 ha).2 (zModIff.1 hb).1
  exact ⟨s - t, by rw [subIsSymm, hs, ht, Int.cast_sub]⟩

omit [Fintype n] [DecidableEq n] in
theorem up {M N : ℕ} (h : M ∣ N) (ha : M • a ∈ submoduleInProof_19 n) : N • a ∈ submoduleInProof_19 n := by
  obtain ⟨c, rfl⟩ := h
  rw [mul_comm, mul_smul]
  exact nsmul_mem ha c

omit [Fintype n] [DecidableEq n] in
theorem castNeZeroFieldSimpMem (hm : m ≠ 0) (b : toLexInProof n m) : m • natDegreeEqEval b ∈ submoduleInProof_19 n := by
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  exact zModIff.2 ⟨fun i => ⟨b.1 i, by simp [natDegreeEqEval]; field_simp⟩, fun i => ⟨b.2 i, by simp [natDegreeEqEval]; field_simp⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem subMembership_4 (hm : m ≠ 0) (h : m • c ∈ submoduleInProof_19 n) : ∃ b : toLexInProof n m, c - natDegreeEqEval b ∈ submoduleInProof_19 n := by
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have : ∀ x : ℚ, (∃ z : ℤ, m • x = z) → ∃ y : Fin m, ∃ z : ℤ, x - y / m = z := by
    rintro x ⟨z, hz⟩
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z (Int.natCast_ne_zero.2 hm))
    have := Int.emod_lt_of_pos z (Int.natCast_pos.2 (Nat.pos_of_ne_zero hm))
    refine ⟨⟨y, by omega⟩, z / m, ?_⟩
    have e := Int.emod_add_mul_ediv z m
    rw [hy] at e
    have e' : (y : ℚ) + m * (z / m : ℤ) = z := by exact_mod_cast e
    rw [nsmul_eq_mul] at hz
    field_simp
    linear_combination hz - e'
  choose s hs using fun i => this _ ((zModIff.1 h).1 i)
  choose t ht using fun i => this _ ((zModIff.1 h).2 i)
  exact ⟨(s, t), zModIff.2 ⟨hs, ht⟩⟩

theorem mulEqPow_12 (h : EvenSubmoduleCardZmultiplesData r e θ) (z : ℤ) (s : ℚ) : e (z * s) = e s ^ z ∧ e s ≠ 0 := by
  have e0 : e 0 = 1 := by
    have := h.add 1 0
    rw [add_zero, h.one] at this
    linear_combination this
  let ε : Multiplicative ℚ →* k := ⟨⟨fun x => e x.toAdd, e0⟩, fun x y => h.add _ _⟩
  exact ⟨by simpa [ε] using map_zpow ε (.ofAdd s) z,
    left_ne_zero_of_mul_eq_one ((h.add s (-s)).symm.trans (by rw [add_neg_cancel, e0]))⟩

end ChartsAndUniformization.NatCastPosMemZmultiplesIffTheory
