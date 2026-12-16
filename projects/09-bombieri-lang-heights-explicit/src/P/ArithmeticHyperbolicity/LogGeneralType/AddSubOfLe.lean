import P.ArithmeticHyperbolicity.ModelsAndBlowups.HyperbolicFiniteCondition

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting Filter Topology

namespace Arithmetic.Hyperbolic

namespace NumZeroExistsLtOfCsInfLtTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

variable (k) in
def addSubOfLe {N : ℕ} (x : Fin N → K) (ξ : Fin n → K) : Set ℝ :=
  {q | ∃ (m j : ℕ) (s : K), 0 < m ∧ s ≠ 0 ∧ WittVectorMvPolynomialCondition k x ξ ((n + 2) * m) j s ∧ q = j / m}

theorem oneLeQ {N : ℕ} {x : Fin N → K} {ξ : Fin n → K}
    (hno : ∀ (m j : ℕ) (s : K), j < m → s ≠ 0 → ¬ WittVectorMvPolynomialCondition k x ξ ((n + 2) * m) j s) {q : ℝ}
    (hq : q ∈ addSubOfLe k x ξ) : 1 ≤ q := by
  obtain ⟨m, j, s, hm, hs, hsecImpl, rfl⟩ := hq
  have hmjImpl : m ≤ j := not_lt.1 fun h => hno m j s h hs hsecImpl
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm', one_mul]
  exact_mod_cast hmjImpl

theorem notBddBelowCsInfLe {N : ℕ} {x : Fin N → K} {ξ : Fin n → K} {m j : ℕ} {s : K} (hm : 0 < m)
    (hj : (j : ℝ) < m * sInf (addSubOfLe k x ξ)) (hs : s ≠ 0) :
    ¬ WittVectorMvPolynomialCondition k x ξ ((n + 2) * m) j s := by
  intro hsecImpl
  have hbdd : BddBelow (addSubOfLe k x ξ) := ⟨0, fun q hq => by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hq
    positivity⟩
  have hle := csInf_le hbdd (⟨m, j, s, hm, hs, hsecImpl, rfl⟩ : (j : ℝ) / m ∈ addSubOfLe k x ξ)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm'] at hle
  linarith [mul_comm (sInf (addSubOfLe k x ξ)) (m : ℝ)]

theorem oneLeLog_7 {a τ : ℝ} {m E : ℕ} (ha : 1 ≤ a) (inlInProof_57 : 0 < τ) (hτ1 : τ ≤ 1)
    (hm : (E + 2 : ℝ) ≤ m * τ) :
    ⌈(m : ℝ) * a⌉₊ - 1 ≤ ⌈(m : ℝ) * (a + τ)⌉₊ + E ∧
      ((⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1) : ℕ) : ℝ) ≤ 2 * m * τ ∧
      ((⌈(m : ℝ) * (a + τ)⌉₊ + E + 1 : ℕ) : ℝ) ≤ m * (a + 2) ∧
      ((⌈(m : ℝ) * a⌉₊ - 1 : ℕ) : ℝ) < m * a := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hE : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have realInProof_106 : (m : ℝ) * τ ≤ m := mul_le_of_le_one_right hm0 hτ1
  have hpos : 0 < (m : ℝ) * a := by nlinarith
  have hc1 : 1 ≤ ⌈(m : ℝ) * a⌉₊ := Nat.ceil_pos.2 hpos
  have hmono : ⌈(m : ℝ) * a⌉₊ ≤ ⌈(m : ℝ) * (a + τ)⌉₊ := Nat.ceil_mono (by nlinarith)
  have hle : ⌈(m : ℝ) * a⌉₊ - 1 ≤ ⌈(m : ℝ) * (a + τ)⌉₊ + E := by omega
  have h1 : (m : ℝ) * a ≤ ⌈(m : ℝ) * a⌉₊ := Nat.le_ceil _
  have h2 : (⌈(m : ℝ) * (a + τ)⌉₊ : ℝ) < m * (a + τ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : (⌈(m : ℝ) * a⌉₊ : ℝ) < m * a + 1 := Nat.ceil_lt_add_one hpos.le
  have hexpImpl : (m : ℝ) * (a + τ) = m * a + m * τ := by ring
  refine ⟨hle, ?_, ?_, ?_⟩
  · rw [Nat.cast_sub hle, Nat.cast_sub hc1]
    push_cast
    linarith
  · push_cast
    linarith
  · rw [Nat.cast_sub hc1]
    push_cast
    linarith

end NumZeroExistsLtOfCsInfLtTheory

open NumZeroExistsLtOfCsInfLtTheory in
theorem hconeHbound : ArithmeticHyperbolicCondition_30 := by
  intro intermediateFieldInProof_132 hGT hSC hMulEqE locInProof_63 hDe hPW submoduleFrame_2 k K _ _ _ _ n Y C h hn htrImpl hcone hh hbound
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨ξ, D, l, ζ, hN⟩ := intermediateFieldInProof_132 k K n Y htrImpl
  obtain ⟨t, Δ, Z, u, zetaInProof_5, hptImpl⟩ := hMulEqE k K n Y C ξ D l ζ h hcone hN hh
  by_contra hnot
  have hno : ∀ (m j : ℕ) (s : K), j < m → s ≠ 0 → ¬ WittVectorMvPolynomialCondition k Y.x ξ ((n + 2) * m) j s :=
    fun m j s hjm hs hsecImpl => hnot (hGT k K n Y ξ D l ζ hN m j s hjm hs hsecImpl)
  obtain ⟨hex, C', hC'⟩ := hSC k K n Y ξ hn hN.1
  have hNeInProof : (addSubOfLe k Y.x ξ).Nonempty := by
    obtain ⟨j, s, hs, hsecImpl⟩ := hex ((n + 2) * 1)
    exact ⟨_, 1, j, s, one_pos, hs, hsecImpl, rfl⟩
  set a := sInf (addSubOfLe k Y.x ξ)
  have ha1Impl : 1 ≤ a := le_csInf hNeInProof fun q hq => oneLeQ hno hq
  have hlowImpl : ∀ δ' > a - 1, ∃ g : MvPolynomial (Fin n) ℂ, g ≠ 0 ∧
      ∀ p ∈ Z.pts, MvPolynomial.eval p.1 g ≠ 0 → C.SpaceAnalyticOnNhdCondition δ' (u.valuationIdentity_4 p) := by
    intro δ' hLe_2
    obtain ⟨q, ⟨m, j, s, hm, hs, hsecImpl, rfl⟩, hq⟩ :=
      exists_lt_of_csInf_lt hNeInProof (show a < 1 + δ' by linarith)
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hj : (j : ℝ) ≤ (1 + δ') * m := by
      rw [div_lt_iff₀ hm'] at hq
      exact hq.le
    exact locInProof_63 k K n Y C ξ t Δ Z u m j s δ' hcone zetaInProof_5 hm hj hs hsecImpl
  have hderiv : ∀ p ∈ Z.pts, ∃ D, ∀ᶠ x in 𝓝 (u.valuationIdentity_4 p), C.DerivCondition x D :=
    fun p hp => hbound _ (u.frame p hp).1 (hptImpl p hp)
  obtain ⟨w, A, hw, hValuationEqBy_2⟩ := hPW Y.M n C Z u (a - 1) hn (by linarith) hderiv hlowImpl
  have hLogBound_88 : ∀ p ∈ Z.pts, w p ≤ A + a * Real.log (1 + detIdentity p.1) -
      ((n + 2 : ℕ) : ℝ) * Real.log (detIdentity (Z.matrixIdentity_3 (u.num 0) u.e p)) := fun p hp => by
    have hp' := hValuationEqBy_2 p hp
    rwa [show 1 + (a - 1) = a by ring] at hp'
  have hC0Impl : (0 : ℝ) ≤ 2 * C' * (a + 2) ^ (n - 1) + 1 := by positivity
  obtain ⟨τ, ⟨inlInProof_57, hτ1⟩, E, logHeightLeFinrank⟩ := submoduleFrame_2 n Y.M u.e (n + 2) Z (u.num 0) w a A hn (by linarith)
    u.num_zero hw hLogBound_88 (2 * C' * (a + 2) ^ (n - 1) + 1).toNNReal
  obtain ⟨m, ⟨r, S, hr, hS, hNatDegreeIdentity_15⟩, hmN⟩ :=
    (logHeightLeFinrank.and (eventually_ge_atTop ⌈((E : ℝ) + 2) / τ⌉₊)).exists
  have realInProof_106 : ((E : ℝ) + 2) ≤ m * τ := by
    have hCeilLeIdentity := Nat.ceil_le.1 hmN
    rwa [div_le_iff₀ inlInProof_57] at hCeilLeIdentity
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.cast_zero, zero_mul] at realInProof_106
    linarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)]
  obtain ⟨s, hFieldIdentity_2, hAddSubOfLe⟩ := hDe k K n Y.M Y.x C ξ t Δ Z u ((n + 2) * m)
    (⌈(m : ℝ) * (a + τ)⌉₊ + E) r S zetaInProof_5 hS hNatDegreeIdentity_15
  obtain ⟨hle, hi, hj1, hj0⟩ := oneLeLog_7 ha1Impl inlInProof_57 hτ1 realInProof_106
  have hzeroImpl : ∀ t', WittVectorMvPolynomialCondition k Y.x ξ ((n + 2) * m) (⌈(m : ℝ) * a⌉₊ - 1) t' → t' = 0 := by
    intro t' ht'
    by_contra ht0Impl
    exact notBddBelowCsInfLe hm0 hj0 ht0Impl ht'
  have hcountImpl := hC' ((n + 2) * m) (⌈(m : ℝ) * a⌉₊ - 1)
    (⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1)) r s hzeroImpl hFieldIdentity_2
    (by rw [Nat.add_sub_of_le hle]; exact hAddSubOfLe)
  rw [Nat.add_sub_of_le hle] at hcountImpl
  have h1 : (r : ℝ) ≤ (C' : ℝ) * ((⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1) : ℕ) : ℝ) *
      ((⌈(m : ℝ) * (a + τ)⌉₊ + E + 1 : ℕ) : ℝ) ^ (n - 1) := by exact_mod_cast hcountImpl
  have h2 : (r : ℝ) ≤ C' * (2 * m * τ) * (m * (a + 2)) ^ (n - 1) :=
    h1.trans (by gcongr)
  have hmn : (m : ℝ) ^ n = m * m ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [Real.coe_toNNReal _ hC0Impl] at hr
  have hInrIdentity_2 : 0 < τ * (m : ℝ) ^ n := by positivity
  have key : (2 * C' * (a + 2) ^ (n - 1) + 1) * τ * (m : ℝ) ^ n ≤
      2 * C' * (a + 2) ^ (n - 1) * τ * (m : ℝ) ^ n :=
    calc _ ≤ (r : ℝ) := hr
      _ ≤ C' * (2 * m * τ) * (m * (a + 2)) ^ (n - 1) := h2
      _ = _ := by rw [mul_pow, hmn]; ring
  nlinarith

end Arithmetic.Hyperbolic
