import P.ArithmeticHyperbolicity.LogGeneralType.BirationalData
import P.ArithmeticHyperbolicity.LogGeneralType.AddSubOfLe

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting Filter Topology

namespace Arithmetic.Hyperbolic.Log

namespace NumZeroExistsLtOfCsInfLtTheory_2

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

variable (k) in
def addSubOfLe {N : ℕ} (W : ℕ) (x : Fin N → K) (ξ : Fin n → K) : Set ℝ :=
  {q | ∃ (m j : ℕ) (s : K), 0 < m ∧ s ≠ 0 ∧ WittVectorMvPolynomialCondition k x ξ (W * m) j s ∧ q = j / m}

theorem oneLeQ {N W : ℕ} {x : Fin N → K} {ξ : Fin n → K}
    (hno : ∀ (m j : ℕ) (s : K), j < m → s ≠ 0 → ¬ WittVectorMvPolynomialCondition k x ξ (W * m) j s) {q : ℝ}
    (hq : q ∈ addSubOfLe k W x ξ) : 1 ≤ q := by
  obtain ⟨m, j, s, hm, hs, hsecImpl, rfl⟩ := hq
  have hmjImpl : m ≤ j := not_lt.1 fun h => hno m j s h hs hsecImpl
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm', one_mul]
  exact_mod_cast hmjImpl

theorem notBddBelowCsInfLe {N W : ℕ} {x : Fin N → K} {ξ : Fin n → K} {m j : ℕ} {s : K} (hm : 0 < m)
    (hj : (j : ℝ) < m * sInf (addSubOfLe k W x ξ)) (hs : s ≠ 0) :
    ¬ WittVectorMvPolynomialCondition k x ξ (W * m) j s := by
  intro hsecImpl
  have hbdd : BddBelow (addSubOfLe k W x ξ) := ⟨0, fun q hq => by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hq
    positivity⟩
  have hle := csInf_le hbdd (⟨m, j, s, hm, hs, hsecImpl, rfl⟩ : (j : ℝ) / m ∈ addSubOfLe k W x ξ)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm'] at hle
  linarith [mul_comm (sInf (addSubOfLe k W x ξ)) (m : ℝ)]

theorem leAntisymmNotLt {a τ : ℝ} {n m E r C' : ℕ} (hn : 0 < n) (ha : 1 ≤ a) (inlInProof_57 : 0 < τ) (hτ1 : τ ≤ 1)
    (realInProof_106 : (E + 2 : ℝ) ≤ m * τ) (hr : (2 * C' * (a + 2) ^ (n - 1) + 1) * τ * (m : ℝ) ^ n ≤ r)
    (hcountImpl : r ≤ C' * (⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1)) *
      (⌈(m : ℝ) * (a + τ)⌉₊ + E + 1) ^ (n - 1)) :
    False := by
  obtain ⟨-, hi, hj1, -⟩ := NumZeroExistsLtOfCsInfLtTheory.oneLeLog_7 (E := E) ha inlInProof_57 hτ1 realInProof_106
  have hm0 : (0 : ℝ) < m := by
    by_contra h0
    have : (m : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg m)
    rw [this, zero_mul] at realInProof_106
    linarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)]
  have h1 : (r : ℝ) ≤ (C' : ℝ) * ((⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1) : ℕ) : ℝ) *
      ((⌈(m : ℝ) * (a + τ)⌉₊ + E + 1 : ℕ) : ℝ) ^ (n - 1) := by exact_mod_cast hcountImpl
  have h2 : (r : ℝ) ≤ C' * (2 * m * τ) * (m * (a + 2)) ^ (n - 1) :=
    h1.trans (by gcongr)
  have hmn : (m : ℝ) ^ n = m * m ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hInrIdentity_2 : 0 < τ * (m : ℝ) ^ n := by positivity
  have key : (2 * C' * (a + 2) ^ (n - 1) + 1) * τ * (m : ℝ) ^ n ≤
      2 * C' * (a + 2) ^ (n - 1) * τ * (m : ℝ) ^ n :=
    calc _ ≤ (r : ℝ) := hr
      _ ≤ C' * (2 * m * τ) * (m * (a + 2)) ^ (n - 1) := h2
      _ = _ := by rw [mul_pow, hmn]; ring
  nlinarith

end NumZeroExistsLtOfCsInfLtTheory_2

open NumZeroExistsLtOfCsInfLtTheory_2 NumZeroExistsLtOfCsInfLtTheory in
theorem hboundCharZero : ArithmeticHyperbolicCondition_28 := by
  intro hSC submoduleFrame_2 hPW hMulEqE locInProof_63 hDe k K _ _ _ _ n Y C ω ε ξ D l ζ h hn pairInProof_27 hN hh hbound
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨t, Δ, Z, u, zetaInProof_5, hptImpl⟩ := hMulEqE k K n Y C ω ε ξ D l ζ h pairInProof_27 hN hh
  obtain ⟨W, hW⟩ : ∃ W : ℕ, (n + 1) * (C.k + 1) + 1 = W := ⟨_, rfl⟩
  rw [hW]
  by_contra hnot
  have hno : ∀ (m j : ℕ) (s : K), j < m → s ≠ 0 → ¬ WittVectorMvPolynomialCondition k Y.x ξ (W * m) j s :=
    fun m j s hjm hs hsecImpl => hnot ⟨m, j, s, hjm, hs, hsecImpl⟩
  obtain ⟨hex, C', hC'⟩ := hSC k K n Y ξ hn hN.1
  have hNeInProof : (addSubOfLe k W Y.x ξ).Nonempty := by
    obtain ⟨j, s, hs, hsecImpl⟩ := hex (W * 1)
    exact ⟨_, 1, j, s, one_pos, hs, hsecImpl, rfl⟩
  set a := sInf (addSubOfLe k W Y.x ξ)
  have ha1Impl : 1 ≤ a := le_csInf hNeInProof fun q hq => oneLeQ hno hq
  have hlowImpl : ∀ δ' > a - 1, ∃ g : MvPolynomial (Fin n) ℂ, g ≠ 0 ∧
      ∀ p ∈ Z.pts, MvPolynomial.eval p.1 g ≠ 0 → C.SpaceAnalyticOnNhdCondition δ' (Z.matrixIdentity_3 u.num 1 p) := by
    intro δ' hLe_2
    obtain ⟨q, ⟨m, j, s, hm, hs, hsecImpl, rfl⟩, hq⟩ :=
      exists_lt_of_csInf_lt hNeInProof (show a < 1 + δ' by linarith)
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hj : (j : ℝ) ≤ (1 + δ') * m := by
      rw [div_lt_iff₀ hm'] at hq
      exact hq.le
    exact locInProof_63 k K n Y C ξ t Δ Z u m j s δ' pairInProof_27.1 zetaInProof_5 hm hj hs (hW ▸ hsecImpl)
  have hderiv : ∀ p ∈ Z.pts, ∃ D, ∀ᶠ x in 𝓝 (Z.matrixIdentity_3 u.num 1 p), C.DerivCondition x D :=
    fun p hp => hbound _ (u.basis p hp).1 (hptImpl p hp)
  obtain ⟨w, A, hw, hValuationEqBy_2⟩ := hPW Y.M n C Z u (a - 1) hn (by linarith) hderiv hlowImpl
  have hLogBound_88 : ∀ p ∈ Z.pts, w p ≤ A + a * Real.log (1 + detIdentity p.1) -
      (W : ℝ) * Real.log (detIdentity (Z.matrixIdentity_3 u.num 1 p)) := fun p hp => by
    have hp' := hValuationEqBy_2 p hp
    rwa [show 1 + (a - 1) = a by ring, hW] at hp'
  have hC0Impl : (0 : ℝ) ≤ 2 * C' * (a + 2) ^ (n - 1) + 1 := by positivity
  obtain ⟨τ, ⟨inlInProof_57, hτ1⟩, E, logHeightLeFinrank⟩ := submoduleFrame_2 n Y.M 1 W Z u.num w a A hn (by linarith)
    u.num_zero hw hLogBound_88 (2 * C' * (a + 2) ^ (n - 1) + 1).toNNReal
  obtain ⟨m, ⟨r, S, hr, hS, hNatDegreeIdentity_15⟩, hmN⟩ :=
    (logHeightLeFinrank.and (eventually_ge_atTop ⌈((E : ℝ) + 2) / τ⌉₊)).exists
  have realInProof_106 : ((E : ℝ) + 2) ≤ m * τ := by
    have hCeilLeIdentity := Nat.ceil_le.1 hmN
    rwa [div_le_iff₀ inlInProof_57] at hCeilLeIdentity
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.cast_zero, zero_mul] at realInProof_106
    linarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)]
  obtain ⟨s, hFieldIdentity_2, hAddSubOfLe⟩ := hDe k K n Y.M Y.x C ξ t Δ Z u (W * m)
    (⌈(m : ℝ) * (a + τ)⌉₊ + E) r S zetaInProof_5 hS hNatDegreeIdentity_15
  obtain ⟨hle, -, -, hj0⟩ := oneLeLog_7 ha1Impl inlInProof_57 hτ1 realInProof_106
  have hzeroImpl : ∀ t', WittVectorMvPolynomialCondition k Y.x ξ (W * m) (⌈(m : ℝ) * a⌉₊ - 1) t' → t' = 0 := by
    intro t' ht'
    by_contra ht0Impl
    exact notBddBelowCsInfLe (k := k) (W := W) (x := Y.x) (ξ := ξ) hm0 hj0 ht0Impl ht'
  have hcountImpl := hC' (W * m) (⌈(m : ℝ) * a⌉₊ - 1)
    (⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1)) r s hzeroImpl hFieldIdentity_2
    (by rw [Nat.add_sub_of_le hle]; exact hAddSubOfLe)
  rw [Nat.add_sub_of_le hle] at hcountImpl
  rw [Real.coe_toNNReal _ hC0Impl] at hr
  exact leAntisymmNotLt hn ha1Impl inlInProof_57 hτ1 realInProof_106 hr hcountImpl

end Arithmetic.Hyperbolic.Log
