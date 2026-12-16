import P.AbcPolynomialMethod.Specialization.ClsPadicValRat

noncomputable section

namespace ExplicitBounds.SharpInequalityReduction

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem submoduleDepBound_8 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    submoduleDep p dep K ω γ ≤ submoduleDep p dep K ω γ' :=
  fun _ hQ => depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

theorem depMemSubmoduleDep_16 {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω γ := by
  refine submoduleDepBound_8 h ?_
  simpa using powMemDep (p := p) (ω := ω) (γ := 0) (Q := (0 : idealMvPowerSeries K dep)) (zero_mem _) 0

private theorem xMemMul {M M' N N' : Submodule K (idealMvPowerSeries K dep)} (hM : M ≤ M') (hN : N ≤ N')
    {x : idealMvPowerSeries K dep} (hx : x ∈ M * N) : x ∈ M' * N' :=
  (mul_le_mul' hM hN : M * N ≤ M' * N') hx

private theorem submoduleDepBound_18 {ω : ι → ℝ} (γ γ' : ℝ) :
    submoduleDep p dep K ω γ * submoduleDep p dep K ω γ' ≤ submoduleDep p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ hQ _ hR => mulMemDep hQ hR

theorem mulMemSubmoduleDep_4 {ω : ι → ℝ} {M : Submodule K (idealMvPowerSeries K dep)} {s t : ℝ} {x y : idealMvPowerSeries K dep}
    (hx : x ∈ M * submoduleDep p dep K ω s) (hy : y ∈ submoduleDep p dep K ω t) :
    x * y ∈ M * submoduleDep p dep K ω (s + t) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact mul_le_mul' le_rfl (submoduleDepBound_18 s t) h

theorem xMemSubmoduleDep_3 {ω : ι → ℝ} {M M' : Submodule K (idealMvPowerSeries K dep)} {s s' : ℝ} {x : idealMvPowerSeries K dep}
    (hM : M ≤ M') (hs : s ≤ s') (hx : x ∈ M * submoduleDep p dep K ω s) : x ∈ M' * submoduleDep p dep K ω s' :=
  mul_le_mul' hM (submoduleDepBound_8 hs) hx

theorem xMemSubmoduleDep_2 {ω : ι → ℝ} {M : Submodule K (idealMvPowerSeries K dep)} {s : ℝ} (hs : 0 ≤ s)
    {x : idealMvPowerSeries K dep} (hx : x ∈ M) : x ∈ M * submoduleDep p dep K ω s := by
  simpa using Submodule.mul_mem_mul hx (depMemSubmoduleDep_16 (p := p) (ω := ω) hs)

omit [Fact p.Prime] in
theorem xMemSubmodule_2 {ω : ι → ℝ} (S S' : Submodule K (idealMvPowerSeries K dep)) {s : ℝ} {x : idealMvPowerSeries K dep}
    (hx : x ∈ submoduleDep p dep K ω s) :
    x ∈ (Submodule.span K {(1 : idealMvPowerSeries K dep)} ⊔ S ⊔ S') * submoduleDep p dep K ω s := by
  have h1 : (1 : idealMvPowerSeries K dep) ∈ Submodule.span K {(1 : idealMvPowerSeries K dep)} ⊔ S ⊔ S' :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self 1))
  simpa using Submodule.mul_mem_mul h1 hx

private theorem yMemSubmodule_3 {N M : Submodule K (idealMvPowerSeries K dep)} (hNM : N ≤ M)
    {v a g Y : idealMvPowerSeries K dep} {k q s b : ℝ} (hvImpl : v - (1 + a * g) ∈ N * submoduleDep p dep K 1 k)
    (ha : a ∈ submoduleDep p dep K 1 1) (hY : Y ∈ submoduleDep p dep K 1 q) (hMulMemDep : g * Y ∈ M * submoduleDep p dep K 1 s)
    (hq : q ≤ b) (hs : s + 1 ≤ b) (hAddLeB : k + q ≤ b) :
    Y ∈ (Submodule.span K {v} ⊔ M) * submoduleDep p dep K 1 b := by
  rw [show Y = v * Y - (g * Y) * a - (v - (1 + a * g)) * Y by ring]
  refine sub_mem (sub_mem ?_ ?_) ?_
  · exact xMemMul le_sup_left (submoduleDepBound_8 hq)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) hY)
  · exact xMemSubmoduleDep_3 le_sup_right hs (mulMemSubmoduleDep_4 hMulMemDep ha)
  · exact xMemSubmoduleDep_3 (hNM.trans le_sup_right) hAddLeB (mulMemSubmoduleDep_4 hvImpl hY)

end

theorem xMemArithmetic_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → idealMvPowerSeries K fun _ : ι => n}
    {j : ℕ} {x : idealMvPowerSeries K fun _ : ι => n} (h1 : x ∈ submoduleDep p _ K 1 k) (h2 : x ∈ submoduleDep p _ K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ Arithmetic.submoduleInProof_15 p K n k r ⊔ Arithmetic.null p K n k r τ γ U
        j) *
      submoduleDep p _ K 1 k) :
    x ∈ Arithmetic.null p K n k r τ γ U (j + 1) := by
  rw [Arithmetic.null]
  exact Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem arithmeticBound_14 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {n k k' : ℕ}
    (hk : k ≤ k') (r : Pt p κ (idealMvPowerSeries K
        fun _ : ι => n)) : Arithmetic.submoduleInProof_15 p K n k r ≤ Arithmetic.submoduleInProof_15 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (submoduleDepBound_8 (Nat.cast_le.2 hk)))

theorem hkCastNonneg : PrimeSubmoduleCondition_5 := by
  intro p _ K _ ι κ φ n k k' r τ γ v a g h t w ℓ u 𝒳 hk _ hvImpl ha hg ht hw _ hℓ hSubmoduleDepIdentity_3 hSubmoduleSubmoduleIdentity depInProof_149 hX hgh depInProof_162
  have hk' : (2 * k + 2 : ℝ) ≤ k' := by exact_mod_cast hk
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN := arithmeticBound_14 (K := K) (ι := ι) (n := n) (show k ≤ k' by omega) r
  have hSubmoduleDepMembership_2 : ∀ Y, Y ∈ submoduleDep p _ K 1 k → Y ∈ submoduleDep p _ K τ (γ 0) →
      g * Y ∈ Arithmetic.submoduleInProof_15 p K n k r * submoduleDep p _ K 1 k → Y ∈ Arithmetic.null p K n k' r τ γ (explicitBounds_87 v
          u) 1 := by
    intro Y hY hYMemSubmoduleDep hMulMemDep
    refine xMemArithmetic_2 (j := 0) (submoduleDepBound_8 (by linarith) hY) hYMemSubmoduleDep ?_
    rintro (_ | _)
    · refine xMemSubmoduleDep_3 (sup_le (le_sup_left.trans le_sup_left)
        (hN.trans (le_sup_right.trans le_sup_left))) le_rfl ?_
      exact yMemSubmodule_3 le_rfl hvImpl ha hY hMulMemDep (by linarith) (by linarith)
        (by linarith)
    · exact xMemSubmodule_2 _ _ (submoduleDepBound_8 (by linarith) hY)
  have hNullEqBy : 𝒳 ≤ Arithmetic.null p K n k' r τ γ (explicitBounds_87 v u) 2 := by
    intro X depInProof_160
    refine xMemArithmetic_2 (j := 1) (submoduleDepBound_8 (by linarith) (hSubmoduleSubmoduleIdentity depInProof_160)) (depInProof_149 depInProof_160) ?_
    rintro (_ | f)
    · exact xMemSubmodule_2 _ _ (submoduleDepBound_8 (by linarith) (hSubmoduleSubmoduleIdentity depInProof_160))
    obtain ⟨B, hB, hY, hYMemSubmoduleDep, hMulMemDep⟩ := hX f X depInProof_160
    rw [show X = u f * B + (X - u f * B) by ring]
    refine add_mem ?_ (xMemSubmoduleDep_3 le_sup_right le_rfl
      (xMemSubmoduleDep_2 (by linarith) (hSubmoduleDepMembership_2 _ hY hYMemSubmoduleDep hMulMemDep)))
    exact xMemMul (le_sup_left.trans le_sup_left) (submoduleDepBound_8 (by linarith))
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (u f)) hB)
  refine xMemArithmetic_2 (j := 2) (submoduleDepBound_8 (by linarith) hℓ) hSubmoduleDepIdentity_3 ?_
  rintro (_ | _)
  · have hSubmoduleEqBy_6 : g * ℓ ∈ (𝒳 ⊔ Arithmetic.submoduleInProof_15 p K n k r ⊔ Submodule.span K {v}) * submoduleDep p _ K 1 (k +
      1) := by
      rw [show g * ℓ = (g * h) * t + v * (g * w) + (ℓ - (t * h + v * w)) * g by ring]
      refine add_mem (add_mem ?_ ?_) ?_
      · exact xMemSubmoduleDep_3 le_sup_left le_rfl (mulMemSubmoduleDep_4 hgh ht)
      · exact xMemMul le_sup_right le_rfl
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) (mulMemDep hg hw))
      · exact xMemSubmoduleDep_3 (le_sup_right.trans le_sup_left) (by linarith)
          (Submodule.mul_mem_mul depInProof_162 hg)
    refine xMemSubmoduleDep_3 ?_ le_rfl (yMemSubmodule_3
      (le_sup_right.trans le_sup_left) hvImpl ha hℓ hSubmoduleEqBy_6 (by linarith) (by linarith) (by linarith))
    exact sup_le (le_sup_left.trans le_sup_left) (sup_le (sup_le (hNullEqBy.trans le_sup_right)
      (hN.trans (le_sup_right.trans le_sup_left))) (le_sup_left.trans le_sup_left))
  · exact xMemSubmodule_2 _ _ (submoduleDepBound_8 (by linarith) hℓ)

end ExplicitBounds.SharpInequalityReduction
