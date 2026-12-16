module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ClsPadicValRat

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.IntegerPointTransfer
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem depBound_5 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : submoduleDep p dep K ω γ ≤ submoduleDep p dep K ω γ' :=
  fun _ hQ => depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

theorem depMembership_2 {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω γ := by
  have h0 : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω 0 := by
    simpa using powMemDep (p := p) (ω := ω) (γ := 0) (Q := (0 : idealMvPowerSeries K dep)) (zero_mem _) 0
  exact depBound_5 h h0

theorem xMemMul {M M' N N' : Submodule K (idealMvPowerSeries K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : idealMvPowerSeries K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  (mul_le_mul' hM hN : M * N ≤ M' * N') hx

theorem depBound_8 {ω : ι → ℝ} (γ γ' : ℝ) :
    submoduleDep p dep K ω γ * submoduleDep p dep K ω γ' ≤ submoduleDep p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ hQ _ hR => mulMemDep hQ hR

theorem mulMemDep_2 {ω : ι → ℝ} {M : Submodule K (idealMvPowerSeries K dep)} {s t : ℝ} {x y : idealMvPowerSeries K dep}
    (hx : x ∈ M * submoduleDep p dep K ω s) (hy : y ∈ submoduleDep p dep K ω t) : x * y ∈ M * submoduleDep p dep K ω (s + t) := by
  have := Submodule.mul_mem_mul hx hy
  rw [mul_assoc M] at this
  exact xMemMul le_rfl (depBound_8 s t) this

theorem xMemDep {ω : ι → ℝ} {M M' : Submodule K (idealMvPowerSeries K dep)} {s s' : ℝ} {x : idealMvPowerSeries K dep}
    (hM : M ≤ M') (hs : s ≤ s') (hx : x ∈ M * submoduleDep p dep K ω s) : x ∈ M' * submoduleDep p dep K ω s' :=
  xMemMul hM (depBound_5 hs) hx

theorem xMemDep_2 {ω : ι → ℝ} {M : Submodule K (idealMvPowerSeries K dep)} {s : ℝ} (hs : 0 ≤ s) {x : idealMvPowerSeries K dep}
    (hx : x ∈ M) : x ∈ M * submoduleDep p dep K ω s := by
  have h := Submodule.mul_mem_mul hx (depMembership_2 (p := p) (dep := dep) (K := K) (ω := ω) hs)
  rwa [mul_one] at h

omit [Fact p.Prime] in
theorem xMemSubmodule_2 {ω : ι → ℝ} (S S' : Submodule K (idealMvPowerSeries K dep)) {s : ℝ} {x : idealMvPowerSeries K dep}
    (hx : x ∈ submoduleDep p dep K ω s) : x ∈ (Submodule.span K {(1 : idealMvPowerSeries K dep)} ⊔ S ⊔ S') * submoduleDep p dep K ω s := by
  have h := Submodule.mul_mem_mul (Submodule.mem_sup_left (T := S') (Submodule.mem_sup_left (T := S)
    (Submodule.mem_span_singleton_self (R := K) (1 : idealMvPowerSeries K dep)))) hx
  rwa [one_mul] at h

theorem yMemSubmodule_3 {N M : Submodule K (idealMvPowerSeries K dep)} (hNM : N ≤ M) {v a g Y : idealMvPowerSeries K dep}
    {k q s b : ℝ} (hvImpl : v - (1 + a * g) ∈ N * submoduleDep p dep K 1 k) (ha : a ∈ submoduleDep p dep K 1 1)
    (hY : Y ∈ submoduleDep p dep K 1 q) (hMulMemDep : g * Y ∈ M * submoduleDep p dep K 1 s) (hq : q ≤ b) (hs : s + 1 ≤ b)
    (hAddLeB : k + q ≤ b) : Y ∈ (Submodule.span K {v} ⊔ M) * submoduleDep p dep K 1 b := by
  have e : Y = v * Y - (g * Y) * a - (v - (1 + a * g)) * Y := by ring
  rw [e]
  refine sub_mem (sub_mem ?_ ?_) ?_
  · exact xMemMul le_sup_left (depBound_5 hq)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) hY)
  · exact xMemDep le_sup_right hs (mulMemDep_2 hMulMemDep ha)
  · exact xMemDep (hNM.trans le_sup_right) hAddLeB (mulMemDep_2 hvImpl hY)
end

section maximalIdealEqLog
variable {φ R : Type} [One R] (v : R) (u : φ → R) (f : φ)
theorem vIdentity_64 : maximalIdealEqLog v u 0 none = v := rfl
theorem oneIdentity_428 : maximalIdealEqLog v u 0 (some f) = 1 := rfl
theorem oneIdentity_479 : maximalIdealEqLog v u 1 none = 1 := rfl
theorem arithmeticSubmoduleMatrixEq_2 : maximalIdealEqLog v u 1 (some f) = u f := rfl
theorem vIdentity_76 : maximalIdealEqLog v u 2 none = v := rfl
theorem oneIdentity_456 : maximalIdealEqLog v u 2 (some f) = 1 := rfl
end maximalIdealEqLog

theorem xMemArithmetic {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → idealMvPowerSeries K fun _ : ι => n} {j : ℕ}
    {x : idealMvPowerSeries K fun _ : ι => n} (h1 : x ∈ submoduleDep p _ K 1 k) (h2 : x ∈ submoduleDep p _ K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ submoduleInProof_15 p K n k r ⊔ null p K n k r τ γ U j) * submoduleDep p _ K 1 k) :
    x ∈ null p K n k r τ γ U (j + 1) := by
  rw [null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem unfoldSubmoduleLe {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {n k k' : ℕ} (hk : k ≤ k')
    (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) : submoduleInProof_15 p K n k r ≤ submoduleInProof_15 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (depBound_5 (Nat.cast_le.2 hk)))

theorem hkCastNonneg : PrimeSubmoduleCondition_5 := by
  intro p _ K _ ι κ φ n k k' r τ γ v a g h t w ℓ u 𝒳 hk _ hvImpl ha hg ht hw _ hℓ hSubmoduleDepIdentity_3 hSubmoduleSubmoduleIdentity depInProof_149 hX hgh depInProof_162
  have hk' : (2 * k + 2 : ℝ) ≤ k' := by exact_mod_cast hk
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN := unfoldSubmoduleLe (K := K) (ι := ι) (n := n) (show k ≤ k' by omega) r
  have hSubmoduleDepMembership_2 : ∀ f, ∀ X ∈ 𝒳, ∀ B ∈ submoduleDep p _ K 1 k, X - u f * B ∈ submoduleDep p _ K 1 k →
      X - u f * B ∈ submoduleDep p _ K τ (γ 0) → g * (X - u f * B) ∈ submoduleInProof_15 p K n k r * submoduleDep p _ K 1 k →
      X - u f * B ∈ null p K n k' r τ γ (maximalIdealEqLog v u) 1 := by
    intro f X _ B _ hY hYMemSubmoduleDep hMulMemDep
    refine xMemArithmetic (j := 0) (depBound_5 (by linarith) hY) hYMemSubmoduleDep ?_
    rintro (_ | f')
    · rw [vIdentity_64]
      have := yMemSubmodule_3 (b := k') le_rfl hvImpl ha hY hMulMemDep (by linarith) (by linarith) (by linarith)
      exact xMemDep (sup_le (le_sup_left.trans le_sup_left) (hN.trans (le_sup_right.trans le_sup_left)))
        le_rfl this
    · rw [oneIdentity_428]
      exact xMemSubmodule_2 _ _ (depBound_5 (by linarith) hY)
  have hNullEqBy : 𝒳 ≤ null p K n k' r τ γ (maximalIdealEqLog v u) 2 := by
    intro X depInProof_160
    refine xMemArithmetic (j := 1) (depBound_5 (by linarith) (hSubmoduleSubmoduleIdentity depInProof_160)) (depInProof_149 depInProof_160) ?_
    rintro (_ | f)
    · rw [oneIdentity_479]
      exact xMemSubmodule_2 _ _ (depBound_5 (by linarith) (hSubmoduleSubmoduleIdentity depInProof_160))
    · obtain ⟨B, hB, hY, hYMemSubmoduleDep, hMulMemDep⟩ := hX f X depInProof_160
      rw [arithmeticSubmoduleMatrixEq_2]
      have e : X = u f * B + (X - u f * B) := by ring
      rw [e]
      refine add_mem ?_ ?_
      · exact xMemMul (le_sup_left.trans le_sup_left) (depBound_5 (by linarith))
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (u f)) hB)
      · exact xMemDep le_sup_right le_rfl
          (xMemDep_2 (by linarith) (hSubmoduleDepMembership_2 f X depInProof_160 B hB hY hYMemSubmoduleDep hMulMemDep))
  refine xMemArithmetic (j := 2) (depBound_5 (by linarith) hℓ) hSubmoduleDepIdentity_3 ?_
  rintro (_ | f)
  · rw [vIdentity_76]
    have hSubmoduleEqBy_6 : g * ℓ ∈ (𝒳 ⊔ submoduleInProof_15 p K n k r ⊔ Submodule.span K {v}) * submoduleDep p _ K 1 (k + 1) := by
      have e : g * ℓ = (g * h) * t + v * (g * w) + (ℓ - (t * h + v * w)) * g := by ring
      rw [e]
      refine add_mem (add_mem ?_ ?_) ?_
      · exact xMemDep le_sup_left le_rfl (mulMemDep_2 hgh ht)
      · exact xMemMul le_sup_right le_rfl
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) (mulMemDep hg hw))
      · exact xMemDep ((le_sup_right).trans le_sup_left) (by linarith)
          (Submodule.mul_mem_mul depInProof_162 hg)
    have := yMemSubmodule_3 (b := k') (le_sup_right.trans le_sup_left) hvImpl ha hℓ hSubmoduleEqBy_6
      (by linarith) (by linarith) (by linarith)
    refine xMemDep ?_ le_rfl this
    refine sup_le (le_sup_left.trans le_sup_left) (sup_le (sup_le ?_ ?_) (le_sup_left.trans le_sup_left))
    · exact hNullEqBy.trans le_sup_right
    · exact hN.trans (le_sup_right.trans le_sup_left)
  · rw [oneIdentity_456]
    exact xMemSubmodule_2 _ _ (depBound_5 (by linarith) hℓ)

end Arithmetic.WittVectorMethod.IntegerPointTransfer
