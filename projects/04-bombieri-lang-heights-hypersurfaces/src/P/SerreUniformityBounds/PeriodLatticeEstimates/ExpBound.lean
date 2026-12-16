module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CorollariesCondition2

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory_2

open AbcStatement Real Module Matrix Complex
open scoped Classical

namespace PrimePeriodPairCondition_3

noncomputable def toAffinePoint_3 (Λ : PeriodPair) (v : Fin 2 → ℤ) : ℂ := v 0 * Λ.ω₁ + v 1 * Λ.ω₂

theorem valueNeZero_379 (Λ : PeriodPair) {v : Fin 2 → ℤ} (hvImpl : v ≠ 0) : toAffinePoint_3 Λ v ≠ 0 := by
  intro h
  have h2 := (LinearIndependent.pair_iff.mp Λ.indep) (v 0 : ℝ) (v 1 : ℝ)
    (by simpa [Complex.real_smul, toAffinePoint_3] using h)
  apply hvImpl
  funext i
  fin_cases i
  · exact_mod_cast h2.1
  · exact_mod_cast h2.2

noncomputable def latticePeriodPair_2 (Λ : PeriodPair) : (Fin 2 → ℤ) ≃ Λ.lattice :=
  Λ.latticeBasis.equivFun.symm.toEquiv

theorem latticeIdentity_9 (Λ : PeriodPair) (v : Fin 2 → ℤ) :
    ((latticePeriodPair_2 Λ v : Λ.lattice) : ℂ) = toAffinePoint_3 Λ v := by
  simp [latticePeriodPair_2, toAffinePoint_3, Basis.equivFun_symm_apply, Fin.sum_univ_two, zsmul_eq_mul]

def periodPair_32 (p : ℕ) (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ) : Fin 2 → ℤ :=
  fun i => ((a i).val : ℤ) - p * m i

theorem elimCexpIdentity_3 (p : ℕ) [NeZero p] (Λ : PeriodPair) (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ) :
    elimCexp Λ a - toAffinePoint_3 Λ m = toAffinePoint_3 Λ (periodPair_32 p a m) / p := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [elimCexp, toAffinePoint_3, periodPair_32]
  field_simp
  push_cast
  ring

theorem xIdentity_201 {p : ℕ} [NeZero p] {x y : ZMod p} {m n : ℤ}
    (h : (x.val : ℤ) - p * m = y.val - p * n) : x = y ∧ m = n := by
  have hx : (x.val : ℤ) < p := by exact_mod_cast ZMod.val_lt x
  have hy : (y.val : ℤ) < p := by exact_mod_cast ZMod.val_lt y
  have hp : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hmn : m = n := by
    rcases lt_trichotomy m n with h1 | h1 | h1
    · have : m + 1 ≤ n := h1
      nlinarith
    · exact h1
    · have : n + 1 ≤ m := h1
      nlinarith
  subst hmn
  refine ⟨ZMod.val_injective p ?_, rfl⟩
  have : (x.val : ℤ) = y.val := by linarith
  exact_mod_cast this

theorem valueNeZero_377 {p : ℕ} [NeZero p] {a : Fin 2 → ZMod p} (ha : a ≠ 0) (m : Fin 2 → ℤ) :
    periodPair_32 p a m ≠ 0 := by
  intro h
  apply ha
  funext i
  have hi := congrFun h i
  simp only [periodPair_32, Pi.zero_apply] at hi
  exact (xIdentity_201 (p := p) (x := a i) (y := 0) (m := m i) (n := 0) (by
    rw [ZMod.val_zero]; push_cast; linarith)).1

theorem injectiveZMod_12 (p : ℕ) [NeZero p] :
    Function.Injective fun x : (Fin 2 → ZMod p) × (Fin 2 → ℤ) => periodPair_32 p x.1 x.2 := by
  rintro ⟨a, m⟩ ⟨b, n⟩ h
  have hi : ∀ i, a i = b i ∧ m i = n i := fun i => xIdentity_201 (congrFun h i)
  simp only [Prod.mk.injEq]
  exact ⟨funext fun i => (hi i).1, funext fun i => (hi i).2⟩

noncomputable def expBound (Λ : PeriodPair) (v : Fin 2 → ℤ) : ℝ :=
  if (1 : ℝ) ≤ ‖v‖ then ‖v 0 * Λ.ω₁ + v 1 * Λ.ω₂‖⁻¹ ^ 4 else 0

theorem logNonneg_5 (Λ : PeriodPair) (v : Fin 2 → ℤ) : 0 ≤ expBound Λ v := by
  unfold expBound; split_ifs <;> positivity

theorem expBoundEqNorm (Λ : PeriodPair) {v : Fin 2 → ℤ} (hvImpl : v ≠ 0) :
    expBound Λ v = ‖toAffinePoint_3 Λ v‖⁻¹ ^ 4 := by
  have h1 : (1 : ℝ) ≤ ‖v‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hvImpl
    have hi' : (1 : ℝ) ≤ |(v i : ℝ)| := by
      have : 1 ≤ |v i| := Int.one_le_abs hi
      exact_mod_cast this
    calc (1 : ℝ) ≤ |(v i : ℝ)| := hi'
      _ = ‖v i‖ := (Int.norm_eq_abs _).symm
      _ ≤ ‖v‖ := norm_le_pi_norm v i
  simp [expBound, h1, toAffinePoint_3]

theorem expGt_24 (Λ : PeriodPair) : Summable (expBound Λ) := by
  have hL : Summable fun z : Λ.lattice => ‖z‖ ^ (-4 : ℤ) :=
    ZLattice.summable_norm_zpow Λ.lattice (-4) (by simp)
  have hc : Summable fun v : Fin 2 → ℤ => ‖toAffinePoint_3 Λ v‖ ^ (-4 : ℤ) := by
    have := (latticePeriodPair_2 Λ).summable_iff.mpr hL
    refine this.congr fun v => ?_
    simp [Function.comp, latticeIdentity_9]
  refine Summable.of_nonneg_of_le (logNonneg_5 Λ) (fun v => ?_) hc
  unfold expBound
  split_ifs
  · simp [toAffinePoint_3, _root_.zpow_neg, inv_pow]
  · positivity

theorem injectiveInProof_261 (p : ℕ) [NeZero p] (a : Fin 2 → ZMod p) :
    Function.Injective (periodPair_32 p a) := fun m n h =>
  congrArg Prod.snd (injectiveZMod_12 p (a₁ := (a, m)) (a₂ := (a, n)) h)

theorem genIdentity_11 (hS : PeriodPairLatticeCondition_7) (p : ℕ) [NeZero p] (Λ : PeriodPair) {a : Fin 2 → ZMod p}
    (ha : a ≠ 0) : ‖6 * Λ.weierstrassP (elimCexp Λ a) ^ 2 - Λ.g₂ / 2‖ ≤
      6 * p ^ 4 * ∑' m, expBound Λ (periodPair_32 p a m) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hz : elimCexp Λ a ∉ Λ.lattice := by
    intro hz
    obtain ⟨m, hm⟩ := (latticePeriodPair_2 Λ).surjective ⟨_, hz⟩
    have h1 : elimCexp Λ a - toAffinePoint_3 Λ m = 0 := by
      rw [← latticeIdentity_9, hm, sub_self]
    rw [elimCexpIdentity_3] at h1
    exact div_ne_zero (valueNeZero_379 Λ (valueNeZero_377 ha m)) hp h1
  have hsum := (latticePeriodPair_2 Λ).hasSum_iff.mpr (hS Λ _ hz)
  have htermImpl : ∀ m, ‖((fun ω : Λ.lattice => 6 / (elimCexp Λ a - ω) ^ 4) ∘ latticePeriodPair_2 Λ) m‖ =
      6 * p ^ 4 * expBound Λ (periodPair_32 p a m) := by
    intro m
    have hL := valueNeZero_379 Λ (valueNeZero_377 ha m)
    simp only [Function.comp, latticeIdentity_9]
    rw [elimCexpIdentity_3, expBoundEqNorm Λ (valueNeZero_377 ha m)]
    have hn : ‖toAffinePoint_3 Λ (periodPair_32 p a m)‖ ≠ 0 := norm_ne_zero_iff.mpr hL
    simp only [div_pow, norm_div, norm_pow, Complex.norm_natCast, inv_pow]
    norm_num
    field_simp
  have hInfinitePlaceEqFinrank_2 : Summable fun m => 6 * (p : ℝ) ^ 4 * expBound Λ (periodPair_32 p a m) :=
    ((expGt_24 Λ).comp_injective (injectiveInProof_261 p a)).mul_left _
  rw [← hsum.tsum_eq, ← tsum_mul_left]
  calc _ ≤ ∑' m, ‖((fun ω : Λ.lattice => 6 / (elimCexp Λ a - ω) ^ 4) ∘ latticePeriodPair_2 Λ) m‖ :=
        norm_tsum_le_tsum_norm (hInfinitePlaceEqFinrank_2.congr fun m => (htermImpl m).symm)
    _ = _ := tsum_congr htermImpl

theorem sumEqCard (p : ℕ) [NeZero p] (Λ : PeriodPair) (s : Finset (Fin 2 → ZMod p)) :
    ∑ a ∈ s, ∑' m, expBound Λ (periodPair_32 p a m) ≤ ∑' v, expBound Λ v := by
  have hinj : Function.Injective fun x : s × (Fin 2 → ℤ) => periodPair_32 p x.1.1 x.2 := by
    intro x y h
    have := injectiveZMod_12 p (a₁ := (x.1.1, x.2)) (a₂ := (y.1.1, y.2)) h
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (Subtype.ext this.1) this.2
  have hG : Summable fun x : s × (Fin 2 → ℤ) => expBound Λ (periodPair_32 p x.1.1 x.2) :=
    (expGt_24 Λ).comp_injective hinj
  calc ∑ a ∈ s, ∑' m, expBound Λ (periodPair_32 p a m)
      = ∑' x : s × (Fin 2 → ℤ), expBound Λ (periodPair_32 p x.1.1 x.2) := by
        rw [hG.tsum_prod' (fun b => hG.prod_factor b), tsum_fintype]
        exact (Finset.sum_coe_sort s fun a => ∑' m, expBound Λ (periodPair_32 p a m)).symm
    _ ≤ _ := tsum_comp_le_tsum_of_inj (expGt_24 Λ) (logNonneg_5 Λ) hinj

end PrimePeriodPairCondition_3

open PrimePeriodPairCondition_3 in
theorem neZeroOut_4 : CorollariesCondition_99 := by
  intro argumentInProof_13 weierstrassPInProof_13 p _ Λ s hΛ hs
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hw : ∑' v, expBound Λ v ≤ 30 / ‖Λ.ω₁‖ ^ 4 :=
    le_of_le_of_eq ((argumentInProof_13 Λ hΛ).2 1 le_rfl) (by ring)
  calc ∑ a ∈ s, ‖6 * Λ.weierstrassP (elimCexp Λ a) ^ 2 - Λ.g₂ / 2‖
      ≤ ∑ a ∈ s, 6 * (p : ℝ) ^ 4 * ∑' m, expBound Λ (periodPair_32 p a m) :=
        Finset.sum_le_sum fun a ha => genIdentity_11 weierstrassPInProof_13 p Λ fun h => hs (h ▸ ha)
    _ = 6 * (p : ℝ) ^ 4 * ∑ a ∈ s, ∑' m, expBound Λ (periodPair_32 p a m) := (Finset.mul_sum _ _ _).symm
    _ ≤ 6 * (p : ℝ) ^ 4 * (30 / ‖Λ.ω₁‖ ^ 4) := by
        gcongr
        exact (sumEqCard p Λ s).trans hw
    _ = 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 := by ring

end Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory_2
