module
public import P.EllipticGaloisImages.LatticeIsogenies.Multipliers
public import P.EllipticGaloisImages.LatticeIsogenies.LatticeIdentity

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

private theorem multipliersIffLattice {L₁ L₂ : PeriodPair} {β : ℂ} :
    β ∈ multipliersInProof L₁ L₂ ↔ ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice :=
  Iff.rfl

private theorem mulMemMultipliers {L : PeriodPair} {β β' : ℂ} (hβ : β ∈ multipliersInProof L L)
    (hβ' : β' ∈ multipliersInProof L L) : β * β' ∈ multipliersInProof L L := fun ω hω => by
  simpa [mul_assoc] using hβ _ (hβ' ω hω)

private theorem valueNeZero_226 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  simpa using L.indep.ne_zero 0

private theorem kIdentity_19 {L : PeriodPair} {β : ℂ} (hβ : β.im = 0) {a k : ℤ}
    (h : β * L.ω₁ = a * L.ω₁ + k * L.ω₂) : k = 0 ∧ β = a := by
  have hIsRootEqMemRoots : β = (β.re : ℂ) := Complex.ext (by simp) (by simp [hβ])
  have h0 : (β.re - a) • L.ω₁ + (-(k : ℝ)) • L.ω₂ = 0 := by
    rw [hIsRootEqMemRoots] at h
    simp only [Complex.real_smul]
    push_cast
    linear_combination h
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.mp L.indep _ _ h0
  refine ⟨by exact_mod_cast neg_eq_zero.mp h2, ?_⟩
  rw [hIsRootEqMemRoots, show β.re = a by linarith]
  simp

private def addSubgroupInProof_73 (L : PeriodPair) : AddSubgroup ℤ where
  carrier := {k | ∃ β ∈ multipliersInProof L L, ∃ a : ℤ, β * L.ω₁ = a * L.ω₁ + k * L.ω₂}
  add_mem' := by
    rintro k k' ⟨β, hβ, a, h⟩ ⟨β', hβ', a', h'⟩
    exact ⟨β + β', add_mem hβ hβ', a + a', by push_cast; linear_combination h + h'⟩
  zero_mem' := ⟨0, zero_mem _, 0, by simp⟩
  neg_mem' := by
    rintro k ⟨β, hβ, a, h⟩
    exact ⟨-β, neg_mem hβ, -a, by push_cast; linear_combination -h⟩

theorem multipliersIdentity {L : PeriodPair} (h : ∃ γ ∈ multipliersInProof L L, ∀ m : ℤ, γ ≠ m) :
    ∃ (ω : ℂ) (t n : ℤ), ω ∈ multipliersInProof L L ∧ ω ^ 2 = t * ω - n ∧ t ^ 2 < 4 * n ∧
      ∀ γ ∈ multipliersInProof L L, ∃ a b : ℤ, γ = a + b * ω := by
  obtain ⟨γ, hγ, measurableInProof_42⟩ := h
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic (addSubgroupInProof_73 L)
  obtain ⟨ω, hω, a₀, ha₀⟩ : d ∈ addSubgroupInProof_73 L := hd ▸ AddSubgroup.mem_closure_singleton_self d
  have hrep : ∀ β ∈ multipliersInProof L L, ∃ a b : ℤ, β = a + b * ω := by
    intro β hβ
    obtain ⟨a, k, hak⟩ := PeriodPair.mem_lattice.mp (hβ _ L.ω₁_mem_lattice)
    have hk : k ∈ addSubgroupInProof_73 L := ⟨β, hβ, a, hak.symm⟩
    rw [hd, AddSubgroup.mem_closure_singleton] at hk
    obtain ⟨n, rfl⟩ := hk
    refine ⟨a - n * a₀, n, ?_⟩
    have h1 : (β - n * ω) * L.ω₁ = ((a - n * a₀ : ℤ) : ℂ) * L.ω₁ := by
      simp only [zsmul_eq_mul] at hak
      push_cast at hak ⊢
      linear_combination (-1 : ℂ) * hak - (n : ℂ) * ha₀
    linear_combination mul_right_cancel₀ (valueNeZero_226 L) h1
  have himImpl : ω.im ≠ 0 := by
    intro h0
    obtain ⟨-, hAnalyticAtIdentity_6⟩ := kIdentity_19 h0 ha₀
    obtain ⟨a, b, rfl⟩ := hrep γ hγ
    exact measurableInProof_42 (a + b * a₀) (by rw [hAnalyticAtIdentity_6]; push_cast; ring)
  obtain ⟨a, b, hab⟩ := hrep (ω * ω) (mulMemMultipliers hω hω)
  refine ⟨ω, b, -a, hω, by push_cast; linear_combination hab, ?_, hrep⟩
  have hreImpl := congrArg Complex.re hab
  have hOneBound_46 := congrArg Complex.im hab
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im] at hreImpl hOneBound_46
  have hb : (b : ℝ) = 2 * ω.re := by
    apply mul_left_cancel₀ himImpl
    linarith
  have hpos : 0 < ω.im ^ 2 := by positivity
  have : ((b : ℤ) : ℝ) ^ 2 < 4 * ((-a : ℤ) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast this

theorem mDistinct_2 {F : Type} [Field F] {W : WeierstrassCurve F} {σ : F →+* ℂ}
    {L : PeriodPair} (hL : CorollariesCondition_2 (W.map σ) L) (h : ¬ PeriodPairLatticeCondition_4 W σ) :
    ∃ γ ∈ multipliersInProof L L, ∀ m : ℤ, γ ≠ m := by
  simp only [PeriodPairLatticeCondition_4, not_forall, not_exists] at h
  obtain ⟨L', hL', γ, hγ, hNeInProof⟩ := h
  have he : L'.lattice = L.lattice :=
    latticeIdentity (hL'.1.trans hL.1.symm) (hL'.2.trans hL.2.symm)
  refine ⟨γ, multipliersIffLattice.mpr fun ω hω => ?_, hNeInProof⟩
  rw [← he] at hω ⊢
  exact hγ ω hω

end Corollaries
