module
public import P.EllipticGaloisImages.LatticeIsogenies.WeierstrassPIdentity2
public import P.EllipticGaloisImages.LatticeIsogenies.LatticeEqWeierstrassP
public import P.EllipticGaloisImages.LatticeIsogenies.LatticeIff
public import P.EllipticGaloisImages.LatticeIsogenies.IsAlgebraic

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

private theorem algebraicClosureMembership {F : Type} [Field F] [NumberField F] (σ : F →+* ℂ)
    (a : F) : σ a ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic a).algHom σ.toRatAlgHom)

private theorem weierstrassPMemAlgebraicClosure (hU : WeierstrassCurvePeriodPairCondition)
    (hF : PeriodPairLatticeCondition) {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (σ : F →+* ℂ) (hΔ : W.Δ ≠ 0) {L : PeriodPair} (hL : CorollariesCondition_2 (W.map σ) L) {n : ℕ}
    (hn : 0 < n) {t : ℂ} (ht : t ∉ L.lattice) (hnt : (n : ℂ) * t ∈ L.lattice) :
    L.weierstrassP t ∈ algebraicClosure ℚ ℂ := by
  obtain ⟨h, hP⟩ := existsToAffineNonsingular_2 hF hL ht
  have hmul : toAffinePoint_3 (W.map σ) L ((n : ℂ) * t) = n • toAffinePoint_3 (W.map σ) L t := by
    rw [← nsmul_eq_mul]
    exact map_nsmul (toAffinePoint_13 hF hL) n t
  have h0 : n • (Point.some _ _ h : (W.map σ).toAffine.Point) = 0 := by
    rw [← hP, ← hmul]
    exact (latticeIff_2 hF hL _).2 hnt
  have hx := (isAlgebraicInProof_7 hU hF W σ hΔ hn h h0).1
  have hP' : L.weierstrassP t = weierstrassPInProof (W.map σ) L t + σ W.b₂ / 12 := by
    rw [weierstrassPInProof, map_b₂]
    ring
  rw [hP']
  exact add_mem (mem_algebraicClosure_iff.2 hx)
    (div_mem (algebraicClosureMembership σ _) (ofNat_mem _ 12))

theorem eqOrNeIsAlgebraicZero (hU : WeierstrassCurvePeriodPairCondition) (hF : PeriodPairLatticeCondition) :
    NumberFieldWeierstrassCurveCondition_115 := by
  intro F _ _ W₁ W₂ σ α hΔ₁ hValueNeZero_20 ⟨L₁, L₂, hL₁, hL₂, hα⟩
  rcases eq_or_ne α 0 with rfl | hα0
  · exact isAlgebraic_zero
  obtain ⟨L', hL', hg₂, hg₃, -⟩ := latticeEqWeierstrassP L₂ hα0
  have hle : L₁.lattice ≤ L'.lattice := fun z hz => (hL' z).2 (hα z hz)
  obtain ⟨s, hs⟩ := existsLatticeCondition hle
  obtain ⟨n, hn, hltImpl⟩ := latticePos hle
  have hP : ∀ t ∈ s, L₁.weierstrassP t ∈ algebraicClosure ℚ ℂ := fun t ht =>
    weierstrassPMemAlgebraicClosure hU hF W₁ σ hΔ₁ hL₁ hn (hs.2.1 t ht).2
      (hltImpl t (hs.2.1 t ht).1)
  have hAlgebraicClosureEqBy_2 : L₁.g₂ ∈ algebraicClosure ℚ ℂ := by
    rw [hL₁.1, map_c₄]
    exact div_mem (algebraicClosureMembership σ _) (ofNat_mem _ 12)
  have hAlgebraicClosureEqBy_3 : L₁.g₃ ∈ algebraicClosure ℚ ℂ := by
    rw [hL₁.2, map_c₆]
    exact div_mem (algebraicClosureMembership σ _) (ofNat_mem _ 216)
  have hAlgebraicClosureEqBy_6 : L₂.g₂ ∈ algebraicClosure ℚ ℂ := by
    rw [hL₂.1, map_c₄]
    exact div_mem (algebraicClosureMembership σ _) (ofNat_mem _ 12)
  have hAlgebraicClosureEqBy_5 : L₂.g₃ ∈ algebraicClosure ℚ ℂ := by
    rw [hL₂.2, map_c₆]
    exact div_mem (algebraicClosureMembership σ _) (ofNat_mem _ 216)
  have h4 : α ^ 4 * L₂.g₂ ∈ algebraicClosure ℚ ℂ := by
    rw [← hg₂, weierstrassPIdentity_2 hs]
    exact add_mem hAlgebraicClosureEqBy_2 (sum_mem fun t ht =>
      sub_mem (mul_mem (ofNat_mem _ 60) (pow_mem (hP t ht) 2)) (mul_mem (ofNat_mem _ 5) hAlgebraicClosureEqBy_2))
  have h6Impl : α ^ 6 * L₂.g₃ ∈ algebraicClosure ℚ ℂ := by
    rw [← hg₃, weierstrassPIdentity_3 hs]
    exact add_mem hAlgebraicClosureEqBy_3 (sum_mem fun t ht => sub_mem (sub_mem
      (mul_mem (ofNat_mem _ 140) (pow_mem (hP t ht) 3))
      (mul_mem (mul_mem (ofNat_mem _ 21) hAlgebraicClosureEqBy_2) (hP t ht))) (mul_mem (ofNat_mem _ 14) hAlgebraicClosureEqBy_3))
  by_cases h2 : L₂.g₂ = 0
  · have h3 : L₂.g₃ ≠ 0 := by
      intro h3
      apply hValueNeZero_20
      rw [hL₂.1] at h2
      rw [hL₂.2] at h3
      have hc := (W₂.map σ).c_relation
      have hc₄ : (W₂.map σ).c₄ = 0 := by linear_combination 12 * h2
      have hValueNeZero_19 : (W₂.map σ).c₆ = 0 := by linear_combination 216 * h3
      rw [hc₄, hValueNeZero_19, map_Δ] at hc
      exact (map_eq_zero σ).1 (by linear_combination hc / 1728)
    refine IsAlgebraic.of_pow (n := 6) (by norm_num) (mem_algebraicClosure_iff.1 ?_)
    rw [show α ^ 6 = α ^ 6 * L₂.g₃ / L₂.g₃ by field_simp]
    exact div_mem h6Impl hAlgebraicClosureEqBy_5
  · refine IsAlgebraic.of_pow (n := 4) (by norm_num) (mem_algebraicClosure_iff.1 ?_)
    rw [show α ^ 4 = α ^ 4 * L₂.g₂ / L₂.g₂ by field_simp]
    exact div_mem h4 hAlgebraicClosureEqBy_6

end Corollaries
