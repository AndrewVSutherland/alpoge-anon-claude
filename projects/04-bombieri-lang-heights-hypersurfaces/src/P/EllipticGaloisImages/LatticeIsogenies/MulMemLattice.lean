module
public import P.EllipticGaloisImages.LatticeIsogenies.LEqWeierstrassP
public import P.EllipticGaloisImages.LatticeIsogenies.WeierstrassPIdentity2
public import P.EllipticGaloisImages.LatticeIsogenies.LatticeEqWeierstrassP
public import P.EllipticGaloisImages.LatticeIsogenies.ToAffinePoint2
public import P.EllipticGaloisImages.LatticeIsogenies.LatticeIdentity

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} (τ : ℂ ≃+* ℂ) {L₁ L₂ : PeriodPair}

private lemma periodPairLinearEquivEq_2 {P Q : PeriodPair} (h : P.lattice = Q.lattice) (n : ℕ) :
    P.G n = Q.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

private lemma periodPairEq_2 {P Q : PeriodPair} (h : P.lattice = Q.lattice) :
    P.g₂ = Q.g₂ := by
  rw [PeriodPair.g₂, PeriodPair.g₂, periodPairLinearEquivEq_2 h]

private lemma periodPairEq_3 {P Q : PeriodPair} (h : P.lattice = Q.lattice) :
    P.g₃ = Q.g₃ := by
  rw [PeriodPair.g₃, PeriodPair.g₃, periodPairLinearEquivEq_2 h]

private lemma weierstrassCurveMapCEq_2 {f : ℂ →+* ℂ} {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : CorollariesCondition_2 W L) (hf : W.map f = W) : f L.g₂ = L.g₂ := by
  have h := congrArg WeierstrassCurve.c₄ hf
  rw [WeierstrassCurve.map_c₄] at h
  rw [hL.1, map_div₀, h, map_ofNat]

private lemma weierstrassCurveMapCEq {f : ℂ →+* ℂ} {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : CorollariesCondition_2 W L) (hf : W.map f = W) : f L.g₃ = L.g₃ := by
  have h := congrArg WeierstrassCurve.c₆ hf
  rw [WeierstrassCurve.map_c₆] at h
  rw [hL.2, map_div₀, h, map_ofNat]

private lemma lIdentity_19 {f : ℂ →+* ℂ} {L L' L'' : PeriodPair} {s s'' : Finset ℂ}
    (hs : LatticeCondition L L' s) (hs'' : LatticeCondition L L'' s'') (e : s ≃ s'')
    (he : ∀ t : s, L.weierstrassP (e t) = f (L.weierstrassP t)) (hg₂ : f L.g₂ = L.g₂) :
    L''.g₂ = f L'.g₂ := by
  rw [weierstrassPIdentity_2 hs'', weierstrassPIdentity_2 hs, map_add, map_sum, hg₂,
    ← Finset.sum_coe_sort s'', ← Finset.sum_coe_sort s, ← e.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [he t, map_sub, map_mul, map_mul, map_pow, map_ofNat, map_ofNat, hg₂]

private lemma lIdentity_32 {f : ℂ →+* ℂ} {L L' L'' : PeriodPair} {s s'' : Finset ℂ}
    (hs : LatticeCondition L L' s) (hs'' : LatticeCondition L L'' s'') (e : s ≃ s'')
    (he : ∀ t : s, L.weierstrassP (e t) = f (L.weierstrassP t)) (hg₂ : f L.g₂ = L.g₂)
    (hg₃ : f L.g₃ = L.g₃) : L''.g₃ = f L'.g₃ := by
  rw [weierstrassPIdentity_3 hs'', weierstrassPIdentity_3 hs, map_add, map_sum, hg₃,
    ← Finset.sum_coe_sort s'', ← Finset.sum_coe_sort s, ← e.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [he t, map_sub, map_mul, map_pow, map_ofNat, hg₂, hg₃]

private lemma corollariesEq_6 {f : ℂ →+* ℂ} {W W' : WeierstrassCurve ℂ}
    (h : W.map f = W') {L L₁ : PeriodPair} {t u : ℂ}
    (hu : toAffinePoint_3 (W.map f) L₁ u = toAffinePoint_16 f (toAffinePoint_3 W L t)) :
    toAffinePoint_3 W' L₁ u = toAffinePoint_11 f h (toAffinePoint_3 W L t) := by
  subst h
  exact hu

theorem lIdentity_10 (hF : PeriodPairLatticeCondition) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁)
    (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂) (hL₁ : CorollariesCondition_2 W₁ L₁)
    (hL₂ : CorollariesCondition_2 W₂ L₂) {L' : PeriodPair} {β : ℂ} (hβ : β ≠ 0)
    (hL' : ∀ z, z ∈ L'.lattice ↔ β * z ∈ L₂.lattice) {s : Finset ℂ} (hs : LatticeCondition L₁ L' s) :
    ∃ (L'' : PeriodPair) (s'' : Finset ℂ), (∀ z, z ∈ L''.lattice ↔ τ β * z ∈ L₂.lattice) ∧
      LatticeCondition L₁ L'' s'' ∧ ∃ e : s ≃ s'', ∀ t : s,
        toAffinePoint_3 W₁ L₁ (e t) = toAffinePoint_11 (τ : ℂ →+* ℂ) hτ₁ (toAffinePoint_3 W₁ L₁ t) := by
  have hUpperHalfPlaneIdentity : CorollariesCondition_2 (W₁.map (τ : ℂ →+* ℂ)) L₁ := by rw [hτ₁]; exact hL₁
  obtain ⟨L'', s'', hs'', e, he⟩ := lEqWeierstrassP hF (τ : ℂ →+* ℂ) hL₁ hUpperHalfPlaneIdentity hs
  have hg₂ := weierstrassCurveMapCEq_2 hL₁ hτ₁
  have hg₃ := weierstrassCurveMapCEq hL₁ hτ₁
  have h₂ := lIdentity_19 hs hs'' e (fun t ↦ (he t).1) hg₂
  have h₃ := lIdentity_32 hs hs'' e (fun t ↦ (he t).1) hg₂ hg₃
  obtain ⟨L₀, hnGe, hHsInProof_4, hHsInProof_5, -⟩ := latticeEqWeierstrassP L₂ hβ
  have submoduleSpanInProof_52 : L'.lattice = L₀.lattice := by
    ext z
    rw [hL', hnGe]
  have hAlgebraMapIdentity_9 : τ β ≠ 0 := (map_ne_zero τ).mpr hβ
  obtain ⟨L₃, hMatrixIdentity_34, hHGG, hHsInProof_3, -⟩ := latticeEqWeierstrassP L₂ hAlgebraMapIdentity_9
  have hLEqLattice : L''.lattice = L₃.lattice := by
    refine latticeIdentity ?_ ?_
    · rw [h₂, periodPairEq_2 submoduleSpanInProof_52, hHsInProof_4, map_mul, map_pow,
        weierstrassCurveMapCEq_2 hL₂ hτ₂, hHGG]
      rfl
    · rw [h₃, periodPairEq_3 submoduleSpanInProof_52, hHsInProof_5, map_mul, map_pow,
        weierstrassCurveMapCEq hL₂ hτ₂, hHsInProof_3]
      rfl
  refine ⟨L'', s'', fun z ↦ by rw [hLEqLattice, hMatrixIdentity_34], hs'', e, fun t ↦ ?_⟩
  exact corollariesEq_6 hτ₁ (he t).2

theorem mulMemLattice_2 (hF : PeriodPairLatticeCondition) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁)
    (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂) (hL₁ : CorollariesCondition_2 W₁ L₁)
    (hL₂ : CorollariesCondition_2 W₂ L₂) {β : ℂ} (hβ : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice) :
    ∀ ω ∈ L₁.lattice, τ β * ω ∈ L₂.lattice := by
  rcases eq_or_ne β 0 with rfl | filterInProof_54
  · intro ω _
    rw [map_zero, zero_mul]
    exact zero_mem _
  obtain ⟨L', hL', -⟩ := latticeEqWeierstrassP L₂ filterInProof_54
  obtain ⟨s, hs⟩ := existsLatticeCondition (L := L₁) (L' := L') fun ω hω ↦ (hL' ω).mpr (hβ ω hω)
  obtain ⟨L'', s'', hInlEqBy_2, hs'', -⟩ := lIdentity_10 τ hF hτ₁ hτ₂ hL₁ hL₂ filterInProof_54 hL' hs
  exact fun ω hω ↦ (hInlEqBy_2 ω).mp (hs''.1 hω)

end Corollaries
