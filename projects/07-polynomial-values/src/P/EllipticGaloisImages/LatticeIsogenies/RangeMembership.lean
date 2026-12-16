module
public import P.EllipticGaloisImages.LatticeIsogenies.WeierstrassPIdentity
public import P.EllipticGaloisImages.LatticeIsogenies.ToAffinePoint2
public import P.EllipticGaloisImages.IsogenyMultipliers.MulIdentity
public import P.EllipticGaloisImages.LatticeIsogenies.IsAlgebraic
public import P.EllipticGaloisImages.LatticeIsogenies.AffineMembership
public import P.EllipticGaloisImages.LatticeIsogenies.ExistsLatticeCondition
public import P.EllipticGaloisImages.LatticeIsogenies.LatticeIff

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

section Range

variable {K : Type} [Field K] (ι : K →+* ℂ) {W : WeierstrassCurve K} {V : WeierstrassCurve ℂ}

open Classical in
private lemma pointMemRange_2 (h : W.map ι = V) {x y : ℂ}
    (hxy : V.toAffine.Nonsingular x y) (hx : x ∈ ι.fieldRange) (hy : y ∈ ι.fieldRange) :
    Point.some x y hxy ∈ (toAffinePoint_11 ι h).range := by
  obtain ⟨a, rfl⟩ := RingHom.mem_fieldRange.1 hx
  obtain ⟨b, rfl⟩ := RingHom.mem_fieldRange.1 hy
  subst h
  have hab : W.toAffine.Nonsingular a b := (W.toAffine.map_nonsingular ι.injective a b).1 hxy
  obtain ⟨_, e⟩ := existsToAffineNonsingular ι rfl hab
  exact ⟨_, e⟩

open Classical in
private lemma xMemFieldRange_2 (h : W.map ι = V) {x y : ℂ}
    (hxy : V.toAffine.Nonsingular x y) (hP : Point.some x y hxy ∈ (toAffinePoint_11 ι h).range) :
    x ∈ ι.fieldRange ∧ y ∈ ι.fieldRange := by
  obtain ⟨P, hP⟩ := hP
  subst h
  cases P with
  | zero =>
    have h0 : toAffinePoint_11 ι rfl (0 : W.toAffine.Point) = 0 := map_zero _
    exact (Point.some_ne_zero _ (hP.symm.trans h0)).elim
  | some a b hab =>
    obtain ⟨_, e⟩ := existsToAffineNonsingular ι rfl hab
    obtain ⟨rfl, rfl⟩ := Point.some.inj (e.symm.trans hP)
    exact ⟨RingHom.mem_fieldRange_self ι a, RingHom.mem_fieldRange_self ι b⟩

private lemma fieldRangeMembership_3 (h : W.map ι = V) :
    V.a₁ ∈ ι.fieldRange ∧ V.a₃ ∈ ι.fieldRange ∧ V.b₂ ∈ ι.fieldRange := by
  subst h
  exact ⟨RingHom.mem_fieldRange_self ι _, RingHom.mem_fieldRange_self ι _,
    (map_b₂ W ι).symm ▸ RingHom.mem_fieldRange_self ι _⟩

private lemma weierstrassPMemFieldRange (h : W.map ι = V) {L : PeriodPair} {w : ℂ}
    (hp : L.weierstrassP w ∈ ι.fieldRange) (hd : L.derivWeierstrassP w ∈ ι.fieldRange) :
    weierstrassPInProof V L w ∈ ι.fieldRange ∧ derivWeierstrassPWeierstrassP V L w ∈ ι.fieldRange := by
  obtain ⟨h₁, h₃, h₂⟩ := fieldRangeMembership_3 ι h
  have hX : weierstrassPInProof V L w ∈ ι.fieldRange := sub_mem hp (div_mem h₂ (ofNat_mem _ 12))
  exact ⟨hX, div_mem (sub_mem (sub_mem hd (mul_mem h₁ hX)) h₃) (ofNat_mem _ 2)⟩

open Classical in
private lemma weierstrassPMemFieldRange_2 (hF : PeriodPairLatticeCondition) (h : W.map ι = V)
    {L : PeriodPair} (hL : CorollariesCondition_2 V L) {w : ℂ} (hw : w ∉ L.lattice)
    (hP : toAffinePoint_3 V L w ∈ (toAffinePoint_11 ι h).range) :
    L.weierstrassP w ∈ ι.fieldRange ∧ L.derivWeierstrassP w ∈ ι.fieldRange := by
  obtain ⟨hns, e⟩ := existsToAffineNonsingular_2 hF hL hw
  rw [e] at hP
  obtain ⟨hx, hy⟩ := xMemFieldRange_2 ι h hns hP
  obtain ⟨h₁, h₃, h₂⟩ := fieldRangeMembership_3 ι h
  have ePImpl : L.weierstrassP w = weierstrassPInProof V L w + V.b₂ / 12 := by
    rw [weierstrassPInProof, sub_add_cancel]
  have eD : L.derivWeierstrassP w = 2 * derivWeierstrassPWeierstrassP V L w + V.a₁ * weierstrassPInProof V L w + V.a₃ := by
    rw [derivWeierstrassPWeierstrassP]
    ring
  refine ⟨ePImpl ▸ add_mem hx (div_mem h₂ (ofNat_mem _ 12)), eD ▸ ?_⟩
  exact add_mem (add_mem (mul_mem (ofNat_mem _ 2) hy) (mul_mem h₁ hx)) h₃

end Range

open Classical in
private lemma rangeMembership_30 (hU : WeierstrassCurvePeriodPairCondition) (hF : PeriodPairLatticeCondition)
    {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (h : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ)
    {L : PeriodPair} (hL : CorollariesCondition_2 (W.map σ) L) {n : ℕ} (hn : 0 < n) {t : ℂ}
    (ht : (n : ℂ) * t ∈ L.lattice) : toAffinePoint_3 _ L t ∈ (toAffinePoint_11 ι h).range := by
  by_cases eNNRealOfReal_9 : t ∈ L.lattice
  · rw [(latticeIff_2 hF hL t).2 eNNRealOfReal_9]
    exact zero_mem _
  obtain ⟨hns, e⟩ := existsToAffineNonsingular_2 hF hL eNNRealOfReal_9
  rw [← nsmul_eq_mul] at ht
  have hnPImpl : n • toAffinePoint_3 (W.map σ) L t = 0 :=
    (map_nsmul (toAffinePoint_13 hF hL) n t).symm.trans
      ((latticeIff_2 hF hL _).2 ht)
  rw [e] at hnPImpl ⊢
  obtain ⟨hx, hy⟩ := isAlgebraicInProof_7 hU hF W σ hΔ hn hns hnPImpl
  obtain ⟨a, ha⟩ := RingHom.mem_range.1 (affineMembership ι hx)
  obtain ⟨b, hb⟩ := RingHom.mem_range.1 (affineMembership ι hy)
  exact pointMemRange_2 ι h hns (ha ▸ RingHom.mem_fieldRange_self ι a)
    (hb ▸ RingHom.mem_fieldRange_self ι b)

open Classical in
theorem rangeMembership_24 (hU : WeierstrassCurvePeriodPairCondition) (hF : PeriodPairLatticeCondition) {F : Type}
    [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0)
    (σ : F →+* ℂ) (ι : AlgebraicClosure F →+* ℂ)
    (h₁ : (W₁.baseChange (AlgebraicClosure F)).map ι = W₁.map σ)
    (h₂ : (W₂.baseChange (AlgebraicClosure F)).map ι = W₂.map σ) {L₁ L₂ : PeriodPair}
    (hL₁ : CorollariesCondition_2 (W₁.map σ) L₁) (hL₂ : CorollariesCondition_2 (W₂.map σ) L₂) {β : ℂ}
    (hβ : IsAlgebraic ℚ β) (hmul : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice)
    {Ψ : (W₁.map σ).toAffine.Point →+ (W₂.map σ).toAffine.Point}
    (hΨ : ∀ z, Ψ (toAffinePoint_3 _ L₁ z) = toAffinePoint_3 _ L₂ (β * z)) (P : AlgebraMapCarrier W₁) :
    Ψ (toAffinePoint_11 ι h₁ P) ∈ (toAffinePoint_11 ι h₂).range := by
  obtain ⟨z, hz⟩ := surjectiveInProof_3 hF hL₁ (toAffinePoint_11 ι h₁ P)
  rw [← hz, hΨ]
  by_cases hLatticeEqHL : β * z ∈ L₂.lattice
  · rw [(latticeIff_2 hF hL₂ _).2 hLatticeEqHL]
    exact zero_mem _
  have filterInProof_54 : β ≠ 0 := by
    rintro rfl
    exact hLatticeEqHL (by simp)
  obtain ⟨L', hL', -, -, -⟩ := latticeEqWeierstrassP L₂ filterInProof_54
  have hle : L₁.lattice ≤ L'.lattice := fun ω hω ↦ (hL' ω).2 (hmul ω hω)
  obtain ⟨s, hs⟩ := existsLatticeCondition hle
  obtain ⟨n, hn, hNormIdentity_8⟩ := latticePos hle
  have hLatticeEqHL_2 : z ∉ L'.lattice := fun h ↦ hLatticeEqHL ((hL' z).1 h)
  obtain ⟨ePImpl, eD⟩ := weierstrassPIdentity_4 filterInProof_54 hL' hs z
  have hPz : toAffinePoint_3 _ L₁ z ∈ (toAffinePoint_11 ι h₁).range := hz ▸ ⟨P, rfl⟩
  have hEvalGtElim : ∀ t ∈ s, toAffinePoint_3 _ L₁ t ∈ (toAffinePoint_11 ι h₁).range := fun t ht ↦
    rangeMembership_30 hU hF W₁ hΔ₁ σ ι h₁ hL₁ hn (hNormIdentity_8 t (hs.2.1 t ht).1)
  have hRangeEqBy_33 : ∀ t ∈ s, toAffinePoint_3 _ L₁ (z - t) ∈ (toAffinePoint_11 ι h₁).range := by
    intro t ht
    have e := addIdentity_42 hF hL₁ (z - t) t
    rw [sub_add_cancel] at e
    rw [eq_sub_of_add_eq e.symm]
    exact sub_mem hPz (hEvalGtElim t ht)
  have hz₁ : z ∉ L₁.lattice := fun h ↦ hLatticeEqHL_2 (hle h)
  have hzt : ∀ t ∈ s, z - t ∉ L₁.lattice := fun t ht h ↦
    hLatticeEqHL_2 (by simpa using add_mem (hle h) (hs.2.1 t ht).1)
  have hR := fun w hw hP ↦ weierstrassPMemFieldRange_2 ι hF h₁ hL₁ (w := w) hw hP
  have hMulBound_33 : β ∈ ι.fieldRange := by
    obtain ⟨b, hb⟩ := RingHom.mem_range.1 (affineMembership ι hβ)
    exact hb ▸ RingHom.mem_fieldRange_self ι b
  have hp : L₂.weierstrassP (β * z) ∈ ι.fieldRange := by
    rw [ePImpl]
    refine mul_mem (pow_mem (inv_mem hMulBound_33) 2) (add_mem (hR z hz₁ hPz).1 (sum_mem fun t ht ↦ ?_))
    exact sub_mem (hR _ (hzt t ht) (hRangeEqBy_33 t ht)).1 (hR t (hs.2.1 t ht).2 (hEvalGtElim t ht)).1
  have hd : L₂.derivWeierstrassP (β * z) ∈ ι.fieldRange := by
    rw [eD]
    refine mul_mem (pow_mem (inv_mem hMulBound_33) 3) (add_mem (hR z hz₁ hPz).2 (sum_mem fun t ht ↦ ?_))
    exact (hR _ (hzt t ht) (hRangeEqBy_33 t ht)).2
  obtain ⟨hns, e⟩ := existsToAffineNonsingular_2 hF hL₂ hLatticeEqHL
  obtain ⟨hX, hY⟩ := weierstrassPMemFieldRange ι h₂ hp hd
  rw [e]
  exact pointMemRange_2 ι h₂ hns hX hY

end Corollaries
