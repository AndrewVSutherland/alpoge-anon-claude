module
public import P.EllipticGaloisImages.LatticeIsogenies.WeierstrassCurvePeriodPairEq
public import P.EllipticGaloisImages.LatticeIsogenies.RangeMembership
public import P.EllipticGaloisImages.LatticeIsogenies.ExistsToAlgebraFaithfulSMul
public import P.EllipticGaloisImages.LatticeIsogenies.Erase
public import P.EllipticGaloisImages.IsogenyMultipliers.EqOrNeIsAlgebraicZero

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

private lemma existsAddMonoidHomMemRange {A B C : Type} [AddGroup A] [AddGroup B] [AddGroup C]
    (f : A →+ C) (g : B →+ C) (hg : Function.Injective g) (h : ∀ a, f a ∈ g.range) :
    ∃ φ : A →+ B, ∀ a, g (φ a) = f a := by
  choose φ hφ using fun a ↦ AddMonoidHom.mem_range.1 (h a)
  refine ⟨{ toFun := φ, map_zero' := hg ?_, map_add' := fun a b ↦ hg ?_ }, hφ⟩
  · rw [hφ, map_zero, map_zero]
  · rw [hφ, map_add f, map_add g, hφ, hφ]

open Classical in
private lemma existsAffineMembershipToAffine {K : Type} [Field K] (f : K →+* ℂ)
    {W : WeierstrassCurve K} {V : WeierstrassCurve ℂ} (h : W.map f = V) {x y : ℂ}
    (hxy : V.toAffine.Nonsingular x y) (hx : x ∈ f.range) (hy : y ∈ f.range) :
    ∃ T, toAffinePoint_11 f h T = .some x y hxy := by
  obtain ⟨a, rfl⟩ := RingHom.mem_range.1 hx
  obtain ⟨b, rfl⟩ := RingHom.mem_range.1 hy
  subst h
  obtain ⟨_, e⟩ := existsToAffineNonsingular f rfl ((W.toAffine.map_nonsingular f.injective a b).1 hxy)
  exact ⟨_, e⟩

open Classical in
private lemma toAffinePointEq {K : Type} [Field K] (f : K →+* ℂ)
    {W : WeierstrassCurve K} {V : WeierstrassCurve ℂ} (h : W.map f = V)
    (hF : PeriodPairLatticeCondition) {L : PeriodPair} (hL : CorollariesCondition_2 V L) {Q : W.toAffine.Point}
    {w : ℂ} (hw : w ∉ L.lattice) (hQ : toAffinePoint_11 f h Q = toAffinePoint_3 V L w) :
    f (toAffinePoint_7 Q) = weierstrassPInProof V L w := by
  obtain ⟨hns, e⟩ := existsToAffineNonsingular_2 hF hL hw
  rw [e] at hQ
  cases Q with
  | zero =>
    have h0 : toAffinePoint_11 f h (0 : W.toAffine.Point) = 0 := map_zero _
    exact (Point.some_ne_zero _ (hQ.symm.trans h0)).elim
  | some x y hxy =>
    obtain ⟨_, e'⟩ := existsToAffineNonsingular f h hxy
    exact (Point.some.inj (e'.symm.trans hQ)).1

open Classical in
private lemma existsLatticeMapZero (hU : WeierstrassCurvePeriodPairCondition) (hF : PeriodPairLatticeCondition)
    {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (h : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ)
    {L : PeriodPair} (hL : CorollariesCondition_2 (W.map σ) L) {n : ℕ} (hn : 0 < n) {t : ℂ}
    (ht : (n : ℂ) * t ∈ L.lattice) : ∃ T, toAffinePoint_11 ι h T = toAffinePoint_3 _ L t := by
  by_cases eNNRealOfReal_9 : t ∈ L.lattice
  · exact ⟨0, (map_zero _).trans ((latticeIff_2 hF hL t).2 eNNRealOfReal_9).symm⟩
  obtain ⟨hns, e⟩ := existsToAffineNonsingular_2 hF hL eNNRealOfReal_9
  rw [← nsmul_eq_mul] at ht
  have hnPImpl : n • toAffinePoint_3 (W.map σ) L t = 0 :=
    (map_nsmul (toAffinePoint_13 hF hL) n t).symm.trans ((latticeIff_2 hF hL _).2 ht)
  rw [e] at hnPImpl ⊢
  obtain ⟨hx, hy⟩ := isAlgebraicInProof_7 hU hF W σ hΔ hn hns hnPImpl
  exact existsAffineMembershipToAffine ι h hns (affineMembership ι hx)
    (affineMembership ι hy)

open Classical in
private lemma mapZeroPointEq {F : Type} [Field F] (W : WeierstrassCurve F)
    (σ : F →+* ℂ) (ι : AlgebraicClosure F →+* ℂ)
    (h : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ) (τ : ℂ ≃+* ℂ)
    (hτ : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ) (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (hg : ∀ x, τ (ι x) = ι (g x)) (P : AlgebraMapCarrier W) :
    toAffinePoint_11 ι h (pointsAlgebraicClosure W g P) = toAffinePoint_11 (τ : ℂ →+* ℂ) hτ (toAffinePoint_11 ι h P) := by
  cases P with
  | zero =>
    change toAffinePoint_11 ι h (pointsAlgebraicClosure W g 0) = toAffinePoint_11 (τ : ℂ →+* ℂ) hτ (toAffinePoint_11 ι h 0)
    simp only [map_zero]
  | some x y hxy =>
    obtain ⟨hQ, eQImpl⟩ : ∃ hQ, pointsAlgebraicClosure W g (.some x y hxy) = .some (g x) (g y) hQ :=
      ⟨_, Point.map_some _ hxy⟩
    obtain ⟨h₁, e₁⟩ := existsToAffineNonsingular ι h hxy
    obtain ⟨h₂, e₂⟩ := existsToAffineNonsingular (τ : ℂ →+* ℂ) hτ h₁
    obtain ⟨h₃, e₃⟩ := existsToAffineNonsingular ι h hQ
    rw [eQImpl, e₁, e₂, e₃]
    simp only [RingEquiv.coe_toRingHom, hg]

open Classical in
theorem algebraMapIdentity_238 (hU : WeierstrassCurvePeriodPairCondition) (hF : PeriodPairLatticeCondition) {F : Type}
    [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0)
    (σ : F →+* ℂ) {L₁ L₂ : PeriodPair} (hL₁ : CorollariesCondition_2 (W₁.map σ) L₁)
    (hL₂ : CorollariesCondition_2 (W₂.map σ) L₂) {α : F} (hα : α ≠ 0)
    (hmul : ∀ ω ∈ L₁.lattice, σ α * ω ∈ L₂.lattice) :
    ∃ (φ : AlgebraMapCarrier W₁ →+ AlgebraMapCarrier W₂) (S : Finset (AlgebraMapCarrier W₁)),
      (∀ T, T ∈ S ↔ T ≠ 0 ∧ φ T = 0) ∧
      (∀ g P, φ (pointsAlgebraicClosure W₁ g P) = pointsAlgebraicClosure W₂ g (φ P)) ∧
      ∀ P, φ P ≠ 0 → (∀ T ∈ S, toAffinePoint_7 P ≠ toAffinePoint_7 T) ∧
        toAffinePoint_7 (φ P) = (algebraMap F (AlgebraicClosure F) α)⁻¹ ^ 2 *
          (toAffinePoint_7 P + algebraMap F (AlgebraicClosure F) W₁.b₂ / 12 +
            ∑ T ∈ S, (toAffinePoint_7 (P + T) - toAffinePoint_7 T)) -
          algebraMap F (AlgebraicClosure F) W₂.b₂ / 12 := by
  obtain ⟨ι, hι⟩ : ∃ ι : AlgebraicClosure F →+* ℂ, ι.comp (algebraMap F _) = σ := by
    let : Algebra F ℂ := σ.toAlgebra
    exact ⟨_, (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).comp_algebraMap⟩
  have hAlgebraMapEqPowerSeries : ∀ a, ι (algebraMap F _ a) = σ a := fun a ↦ RingHom.congr_fun hι a
  have hW : ∀ W : WeierstrassCurve F, (W.baseChange (AlgebraicClosure F)).map ι = W.map σ :=
    fun W ↦ by rw [WeierstrassCurve.baseChange, map_map, hι]
  have h₁ := hW W₁
  have h₂ := hW W₂
  have hInjectiveEqMapInjective := injectiveInProof_15 ι h₁
  have hInjectiveIdentity_18 := injectiveInProof_15 ι h₂
  obtain ⟨Ψ, hΨ⟩ := mulIdentity_203 hF hL₁ hL₂ hmul
  have hβ : IsAlgebraic ℚ (σ α) := (Algebra.IsAlgebraic.isAlgebraic α).algHom σ.toRatAlgHom
  obtain ⟨φ, hφ⟩ := existsAddMonoidHomMemRange (Ψ.comp (toAffinePoint_11 ι h₁)) (toAffinePoint_11 ι h₂) hInjectiveIdentity_18
    (rangeMembership_24 hU hF W₁ W₂ hΔ₁ σ ι h₁ h₂ hL₁ hL₂ hβ hmul hΨ)
  simp only [AddMonoidHom.comp_apply] at hφ
  have filterInProof_54 : σ α ≠ 0 := (map_ne_zero σ).2 hα
  obtain ⟨L', hL', -, -, -⟩ := latticeEqWeierstrassP L₂ filterInProof_54
  have hle : L₁.lattice ≤ L'.lattice := fun ω hω ↦ (hL' ω).2 (hmul ω hω)
  obtain ⟨s, hs⟩ := existsLatticeCondition hle
  obtain ⟨n, hn, hNormIdentity_8⟩ := latticePos hle
  have hkerImpl : ∀ P z, toAffinePoint_11 ι h₁ P = toAffinePoint_3 _ L₁ z → (φ P = 0 ↔ z ∈ L'.lattice) := by
    intro P z hz
    rw [← map_eq_zero_iff _ hInjectiveIdentity_18, hφ, hz, hΨ, latticeIff_2 hF hL₂, hL']
  have hcongrImpl : ∀ z t, z - t ∈ L₁.lattice →
      toAffinePoint_3 (W₁.map σ) L₁ z = toAffinePoint_3 _ L₁ t := by
    intro z t h
    have e := addIdentity_42 hF hL₁ (z - t) t
    rwa [sub_add_cancel, (latticeIff_2 hF hL₁ _).2 h, zero_add] at e
  have : Nonempty (AlgebraMapCarrier W₁) := ⟨0⟩
  choose! T hT using fun t (ht : t ∈ s) ↦
    existsLatticeMapZero hU hF W₁ hΔ₁ σ ι h₁ hL₁ hn (hNormIdentity_8 t (hs.2.1 t ht).1)
  have hInjectiveIdentity_2 : Set.InjOn T s := by
    intro t ht t' ht' e
    apply hs.2.2.1 t ht t' ht'
    have e₂ : toAffinePoint_3 (W₁.map σ) L₁ t = toAffinePoint_3 _ L₁ t' := by
      rw [← hT t ht, ← hT t' ht', e]
    rw [← latticeIff_2 hF hL₁]
    have e₃ := addIdentity_42 hF hL₁ (t - t') t'
    rw [sub_add_cancel, e₂] at e₃
    exact add_right_cancel (e₃.symm.trans (zero_add _).symm)
  have hS : ∀ Q, Q ∈ s.image T ↔ Q ≠ 0 ∧ φ Q = 0 := by
    intro Q
    constructor
    · intro hQ
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hQ
      refine ⟨fun h0 ↦ (hs.2.1 t ht).2 ?_, (hkerImpl _ t (hT t ht)).2 (hs.2.1 t ht).1⟩
      rw [← latticeIff_2 hF hL₁, ← hT t ht, h0, map_zero]
    · rintro ⟨h0, hConstantCoeffEqZero⟩
      obtain ⟨z, hz⟩ := surjectiveInProof_3 hF hL₁ (toAffinePoint_11 ι h₁ Q)
      have hLatticeEqHL_2 := (hkerImpl Q z hz.symm).1 hConstantCoeffEqZero
      rcases hs.2.2.2 z hLatticeEqHL_2 with hz₁ | ⟨t, ht, hzt⟩
      · exact absurd (hInjectiveEqMapInjective (by rw [← hz, (latticeIff_2 hF hL₁ z).2 hz₁, map_zero]))
          h0
      · exact Finset.mem_image.2 ⟨t, ht, hInjectiveEqMapInjective (by rw [hT t ht, ← hz, hcongrImpl z t hzt])⟩
  have hImageEqBy_3 : ∀ Q ∈ s.image T, -Q ∈ s.image T := by
    intro Q hQ
    rw [hS] at hQ ⊢
    exact ⟨neg_ne_zero.2 hQ.1, by rw [map_neg, hQ.2, neg_zero]⟩
  refine ⟨φ, s.image T, hS, ?_, ?_⟩
  ·
    intro g P
    have : CharZero (AlgebraicClosure F) := ι.charZero
    have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
    obtain ⟨τ, hτ⟩ := existsToAlgebraFaithfulSMul ι (ι.comp (g : AlgebraicClosure F →+* _))
    have hRingHomIdentity_5 : ∀ a, τ (σ a) = σ a := fun a ↦ by
      rw [← hAlgebraMapEqPowerSeries, hτ, RingHom.comp_apply]
      exact congrArg ι (g.commutes a)
    have hLe_10 : ∀ W : WeierstrassCurve F, (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := fun W ↦ by
      rw [map_map]
      congr 1
      ext a
      simp [hRingHomIdentity_5]
    have hMulLeLam : ∀ z, Ψ (toAffinePoint_3 _ L₁ z) = toAffinePoint_3 _ L₂ (τ (σ α) * z) := by
      rw [hRingHomIdentity_5]
      exact hΨ
    have key := weierstrassCurvePeriodPairEq hF τ (hLe_10 W₁) (hLe_10 W₂) hL₁ hL₂ hmul hΨ hMulLeLam
    have hg : ∀ x, τ (ι x) = ι (g x) := fun x ↦ hτ x
    apply hInjectiveIdentity_18
    rw [hφ, mapZeroPointEq W₁ σ ι h₁ τ (hLe_10 W₁) g hg, ← key, ← hφ,
      mapZeroPointEq W₂ σ ι h₂ τ (hLe_10 W₂) g hg]
  ·
    intro P hP
    obtain ⟨z, hz⟩ := surjectiveInProof_3 hF hL₁ (toAffinePoint_11 ι h₁ P)
    have hLatticeEqHL_2 : z ∉ L'.lattice := fun h ↦ hP ((hkerImpl P z hz.symm).2 h)
    have hz₁ : z ∉ L₁.lattice := fun h ↦ hLatticeEqHL_2 (hle h)
    have hxP := toAffinePointEq ι h₁ hF hL₁ hz₁ hz.symm
    have hxTImpl : ∀ t ∈ s, ι (toAffinePoint_7 (T t)) = weierstrassPInProof (W₁.map σ) L₁ t := fun t ht ↦
      toAffinePointEq ι h₁ hF hL₁ (hs.2.1 t ht).2 (hT t ht)
    have hzt : ∀ t ∈ s, z - t ∉ L₁.lattice := fun t ht h ↦
      hLatticeEqHL_2 (by simpa using add_mem (hle h) (hs.2.1 t ht).1)
    have hSubEqWeierstrassP : ∀ t ∈ s, ι (toAffinePoint_7 (P - T t)) = weierstrassPInProof (W₁.map σ) L₁ (z - t) := by
      intro t ht
      refine toAffinePointEq ι h₁ hF hL₁ (hzt t ht) ?_
      rw [map_sub, hT t ht, ← hz, sub_eq_iff_eq_add, ← addIdentity_42 hF hL₁, sub_add_cancel]
    refine ⟨fun Q hQ hx ↦ ?_, ?_⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hQ
      have e : L₁.weierstrassP z = L₁.weierstrassP t := by
        have e' := congrArg ι hx
        rw [hxP, hxTImpl t ht, weierstrassPInProof, weierstrassPInProof] at e'
        exact sub_left_injective e'
      rcases (hF L₁).2 z hz₁ t (hs.2.1 t ht).2 e with h | h
      · exact hLatticeEqHL_2 (by simpa using add_mem (hle h) (hs.2.1 t ht).1)
      · exact hLatticeEqHL_2 (by simpa using sub_mem (hle h) (hs.2.1 t ht).1)
    · apply ι.injective
      have hLatticeEqHL : σ α * z ∉ L₂.lattice := fun h ↦ hLatticeEqHL_2 ((hL' z).2 h)
      have hx₂ : ι (toAffinePoint_7 (φ P)) = weierstrassPInProof (W₂.map σ) L₂ (σ α * z) :=
        toAffinePointEq ι h₂ hF hL₂ hLatticeEqHL (by rw [hφ, ← hz, hΨ])
      have hsym : ∑ Q ∈ s.image T, toAffinePoint_7 (P + Q) = ∑ Q ∈ s.image T, toAffinePoint_7 (P - Q) :=
        Finset.sum_nbij' (fun Q ↦ -Q) (fun Q ↦ -Q) hImageEqBy_3 hImageEqBy_3 (fun Q _ ↦ neg_neg Q)
          (fun Q _ ↦ neg_neg Q) (fun Q _ ↦ by rw [sub_neg_eq_add])
      have hsum : ∑ t ∈ s, (ι (toAffinePoint_7 (P - T t)) - ι (toAffinePoint_7 (T t))) =
          ∑ t ∈ s, (L₁.weierstrassP (z - t) - L₁.weierstrassP t) :=
        Finset.sum_congr rfl fun t ht ↦ by rw [hSubEqWeierstrassP t ht, hxTImpl t ht, weierstrassPInProof, weierstrassPInProof]; ring
      rw [Finset.sum_sub_distrib, hsym, ← Finset.sum_sub_distrib, Finset.sum_image hInjectiveIdentity_2, hx₂]
      simp only [map_sub, map_mul, map_pow, map_inv₀, map_add, map_div₀, map_sum, map_ofNat, hAlgebraMapEqPowerSeries,
        hxP, hsum]
      obtain ⟨ePImpl, -⟩ := weierstrassPIdentity_4 filterInProof_54 hL' hs z
      rw [weierstrassPInProof, weierstrassPInProof, ePImpl, map_b₂, map_b₂]
      ring

end Corollaries
