module
public import P.SerreUniformityBounds.TorsionPointValuations.CorollariesCondition3

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve Polynomial

open Classical in
private theorem unfoldWeierstrassCurveEq {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (t : R) : (weierstrassCurve_2 j₀ t).map f = weierstrassCurve_2 j₀ (f t) := by
  unfold weierstrassCurve_2
  split_ifs <;> ext <;> simp [map_ofNat]

open Classical in
private theorem weierstrassCurveIdentity_6 {R S : Type} [Field R] [Field S] [Algebra R S]
    (j₀ : ℤ) : (weierstrassCurve_2 j₀ (0 : R)).baseChange S = weierstrassCurve_2 j₀ (0 : S) := by
  rw [baseChange, unfoldWeierstrassCurveEq, map_zero]

open Classical in
private theorem valueNeZero_177 {K : Type} [Field K] [CharZero K] {j₀ : ℤ}
    (hj : j₀ = 0 ∨ j₀ = 1728) : (weierstrassCurve_2 j₀ (0 : K)).Δ ≠ 0 := by
  rcases hj with rfl | rfl <;>
    simp [weierstrassCurve_2, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]

open Classical in
private theorem pIdentity_13 {F : Type} [Field F] {W : WeierstrassCurve F}
    {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) :
    P = Q ∨ P = -Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact absurd rfl hQ
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h
  rcases Affine.Y_eq_of_X_eq h₁.1 h₂.1 h with hy | hy
  · left
    subst h hy
    rfl
  · right
    subst h hy
    rfl

open Classical in
private theorem valueEqZero_1069 {p : ℕ} (v : Fin 2 → ZMod p) : p • v = 0 := by
  ext i
  simp [nsmul_eq_mul]

open Classical in
private theorem weierstrassCurvePre (hB : FInProof_2) (hR : WeierstrassCurveToAffineCondition) {j₀ : ℤ}
    {p : ℕ} (hj : j₀ = 0 ∨ j₀ = 1728) (hp : p.Prime) (h5 : 5 ≤ p) :
    ((weierstrassCurve_2 j₀ (0 : ℚ)).preΨ p).Separable := by
  have := Fact.mk hp
  set W := weierstrassCurve_2 j₀ (0 : ℚ) with hW
  obtain ⟨e, ⟨hinj, -⟩, -⟩ := hB ℚ W p (valueNeZero_177 hj) (by omega)
  set subfieldInProof := AlgebraicClosure ℚ
  have : CharZero subfieldInProof := (RingHom.charZero_iff (algebraMap ℚ subfieldInProof).injective).1 inferInstance
  set f := (W.baseChange subfieldInProof).preΨ p with hf
  have hPreEqConstantCoeff : f = (W.preΨ p).map (algebraMap ℚ subfieldInProof) := map_preΨ _ _ _
  have hp0 : ((p : ℤ) : subfieldInProof) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have rEqZero : f ≠ 0 := preΨ_ne_zero _ hp0
  have hdegImpl : f.natDegree = (p ^ 2 - 1) / 2 := by
    rw [hf, natDegree_preΨ _ hp0]
    have : ¬ Even (p : ℤ) := by
      rw [Int.not_even_iff_odd]
      exact_mod_cast hodd
    simp [this]
  have hΔ : (W.baseChange subfieldInProof).Δ ≠ 0 := by
    rw [hW, weierstrassCurveIdentity_6]
    exact valueNeZero_177 hj
  have oneLeExpExp : ∀ v : Fin 2 → ZMod p, v ≠ 0 → (e v).xRep 0 ∈ f.roots.toFinset := by
    intro v hvImpl
    have hNeInProof : e v ≠ 0 := fun h => hvImpl (hinj (h.trans (map_zero e).symm))
    have hkill : p • e v = 0 := by rw [← map_nsmul, valueEqZero_1069, map_zero]
    have := (hR subfieldInProof (W.baseChange subfieldInProof) (e v) p hΔ hodd (by exact_mod_cast hp0) hNeInProof).1 hkill
    rw [Multiset.mem_toFinset, mem_roots rEqZero]
    exact this
  set s := (Finset.univ : Finset (Fin 2 → ZMod p)).erase 0
  have hs : s.card = p ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp
  have hSLeUniv : ∀ b ∈ s.image (fun v => (e v).xRep 0),
      (s.filter (fun a => (e a).xRep 0 = b)).card ≤ 2 := by
    intro b hb
    obtain ⟨v, hvImpl, rfl⟩ := Finset.mem_image.1 hb
    have hv0Impl : v ≠ 0 := (Finset.mem_erase.1 hvImpl).1
    have hsub : s.filter (fun a => (e a).xRep 0 = (e v).xRep 0) ⊆ {v, -v} := by
      intro u hu
      obtain ⟨hus, tendstoAtTop_26⟩ := Finset.mem_filter.1 hu
      have hu0 : u ≠ 0 := (Finset.mem_erase.1 hus).1
      have hNeInProof : ∀ z : Fin 2 → ZMod p, z ≠ 0 → e z ≠ 0 :=
        fun z hz h => hz (hinj (h.trans (map_zero e).symm))
      rcases pIdentity_13 (hNeInProof u hu0) (hNeInProof v hv0Impl) tendstoAtTop_26 with h | h
      · simp [hinj h]
      · rw [← map_neg] at h
        simp [hinj h]
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have hcountImpl := Finset.card_le_mul_card_image s 2 hSLeUniv
  have himgImpl : (s.image (fun v => (e v).xRep 0)).card ≤ f.roots.toFinset.card := by
    refine Finset.card_le_card fun b hb => ?_
    obtain ⟨v, hvImpl, rfl⟩ := Finset.mem_image.1 hb
    exact oneLeExpExp v (Finset.mem_erase.1 hvImpl).1
  have h1 := Multiset.toFinset_card_le f.roots
  have h2 := card_roots' f
  have heq : f.roots.toFinset.card = f.roots.card := by omega
  have hRootEqBy := Multiset.toFinset_card_eq_card_iff_nodup.1 heq
  have hsep := (nodup_roots_iff_of_splits rEqZero (IsAlgClosed.splits f)).1 hRootEqBy
  rw [hPreEqConstantCoeff] at hsep
  exact (separable_map (algebraMap ℚ subfieldInProof)).1 hsep

open Classical in
private theorem weierstrassCurveIdentity_24 {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (n : ℤ) :
    (weierstrassCurve_2 j₀ (0 : K)).preΨ n =
      ((weierstrassCurve_2 j₀ (0 : ℚ)).preΨ n).map (algebraMap ℚ K) := by
  rw [← map_preΨ, ← baseChange, weierstrassCurveIdentity_6]

open Classical in
private theorem derivativeNeZero (hB : FInProof_2) (hR : WeierstrassCurveToAffineCondition)
    {K : Type} [Field K] [CharZero K] {j₀ : ℤ} {p : ℕ}
    {P : (weierstrassCurve_2 j₀ (0 : K)).toAffine.Point} (hj : j₀ = 0 ∨ j₀ = 1728) (hp : p.Prime)
    (h5 : 5 ≤ p) (hP : addOrderOf P = p) :
    ((weierstrassCurve_2 j₀ (0 : K)).preΨ p).derivative.eval (P.xRep 0) ≠ 0 := by
  have hNeInProof : P ≠ 0 := by
    rintro rfl
    rw [addOrderOf_zero] at hP
    exact hp.one_lt.ne hP
  have hkill : p • P = 0 := hP ▸ addOrderOf_nsmul_eq_zero P
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hx := (hR K _ P p (valueNeZero_177 hj) hodd (by exact_mod_cast hp.ne_zero)
    hNeInProof).1 hkill
  have hsep : ((weierstrassCurve_2 j₀ (0 : K)).preΨ p).Separable := by
    rw [weierstrassCurveIdentity_24]
    exact (weierstrassCurvePre hB hR hj hp h5).map
  exact hsep.eval₂_derivative_ne_zero (RingHom.id K) hx

open Classical in
private noncomputable def baseChangeToAffine_2 {E : Type} [Field E] {W : WeierstrassCurve E} :
    W.toAffine.Point → Finset E
  | .zero => ∅
  | .some x y _ => {x, y}

open Classical in
private theorem existsBaseChangeToAffine {K : Type} [Field K] (W : WeierstrassCurve K)
    (M : IntermediateField K (AlgebraicClosure K))
    (T : (W.baseChange (AlgebraicClosure K)).toAffine.Point)
    (hT : ∀ z ∈ baseChangeToAffine_2 T, z ∈ M) :
    ∃ Q : (W.baseChange M).toAffine.Point, Affine.Point.map (W' := W) M.val Q = T := by
  rcases T with _ | ⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  · have hx : x ∈ M := hT x (by simp [baseChangeToAffine_2])
    have hy : y ∈ M := hT y (by simp [baseChangeToAffine_2])
    exact ⟨.some ⟨x, hx⟩ ⟨y, hy⟩
      ((Affine.baseChange_nonsingular (W := W) (f := M.val) M.val.injective ⟨x, hx⟩
        ⟨y, hy⟩).1 h),
      rfl⟩

open Classical in
private theorem vEqOne {x : WithZero (Multiplicative ℤ)} {n : ℕ} (hn : n ≠ 0)
    (h : x ^ n = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hx | hx | hx
  · exact absurd h (pow_lt_one₀ zero_le hx hn).ne
  · exact hx
  · exact absurd h (one_lt_pow₀ hx hn).ne'

open Classical in
private theorem valuationEqOne_109 (hB : FInProof_2) (hS : NumberFieldHeightOneSpectrum_20)
    {K : Type} [Field K] [NumberField K] {j₀ : ℤ} {p : ℕ}
    {P : (weierstrassCurve_2 j₀ (0 : K)).toAffine.Point} (hj : j₀ = 0 ∨ j₀ = 1728) (hp : p.Prime)
    (h5 : 5 ≤ p) (hP : addOrderOf P = p) (w : HeightOneSpectrum (𝓞 K))
    (hw : w.valuation K (6 * p : K) = 1) :
    w.valuation K (((weierstrassCurve_2 j₀ (0 : K)).preΨ p).derivative.eval (P.xRep 0)) = 1 := by
  have hNeInProof : P ≠ 0 := by
    rintro rfl
    exact hp.one_lt.ne (addOrderOf_zero (G := (weierstrassCurve_2 j₀ (0 : K)).toAffine.Point) ▸ hP)
  have hkill : p • P = 0 := by
    rw [← hP]
    exact addOrderOf_nsmul_eq_zero P
  have := Fact.mk hp
  obtain ⟨e, ⟨hinj, -⟩, -⟩ :=
    hB K (weierstrassCurve_2 j₀ (0 : K)) p (valueNeZero_177 hj) (by omega)
  set subfieldInProof := AlgebraicClosure K
  set S : Finset subfieldInProof := Finset.univ.biUnion fun v => baseChangeToAffine_2 (e v)
  set M := IntermediateField.adjoin K (S : Set subfieldInProof)
  have : FiniteDimensional K M :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField M := NumberField.of_module_finite K M
  have hlift : ∀ v, ∃ Q : ((weierstrassCurve_2 j₀ (0 : K)).baseChange M).toAffine.Point,
      Affine.Point.map (W' := weierstrassCurve_2 j₀ (0 : K)) M.val Q = e v := fun v =>
    existsBaseChangeToAffine _ M (e v) fun z hz =>
      IntermediateField.subset_adjoin K _ (Finset.mem_biUnion.2 ⟨v, Finset.mem_univ _, hz⟩)
  choose lift hlift using hlift
  have hInjectiveIdentity_23 := Affine.Point.map_injective (W' := weierstrassCurve_2 j₀ (0 : K)) M.val
  have hInjectiveEqHlift : Function.Injective lift := fun a b h => hinj (by rw [← hlift a, ← hlift b, h])
  set s := (Finset.univ : Finset (Fin 2 → ZMod p)).image lift
  have hs : s.card = p ^ 2 := by
    rw [Finset.card_image_of_injective _ hInjectiveEqHlift, Finset.card_univ]
    simp
  have hMapPre : ∀ Q ∈ s, p • Q = 0 := by
    intro Q hQ
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hQ
    apply hInjectiveIdentity_23
    rw [map_nsmul, hlift, ← map_nsmul, valueEqZero_1069, map_zero, map_zero]
  obtain ⟨Q, hQmax, hQ⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) w.asIdeal
  let w' : HeightOneSpectrum (𝓞 M) :=
    ⟨Q, hQmax.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
  have : w'.asIdeal.LiesOver w.asIdeal := hQ
  have hvalImpl : ∀ x : K, w.valuation K x ^ w.asIdeal.ramificationIdx' w'.asIdeal =
      w'.valuation M (algebraMap K M x) := HeightOneSpectrum.valuation_liesOver M w w'
  have he : w.asIdeal.ramificationIdx' w'.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot
  have hw' : w'.valuation M (6 * p : M) = 1 := by
    have h6Impl := hvalImpl (6 * p)
    rw [hw, one_pow] at h6Impl
    simpa [map_ofNat] using h6Impl.symm
  set P' := Affine.Point.map (W' := weierstrassCurve_2 j₀ (0 : K)) (Algebra.ofId K M)
    (show ((weierstrassCurve_2 j₀ (0 : K)).baseChange K).toAffine.Point from P)
  have hMapPre_3 :=
    Affine.Point.map_injective (W' := weierstrassCurve_2 j₀ (0 : K)) (F := K) (Algebra.ofId K M)
  have hPolynomialDistinct : P' ≠ 0 := fun h => hNeInProof (hMapPre_3 (h.trans (map_zero _).symm))
  have hMapPre_2 : p • P' = 0 := by
    rw [← map_nsmul]
    exact (congrArg _ hkill).trans (map_zero _)
  have hψ : ((weierstrassCurve_2 j₀ (0 : K)).baseChange M).preΨ p =
      ((weierstrassCurve_2 j₀ (0 : K)).preΨ p).map (algebraMap K M) := map_preΨ _ _ _
  have hsep := hS M w' j₀ p
  rw [← weierstrassCurveIdentity_6 (R := K)] at hsep
  obtain ⟨-, h2, -⟩ := hsep (s := s) hj hp h5 hw' hs (by convert hMapPre) P' P'
    (by convert hMapPre_2) (by convert hMapPre_2) hPolynomialDistinct
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl hNeInProof
  have hx : P'.xRep 0 = algebraMap K M x := rfl
  rw [hx, hψ, derivative_map, eval_map, eval₂_at_apply, ← hvalImpl] at h2
  exact vEqOne he h2

open Classical in
private theorem corollariesInProof_405 (hB : FInProof_2) (hR : WeierstrassCurveToAffineCondition)
    (hS : NumberFieldHeightOneSpectrum_20) : CharZeroWeierstrassCurveCondition_6 := by
  intro K _ _ j₀ p P hj hp h5 hP
  exact ⟨derivativeNeZero hB hR hj hp h5 hP,
    fun _ w hw _ => valuationEqOne_109 hB hS hj hp h5 hP w hw⟩

open Classical in
theorem corollariesInProof_182 : CorollariesCondition_317 :=
  fun hB hR hS => corollariesInProof_405 hB hR hS

end Corollaries
