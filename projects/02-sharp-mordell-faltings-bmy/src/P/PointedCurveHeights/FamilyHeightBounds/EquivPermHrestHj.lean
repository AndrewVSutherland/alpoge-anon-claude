import P.PointedCurveHeights.FamilyHeightBounds.BranchTop

noncomputable section

namespace Arithmetic.SmoothCurve



section
open MilnorWood CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain
open scoped LaurentSeries

theorem iffUnfoldAndCongr
    {F : Type} [Field F] {A : Subalgebra F F⸨X⸩} (m : ℕ)
    (χ : Fin 0 → A →ₐ[F] F) (η : F⸨X⸩) : IsPolarForm m χ η ↔ IsPluriform m A η := by
  unfold IsPolarForm IsPluriform
  refine and_congr Iff.rfl ⟨fun ⟨N, hN⟩ => ?_, fun h => ⟨0, fun c _ => ?_⟩⟩
  · simpa using hN 1 (fun i => i.elim0)
  · simpa using h

theorem iffUnfold_5
    {F : Type} [Field F] [NumberField F] {A : Subalgebra F F⸨X⸩} (m : ℕ)
    (χ : Fin 0 → A →ₐ[F] F) (h : ℝ) : PolarFormsLe m χ h ↔ FormsLe m A h := by
  unfold PolarFormsLe FormsLe
  simp only [iffUnfoldAndCongr]

theorem subalgebraIff_9 {F : Type} [Field F] [NumberField F] {n m : ℕ}
    {A A' : Subalgebra F F⸨X⸩} (e : A = A') (χ : Fin n → A' →ₐ[F] F) (h : ℝ) :
    PolarFormsLe m (fun i => (χ i).comp (Subalgebra.equivOfEq A A' e).toAlgHom) h ↔
      PolarFormsLe m χ h := by
  subst e
  have : (fun i => (χ i).comp (Subalgebra.equivOfEq A A rfl).toAlgHom) = χ :=
    funext fun i => AlgHom.ext fun c => rfl
  rw [this]

theorem arithmeticSmoothCurve_15 {F : Type} [Field F] [NumberField F] {P : Pair F}
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : P.PrimeIsDedekindDomainCondition S) : P.C.PrimeIsDedekindDomainCondition S :=
  fun l hl => by
    obtain ⟨𝒳, Z, t, i, z, hs, hp, hpb, -⟩ := hS l hl
    exact ⟨𝒳, t, i, hs, hp, hpb⟩

theorem valuationIffFinitePlace
    {F : Type} [Field F] [NumberField F] (l : HeightOneSpectrum (𝓞 F)) (a : F) :
    a ∈ (l.valuation F).valuationSubring ↔ FinitePlace.mk l a ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def]
  rw [NNReal.coe_le_one, WithZeroMulInt.toNNReal_le_one_iff]
  exact HeightOneSpectrum.one_lt_absNorm_nnreal l

theorem pairInProof_17
    (G : DomIntegralIdentityFinFaceData) {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) (x : C.Point)
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : C.PrimeIsDedekindDomainCondition S) :
    (⟨C, x, ∅, by simp, by simp⟩ : Pair F).PrimeIsDedekindDomainCondition S := fun l hl => by
  have := ((G.ratFunc_32 F C x (FinitePlace.mk l) _ (valuationIffFinitePlace l)).1).mp
    (hS l hl)
  simpa [Pair.SpaceDetIdentityCondition] using this

theorem zIdentity_78
    (fractionRingAlgebraMap : PairInjectiveCondition) {E : Type} [Field E] {C' : SmoothCurve E}
    {x' z : C'.Point} (h : x'.valuationLtOne_4 = z.valuationLtOne_4) : x' = z :=
  (fractionRingAlgebraMap E ⟨C', x', ∅, by simp, by simp⟩ 0).1 h

theorem arithmeticSmoothCurveEq_2
    {F E : Type} [Field F] [Field E] {C : SmoothCurve F} {C' : SmoothCurve E}
    {p : C'.X ⟶ C.X} {e : C.Point → C'.Point} (hpe : ∀ x, p ⁻¹' {x.valuationLtOne_4} = {(e x).valuationLtOne_4})
    (x : C.Point) : p (e x).valuationLtOne_4 = x.valuationLtOne_4 := by
  have h : (e x).valuationLtOne_4 ∈ p ⁻¹' {x.valuationLtOne_4} := by rw [hpe]; rfl
  simpa using h

theorem zIdentity_96
    {F E : Type} [Field F] [Field E] {C : SmoothCurve F} {C' : SmoothCurve E}
    {p : C'.X ⟶ C.X} {e : C.Point → C'.Point} (hpe : ∀ x, p ⁻¹' {x.valuationLtOne_4} = {(e x).valuationLtOne_4})
    (x : C.Point) {z : C'.X} (hz : p z = x.valuationLtOne_4) : z = (e x).valuationLtOne_4 := by
  have h : z ∈ p ⁻¹' {x.valuationLtOne_4} := hz
  rw [hpe] at h
  exact h

theorem rangeIdentity_212
    {F E : Type} [Field F] [Field E] {C : SmoothCurve F} {C' : SmoothCurve E}
    {p : C'.X ⟶ C.X} {e : C.Point → C'.Point} (hpe : ∀ x, p ⁻¹' {x.valuationLtOne_4} = {(e x).valuationLtOne_4})
    {n : ℕ} (y : Fin n → C.Point) :
    p ⁻¹' Set.range (fun i => (y i).valuationLtOne_4) = Set.range fun i => (e (y i)).valuationLtOne_4 := by
  rw [← Set.iUnion_singleton_eq_range, ← Set.iUnion_singleton_eq_range, Set.preimage_iUnion]
  simp only [hpe]

theorem subalgebraGt_9 {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ}
    {A : Subalgebra F F⸨X⸩} {A' : Subalgebra E E⸨X⸩} (hA : A' = extend A E)
    (χ : Fin n → A →ₐ[F] F) (finiteIndexInProof_45 : Fin n → A' →ₐ[E] E)
    (h : ∀ i (c : A) (c' : A'), c'.1 = c.1.map (algebraMap F E) →
      finiteIndexInProof_45 i c' = algebraMap F E (χ i c)) :
    SamePoints χ (fun i => (finiteIndexInProof_45 i).comp (Subalgebra.equivOfEq _ _ hA.symm).toAlgHom) := by
  intro i a a' ha
  exact h i a _ ha

theorem subalgebraEqAlgebraMap_2
    {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ}
    {A : Subalgebra F F⸨X⸩} {A' : Subalgebra E E⸨X⸩} (hA : A' = extend A E)
    (χ : Fin n → A →ₐ[F] F) (χ' : Fin n → extend A E →ₐ[E] E) (hs : SamePoints χ χ') (i : Fin n)
    (c : A) (c' : A') (hc : c'.1 = c.1.map (algebraMap F E)) :
    (χ' i).comp (Subalgebra.equivOfEq _ _ hA).toAlgHom c' = algebraMap F E (χ i c) :=
  hs i c _ hc

theorem hrestHj
    (G : DomIntegralIdentityFinFaceData) (iUnionSingletonEqRange : PairInjectiveCondition) (padicIntDistinct : PerfectFieldIsAlgebraicCondition)
    (equivPerm : NumberFieldSmoothCurveCondition_23) {g r : ℕ} {a b B : ℝ}
    (hc : CanonicalHeightWith g 0 r a b B) : HeightWith g r a b B := by
  intro F E _ _ _ _ _ C x j S hr hg hj hS m hm
  obtain ⟨⟨C', p, hbc⟩, hrestImpl⟩ := padicIntDistinct F E C
  obtain ⟨-, e, hpe, hexpImpl⟩ := hrestImpl C' p hbc
  obtain ⟨j', hj', hreg, -⟩ := hexpImpl x j hj
  have key := hc F E ⟨C, x, ∅, by simp, by simp⟩ C' p (e x) S hr hg rfl
    (by simp [Pair.degree]) hbc (arithmeticSmoothCurveEq_2 hpe x)
      (pairInProof_17 G C x hS) m hm
  rw [← hreg, ← iffUnfold_5 m (fun i => i.elim0)]
  refine (equivPerm E C' (e x) j' 0 m (fun i => i.elim0) (fun i => i.elim0) _ hj' hm
    (fun i => i.elim0)).mp ?_
  have hT : p ⁻¹' ((∅ : Finset C.X) : Set C.X) =
      Set.range (fun i : Fin 0 => (i.elim0 : C'.Point).valuationLtOne_4) := by
    simp
  rw [hT] at key
  exact key

theorem hcardCardEqZero
    (G : DomIntegralIdentityFinFaceData) (fractionRingAlgebraMap : PairInjectiveCondition) (padicIntDistinct : PerfectFieldIsAlgebraicCondition) (equivPerm : NumberFieldSmoothCurveCondition_23)
    {g r : ℕ} {a b B : ℝ}
    (hw : HeightWith g r a b B) : CanonicalHeightWith g 0 r a b B := by
  intro F E _ _ _ _ _ P C' p x' S hr hg hcard hdegImpl hbc hx hS m hm
  have hΔ : P.Δ = ∅ := Finset.card_eq_zero.mp hcard
  obtain ⟨j, hj⟩ := (G.dimensionInProof_6 F P.C).1 P.x
  obtain ⟨-, e, hpe, hexpImpl⟩ := (padicIntDistinct F E P.C).2 C' p hbc
  obtain ⟨j', hj', hreg, -⟩ := hexpImpl P.x j hj
  obtain rfl : x' = e P.x := zIdentity_78 fractionRingAlgebraMap
    (zIdentity_96 hpe P.x hx)
  have key := hw F E P.C P.x j S hr hg hj (arithmeticSmoothCurve_15 hS) m hm
  rw [← hreg, ← iffUnfold_5 m (fun i => i.elim0)] at key
  have := (equivPerm E C' (e P.x) j' 0 m (fun i => i.elim0) (fun i => i.elim0) _ hj' hm
    (fun i => i.elim0)).mpr key
  have hT : p ⁻¹' (P.Δ : Set P.C.X) =
      Set.range (fun i : Fin 0 => (i.elim0 : C'.Point).valuationLtOne_4) := by
    simp [hΔ]
  rw [hT]
  exact this

theorem hrestHj_2
    (G : DomIntegralIdentityFinFaceData) (fractionRingAlgebraMap : PairInjectiveCondition) (padicIntDistinct : PerfectFieldIsAlgebraicCondition) (equivPerm : NumberFieldSmoothCurveCondition_23)
    {g r : ℕ} {n : ℕ} {a B : ℝ}
    (hc : CanonicalHeightWith g n r (1 + a) (1 + a) B) : PoleHeightAt g n r a B := by
  intro F E _ _ _ _ _ P j y χ S hr hg hj hInjectiveIdentity_12 hΔ hχ hS
  obtain ⟨⟨C', p, hbc⟩, hrestImpl⟩ := padicIntDistinct F E P.C
  obtain ⟨-, e, hpe, hexpImpl⟩ := hrestImpl C' p hbc
  obtain ⟨j', hj', hreg, hvalImpl⟩ := hexpImpl P.x j hj
  obtain ⟨ev, logHeightLeFinrank⟩ := G.values E C' (e P.x) j' hj'
  have hNeInProof : ∀ i, e (y i) ≠ e P.x := by
    intro i h
    have h1 := arithmeticSmoothCurveEq_2 hpe (y i)
    rw [h, arithmeticSmoothCurveEq_2 hpe P.x] at h1
    apply P.off
    have h2 : P.x.valuationLtOne_4 ∈ (P.Δ : Set P.C.X) := by rw [hΔ, h1]; exact ⟨i, rfl⟩
    exact h2
  have hχ' : ∀ i, ExpCondition_5 j' (e (y i)) (ev ⟨e (y i), hNeInProof i⟩) := fun i =>
    (logHeightLeFinrank ⟨e (y i), hNeInProof i⟩ _).mpr rfl
  refine ⟨fun i => (ev ⟨e (y i), hNeInProof i⟩).comp (Subalgebra.equivOfEq _ _ hreg.symm).toAlgHom,
    subalgebraGt_9 hreg χ _ fun i => (hvalImpl (y i) (χ i) _ (hχ i)).mp (hχ' i),
      fun m hm => ?_⟩
  rw [subalgebraIff_9]
  refine (equivPerm E C' (e P.x) j' n m (fun i => e (y i)) _ _ hj' hm hχ').mp ?_
  have hcd := ((fractionRingAlgebraMap F P n).2).mpr ⟨y, hInjectiveIdentity_12, hΔ⟩
  have key := hc F E P C' p (e P.x) S hr hg hcd.1 hcd.2 hbc
    (arithmeticSmoothCurveEq_2 hpe P.x) hS m hm
  rw [hΔ, rangeIdentity_212 hpe] at key
  exact key

theorem hcardValues
    (G : DomIntegralIdentityFinFaceData) (fractionRingAlgebraMap : PairInjectiveCondition) (padicIntDistinct : PerfectFieldIsAlgebraicCondition) (equivPerm : NumberFieldSmoothCurveCondition_23)
    {g r : ℕ} {n : ℕ} {a B : ℝ}
    (hp : PoleHeightAt g n r a B) : CanonicalHeightWith g n r (1 + a) (1 + a) B := by
  intro F E _ _ _ _ _ P C' p x' S hr hg hcard hdegImpl hbc hx hS m hm
  obtain ⟨y, hInjectiveIdentity_12, hΔ⟩ := ((fractionRingAlgebraMap F P n).2).mp ⟨hcard, hdegImpl⟩
  obtain ⟨j, hj⟩ := (G.dimensionInProof_6 F P.C).1 P.x
  obtain ⟨ev, logHeightLeFinrank⟩ := G.values F P.C P.x j hj
  have hNeInProof : ∀ i, y i ≠ P.x := by
    intro i h
    apply P.off
    have h2 : P.x.valuationLtOne_4 ∈ (P.Δ : Set P.C.X) := by rw [hΔ, ← h]; exact ⟨i, rfl⟩
    exact h2
  have hχ : ∀ i, ExpCondition_5 j (y i) (ev ⟨y i, hNeInProof i⟩) := fun i =>
    (logHeightLeFinrank ⟨y i, hNeInProof i⟩ _).mpr rfl
  obtain ⟨χ', hValuationIff, hle⟩ := hp F E P j y _ S hr hg hj hInjectiveIdentity_12 hΔ hχ hS
  obtain ⟨-, e, hpe, hexpImpl⟩ := (padicIntDistinct F E P.C).2 C' p hbc
  obtain ⟨j', hj', hreg, hvalImpl⟩ := hexpImpl P.x j hj
  obtain rfl : x' = e P.x := zIdentity_78 fractionRingAlgebraMap
    (zIdentity_96 hpe P.x hx)
  have hχ' : ∀ i, ExpCondition_5 j' (e (y i))
      ((χ' i).comp (Subalgebra.equivOfEq _ _ hreg).toAlgHom) := fun i =>
    (hvalImpl (y i) _ _ (hχ i)).mpr
      (subalgebraEqAlgebraMap_2 hreg (fun i => ev ⟨y i, hNeInProof i⟩) χ' hValuationIff i)
  have := (equivPerm E C' (e P.x) j' n m (fun i => e (y i)) _ _ hj' hm hχ').mpr
    ((subalgebraIff_9 hreg χ' _).mpr (hle m hm))
  rw [hΔ, rangeIdentity_212 hpe]
  exact this

end

theorem equivPermHrestHj : ArithmeticSmoothCurveCondition_75 := fun G fractionRingAlgebraMap padicIntDistinct equivPerm _ _ _ _ _ =>
  ⟨⟨hrestHj G fractionRingAlgebraMap padicIntDistinct equivPerm,
      hcardCardEqZero G fractionRingAlgebraMap padicIntDistinct equivPerm⟩,
    fun _ => ⟨hrestHj_2 G fractionRingAlgebraMap padicIntDistinct equivPerm,
      hcardValues G fractionRingAlgebraMap padicIntDistinct equivPerm⟩⟩

end Arithmetic.SmoothCurve
