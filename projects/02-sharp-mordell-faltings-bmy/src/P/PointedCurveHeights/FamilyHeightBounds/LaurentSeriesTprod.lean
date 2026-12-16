import P.PointedCurveHeights.FamilyHeightBounds.BranchTop

noncomputable section

namespace Arithmetic.SmoothCurve



namespace isAlgebraicIntermediateField_10
open MilnorWood KaehlerDifferential PiTensorProduct
open scoped LaurentSeries TensorProduct

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem cardEqPow {m : ℕ} (W : ValuationSubring K) {w : K} (hw : w ∈ W) {ω : ⨂[K]^m Ω[K⁄F]}
    (h : ω ∈ pluriformsOn F m (W : Set K)) : w • ω ∈ pluriformsOn F m (W : Set K) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    rw [smul_smul]
    exact Submodule.subset_span ⟨w * c, mul_mem hw hc, u, hu, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ a hx

theorem coneInProof_10 (m : ℕ) (t s : K) :
    s • power F m (D F K t) ∈ pluriformsOn F m ((⊤ : ValuationSubring K) : Set K) :=
  Submodule.subset_span
    ⟨s, ValuationSubring.mem_top _, fun _ => t, fun _ => ValuationSubring.mem_top _, rfl⟩

theorem wMembership_20 (W : ValuationSubring K) {x : K} (h : W.valuation x = 1) : x⁻¹ ∈ W := by
  rw [← W.valuation_le_one_iff, map_inv₀, h, inv_one]

theorem valuationEqOne_148 (W : ValuationSubring K) {x : K} (hx : x ∈ W) (hx' : x⁻¹ ∈ W)
    (h0 : x ≠ 0) :
    W.valuation x = 1 :=
  (W.valuation_eq_one_iff ⟨x, hx⟩).1
    (isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, hx'⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩)

theorem valuationEqOne_119 (W : ValuationSubring K) (hW : Over F W) {a : F} (ha : a ≠ 0) :
    W.valuation (algebraMap F K a) = 1 :=
  valuationEqOne_148 W (hW a) (by rw [← map_inv₀]; exact hW a⁻¹) (by simpa using ha)

theorem toRingHomNonneg (a : F) : 0 ≤ (algebraMap F F⸨X⸩ a).order := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.order_C]

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

abbrev S (j : K →ₐ[F] F⸨X⸩) (m : ℕ) : Submodule (regularOff j) F⸨X⸩ :=
  Submodule.span (regularOff j) (Set.range fun a : Fin m → regularOff j =>
    ∏ i, LaurentSeries.derivative F (a i).1)

theorem prodMembership_18 (j : K →ₐ[F] F⸨X⸩) : ∀ (m : ℕ) (ζ : Fin m → F⸨X⸩),
    (∀ i, ζ i ∈ Submodule.span (regularOff j)
      (Set.range fun a : regularOff j => LaurentSeries.derivative F a.1)) → ∏ i, ζ i ∈ S j m
  | 0, ζ, _ => Submodule.subset_span ⟨Fin.elim0, by simp⟩
  | m + 1, ζ, h => by
    rw [Fin.prod_univ_succ]
    have h1 := Submodule.mul_mem_mul (h 0) (prodMembership_18 j m (fun i => ζ i.succ) fun i => h i.succ)
    rw [Submodule.span_mul_span] at h1
    refine Submodule.span_le.2 ?_ h1
    rintro _ ⟨x, ⟨a, rfl⟩, y, ⟨b, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Fin.cons a b, by simp [Fin.prod_univ_succ]⟩

theorem laurentSeriesIdentity_12 (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ) (R : Subalgebra F K)
    (hR : ∀ c : regularOff j, ∃ f ∈ R, j f = c.1)
    (hsep : ∀ u : K, ∃ d : K, D F K u = d • D F K t)
    (hch : ∀ u d : K, D F K u = d • D F K t →
      LaurentSeries.derivative F (j u) = j d * LaurentSeries.derivative F (j t))
    (hpowImpl : ∀ d : Fin m → K, (tprod K fun i => d i • D F K t) = (∏ i, d i) • power F m (D F K t))
    (W : ValuationSubring K) (schemeInProof_21 : (R : Set K) ⊆ W) :
    ∀ ζ ∈ S j m, ∃ g, ζ = j g * LaurentSeries.derivative F (j t) ^ m ∧
      g • power F m (D F K t) ∈ pluriformsOn F m (W : Set K) := by
  intro ζ hζ
  induction hζ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    choose f hf castGt_2 using fun i => hR (a i)
    choose d hd using fun i => hsep (f i)
    refine ⟨∏ i, d i, ?_, ?_⟩
    · calc ∏ i, LaurentSeries.derivative F (a i).1
          = ∏ i, (j (d i) * LaurentSeries.derivative F (j t)) :=
            Finset.prod_congr rfl fun i _ => by rw [← castGt_2 i]; exact hch _ _ (hd i)
        _ = _ := by
          rw [Finset.prod_mul_distrib, map_prod, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
    · rw [← hpowImpl d]
      have : (fun i => d i • D F K t) = fun i => D F K (f i) := funext fun i => (hd i).symm
      rw [this]
      exact Submodule.subset_span ⟨1, W.one_mem, f, fun i => schemeInProof_21 (hf i), (one_smul _ _).symm⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨g1, rfl, h1⟩ := hx
    obtain ⟨g2, rfl, h2⟩ := hy
    exact ⟨g1 + g2, by rw [map_add, add_mul], by rw [add_smul]; exact add_mem h1 h2⟩
  | smul c x _ hx =>
    obtain ⟨g, rfl, h⟩ := hx
    obtain ⟨f, hf, castGt_2⟩ := hR c
    refine ⟨f * g, ?_, ?_⟩
    · rw [Subalgebra.smul_def, smul_eq_mul, ← castGt_2, map_mul, mul_assoc]
    · rw [mul_smul]; exact cardEqPow W (schemeInProof_21 hf) h

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem valuationEqLaurentSeries (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ) (R : Subalgebra F K)
    (hRA : ∀ f ∈ R, j f ∈ regularOff j)
    (hsep : ∀ u : K, ∃ d : K, D F K u = d • D F K t)
    (hinj : ∀ d d' : K, d • D F K t = d' • D F K t → d = d')
    (hch : ∀ u d : K, D F K u = d • D F K t →
      LaurentSeries.derivative F (j u) = j d * LaurentSeries.derivative F (j t))
    (hpowImpl : ∀ d : Fin m → K, (tprod K fun i => d i • D F K t) = (∏ i, d i) • power F m (D F K t))
    (hbij : Function.Bijective fun s : K => s • power F m (D F K t))
    (W : ValuationSubring K)
    (hloc : ∀ f ∈ W, ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R) (s : K)
    (hs : s • power F m (D F K t) ∈ pluriformsOn F m (W : Set K)) :
    ∃ b ∈ R, W.valuation b = 1 ∧
      j b * (j s * LaurentSeries.derivative F (j t) ^ m) ∈ S j m := by
  set dt := LaurentSeries.derivative F (j t)
  set e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton K _ (power F m (D F K t))) hbij
  have he : ∀ g : K, e.symm (g • power F m (D F K t)) = g := fun g => e.symm_apply_apply g
  suffices key : ∀ ω ∈ pluriformsOn F m (W : Set K), ∃ b ∈ R, W.valuation b = 1 ∧
      j (b * e.symm ω) * dt ^ m ∈ S j m by
    obtain ⟨b, hb, hvImpl, h⟩ := key _ hs
    rw [he, map_mul, mul_assoc] at h
    exact ⟨b, hb, hvImpl, h⟩
  intro ω hω
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    obtain ⟨sc, hLaurentSeries_3, hscv, hLaurentSeries_2⟩ := hloc c hc
    choose injectiveIdentity injectiveIdentity_21 hsuv injectiveIdentity_22 using fun i => hloc (u i) (hu i)
    have hIdealEqFinrank : (∏ i, injectiveIdentity i) ∈ R := Subalgebra.prod_mem R fun i _ => injectiveIdentity_21 i
    set b0Impl := sc * ∏ i, injectiveIdentity i with hb0Impl
    have hMulMemIdentity_6 : b0Impl ∈ R := R.mul_mem hLaurentSeries_3 hIdealEqFinrank
    have hValuationIdentity_52 : W.valuation b0Impl = 1 := by
      rw [hb0Impl, map_mul, map_prod, hscv, one_mul]
      exact Finset.prod_eq_one fun i _ => hsuv i
    have hMulEqBy_284 : b0Impl * c ∈ R := by
      rw [hb0Impl, mul_right_comm]; exact R.mul_mem hLaurentSeries_2 hIdealEqFinrank
    have hMulEqBy_234 : ∀ i, b0Impl * u i ∈ R := by
      intro i
      rw [hb0Impl, ← Finset.mul_prod_erase Finset.univ injectiveIdentity (Finset.mem_univ i)]
      have : sc * (injectiveIdentity i * ∏ k ∈ Finset.univ.erase i, injectiveIdentity k) * u i =
          (injectiveIdentity i * u i) * (sc * ∏ k ∈ Finset.univ.erase i, injectiveIdentity k) := by ring
      rw [this]
      exact R.mul_mem (injectiveIdentity_22 i) (R.mul_mem hLaurentSeries_3 (Subalgebra.prod_mem R fun k _ => injectiveIdentity_21 k))
    choose d hd using fun i => hsep (u i)
    obtain ⟨e0, he0⟩ := hsep b0Impl
    choose condInr heiImpl using fun i => hsep (b0Impl * u i)
    have hrel : ∀ i, b0Impl ^ 2 * d i = b0Impl * condInr i - b0Impl * u i * e0 := by
      intro i
      have h1 : D F K (b0Impl * u i) = (b0Impl * d i + u i * e0) • D F K t := by
        rw [Derivation.leibniz, hd i, he0, smul_smul, smul_smul, ← add_smul]
      have := hinj _ _ ((heiImpl i).symm.trans h1)
      rw [this]; ring
    have hx : e.symm (c • tprod K fun i => D F K (u i)) = c * ∏ i, d i := by
      have : (c • tprod K fun i => D F K (u i)) = (c * ∏ i, d i) • power F m (D F K t) := by
        simp_rw [hd]; rw [hpowImpl, smul_smul]
      rw [this, he]
    refine ⟨b0Impl * b0Impl ^ (2 * m), R.mul_mem hMulMemIdentity_6 (R.pow_mem hMulMemIdentity_6 _), by
      rw [map_mul, map_pow, hValuationIdentity_52, one_pow, one_mul], ?_⟩
    rw [hx]
    have hfac : ∀ i, j (b0Impl ^ 2 * d i) * dt ∈ Submodule.span (regularOff j)
        (Set.range fun a : regularOff j => LaurentSeries.derivative F a.1) := by
      intro i
      have : j (b0Impl ^ 2 * d i) * dt =
          (⟨j b0Impl, hRA _ hMulMemIdentity_6⟩ : regularOff j) • LaurentSeries.derivative F (j (b0Impl * u i)) -
          (⟨j (b0Impl * u i), hRA _ (hMulEqBy_234 i)⟩ : regularOff j) • LaurentSeries.derivative F (j b0Impl) := by
        rw [hrel, Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul,
          hch _ _ (heiImpl i), hch _ _ he0]
        simp only [map_sub, map_mul]; ring
      rw [this]
      exact sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, hRA _ (hMulEqBy_234 i)⟩, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, hRA _ hMulMemIdentity_6⟩, rfl⟩))
    have hprodImpl := prodMembership_18 j m _ hfac
    have : j (b0Impl * b0Impl ^ (2 * m) * (c * ∏ i, d i)) * dt ^ m =
        (⟨j (b0Impl * c), hRA _ hMulEqBy_284⟩ : regularOff j) • ∏ i : Fin m, j (b0Impl ^ 2 * d i) * dt := by
      rw [Subalgebra.smul_def, smul_eq_mul]
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        map_mul, map_pow, map_prod]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ hprodImpl
  | zero => exact ⟨1, R.one_mem, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b1Impl, hb1, hv1, h1⟩ := hx
    obtain ⟨b2Impl, hb2, hv2Impl, h2⟩ := hy
    refine ⟨b1Impl * b2Impl, R.mul_mem hb1 hb2, by rw [map_mul, hv1, hv2Impl, one_mul], ?_⟩
    have : j (b1Impl * b2Impl * e.symm (x + y)) * dt ^ m =
        (⟨j b2Impl, hRA _ hb2⟩ : regularOff j) • (j (b1Impl * e.symm x) * dt ^ m) +
        (⟨j b1Impl, hRA _ hb1⟩ : regularOff j) • (j (b2Impl * e.symm y) * dt ^ m) := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_add]
      simp only [map_mul, map_add]; ring
    rw [this]
    exact add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
  | smul a x _ hx =>
    obtain ⟨b, hb, hvImpl, h⟩ := hx
    refine ⟨b, hb, hvImpl, ?_⟩
    have h1 : e.symm (a • x) = algebraMap F K a * e.symm x := by
      rw [← algebraMap_smul K a x, map_smul, smul_eq_mul]
    have h2 : j (b * e.symm (a • x)) * dt ^ m =
        (algebraMap F (regularOff j) a) • (j (b * e.symm x) * dt ^ m) := by
      rw [h1, Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_algebraMap]
      simp only [map_mul, AlgHom.commutes]; ring
    rw [h2]
    exact Submodule.smul_mem _ _ h

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem valuationIdentity_233 (R : Subalgebra F K) (W P' : ValuationSubring K) (κ : R →ₐ[F] F)
    (hoverImpl : Over F P') (hP' : ∀ f : R, P'.valuation ((f : K) - algebraMap F K (κ f)) < 1)
    (hTopDistinct_2 : P' ≠ ⊤) (hloc : ∀ f ∈ W, ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R)
    (isCoatomInProof_2 : IsCoatom W) (hNeInProof : W ≠ P') : ∃ f : R, κ f = 0 ∧ W.valuation (f : K) = 1 := by
  by_contra hcon
  push Not at hcon
  apply hNeInProof
  have hRP : ∀ f : R, (f : K) ∈ P' := fun f => by
    have h := hP' f
    have h1 : (f : K) - algebraMap F K (κ f) ∈ P' := (P'.valuation_le_one_iff _).1 h.le
    simpa using add_mem h1 (hoverImpl (κ f))
  have hle : W ≤ P' := by
    intro g hg
    obtain ⟨b, finiteIndexInProof_16, hbv, hbg⟩ := hloc g hg
    have ha : κ ⟨b, finiteIndexInProof_16⟩ ≠ 0 := fun h0 => hcon ⟨b, finiteIndexInProof_16⟩ h0 hbv
    have hav := valuationEqOne_119 P' hoverImpl ha
    have hBNotMemRoots : P'.valuation b = 1 := by
      have h := hP' ⟨b, finiteIndexInProof_16⟩
      rw [← hav] at h
      have := Valuation.map_add_eq_of_lt_right P'.valuation h
      simpa [hav] using this
    have hb0Impl : b ≠ 0 := by rintro rfl; simp at hbv
    have : g = (b * g) * b⁻¹ := by field_simp
    rw [this]
    exact mul_mem (hRP ⟨_, hbg⟩) (wMembership_20 P' hBNotMemRoots)
  exact ((isCoatomInProof_2.le_iff.1 hle).resolve_left hTopDistinct_2).symm

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]
open IsDedekindDomain

theorem existsIsRelPrimePderiv (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ) (R : Subalgebra F K)
    [IsDedekindDomain R] [IsFractionRing R K]
    (hR : ∀ f, f ∈ R ↔ Arithmetic.MilnorWood.Field.ValuationSubringAlgebraMapCondition j f)
    (hA : ∀ y, y ∈ regularOff j ↔ ∃ f, Arithmetic.MilnorWood.Field.ValuationSubringAlgebraMapCondition j f ∧ j f = y)
    (hoverImpl : ∀ W : ValuationSubring K, (R : Set K) ⊆ W →
      (∀ f ∈ W, ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R) ∧ (W ≠ ⊤ → IsCoatom W))
    (hy : ∃ y, Arithmetic.MilnorWood.Field.ValuationSubringAlgebraMapCondition j y ∧ (j y).order < 0)
    (hPolynomialGtAlgebraMap : ∀ W : ValuationSubring K, Over F W → (∀ y ∈ W, 0 ≤ (j y).order) →
      ∀ y, 0 ≤ (j y).order → y ∈ W)
    (hOverBound : ∃ submoduleInProof_24 : ValuationSubring K, Over F submoduleInProof_24 ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ submoduleInProof_24)
    (hsep : ∀ u : K, ∃ d : K, D F K u = d • D F K t)
    (hinj : ∀ d d' : K, d • D F K t = d' • D F K t → d = d')
    (hch : ∀ u d : K, D F K u = d • D F K t →
      LaurentSeries.derivative F (j u) = j d * LaurentSeries.derivative F (j t))
    (hdt : LaurentSeries.derivative F (j t) ≠ 0)
    (hpowImpl : ∀ d : Fin m → K, (tprod K fun i => d i • D F K t) = (∏ i, d i) • power F m (D F K t))
    (hbij : Function.Bijective fun s : K => s • power F m (D F K t))
    (hreg : ∀ s : K, s • power F m (D F K t) ∈ pluriformsOn F m {f | 0 ≤ (j f).order} ↔
      ∀ n < 0, (j s * LaurentSeries.derivative F (j t) ^ m).coeff n = 0)
    (n : ℕ) (χ : Fin n → regularOff j →ₐ[F] F) (P : Fin n → ValuationSubring K)
    (hP : ∀ i, Over F (P i) ∧ ∀ f (c : regularOff j), j f = c.1 →
      (P i).valuation (f - algebraMap F K (χ i c)) < 1) (η : F⸨X⸩) :
    IsPolarForm m χ η ↔ ∃ s, η = j s * LaurentSeries.derivative F (j t) ^ m ∧
      ∀ W ∉ Set.range P, Over F W → s • power F m (D F K t) ∈ pluriformsOn F m (W : Set K) := by
  set dt := LaurentSeries.derivative F (j t)
  have hRA : ∀ f ∈ R, j f ∈ regularOff j := fun f hf => (hA _).2 ⟨f, (hR f).1 hf, rfl⟩
  have hsurj : ∀ c : regularOff j, ∃ f ∈ R, j f = c.1 := fun c => by
    obtain ⟨f, hf, h⟩ := (hA c.1).1 c.2
    exact ⟨f, (hR f).2 hf, h⟩
  let ι : R →ₐ[F] regularOff j := (j.comp R.val).codRestrict (regularOff j) fun f => hRA f f.2
  have hι : ∀ f : R, ((ι f : regularOff j) : F⸨X⸩) = j f := fun f => rfl
  let κ : Fin n → R →ₐ[F] F := fun i => (χ i).comp ι
  have dualNumber_38 : ∀ i (f : R), (P i).valuation ((f : K) - algebraMap F K (κ i f)) < 1 :=
    fun i f => (hP i).2 f (ι f) rfl
  have hRP : ∀ i (f : R), (f : K) ∈ P i := fun i f => by
    have h1 : (f : K) - algebraMap F K (κ i f) ∈ P i :=
      ((P i).valuation_le_one_iff _).1 (dualNumber_38 i f).le
    simpa using add_mem h1 ((hP i).1 (κ i f))
  obtain ⟨y, hFinSuccEquivEqBy, hValuationIdentityIdentity_21⟩ := hy
  have hyR : y ∈ R := (hR y).2 hFinSuccEquivEqBy
  have hyc : ∀ a : F, y - algebraMap F K a ≠ 0 := fun a h => by
    rw [sub_eq_zero] at h
    have := toRingHomNonneg (F := F) a
    rw [← AlgHom.commutes j a, ← h] at this
    exact absurd hValuationIdentityIdentity_21 (not_lt.2 this)
  have hPtop : ∀ i, P i ≠ ⊤ := fun i h => by
    have h1 := dualNumber_38 i ⟨y, hyR⟩
    rw [h] at h1
    have h2 : (⊤ : ValuationSubring K).valuation (y - algebraMap F K (κ i ⟨y, hyR⟩)) = 1 :=
      valuationEqOne_148 _ (ValuationSubring.mem_top _) (ValuationSubring.mem_top _) (hyc _)
    exact absurd h2 (ne_of_lt h1)
  have hInjectiveEqToRingHom : Function.Injective j := j.toRingHom.injective
  have hProdIdentity_13 : ∀ x : Fin n → R, ((∏ i, x i : R) : K) = ∏ i, (x i : K) :=
    fun x => map_prod R.val x Finset.univ
  constructor
  · rintro ⟨hcoefImpl, N, hN⟩
    let pairIdentity : R := ∏ i, (⟨y, hyR⟩ - algebraMap F R (κ i ⟨y, hyR⟩))
    have rEqZero : ∀ i, χ i (ι pairIdentity) = 0 := fun i => by
      show κ i pairIdentity = 0
      simp only [pairIdentity, map_prod, map_sub, AlgHom.commutes]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Algebra.algebraMap_self])
    have hPairIdentityDistinct_2 : (pairIdentity : K) ≠ 0 := by
      change ((∏ i, (⟨y, hyR⟩ - algebraMap F R (κ i ⟨y, hyR⟩)) : R) : K) ≠ 0
      rw [hProdIdentity_13]
      exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa using hyc (κ i ⟨y, hyR⟩)
    obtain ⟨g, hg, -⟩ :=
      laurentSeriesIdentity_12 j t m R hsurj hsep hch hpowImpl ⊤ (fun _ _ => ValuationSubring.mem_top _)
      _ (hN (ι pairIdentity) rEqZero)
    rw [hι] at hg
    have hHahnSeriesDistinct_2 : j (pairIdentity : K) ≠ 0 := (map_ne_zero_iff _ hInjectiveEqToRingHom).2 hPairIdentityDistinct_2
    have hη : η = j (g / (pairIdentity : K) ^ N) * dt ^ m := by
      rw [map_div₀, map_pow, div_mul_eq_mul_div, ← hg]
      field_simp
    refine ⟨g / (pairIdentity : K) ^ N, hη, fun W hWP hOverEqArithmetic => ?_⟩
    set s := g / (pairIdentity : K) ^ N
    by_cases hneg : ∃ z ∈ W, (j z).order < 0
    · have schemeInProof_21 : (R : Set K) ⊆ W := fun f hf => (hR f).1 hf W hOverEqArithmetic hneg
      by_cases hWNeTop : W = ⊤
      · subst hWNeTop; exact coneInProof_10 m t s
      obtain ⟨hloc, isCoatomInProof_2⟩ := hoverImpl W schemeInProof_21
      have hspImpl : ∀ i, ∃ f : R, κ i f = 0 ∧ W.valuation (f : K) = 1 := fun i =>
        valuationIdentity_233 R W (P i) (κ i) (hP i).1 (dualNumber_38 i) (hPtop i) hloc (isCoatomInProof_2 hWNeTop)
          (fun h => hWP ⟨i, h.symm⟩)
      choose singleMembership hHt's singleMembership_11 using hspImpl
      let f : R := ∏ i, singleMembership i
      have hf1 : W.valuation (f : K) = 1 := by
        change W.valuation ((∏ i, singleMembership i : R) : K) = 1
        rw [hProdIdentity_13, map_prod]
        exact Finset.prod_eq_one fun i _ => singleMembership_11 i
      have hEqnIdentity : ∀ i, χ i (ι f) = 0 := fun i => by
        show κ i f = 0
        simp only [f, map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (hHt's i)
      obtain ⟨g', hg', hMkQIdentity⟩ := laurentSeriesIdentity_12 j t m R hsurj hsep hch hpowImpl W schemeInProof_21 _ (hN (ι f) hEqnIdentity)
      rw [hι, hη, ← mul_assoc, ← map_pow, ← map_mul] at hg'
      have hAlgebraicIndependentEqBy : g' = (f : K) ^ N * s :=
        hInjectiveEqToRingHom (mul_right_cancel₀ (pow_ne_zero _ hdt) hg'.symm)
      have hValueEqZero_26 : (f : K) ≠ 0 := by intro h; rw [h] at hf1; simp at hf1
      have hs : s • power F m (D F K t) = ((f : K) ^ N)⁻¹ • (g' • power F m (D F K t)) := by
        rw [hAlgebraicIndependentEqBy, smul_smul, inv_mul_cancel_left₀ (pow_ne_zero _ hValueEqZero_26)]
      rw [hs]
      refine cardEqPow W (wMembership_20 W ?_) hMkQIdentity
      rw [map_pow, hf1, one_pow]
    · push Not at hneg
      have hOrderIdentity_2 : (W : Set K) = {f | 0 ≤ (j f).order} :=
        Set.ext fun f => ⟨fun h => hneg f h, fun h => hPolynomialGtAlgebraMap W hOverEqArithmetic hneg f h⟩
      rw [hOrderIdentity_2, hreg]
      rw [← hη]
      exact hcoefImpl
  · rintro ⟨s, rfl, hs⟩
    obtain ⟨submoduleInProof_24, hSubmodule_35, hPolynomialGtAlgebraMap⟩ := hOverBound
    have hSubmoduleEqBy_54 : submoduleInProof_24 ∉ Set.range P := by
      rintro ⟨i, hi⟩
      have := hRP i ⟨y, hyR⟩
      rw [hi, ← hPolynomialGtAlgebraMap] at this
      exact absurd hValuationIdentityIdentity_21 (not_lt.2 this)
    have hSubmoduleEqOrder : (submoduleInProof_24 : Set K) = {f | 0 ≤ (j f).order} := Set.ext fun f => (hPolynomialGtAlgebraMap f).symm
    have hcoefImpl := hs submoduleInProof_24 hSubmoduleEqBy_54 hSubmodule_35
    rw [hSubmoduleEqOrder, hreg] at hcoefImpl
    refine ⟨hcoefImpl, ?_⟩
    let I : Ideal R :=
      { carrier := {f | j (f : K) * (j s * dt ^ m) ∈ S j m}
        add_mem' := fun {a b} ha hb => by
          show j ((a + b : R) : K) * (j s * dt ^ m) ∈ S j m
          rw [Subalgebra.coe_add, map_add, add_mul]; exact add_mem ha hb
        zero_mem' := by
          show j ((0 : R) : K) * (j s * dt ^ m) ∈ S j m
          rw [Subalgebra.coe_zero, map_zero, zero_mul]; exact zero_mem _
        smul_mem' := fun c x hx => by
          show j ((c * x : R) : K) * (j s * dt ^ m) ∈ S j m
          have := Submodule.smul_mem (S j m) (ι c) hx
          rw [Subalgebra.smul_def, smul_eq_mul, hι] at this
          rw [Subalgebra.coe_mul, map_mul, mul_assoc]; exact this }
    have hlocal : ∀ W : ValuationSubring K, (R : Set K) ⊆ W → W ∉ Set.range P →
        ∃ b ∈ R, W.valuation b = 1 ∧ j b * (j s * dt ^ m) ∈ S j m := fun W schemeInProof_21 hWP =>
      valuationEqLaurentSeries j t m R hRA hsep hinj hch hpowImpl hbij W (hoverImpl W schemeInProof_21).1 s
        (hs W hWP fun c => schemeInProof_21 (R.algebraMap_mem c))
    have hI0 : I ≠ ⊥ := by
      obtain ⟨b, finiteIndexInProof_16, hbv, hb⟩ := hlocal ⊤ (fun _ _ => ValuationSubring.mem_top _)
        (fun ⟨i, hi⟩ => hPtop i hi)
      intro h
      have hbIImpl : (⟨b, finiteIndexInProof_16⟩ : R) ∈ I := hb
      rw [h, Ideal.mem_bot] at hbIImpl
      have : b = 0 := congrArg Subtype.val hbIImpl
      rw [this, map_zero] at hbv
      exact zero_ne_one hbv
    have hq : (∏ i, RingHom.ker (κ i)) ≤ I.radical := by
      rw [Ideal.radical_eq_sInf]
      refine le_sInf fun J ⟨hIJ, hJImpl⟩ => ?_
      by_cases hJ0Impl : J = ⊥
      · exact absurd (eq_bot_iff.2 (hJ0Impl ▸ hIJ)) hI0
      let v : HeightOneSpectrum R := ⟨J, hJImpl, hJ0Impl⟩
      let arithmeticRoth := (v.valuation K).valuationSubring
      have hArithmeticRothIdentity_6 : (R : Set K) ⊆ arithmeticRoth := fun x hx =>
        (Valuation.mem_valuationSubring_iff _ _).2 (v.valuation_le_one (K := K) ⟨x, hx⟩)
      have hequiv := Valuation.isEquiv_valuation_valuationSubring (v.valuation K)
      have hJ1 : ∀ x : R, arithmeticRoth.valuation (x : K) < 1 → x ∈ J := fun x hx => by
        change x ∈ v.asIdeal
        rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := K)]
        refine lt_of_le_of_ne (v.valuation_le_one (K := K) x) fun h1 => ?_
        have := (hequiv.eq_one_iff_eq_one).1 h1
        exact absurd this (ne_of_lt hx)
      have hJ2 : ∀ x : R, arithmeticRoth.valuation (x : K) = 1 → x ∉ J := fun x hx => by
        change x ∉ v.asIdeal
        rw [← HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K)]
        exact (hequiv.eq_one_iff_eq_one).2 hx
      by_cases hRangeMembership_5 : arithmeticRoth ∈ Set.range P
      · obtain ⟨i, hi⟩ := hRangeMembership_5
        refine (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))).trans
          fun x hx => hJ1 x ?_
        have h := dualNumber_38 i x
        rw [RingHom.mem_ker.1 hx, map_zero, sub_zero, hi] at h
        exact h
      · obtain ⟨b, finiteIndexInProof_16, hbv, hb⟩ := hlocal arithmeticRoth hArithmeticRothIdentity_6 hRangeMembership_5
        exact absurd (hIJ (show (⟨b, finiteIndexInProof_16⟩ : R) ∈ I from hb)) (hJ2 ⟨b, finiteIndexInProof_16⟩ hbv)
    obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hq (IsNoetherian.noetherian _)
    refine ⟨n * N, fun c hc => ?_⟩
    obtain ⟨f, hfR, castGt_2⟩ := hsurj c
    have hfc : ι ⟨f, hfR⟩ = c := Subtype.ext castGt_2
    have hmem : (⟨f, hfR⟩ : R) ^ n ∈ ∏ i, RingHom.ker (κ i) := by
      have := Ideal.prod_mem_prod (s := Finset.univ) (I := fun i => RingHom.ker (κ i))
        (x := fun _ => (⟨f, hfR⟩ : R)) fun i _ => by
          rw [RingHom.mem_ker]; show χ i (ι ⟨f, hfR⟩) = 0; rw [hfc]; exact hc i
      simpa using this
    have h := hN (Ideal.pow_mem_pow hmem N)
    change j (((⟨f, hfR⟩ : R) ^ n) ^ N : R) * (j s * dt ^ m) ∈ S j m at h
    rw [← pow_mul, SubmonoidClass.coe_pow, map_pow, castGt_2] at h
    exact h

end

end isAlgebraicIntermediateField_10

theorem isAlgebraicIntermediateField_10 : ArithmeticSmoothCurveCondition_53 := by
  intro hG hPow pderivInProof_11 _ hRA F K _ _ _ _ hK j t m hz ht hm n χ P hP η
  have valuationAlgebraMap_6 : TranscendentalFiniteDimensional F K := hK.1
  obtain ⟨hfin, -, hDimension_2⟩ := hG.dimensionInProof F K valuationAlgebraMap_6
  have hByIdentity_670 : CoeffSubfieldCondition F t := by
    refine ⟨ht, ?_⟩
    have := hfin t ht
    have : Algebra.IsAlgebraic (IntermediateField.adjoin F {t}) K :=
      Algebra.IsAlgebraic.of_finite _ _
    infer_instance
  have hLaurentSeries := hDimension_2 t hByIdentity_670
  obtain ⟨hbij, hpowImpl⟩ := hPow F K valuationAlgebraMap_6 t m hByIdentity_670
  obtain ⟨hdt, hch⟩ := pderivInProof_11 F K hK j t m hz ht hm
  have hreg := hRA F K hK j t m hz ht hm
  have hgen : MilnorWood.AlgebraMapRangeCondition F K (Module.finrank F (submoduleInProof_56 F K)) :=
    ((hG.dimensionInProof_7 F K).1 _).2 ⟨hK, rfl⟩
  obtain ⟨hA, hPolynomialGtAlgebraMap⟩ := hG.haveIPrime F K _ j hgen hz
  obtain ⟨y, hFinSuccEquivEqBy, hValuationIdentityIdentity_21⟩ := hG.dimensionInProof_3 F K _ j hgen hz
  have hTranscendentalEqIsAlgebraic : Transcendental F y := by
    intro halg
    obtain ⟨c, hc⟩ := hK.2 y halg
    have := isAlgebraicIntermediateField_10.toRingHomNonneg (F := F) c
    rw [← AlgHom.commutes j c, hc] at this
    exact absurd hValuationIdentityIdentity_21 (not_lt.2 this)
  obtain ⟨hcov, hBasicOpenIdentity, -⟩ := hG.dimensionInProof_4 F K valuationAlgebraMap_6 y hTranscendentalEqIsAlgebraic
  have hopenInProof := hcov.1.isDedekindDomainInProof
  have hfr := hcov.1.fraction
  have padicValIntInProof_4 := hG.dimensionInProof_5 K (Arithmetic.SmoothCurve.existsCharZeroIsAlgClosed_2 F y).toSubring hopenInProof hfr
  have hyR : y ∈ Arithmetic.SmoothCurve.existsCharZeroIsAlgClosed_2 F y := by
    show y ∈ integralClosure (Algebra.adjoin F {y}) K
    exact (integralClosure (Algebra.adjoin F {y}) K).algebraMap_mem
      (⟨y, Algebra.subset_adjoin (Set.mem_singleton y)⟩ : Algebra.adjoin F {y})
  have hR : ∀ f, f ∈ Arithmetic.SmoothCurve.existsCharZeroIsAlgClosed_2 F y ↔ Arithmetic.MilnorWood.Field.ValuationSubringAlgebraMapCondition j f := by
    intro f
    constructor
    · intro hf Q hQF laurentSeries_11
      exact (hBasicOpenIdentity Q hQF).2 (hFinSuccEquivEqBy Q hQF laurentSeries_11) hf
    · intro hf
      refine padicValIntInProof_4.1 _ le_rfl f fun W hW => ?_
      have hOverEqArithmetic : Over F W := fun c => hW ((Arithmetic.SmoothCurve.existsCharZeroIsAlgClosed_2 F y).algebraMap_mem c)
      by_cases hneg : ∃ z ∈ W, (j z).order < 0
      · exact hf W hOverEqArithmetic hneg
      · push Not at hneg
        exact absurd hValuationIdentityIdentity_21 (not_lt.2 (hneg y (hW hyR)))
  obtain ⟨submoduleInProof_24, hSubmoduleDimension_2, hSubmoduleDimension⟩ := (hG.dimensionInProof_16 F K).2 j
  exact isAlgebraicIntermediateField_10.existsIsRelPrimePderiv j t m (Arithmetic.SmoothCurve.existsCharZeroIsAlgClosed_2 F y) hR hA
    (fun W schemeInProof_21 => ⟨(padicValIntInProof_4.2.2 W schemeInProof_21).1, fun h => ((padicValIntInProof_4.2.2 W schemeInProof_21).2 h).2⟩)
    ⟨y, hFinSuccEquivEqBy, hValuationIdentityIdentity_21⟩ hPolynomialGtAlgebraMap ⟨submoduleInProof_24, hSubmoduleDimension_2.1, hSubmoduleDimension⟩
    (fun u => (hLaurentSeries.2 (KaehlerDifferential.D F K u)).imp fun d h => h.symm)
    (fun d d' h => hLaurentSeries.1 h)
    (fun u d h => (hch u d).1 h) hdt hpowImpl hbij hreg n χ P hP η

end Arithmetic.SmoothCurve
