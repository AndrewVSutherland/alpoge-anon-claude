module
public import P.SerreUniformityBounds.WeierstrassPFunction.CorollariesCondition2

@[expose] public section

namespace Corollaries

open AbcStatement PowerSeries WeierstrassCurve
open scoped Classical

section Maps

variable {K L : Type} [Field K] [Field L]

private noncomputable def ratFuncLaurentSeries (f : K →+* L) : LaurentSeries K →+* LaurentSeries L where
  toFun x := x.map f
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero f.toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom

private theorem coeffIdentity_324 (f : K →+* L) (x : LaurentSeries K) (n : ℤ) :
    (ratFuncLaurentSeries f x).coeff n = f (x.coeff n) := rfl

private theorem injectiveInProof_123 (f : K →+* L) : Function.Injective (ratFuncLaurentSeries f) := by
  intro x y h
  ext n
  have h' := congrArg (fun z : LaurentSeries L ↦ z.coeff n) h
  simp only [coeffIdentity_324] at h'
  exact f.injective h'

private theorem hahnSeriesIdentity_20 (f : K →+* L) (x : K⟦X⟧) :
    ratFuncLaurentSeries f (HahnSeries.ofPowerSeries ℤ K x) =
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.map f x) := by
  ext n
  rw [coeffIdentity_324]
  rcases lt_or_ge n 0 with hn | hn
  · simp [PowerSeries.coeff_coe, hn]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map]

private theorem hahnSeriesIdentity_7 (f : K →+* L) :
    ratFuncLaurentSeries f (HahnSeries.single 1 1) = HahnSeries.single 1 1 := by
  ext n
  rw [coeffIdentity_324, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem mvPolynomialIdentity_284 (f : K →+* L) (s : LaurentSeries K) (P : Polynomial K) :
    ratFuncLaurentSeries f (Polynomial.aeval s P) = Polynomial.aeval (ratFuncLaurentSeries f s) (P.map f) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
  congr 1
  refine RingHom.ext fun c ↦ ?_
  simp only [RingHom.coe_comp, Function.comp_apply, HahnSeries.algebraMap_apply',
    hahnSeriesIdentity_20]
  congr 1
  simp

private theorem unfoldWeierstrassCurveEq {A B : Type} [CommRing A] [CommRing B] (F : A →+* B) (j₀ : ℤ)
    (t : A) : (weierstrassCurve_2 j₀ t).map F = weierstrassCurve_2 j₀ (F t) := by
  unfold weierstrassCurve_2
  split_ifs <;> ext <;>
    simp only [neg_mul, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_mul, neg_inj] <;>
    rw [map_ofNat]

private theorem weierstrassCurveEq_2 (f : K →+* L) (j₀ : ℤ) :
    (weierstrassCurveLaurentSeries K j₀).map (ratFuncLaurentSeries f) = weierstrassCurveLaurentSeries L j₀ := by
  change (weierstrassCurve_2 j₀ _).map _ = weierstrassCurve_2 j₀ _
  rw [unfoldWeierstrassCurveEq, hahnSeriesIdentity_7]

private theorem laurentSeriesIdentity_2 (f : K →+* L) (ψ : K⟦X⟧) :
    derivative (PowerSeries.map f ψ) = PowerSeries.map f (derivative ψ) := by
  ext n
  simp [coeff_derivative, PowerSeries.coeff_map]

end Maps

section Points

variable {A B : Type} [Field A] [Field B]

private noncomputable def toAffinePoint_16 (F : A →+* B) (W : WeierstrassCurve A) :
    W.toAffine.Point →+ (W.map F).toAffine.Point :=
  letI : Algebra A B := F.toAlgebra
  Affine.Point.map (W' := W) (S := A) (Algebra.ofId A B)

private theorem affineIdentity_7 (F : A →+* B) (W : WeierstrassCurve A) {x y : A}
    (h : W.toAffine.Nonsingular x y) (h' : (W.map F).toAffine.Nonsingular (F x) (F y)) :
    toAffinePoint_16 F W (Affine.Point.some x y h) = Affine.Point.some (F x) (F y) h' := rfl

private theorem injectiveInProof_37 (F : A →+* B) (W : WeierstrassCurve A) :
    Function.Injective (toAffinePoint_16 F W) := by
  let _ : Algebra A B := F.toAlgebra
  exact Affine.Point.map_injective (W' := W) (S := A) (Algebra.ofId A B)

private theorem xRepIdentity_10 (F : A →+* B) (W : WeierstrassCurve A) (P : W.toAffine.Point)
    (i : Fin 2) : (toAffinePoint_16 F W P).xRep i = F (P.xRep i) := by
  rcases P with _ | ⟨x, y, h⟩
  · change (toAffinePoint_16 F W 0).xRep i = F ((0 : W.toAffine.Point).xRep i)
    rw [map_zero, Affine.Point.xRep_zero, Affine.Point.xRep_zero]
    fin_cases i <;> simp
  · rw [affineIdentity_7 F W h ((Affine.map_nonsingular _ F.injective x y).mpr h),
      Affine.Point.xRep_some, Affine.Point.xRep_some]
    fin_cases i <;> simp

private noncomputable def toAffinePoint_40 (F : A →+* B) {W : WeierstrassCurve A}
    {W' : WeierstrassCurve B} (hW : W.map F = W') : W.toAffine.Point →+ W'.toAffine.Point := by
  subst hW
  exact toAffinePoint_16 F W

private theorem affineIdentity_8 (F : A →+* B) {W : WeierstrassCurve A} {W' : WeierstrassCurve B}
    (hW : W.map F = W') {x y : A} (h : W.toAffine.Nonsingular x y)
    (h' : W'.toAffine.Nonsingular (F x) (F y)) :
    toAffinePoint_40 F hW (Affine.Point.some x y h) = Affine.Point.some (F x) (F y) h' := by
  subst hW
  rfl

private theorem injectiveInProof_226 (F : A →+* B) {W : WeierstrassCurve A}
    {W' : WeierstrassCurve B} (hW : W.map F = W') : Function.Injective (toAffinePoint_40 F hW) := by
  subst hW
  exact injectiveInProof_37 F W

private theorem xRepIdentity_12 (F : A →+* B) {W : WeierstrassCurve A} {W' : WeierstrassCurve B}
    (hW : W.map F = W') (P : W.toAffine.Point) (i : Fin 2) :
    (toAffinePoint_40 F hW P).xRep i = F (P.xRep i) := by
  subst hW
  exact xRepIdentity_10 F W P i

private theorem jInvIdentity_9 (F : A →+* B) {W : WeierstrassCurve A} {W' : WeierstrassCurve B}
    (hW : W.map F = W') : F (jInv W) = jInv W' := by
  subst hW
  simp only [jInv, map_div₀, map_pow, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

private theorem icoXRepIdentity_6 (F : A →+* B) {W : WeierstrassCurve A} {W' : WeierstrassCurve B}
    (hW : W.map F = W') (p : ℕ) (P : W.toAffine.Point) :
    F (icoXRep W p P) = icoXRep W' p (toAffinePoint_40 F hW P) := by
  subst hW
  have hk : ∀ k : ℕ, k • toAffinePoint_40 F rfl P = toAffinePoint_40 F rfl (k • P) :=
    fun k ↦ (map_nsmul _ k P).symm
  simp only [icoXRep, icoTwoCubic, twoCubic, hk, xRepIdentity_12, WeierstrassCurve.map_c₄,
    WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
    WeierstrassCurve.map_Δ, map_div₀, map_mul, map_pow, map_sum, map_prod, map_add, map_ofNat]

end Points

section Transfer

variable {K L : Type} [Field K] [Field L]

private theorem iffMapEqZeroIffInjective (f : K →+* L) (p : ℕ) (j₀ a b l : ℤ) (θ : K) :
    CorollariesCondition_11 p j₀ a b l (f θ) ↔ CorollariesCondition_11 p j₀ a b l θ := by
  have h₁ : f θ ^ 2 + 1 = f (θ ^ 2 + 1) := by simp
  have h₂ : f θ ^ 2 + f θ + 1 = f (θ ^ 2 + θ + 1) := by simp
  simp only [CorollariesCondition_11, h₁, h₂, map_eq_zero_iff f f.injective]

private theorem unfoldEqInProof_37 (f : K →+* L) (j₀ : ℤ) (θ x : K) :
    corollariesInProof_9 j₀ (f θ) (f x) = f (corollariesInProof_9 j₀ θ x) := by
  unfold corollariesInProof_9
  split_ifs <;> simp

private def DerivativeCondition_4 {R : Type} [CommRing R] (φ x y : R⟦X⟧) : Prop :=
  (2 * derivative φ * derivative (derivative (derivative φ)) - 3 * derivative (derivative φ) ^ 2) *
      (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
    derivative φ ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) =
    derivative φ ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2)

private theorem derivativeConditionIff (f : K →+* L) (φ x y : K⟦X⟧) :
    DerivativeCondition_4 (PowerSeries.map f φ) (PowerSeries.map f x) (PowerSeries.map f y) ↔
      DerivativeCondition_4 φ x y := by
  refine Iff.trans ?_ (PowerSeries.map_injective f f.injective).eq_iff
  simp only [DerivativeCondition_4, map_mul, map_sub, map_add, map_pow, map_ofNat, laurentSeriesIdentity_2]

private theorem powerSeriesIff_4 (f : K →+* L) (j u : K) (φ : K⟦X⟧) :
    PowerSeriesCoeffCondition (f j) (f u) (PowerSeries.map f φ) ↔ PowerSeriesCoeffCondition j u φ := by
  have hx : PowerSeries.map f (C j + X) = C (f j) + X := by simp
  have hy : PowerSeries.map f (C j + φ) = C (f j) + PowerSeries.map f φ := by simp
  constructor
  · rintro ⟨h₀, h₁, h₂⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        coeff_zero_eq_constantCoeff_apply] at h₀
      exact (map_eq_zero_iff f f.injective).mp h₀
    · rw [PowerSeries.coeff_map] at h₁
      exact f.injective h₁
    · rintro x y rfl rfl
      exact (derivativeConditionIff f φ _ _).mp (h₂ _ _ hx hy)
  · rintro ⟨h₀, h₁, h₂⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        coeff_zero_eq_constantCoeff_apply, h₀, map_zero]
    · rw [PowerSeries.coeff_map, h₁]
    · rintro x y rfl rfl
      have h := (derivativeConditionIff f φ (C j + X) (C j + φ)).mpr (h₂ _ _ rfl rfl)
      rwa [hx, hy] at h

private noncomputable abbrev toAffinePoint_44 (f : K →+* L) (j₀ : ℤ) :
    (weierstrassCurveLaurentSeries K j₀).toAffine.Point →+ (weierstrassCurveLaurentSeries L j₀).toAffine.Point :=
  toAffinePoint_40 (ratFuncLaurentSeries f) (weierstrassCurveEq_2 f j₀)

private theorem icoXRepIdentity_4 (f : K →+* L) (p : ℕ) (j₀ : ℤ)
    (T : (weierstrassCurveLaurentSeries K j₀).toAffine.Point) (φ : K⟦X⟧) (μ : ℕ) :
    ratFuncLaurentSeries f (icoXRep (weierstrassCurveLaurentSeries K j₀) p T - j₀ -
        Polynomial.aeval (jInv (weierstrassCurveLaurentSeries K j₀) - j₀) (trunc μ φ)) =
      icoXRep (weierstrassCurveLaurentSeries L j₀) p (toAffinePoint_44 f j₀ T) - j₀ -
        Polynomial.aeval (jInv (weierstrassCurveLaurentSeries L j₀) - j₀) (trunc μ (PowerSeries.map f φ)) := by
  rw [map_sub, map_sub, map_intCast, icoXRepIdentity_6, mvPolynomialIdentity_284, map_sub, map_intCast,
    jInvIdentity_9 (ratFuncLaurentSeries f) (weierstrassCurveEq_2 f j₀), trunc_map]

private theorem jInvIdentity_7 (f : K →+* L) (j₀ : ℤ) (g : K⟦X⟧) (μ : ℕ) :
    ratFuncLaurentSeries f ((jInv (weierstrassCurveLaurentSeries K j₀) - j₀) ^ μ * HahnSeries.ofPowerSeries ℤ K g) =
      (jInv (weierstrassCurveLaurentSeries L j₀) - j₀) ^ μ *
        HahnSeries.ofPowerSeries ℤ L (PowerSeries.map f g) := by
  rw [map_mul, map_pow, map_sub, map_intCast, jInvIdentity_9 (ratFuncLaurentSeries f) (weierstrassCurveEq_2 f j₀),
    hahnSeriesIdentity_20]

private theorem powerSeries_54 (f : K →+* L) (p : ℕ) (j₀ : ℤ)
    (T : (weierstrassCurveLaurentSeries K j₀).toAffine.Point) (φ : K⟦X⟧) (h : ConstantCoeffIcoXRepCondition p j₀ T φ) :
    ConstantCoeffIcoXRepCondition p j₀ (toAffinePoint_44 f j₀ T) (PowerSeries.map f φ) := by
  refine ⟨?_, fun μ ↦ ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      coeff_zero_eq_constantCoeff_apply, h.1, map_zero]
  · obtain ⟨g, hg⟩ := h.2 μ
    exact ⟨PowerSeries.map f g, by rw [← icoXRepIdentity_4, ← jInvIdentity_7, hg]⟩

private theorem xRepIdentity_14 (f : K →+* L) (j₀ : ℤ)
    (T : (weierstrassCurveLaurentSeries K j₀).toAffine.Point) (k : ℕ) :
    (k • toAffinePoint_44 f j₀ T).xRep 0 = ratFuncLaurentSeries f ((k • T).xRep 0) := by
  rw [← map_nsmul, xRepIdentity_12]

end Transfer


section Descent

variable {K L : Type} [Field K] [Field L]

private theorem constantCoeffIdentity_22 (f : K →+* L) (z : K⟦X⟧) :
    constantCoeff (PowerSeries.map f z) = f (constantCoeff z) := by
  rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, coeff_zero_eq_constantCoeff_apply]

private theorem subtypeEqX (K₀ : Subfield K) (x : LaurentSeries K)
    (hx : ∀ n, x.coeff n ∈ K₀) : ∃ z : LaurentSeries K₀, ratFuncLaurentSeries K₀.subtype z = x :=
  ⟨{ coeff := fun n ↦ ⟨x.coeff n, hx n⟩
     isPWO_support' := x.isPWO_support.mono fun _ hn h ↦ hn (Subtype.ext h) }, by ext; rfl⟩

private theorem powerSeriesEqX_3 (K₀ : Subfield K) (x : K⟦X⟧) (hx : ∀ n, coeff n x ∈ K₀) :
    ∃ z : K₀⟦X⟧, PowerSeries.map K₀.subtype z = x :=
  ⟨PowerSeries.mk fun n ↦ ⟨coeff n x, hx n⟩, by ext n; simp [PowerSeries.coeff_map]⟩

end Descent

theorem absurdAddOrderOfZero : CorollariesCondition_132 := by
  intro hembImpl hC K _ _ p j₀ a b l θ T x₁ toAffinePoint_54 φ hp hPBound lmulCharpoly_4 hT hx₁ hPBound_18 hc hbrImpl
  rcases T with _ | ⟨x, y, hxy⟩
  · exact absurd (hT.symm.trans addOrderOf_zero) hp.ne_one
  choose g hg using hbrImpl.2
  obtain ⟨K₀, hθ, hx, hy, hSubfield_11, hSubfield_9, measurableInProof_43, hgm, hK₀⟩ : ∃ K₀ : Subfield K, θ ∈ K₀ ∧
      (∀ n, x.coeff n ∈ K₀) ∧ (∀ n, y.coeff n ∈ K₀) ∧ (∀ n, coeff n x₁ ∈ K₀) ∧
      (∀ n, coeff n toAffinePoint_54 ∈ K₀) ∧ (∀ n, coeff n φ ∈ K₀) ∧ (∀ μ n, coeff n (g μ) ∈ K₀) ∧
      Countable K₀ := by
    let S : Set K := insert θ (Set.range x.coeff ∪ Set.range y.coeff ∪ Set.range (coeff · x₁) ∪
      Set.range (coeff · toAffinePoint_54) ∪ Set.range (coeff · φ) ∪
      Set.range fun q : ℕ × ℕ ↦ coeff q.2 (g q.1))
    have hS : S.Countable :=
      ((((((Set.countable_range _).union (Set.countable_range _)).union
        (Set.countable_range _)).union (Set.countable_range _)).union
        (Set.countable_range _)).union (Set.countable_range _)).insert θ
    refine ⟨Subfield.closure S, Subfield.subset_closure (by simp [S]),
      fun n ↦ Subfield.subset_closure (by simp [S]), fun n ↦ Subfield.subset_closure (by simp [S]),
      fun n ↦ Subfield.subset_closure (by simp [S]), fun n ↦ Subfield.subset_closure (by simp [S]),
      fun n ↦ Subfield.subset_closure (by simp [S]),
      fun μ n ↦ Subfield.subset_closure (Set.mem_insert_of_mem _ (Or.inr ⟨(μ, n), rfl⟩)), ?_⟩
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (Subfield.cardinalMk_closure_le_max S).trans
      (max_le (Cardinal.le_aleph0_iff_set_countable.mpr hS) le_rfl)
  have : CharZero K₀ := K₀.subtype.charZero
  obtain ⟨e⟩ := hembImpl K₀
  obtain ⟨realInProof_3, rfl⟩ : ∃ realInProof_3 : K₀, K₀.subtype realInProof_3 = θ := ⟨⟨θ, hθ⟩, rfl⟩
  obtain ⟨x₀, rfl⟩ := subtypeEqX K₀ x hx
  obtain ⟨y₀, rfl⟩ := subtypeEqX K₀ y hy
  obtain ⟨hPowerSeries_23, rfl⟩ := powerSeriesEqX_3 K₀ x₁ hSubfield_11
  obtain ⟨hPowerSeries_20, rfl⟩ := powerSeriesEqX_3 K₀ toAffinePoint_54 hSubfield_9
  obtain ⟨φ₀, rfl⟩ := powerSeriesEqX_3 K₀ φ measurableInProof_43
  choose g₀ hg₀ using fun μ ↦ powerSeriesEqX_3 K₀ (g μ) (hgm μ)
  have h₀ : (weierstrassCurveLaurentSeries K₀ j₀).toAffine.Nonsingular x₀ y₀ := by
    refine (Affine.map_nonsingular _ (injectiveInProof_123 K₀.subtype) x₀ y₀).mp ?_
    have hxy' := hxy
    rw [← weierstrassCurveEq_2 K₀.subtype j₀] at hxy'
    exact hxy'
  set T₀ : (weierstrassCurveLaurentSeries K₀ j₀).toAffine.Point := Affine.Point.some x₀ y₀ h₀
  have hTT : toAffinePoint_44 K₀.subtype j₀ T₀ = Affine.Point.some _ _ hxy :=
    affineIdentity_8 _ _ h₀ hxy
  rw [← hTT] at hT hx₁ hPBound_18 hg
  have hT₀ : addOrderOf T₀ = p :=
    (addOrderOf_injective _ (injectiveInProof_226 _ _) T₀).symm.trans hT
  have hXRepEqHahnSeries_3 : T₀.xRep 0 = HahnSeries.ofPowerSeries ℤ K₀ hPowerSeries_23 := injectiveInProof_123 K₀.subtype
    (by rw [hahnSeriesIdentity_20, ← hx₁, xRepIdentity_12])
  have hXRepEqHahnSeries_2 : (l • T₀).xRep 0 = HahnSeries.ofPowerSeries ℤ K₀ hPowerSeries_20 :=
    injectiveInProof_123 K₀.subtype (by rw [hahnSeriesIdentity_20, ← hPBound_18, xRepIdentity_14])
  have hc₀ : constantCoeff hPowerSeries_20 = corollariesInProof_9 j₀ realInProof_3 (constantCoeff hPowerSeries_23) := by
    apply K₀.subtype.injective
    rw [← unfoldEqInProof_37, ← constantCoeffIdentity_22, ← constantCoeffIdentity_22]
    exact hc
  have hSubtypeIdentity_27 : CorollariesCondition_11 p j₀ a b l realInProof_3 := (iffMapEqZeroIffInjective K₀.subtype p j₀ a b l realInProof_3).mp lmulCharpoly_4
  have hByIdentity_753 : ConstantCoeffIcoXRepCondition p j₀ T₀ φ₀ := by
    refine ⟨K₀.subtype.injective ?_, fun μ ↦ ⟨g₀ μ, injectiveInProof_123 K₀.subtype ?_⟩⟩
    · rw [map_zero, ← constantCoeffIdentity_22]
      exact hbrImpl.1
    · rw [icoXRepIdentity_4, jInvIdentity_7, hg₀]
      exact hg μ
  have subgroupSubgroupEquiv_5 := hC p j₀ a b l (e realInProof_3) (toAffinePoint_44 e j₀ T₀) (PowerSeries.map e hPowerSeries_23)
    (PowerSeries.map e hPowerSeries_20) (PowerSeries.map e φ₀) hp hPBound
    ((iffMapEqZeroIffInjective e p j₀ a b l realInProof_3).mpr hSubtypeIdentity_27)
    ((addOrderOf_injective _ (injectiveInProof_226 _ _) T₀).trans hT₀)
    (by rw [xRepIdentity_12, hXRepEqHahnSeries_3, hahnSeriesIdentity_20])
    (by rw [xRepIdentity_14, hXRepEqHahnSeries_2, hahnSeriesIdentity_20])
    (by rw [constantCoeffIdentity_22, constantCoeffIdentity_22, hc₀, unfoldEqInProof_37])
    (powerSeries_54 e p j₀ T₀ φ₀ hByIdentity_753)
  rw [PowerSeries.coeff_map, ← map_intCast e j₀] at subgroupSubgroupEquiv_5
  rw [PowerSeries.coeff_map, ← map_intCast K₀.subtype j₀]
  exact (powerSeriesIff_4 K₀.subtype _ _ _).mpr ((powerSeriesIff_4 e _ _ _).mp subgroupSubgroupEquiv_5)

end Corollaries
