import P.FaltingsHeightBounds.SmoothModels.Points3

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces.MvPolynomialIdealCondition_5
open CategoryTheory Limits AlgebraicGeometry MvPolynomial ExplicitAbelianVarieties

variable {O ι F : Type} [CommRing O] [Field F] {f : MvPolynomial ι O} (M : IdealMvPolynomialSpaceProjData (Ideal.span {f}))

abbrev LocalizationAwayCarrier (k : ι) (q : MvPolynomial ι O) : Type := Localization.Away (M.pNeTotalDegree k q)

def insertDistinct_2 (k : ι) (p : ι → MvPolynomial ι O) (i : ι) : MvPolynomial ι O →+* LocalizationAwayCarrier M k (p i) :=
  eval₂Hom ((algebraMap (M.ring k) (LocalizationAwayCarrier M k (p i))).comp ((M.pNeTotalDegree k).comp C))
    fun j => IsLocalization.Away.invSelf (M.pNeTotalDegree k (p i)) * algebraMap _ _ (M.pNeTotalDegree k (p j))

abbrev iteratedPreimage (k : ι) (q : MvPolynomial ι O) : Spec (.of (LocalizationAwayCarrier M k q)) ⟶ M.space.left :=
  Spec.map (CommRingCat.ofHom (algebraMap (M.ring k) (LocalizationAwayCarrier M k q))) ≫ M.chartImpl k

theorem evalIdentity_97 {k : ι} (a : M.ring k →+* F) (q : MvPolynomial ι O) :
    a (M.pNeTotalDegree k q) = eval₂ (a.comp ((M.pNeTotalDegree k).comp C)) (fun i => a (M.pNeTotalDegree k (X i))) q :=
  RingHom.congr_fun (show a.comp (M.pNeTotalDegree k) = eval₂Hom _ _ from ringHom_ext (by simp) (by simp)) q

theorem specNeInsertDistinct {k i : ι} {p : ι → MvPolynomial ι O} (t : LocalizationAwayCarrier M k (p i) →+* F) :
    ∃ e y, AlgebraMapHahnSeriesCondition M (Spec.map (CommRingCat.ofHom t) ≫ iteratedPreimage M k (p i)) e y ∧ eval₂ e y (p i) ≠ 0 ∧
      t.comp (insertDistinct_2 M k p i) = eval₂Hom e ((eval₂ e y (p i))⁻¹ • fun j => eval₂ e y (p j)) := by
  have one := congrArg t (IsLocalization.Away.mul_invSelf (S := LocalizationAwayCarrier M k (p i)) (M.pNeTotalDegree k (p i)))
  rw [map_mul, map_one] at one
  refine ⟨_, _, ⟨k, 1, t.comp (algebraMap _ _), by rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc],
    fun _ => (RingHom.comp_apply _ ((M.pNeTotalDegree k).comp C) _).symm, fun _ => (one_mul _).symm⟩, ?_, ?_⟩
  · rw [← evalIdentity_97]
    exact left_ne_zero_of_mul_eq_one one
  · simp only [← evalIdentity_97]
    exact ringHom_ext (by simp [insertDistinct_2]) fun j => by simp [insertDistinct_2, eq_inv_of_mul_eq_one_right one]

theorem unitsMulAssoc {Q : Spec (.of F) ⟶ M.space.left} {e : O →+* F} {y : ι → F} (h : AlgebraMapHahnSeriesCondition M Q e y) {c : F} (hc : c ≠ 0) :
    AlgebraMapHahnSeriesCondition M Q e (c • y) := by
  obtain ⟨k, u, α, h₁, h₂, h₃⟩ := h
  exact ⟨k, Units.mk0 c hc * u, α, h₁, h₂, fun i => by simp [h₃, mul_assoc]⟩

theorem algebraMapIdentity_18 : IdealMvPolynomialBaseDenData := by
  intro O ι _ f d₀ M hf hP N d p red hp h
  have := M.proper
  have valuationBound_4 : ∀ k α i, insertDistinct_2 M k (p α) i f = 0 := fun k α i => by
    have : IsReduced (Spec (.of (LocalizationAwayCarrier M k (p α i)))) := isReduced_of_isOpenImmersion (iteratedPreimage M k (p α i))
    have : _root_.IsReduced (LocalizationAwayCarrier M k (p α i)) := (affine_isReduced_iff (.of _)).1 this
    refine (nilpotent_iff_mem_prime.2 fun J hJImpl => ?_).eq_zero
    obtain ⟨e, y, hAlgebraMapResidueField, -, q⟩ := specNeInsertDistinct M (algebraMap (LocalizationAwayCarrier M k (p α i)) J.ResidueField)
    obtain ⟨y₀, xEqZero, -⟩ := (hP _ _).2 e y hAlgebraMapResidueField
    obtain ⟨⟨z, subringInProof_8, hz⟩, -⟩ := h _ e y y₀ xEqZero
    obtain ⟨t, ht⟩ := hz α
    rw [← Ideal.algebraMap_residueField_eq_zero, ← RingHom.comp_apply, q, ht, smul_smul, coe_eval₂Hom,
      ChartsAndUniformization.evalIdentity_92 e hf, subringInProof_8, mul_zero]
  choose u hu using fun k α i => M.lift i _ (insertDistinct_2 M k (p α) i)
    (by rw [insertDistinct_2, eval₂Hom_X', mul_comm, IsLocalization.Away.mul_invSelf]) fun q hq =>
      (Ideal.span_le (I := RingHom.ker _)).2 (Set.singleton_subset_iff.2 (valuationBound_4 k α i)) hq
  have val : ∀ (F : Type) [Field F] k α i (t : Spec (.of F) ⟶ Spec (.of (LocalizationAwayCarrier M k (p α i)))) e y β,
      AlgebraMapHahnSeriesCondition M (t ≫ iteratedPreimage M k (p α i)) e y → (fun j => eval₂ e y (p β j)) ≠ 0 →
        AlgebraMapHahnSeriesCondition M (t ≫ Spec.map (CommRingCat.ofHom (u k α i)) ≫ M.chartImpl i) e fun j => eval₂ e y (p β j) := by
    intro F _ k α i t e y β hEqv_8 ne
    obtain ⟨t, rfl⟩ := Spec.map_surjective t
    obtain ⟨e', y', hAlgebraMapResidueField, n, q⟩ := specNeInsertDistinct M t.hom
    obtain ⟨y₀, xEqZero, b₀, pr⟩ := (hP _ _).2 e y hEqv_8
    obtain rfl : e' = e := congrArg CommRingCat.Hom.hom (Spec.map_injective (((hP _ _).2 e' y' hAlgebraMapResidueField).2.2.1.symm.trans b₀))
    obtain ⟨c, rfl⟩ := (pr _ _ hAlgebraMapResidueField).1 rfl
    obtain ⟨⟨z, -, hz⟩, -⟩ := h _ e' y y₀ xEqZero
    obtain ⟨s, hs⟩ := hz α
    obtain ⟨r, hr⟩ := hz β
    have v : ∀ j, eval₂ e' (c • y) (p α j) = c ^ d α * s * z j := fun j => by
      rw [ChartsAndUniformization.evalIdentity_92 e' (hp α j), congrFun hs j, mul_assoc]
      rfl
    have z₀ := right_ne_zero_of_mul (v i ▸ n)
    have a₀ := left_ne_zero_of_mul (v i ▸ n)
    rw [← hu] at q
    rw [hr] at ne ⊢
    refine unitsMulAssoc M ⟨i, Units.mk0 _ z₀, t.hom.comp (u k α i), by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]; rfl, fun o => ?_, fun j => ?_⟩ (left_ne_zero_of_smul ne)
    · exact (RingHom.congr_fun q _).trans (eval₂Hom_C _ _ _)
    · rw [show (t.hom.comp (u k α i)) _ = _ from RingHom.congr_fun q _, eval₂Hom_X', Pi.smul_apply, v, v, smul_eq_mul,
        Units.val_mk0, inv_mul_eq_div, mul_div_mul_left _ _ a₀, mul_div_cancel₀ _ z₀]
  have fac : ∀ (F : Type) [Field F] (Q : Spec (.of F) ⟶ M.space.left) e y α, AlgebraMapHahnSeriesCondition M Q e y →
      (fun j => eval₂ e y (p α j)) ≠ 0 → ∃ k i t, Q = t ≫ iteratedPreimage M k (p α i) := by
    rintro F _ _ e y α ⟨k, c, a, rfl, h₂, h₃⟩ ne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
    obtain rfl : a.comp ((M.pNeTotalDegree k).comp C) = e := RingHom.ext h₂
    rw [show y = (c : F) • fun i => a (M.pNeTotalDegree k (X i)) from _root_.funext h₃, ChartsAndUniformization.evalIdentity_92 _ (hp α i), ← evalIdentity_97] at hi
    exact ⟨k, i, Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift _ (right_ne_zero_of_mul hi).isUnit)), by
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, IsLocalization.Away.lift_comp]⟩
  have some : ∀ (F : Type) [Field F] (Q : Spec (.of F) ⟶ M.space.left), ∃ e y α, AlgebraMapHahnSeriesCondition M Q e y ∧
      (fun j => eval₂ e y (p α j)) ≠ 0 := fun F _ Q => by
    obtain ⟨e, y, hEqv_8⟩ := (hP F Q).1
    obtain ⟨y₀, xEqZero, -⟩ := (hP F Q).2 e y hEqv_8
    obtain ⟨α, hα⟩ := (h F e y y₀ xEqZero).2
    exact ⟨e, y, α, hEqv_8, Function.ne_iff.2 hα⟩
  have base : ∀ k α i, (Spec.map (CommRingCat.ofHom (u k α i)) ≫ M.chartImpl i) ≫ M.space.hom =
      iteratedPreimage M k (p α i) ≫ M.space.hom := fun k α i => by
    rw [Category.assoc, Category.assoc, M.hChartEqSpecMap, M.hChartEqSpecMap, GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl, GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl, ← Spec.map_comp,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← RingHom.comp_assoc, hu, insertDistinct_2,
      eval₂Hom_comp_C]
  let 𝒰 : M.space.left.OpenCover := Scheme.Cover.mkOfCovers (ι × Fin N × ι) _ (fun a => iteratedPreimage M a.1 (p a.2.1 a.2.2))
    fun x => by
      obtain ⟨e, y, α, hEqv_8, ne⟩ := some _ (M.space.left.fromSpecResidueField x)
      obtain ⟨k, i, t, ht⟩ := fac _ _ e y α hEqv_8 ne
      exact ⟨(k, α, i), t default, by
        rw [← Scheme.Hom.comp_apply, ← ht]
        exact Scheme.fromSpecResidueField_apply _ _⟩
  have agree : ∀ k α i l β j, pullback.fst (iteratedPreimage M k (p α i)) (iteratedPreimage M l (p β j)) ≫
      Spec.map (CommRingCat.ofHom (u k α i)) ≫ M.chartImpl i =
        pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (u l β j)) ≫ M.chartImpl j := fun k α i l β j => by
    have := isReduced_of_isOpenImmersion (pullback.fst (iteratedPreimage M k (p α i)) (iteratedPreimage M l (p β j)) ≫ iteratedPreimage M k (p α i))
    refine ext_of_fromSpecResidueField_eq _ _ M.space.hom _ dense_univ (fun x _ => ?_) ?_
    · have key : ∀ (F : Type) [Field F] (t : Spec (.of F) ⟶ pullback (iteratedPreimage M k (p α i)) (iteratedPreimage M l (p β j))),
          (t ≫ pullback.fst _ _) ≫ Spec.map (CommRingCat.ofHom (u k α i)) ≫ M.chartImpl i =
            (t ≫ pullback.snd _ _) ≫ Spec.map (CommRingCat.ofHom (u l β j)) ≫ M.chartImpl j := fun F _ t => by
        obtain ⟨e, y, γ, hEqv_8, ne⟩ := some F ((t ≫ pullback.fst _ _) ≫ iteratedPreimage M k (p α i))
        have v₁ := val F k α i _ e y γ hEqv_8 ne
        rw [Category.assoc t, pullback.condition, ← Category.assoc t] at hEqv_8
        exact (((hP F _).2 _ _ (val F l β j _ e y γ hEqv_8 ne)).2.2.2 _ _ v₁).2 ⟨1, (one_smul _ _).symm⟩
      exact (Category.assoc _ _ _).symm.trans ((key _ (Scheme.fromSpecResidueField _ x)).trans (Category.assoc _ _ _))
    · rw [Category.assoc, Category.assoc (pullback.snd _ _), base, base, pullback.condition_assoc]
  obtain ⟨g, hg⟩ : ∃ g : M.space.left ⟶ M.space.left, ∀ k α i,
      iteratedPreimage M k (p α i) ≫ g = Spec.map (CommRingCat.ofHom (u k α i)) ≫ M.chartImpl i :=
    ⟨𝒰.glueMorphisms (fun a => Spec.map (CommRingCat.ofHom (u a.1 a.2.1 a.2.2)) ≫ M.chartImpl a.2.2)
      fun a b => agree a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2, fun k α i => 𝒰.ι_glueMorphisms _ _ (k, α, i)⟩
  refine ⟨Over.homMk g (𝒰.hom_ext _ _ fun a => (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ M.space.hom) (hg a.1 a.2.1 a.2.2)).trans (base a.1 a.2.1 a.2.2))), fun F _ Q e y α hEqv_8 ne => ?_⟩
  obtain ⟨k, i, t, rfl⟩ := fac F Q e y α hEqv_8 ne
  change AlgebraMapHahnSeriesCondition M (_ ≫ g) e _
  rw [Category.assoc t, hg]
  exact val F k α i t e y α hEqv_8 ne

end Arithmetic.AbelianHeights.SmoothPlaces.MvPolynomialIdealCondition_5
