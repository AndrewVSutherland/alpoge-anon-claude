module
public import P.ThetaIntegralModels.JacobianMinorPatches.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.MinorPatches

open MvPolynomial Arithmetic.CharZeroOpensCondition

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {h' h : R}

private abbrev subalgebraInclusion_5 (hle : localizationAwayMap K h' ≤ localizationAwayMap K h) : Algebra (localizationAwayMap K h') (localizationAwayMap K h) :=
  (Subalgebra.inclusion hle).toRingHom.toAlgebra

private theorem isLocalizationAway (hle : localizationAwayMap K h' ≤ localizationAwayMap K h)
    [IsLocalization.Away h (localizationAwayMap K h)] :
    letI := subalgebraInclusion_5 hle
    IsLocalization.Away (algebraMap R (localizationAwayMap K h') h) (localizationAwayMap K h) := by
  let := subalgebraInclusion_5 hle
  have hR (r : R) : algebraMap (localizationAwayMap K h') (localizationAwayMap K h) (algebraMap R _ r) = algebraMap R _ r := rfl
  refine ⟨?_, fun z => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
  · rintro ⟨_, n, rfl⟩
    simpa [hR] using (IsLocalization.Away.algebraMap_isUnit (S := localizationAwayMap K h) h).pow n
  · obtain ⟨⟨r, _, n, rfl⟩, hz⟩ := IsLocalization.surj (Submonoid.powers h) z
    exact ⟨⟨algebraMap R _ r, _, n, rfl⟩, by simpa [hR] using hz⟩
  · simp [Subalgebra.inclusion_injective hle hab]

private theorem fieldIdentity_13 {A B ι ν : Type} [CommRing A] [CommRing B] [Algebra A K] [Algebra B K]
    {g : ℕ} {y : ι → K} (P : DerivDerivationVolumeMinorData A ν g y) (P' : DerivDerivationVolumeMinorData B ν g y)
    (hd : ∀ j f, P'.deriv j f = P.deriv j f) (hc : P'.carrierInProof_2 = P.carrierInProof_2)
    (hvImpl : P'.volume = P.volume) (E : Fin g → ν) (j : Fin g) (v : K) :
    P'.field E j v = P.field E j v := by
  simp [DerivDerivationVolumeMinorData.field, DerivDerivationVolumeMinorData.polynomialMvPolynomial_7, hd, hc, hvImpl]

theorem injectiveDvdOfMulRightDvd : ArithmeticAbelianHeightsCondition_219 := by
  intro hA hC hP hR hF hN hW hV R K _ _ _ g F i E h hh hdvd
  obtain ⟨hloc, hsub⟩ := hA R K F.injective h hh
  have hle := hsub _ (dvd_of_mul_right_dvd hdvd)
  let := subalgebraInclusion_5 hle
  have : IsScalarTower (localizationAwayMap K (F.den i)) (localizationAwayMap K h) K := .of_algebraMap_eq fun _ => rfl
  have := isLocalizationAway hle
  set M := Submonoid.powers (algebraMap R (localizationAwayMap K (F.den i)) h)
  obtain ⟨P, hd, hc, hvImpl, hm, hf⟩ :=
    hP (localizationAwayMap K (F.den i)) (localizationAwayMap K h) K _ _ M g F.coord (F.denCoord i)
  obtain ⟨l, hl, hs⟩ :=
    hF (localizationAwayMap K (F.den i)) (localizationAwayMap K h) K _ _ M F.coord _ (F.form i) (F.hIteratedPreimageEqForm i)
  have hl' (f : F.SubfieldWittVectorCondition) (t : K) (ht ht') :
      l f ⟨t, ht'⟩ = algebraMap (localizationAwayMap K (F.den i)) (localizationAwayMap K h) (F.form i f ⟨t, ht⟩) := by
    obtain ⟨_, e⟩ := hl f t ht
    exact e
  have hunit : IsUnit (algebraMap R (localizationAwayMap K h) h) := IsLocalization.Away.algebraMap_isUnit h
  have := F.formallySmoothBase i
  have : Algebra.FormallySmooth (localizationAwayMap K (F.den i)) (localizationAwayMap K h) := .of_isLocalization M
  refine ⟨{
    base := E
    denCoord := P
    deriv_eq := fun j f => (hd j f).trans (F.hDenCoordEqDeriv i j f)
    hDenCoordIdentity_2 := hc.trans (F.hDenCoordIdentity i)
    matrixIdentity_147 := hvImpl.trans (F.hDenCoordEqVolume i)
    evalIdentity_15 := fun E => by rw [hm, F.hDenCoordEqAlgebraMap]; rfl
    isUnitDenCoord := by
      rw [hm, F.hDenCoordEqAlgebraMap]
      exact (isUnit_of_dvd_unit (map_dvd _ (dvd_of_mul_left_dvd hdvd)) hunit :)
    injective := Subtype.val_injective
    smooth := fun c => (hC (localizationAwayMap K (F.den i)) (localizationAwayMap K h) K _ M F.coord).1 c (F.smooth i c)
    faithful := fun c => hf c (F.faithful i c)
    submoduleIdentity := (hR (localizationAwayMap K (F.den i)) (localizationAwayMap K h) K _ M F.coord).2 (F.submoduleIdentity i)
    evalEqZero_6 := fun T _ _ q m hm => by
      let : Algebra (localizationAwayMap K (F.den i)) T :=
        ((algebraMap (localizationAwayMap K h) T).comp (algebraMap (localizationAwayMap K (F.den i)) (localizationAwayMap K h))).toAlgebra
      rw [idealMvPolynomial_18, (hR (localizationAwayMap K (F.den i)) (localizationAwayMap K h) K _ M F.coord).1, idealMvPolynomial_18,
        Ideal.map_map]
      convert hV _ T _ _ q m (F.evalEqZero_6 i T q m hm) using 2
      exact RingHom.ext (map_map _ _)
    rank_le := hN (localizationAwayMap K (F.den i)) (localizationAwayMap K h) K _ M F.coord _ _ Subtype.val_injective
      Subtype.val_injective (F.finrank_eq i)
    form := l
    hFormEqAlgebraMap := fun f γ => by rw [hl' f _ (depMemIteratedPreimage _ _ _), F.hFormEqAlgebraMap]; rfl
    hIteratedPreimageEqForm := hs
    independent := fun A _ x hb => by
      obtain ⟨β, hβ⟩ := F.independent i A (x.comp (algebraMap _ _)) hb
      refine ⟨β, ?_⟩
      convert hβ using 3 with b f
      simp only [RingHom.comp_apply, fieldIdentity_13 _ _ hd hc hvImpl]
      rw [← hl']
    exists_point := fun A _ x => by
      obtain ⟨e, he⟩ := F.exists_point i A (x.comp (algebraMap _ _))
      exact (hC (localizationAwayMap K (F.den i)) (localizationAwayMap K h) K _ M F.coord).2.2 A F.origin x e he
    formallySmoothInProof_2 := .comp ℤ (localizationAwayMap K (F.den i)) (localizationAwayMap K h)
    formallySmoothBase := .of_isLocalization (Submonoid.powers h)
    partDerivative := fun f => (hW (localizationAwayMap K (F.den i)) (localizationAwayMap K h) _ M _ _ (F.partDerivative i f)).some }, rfl⟩

end Arithmetic.AbelianHeights.MinorPatches
