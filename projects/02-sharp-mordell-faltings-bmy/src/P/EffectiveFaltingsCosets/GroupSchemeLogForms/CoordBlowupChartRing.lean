import P.EffectiveFaltingsCosets.GroupSchemeLogForms.GroupConditionCondition

namespace AbelianSetting.GrpOverSpecDomainData

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial Corollaries.LogCotangent

noncomputable section

namespace GroundMvPolynomialCondition

variable {K : Ground} {r : ℕ} {κ : Type} (ρ : κ → MvPolynomial (Fin (r + 1)) K) (o : Fin (r + 1))

abbrev coordBlowupChartRing : Type := MvPolynomial (Fin (r + 1)) K ⧸ Ideal.span (insert (X o - 1) (Set.range ρ))

def arithmeticAbelianHeights_81 (i : Fin (r + 1)) : coordBlowupChartRing ρ o := Ideal.Quotient.mk _ (X i)

variable {ρ o}

theorem aevalEqIdeal_6 (p : MvPolynomial (Fin (r + 1)) K) :
    aeval (arithmeticAbelianHeights_81 ρ o) p = Ideal.Quotient.mk _ p := by
  have : aeval (arithmeticAbelianHeights_81 ρ o) = Ideal.Quotient.mkₐ K (Ideal.span (insert (X o - 1) (Set.range ρ))) :=
    MvPolynomial.algHom_ext fun i => by simp [arithmeticAbelianHeights_81]
  rw [this, Ideal.Quotient.mkₐ_eq_mk]

theorem oneIdentity_474 : arithmeticAbelianHeights_81 ρ o o = 1 := by
  rw [arithmeticAbelianHeights_81, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert _ _)

theorem aevalEqZero_98 (i : κ) : aeval (arithmeticAbelianHeights_81 ρ o) (ρ i) = 0 := by
  rw [aevalEqIdeal_6, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

variable {R : Type} [CommRing R] [Algebra K R]

def homogeneousLocalizationAway_2 (x : Fin (r + 1) → R) (h₁ : x o = 1) (h : ∀ i, aeval x (ρ i) = 0) : coordBlowupChartRing ρ o →ₐ[K] R :=
  Ideal.Quotient.liftₐ _ (aeval x) fun p hp => by
    refine Submodule.span_induction (fun q hq => ?_) (map_zero _) (fun a b _ _ ha hb => by
      rw [map_add, ha, hb, add_zero]) (fun a b _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp
    rcases hq with rfl | ⟨i, rfl⟩
    · simp [h₁]
    · exact h i

theorem idealQuotientEq_2 (x : Fin (r + 1) → R) (h₁ : x o = 1) (h : ∀ i, aeval x (ρ i) = 0) (i : Fin (r + 1)) :
    homogeneousLocalizationAway_2 x h₁ h (arithmeticAbelianHeights_81 ρ o i) = x i :=
  (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X x i)

theorem fEqG_45 {f g : coordBlowupChartRing ρ o →ₐ[K] R} (h : ∀ i, f (arithmeticAbelianHeights_81 ρ o i) = g (arithmeticAbelianHeights_81 ρ o i)) :
    f = g :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext h)

variable {G : GrpOverSpecDomainData K} (T : MvPolynomialGroupMapIdDualNumberData ρ)
  (ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.Pt R ≃+ Additive (Over.mk (specMap (algebraMap K R)) ⟶ G.X))

def NumberFieldIdealCondition_2 : Prop :=
  ∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : T.Pt R),
    (ψ S (T.map f P)).toMul.left = specMap (f : R →+* S) ≫ (ψ R P).toMul.left

variable {T} (ho : T.CommGroupTopologicalSpaceOpenData o)

def coordBlowupChartRing_2 : T.Pt (coordBlowupChartRing ρ o) :=
  (T.existsRelativeInequalityAt ho oneIdentity_474 aevalEqZero_98).choose

theorem relativeInequalityAt_21 : T.RelativeInequalityAt (coordBlowupChartRing_2 ho) o (arithmeticAbelianHeights_81 ρ o) :=
  (T.existsRelativeInequalityAt ho oneIdentity_474 aevalEqZero_98).choose_spec

def awayMvPolynomial : Spec (.of (coordBlowupChartRing ρ o)) ⟶ G.X.left :=
  (ψ _ (coordBlowupChartRing_2 ho)).toMul.left

theorem specMapIdentity_10 : awayMvPolynomial ψ ho ≫ G.X.hom = specMap (algebraMap K (coordBlowupChartRing ρ o)) :=
  Over.w (ψ _ (coordBlowupChartRing_2 ho)).toMul

variable {ψ}

theorem pEqQ_12 {P Q : T.Pt R} (h : (ψ R P).toMul.left = (ψ R Q).toMul.left) : P = Q :=
  (ψ R).injective (Additive.toMul.injective (Over.OverMorphism.ext h))

theorem toMulEqSpecMap (hψ : NumberFieldIdealCondition_2 T ψ) {P : T.Pt R} {x} (h : T.RelativeInequalityAt P o x) :
    (ψ R P).toMul.left = specMap (homogeneousLocalizationAway_2 x (T.relativeInequalityAtIff h).1 (T.relativeInequalityAtIff h).2 : coordBlowupChartRing ρ o →+* R) ≫ awayMvPolynomial ψ ho := by
  have e : T.map (homogeneousLocalizationAway_2 x (T.relativeInequalityAtIff h).1 (T.relativeInequalityAtIff h).2) (coordBlowupChartRing_2 ho) = P := by
    refine T.ext (T.relativeInequalityAtIff_2 _ (relativeInequalityAt_21 ho)) ?_
    convert h using 1
    exact funext fun i => idealQuotientEq_2 _ _ _ i
  have := hψ _ R (homogeneousLocalizationAway_2 x (T.relativeInequalityAtIff h).1 (T.relativeInequalityAtIff h).2) (coordBlowupChartRing_2 ho)
  rw [e] at this
  exact this

theorem specMapPreimageEq (hψ : NumberFieldIdealCondition_2 T ψ) {R : CommRingCat} (g₁ g₂ : Spec R ⟶ Spec (.of (coordBlowupChartRing ρ o)))
    (h : g₁ ≫ awayMvPolynomial ψ ho = g₂ ≫ awayMvPolynomial ψ ho) : g₁ = g₂ := by
  rw [← Spec.map_preimage g₁, ← Spec.map_preimage g₂]
  set φ₁ := (Spec.preimage g₁).hom
  set φ₂ := (Spec.preimage g₂).hom
  letI : Algebra K R := (φ₁.comp (algebraMap K (coordBlowupChartRing ρ o))).toAlgebra
  have hc : φ₂.comp (algebraMap K (coordBlowupChartRing ρ o)) = φ₁.comp (algebraMap K (coordBlowupChartRing ρ o)) := by
    have := congrArg (· ≫ G.X.hom) h
    simp only [Category.assoc, specMapIdentity_10] at this
    rw [← Spec.map_preimage g₁, ← Spec.map_preimage g₂, specMap, ← Spec.map_comp, ← Spec.map_comp] at this
    exact (congrArg CommRingCat.Hom.hom (Spec.map_injective this)).symm
  let f₁ : coordBlowupChartRing ρ o →ₐ[K] R := { φ₁ with commutes' := fun _ => rfl }
  let f₂ : coordBlowupChartRing ρ o →ₐ[K] R := { φ₂ with commutes' := fun a => congrArg (· a) hc }
  have e : T.map f₁ (coordBlowupChartRing_2 ho) = T.map f₂ (coordBlowupChartRing_2 ho) := by
    refine pEqQ_12 (ψ := ψ) ?_
    rw [hψ, hψ]
    have h' := h
    rw [← Spec.map_preimage g₁, ← Spec.map_preimage g₂] at h'
    exact h'
  have a₁ := T.relativeInequalityAtIff_2 f₁ (relativeInequalityAt_21 ho)
  have a₂ := T.relativeInequalityAtIff_2 f₂ (relativeInequalityAt_21 ho)
  rw [e] at a₁
  have hx := T.hXIdentity a₁ a₂
  simp only [oneIdentity_474, map_one, one_smul] at hx
  have : f₁ = f₂ := fEqG_45 fun i => congrFun hx i
  congr 1
  ext1
  exact congrArg AlgHom.toRingHom this

end GroundMvPolynomialCondition

end

end AbelianSetting.GrpOverSpecDomainData
