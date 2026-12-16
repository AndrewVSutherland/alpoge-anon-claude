import P.EffectiveFaltingsCosets.GroupSchemeLogForms.GroupConditionCondition
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.SpecOver
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.Preimage

namespace AbelianSetting.GrpOverSpecDomainData

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial Corollaries.LogCotangent AbelianVariety

noncomputable section

variable {K : Ground} (G : GrpOverSpecDomainData K)

instance instIsCommMonObj : IsCommMonObj G.X := G.comm

namespace AbelianSettingCondition_2

abbrev Pt (R : Type) [CommRing R] [Algebra K R] : Type := Over.mk (specMap (algebraMap K R)) ⟶ G.X

variable {G} {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

def toAffinePoint_16 (f : R →ₐ[K] S) : Pt G R →* Pt G S where
  toFun P := specOverImpl f ≫ P
  map_one' := MonObj.comp_one _
  map_mul' P Q := MonObj.comp_mul _ _ _

variable (G) in
def basePoint (R : Type) [CommRing R] [Algebra K R] : Pt G R →* G.base.Point (algebraMap K R) where
  toFun P := P ≫ G.proj.hom.hom
  map_one' := MonObj.one_comp _
  map_mul' P Q := MonObj.mul_comp _ _ _

theorem exists_liftImpl (P : G.base.Point (algebraMap K R)) :
    ∃ s : Set R, Ideal.span s = ⊤ ∧ ∀ f ∈ s, ∃ Q : Pt G (Localization.Away f),
      Q ≫ G.proj.hom.hom = specOverImpl (IsScalarTower.toAlgHom K R (Localization.Away f)) ≫ P := by
  classical
  choose U sec hxU hsecImpl using G.subschemeEqLimits
  choose I hI using fun x => specMapIffTop P.left (U x)
  refine ⟨⋃ x, (I x : Set R), ?_, fun f hf => ?_⟩
  · by_contra hNeInProof
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hNeInProof
    letI : Field (R ⧸ M) := Ideal.Quotient.field M
    have : Subsingleton (Spec (.of (R ⧸ M))) := inferInstanceAs (Subsingleton (PrimeSpectrum (R ⧸ M)))
    obtain ⟨x₀⟩ : Nonempty (Spec (.of (R ⧸ M))) := inferInstanceAs (Nonempty (PrimeSpectrum (R ⧸ M)))
    have htop : ⊤ ≤ (specMap (Ideal.Quotient.mk M) ≫ P.left) ⁻¹ᵁ U ((specMap (Ideal.Quotient.mk M) ≫ P.left) x₀) := by
      intro y _
      rw [Subsingleton.elim y x₀]
      exact hxU _
    have h1 := (hI _ (R ⧸ M) (Ideal.Quotient.mk M)).1 htop
    have h2 : (I ((specMap (Ideal.Quotient.mk M) ≫ P.left) x₀) : Set R) ⊆ M := fun a ha =>
      hle (Ideal.subset_span (Set.mem_iUnion.2 ⟨_, ha⟩))
    have h3 := Ideal.map_mono (f := Ideal.Quotient.mk M) h2
    rw [Ideal.map_quotient_self, h1] at h3
    exact top_ne_bot (le_bot_iff.1 h3)
  · obtain ⟨x, hfx⟩ := Set.mem_iUnion.1 hf
    have htop : ⊤ ≤ (specMap (algebraMap R (Localization.Away f)) ≫ P.left) ⁻¹ᵁ U x :=
      (hI x _ (algebraMap R (Localization.Away f))).2 (Ideal.eq_top_of_isUnit_mem _
        (Ideal.mem_map_of_mem _ hfx) (IsLocalization.Away.algebraMap_isUnit f))
    have hrange : Set.range (specMap (algebraMap R (Localization.Away f)) ≫ P.left) ⊆ Set.range (U x).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      exact htop trivial
    have hgs : IsOpenImmersion.lift (U x).ι _ hrange ≫ sec x ≫ G.proj.hom.hom.left =
        specMap (algebraMap R (Localization.Away f)) ≫ P.left := by
      rw [hsecImpl, IsOpenImmersion.lift_fac]
    refine ⟨Over.homMk (IsOpenImmersion.lift (U x).ι _ hrange ≫ sec x) ?_, ?_⟩
    · simp only [Over.mk_hom]
      rw [← Over.w G.proj.hom.hom, Category.assoc, reassoc_of% hgs, Over.w P]
      simp only [Over.mk_hom, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    · apply Over.OverMorphism.ext
      simp only [Over.comp_left, Over.homMk_left, specOverImpl, Category.assoc, IsScalarTower.coe_toAlgHom]
      exact hgs

variable {r n : ℕ} (c : G.base.Charts (r + 1)) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K)
  (hvImpl : ∀ i k, c.polynomialMvPolynomial_11 k (ρ i) = 0)
  (hk : ∀ k q, c.polynomialMvPolynomial_11 k q = 0 → ∀ (R : Type) [CommRing R] [Algebra K R] (x : Fin (r + 1) → R), x k = 1 →
    (∀ i, aeval x (ρ i) = 0) → aeval x q = 0)

variable (G) in
def groupInProof : GroupMapIdProjData (additivePoint c ρ hvImpl hk) G.t where
  Pt R _ _ := Additive (Pt G R)
  group R _ _ := inferInstance
  map f := (toAffinePoint_16 f).toAdditive
  map_id P := by
    change specOverImpl (AlgHom.id K _) ≫ Additive.toMul P = Additive.toMul P
    rw [specOverIdentity_4, Category.id_comp]
  map_map f f' P := by
    change specOverImpl f' ≫ specOverImpl f ≫ Additive.toMul P = specOverImpl (f'.comp f) ≫ Additive.toMul P
    rw [specOverIdentity_5, Category.assoc]
  proj := (basePoint G _).toAdditive
  proj_map f P := by
    change (specOverImpl f ≫ Additive.toMul P) ≫ G.proj.hom.hom = specOverImpl f ≫ Additive.toMul P ≫ G.proj.hom.hom
    rw [Category.assoc]
  submoduleLeSum := (G.submoduleLeSum _).toAdditive
  carrierInProof_6 {R S} _ _ _ _ f u := by
    change specOverImpl f ≫ G.submoduleLeSum _ u = G.submoduleLeSum _ fun j => Units.map (f : R →* S) (u j)
    have h := G.carrierInProof_12 (algebraMap K R) (f : R →+* S) u
    have key : ∀ i : K →+* S, i = algebraMap K S → ∀ v, (G.submoduleLeSum i v).left = (G.submoduleLeSum (algebraMap K S) v).left := by
      rintro _ rfl _
      rfl
    rw [key _ (AlgHom.comp_algebraMap f)] at h
    apply Over.OverMorphism.ext
    simp only [specOverImpl, Over.comp_left, Over.homMk_left]
    exact h.symm
  hInjectiveIdentity {R} _ _ _ _ h := G.hInjectiveIdentity (algebraMap K R) h
  exact {R} _ _ P := (G.exact (algebraMap K R) (Additive.toMul P)).trans
    ⟨fun ⟨u, hu⟩ => ⟨.ofMul u, hu⟩, fun ⟨u, hu⟩ => ⟨u.toMul, hu⟩⟩
  lift P := by
    obtain ⟨s, hs, h⟩ := exists_liftImpl (Additive.toMul P)
    exact ⟨s, hs, fun f hf => (h f hf).imp fun Q hQ => hQ⟩

end AbelianSettingCondition_2

open AbelianSettingCondition_2 in
theorem baseExistsEqAddOneOfNeZero : AbelianSettingCondition_2 := by
  intro listsSoundGood K _ G
  obtain ⟨m, ⟨c⟩⟩ := listsSoundGood K G.base
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (AbelianSetting.SubgroupOfCondition_2.lamNeZero c)
  obtain ⟨n, ρ, hh, hvImpl, hk⟩ := mvPolynomialNeAeval_3 c
  exact ⟨r, n, ρ, additivePoint c ρ hvImpl hk, groupInProof G c ρ hvImpl hk, fun R _ _ => AddEquiv.refl _, hh,
    fun _ => trivial, fun R S _ _ _ _ f P => rfl⟩

end

end AbelianSetting.GrpOverSpecDomainData
