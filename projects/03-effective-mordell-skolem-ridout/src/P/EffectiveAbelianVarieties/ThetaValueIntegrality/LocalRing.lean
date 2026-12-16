import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.Isomorphic
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AddMem

namespace ExplicitAbelianVarieties

open CategoryTheory AlgebraicGeometry GaloisIsCommMonObjOfIsProperOfTheory AlgebraicNumberSetting.MulLeProductMapTheory MonObj Obj

variable {K : snocLast} [NumberField K]

noncomputable abbrev localRingImpl (w : MatrixSubmoduleArithmeticAction K) : ValuationSubring K := (w.valuation K).valuationSubring

def SmoothModelIsProperCondition_2 (A : OverSpecGrpGaloisData K) (w : MatrixSubmoduleArithmeticAction K) : Prop :=
  ∃ G : Grp (Over (Spec (.of (localRingImpl w)))), IsProper G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (specMapImpl (localRingImpl w).subtype)).mapGrp.obj G)

def NumberFieldCondition_19 : Prop := ∀ (K : snocLast) [NumberField K] (A : OverSpecGrpGaloisData K) (w : MatrixSubmoduleArithmeticAction K), SmoothModelIsProperCondition_2 A w → MvPolynomialSubtypeCondition A w

noncomputable def abc_and_logarithmicRadicalBound {p : ℕ} [Fact p.Prime] (e : AlgebraicNumbers →+* PadicAlgCl p) : ValuationSubring AlgebraicNumbers :=
  ((NormedField.valuation (K := PadicAlgCl p)).comap e).valuationSubring

theorem abcAndLogarithmicRadicalBoundIffIs {p : ℕ} [Fact p.Prime] {e : AlgebraicNumbers →+* PadicAlgCl p} {z : AlgebraicNumbers} : z ∈ abc_and_logarithmicRadicalBound e ↔ ‖e z‖ ≤ 1 := Iff.rfl

theorem isLocalRingIffNorm {p : ℕ} [Fact p.Prime] {e : AlgebraicNumbers →+* PadicAlgCl p} {z : abc_and_logarithmicRadicalBound e} :
    z ∈ IsLocalRing.maximalIdeal (abc_and_logarithmicRadicalBound e) ↔ ‖e z‖ < 1 :=
  Valuation.mem_maximalIdeal_iff _ _

omit [NumberField K] in
theorem bijectiveEqSubtype {O : ValuationSubring K} {A : OverSpecGrpGaloisData K} {G : Grp (Over (Spec (.of O)))} [IsProper G.X.hom]
    (φ : Grp.mk A.X ≅ (Over.pullback (specMapImpl O.subtype)).mapGrp.obj G) {R : ValuationSubring AlgebraicNumbers} {a : O →+* R}
    (ha : R.subtype.comp a = (algebraMap K AlgebraicNumbers).comp O.subtype) :
    ∃ j : (spec a ⟶ G.X) →* (spec (algebraMap K AlgebraicNumbers) ⟶ A.X), Function.Bijective j ∧
      ∀ (ρ : R →+* R) (g : AlgebraicNumbers →+* AlgebraicNumbers) h h', R.subtype.comp ρ = g.comp R.subtype →
        ∀ x, j (specInProof_8 ρ h ≫ x) = specInProof_8 g h' ≫ j x := by
  let adj := Over.mapPullbackAdj (specMapImpl O.subtype)
  let κ : (Over.map (specMapImpl O.subtype)).obj (spec (algebraMap K AlgebraicNumbers)) ⟶ spec a :=
    Over.homMk (specMapImpl R.subtype) ((aevalIdentityIdentity_19 _ _).symm.trans ((congrArg aevalIdentity_2 ha).trans (aevalIdentityIdentity_19 _ _)))
  have : IsDominant (specMapImpl R.subtype) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
    (((RingHom.injective_iff_ker_eq_bot _).1 R.subtype_injective).le.trans bot_le)⟩
  have bij : Function.Bijective fun x : spec a ⟶ G.X => κ ≫ x := by
    refine ⟨fun x y e => ?_, fun P => ?_⟩
    · exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated (X := Spec (.of R)) G.X.hom
        ((Over.w x).trans (Over.w y).symm) (specMapImpl R.subtype) (congrArg (·.left) e))
    · have w : P.left ≫ G.X.hom = aevalIdentity_2 (R.subtype.comp a) := (Over.w P).trans ((Over.w κ).symm.trans (aevalIdentityIdentity_19 _ _).symm)
      obtain ⟨Q, hQ⟩ := exists_liftImpl G.X.hom R a P.left w
      obtain ⟨a', ha'⟩ := existsExpMatrix (Q ≫ G.X.hom)
      have w' : aevalIdentity_2 (R.subtype.comp a') = aevalIdentity_2 (R.subtype.comp a) := by
        rw [← w, hQ, aevalIdentityIdentity_19, ← ha']
        exact (Category.assoc _ _ _).symm
      obtain rfl : a' = a := RingHom.ext fun z => R.subtype_injective (RingHom.congr_fun (fEqG_5 w') z)
      exact ⟨Over.homMk Q ha', Over.OverMorphism.ext hQ.symm⟩
  refine ⟨MonoidHom.mk' (fun x => adj.homEquiv _ _ (κ ≫ x) ≫ φ.inv.hom.hom) fun x y => ?_,
    ((Grp.forget _).mapIso φ).symm.homToEquiv.bijective.comp ((adj.homEquiv _ _).bijective.comp bij),
    fun ρ g h h' e x => ?_⟩
  · simp only [Adjunction.homEquiv_unit, comp_mul, Functor.map_mul]
    exact mul_comp _ _ φ.inv.hom.hom
  · have : κ ≫ specInProof_8 ρ h = (Over.map _).map (specInProof_8 g h') ≫ κ :=
      Over.OverMorphism.ext ((aevalIdentityIdentity_19 _ _).symm.trans ((congrArg aevalIdentity_2 e).trans (aevalIdentityIdentity_19 _ _)))
    simp only [MonoidHom.mk'_apply]
    rw [← Category.assoc κ, this, Category.assoc, adj.homEquiv_naturality_left]
    exact Category.assoc _ _ _

theorem powOneAlgebraMap : NumberFieldCondition_19 := by
  rintro K _ A w ⟨G, _, ⟨φ⟩⟩ g ⟨E, hg⟩ n P hn hP
  simp only [SubalgebraMatrixCondition, pow_one] at hg
  have hw : w = AlgebraicNumberSetting.PadicAlgClNormedFieldTheory.isPrimeIffEval (E.e.comp (algebraMap K AlgebraicNumbers)) := by
    ext z
    exact E.above z
  let a : localRingImpl w →+* abc_and_logarithmicRadicalBound E.e := ((algebraMap K AlgebraicNumbers).comp (localRingImpl w).subtype).codRestrict _ fun z =>
    (AlgebraicNumberSetting.PadicAlgClNormedFieldTheory.valuationIffNorm_2 (E.e.comp (algebraMap K AlgebraicNumbers))).1 (hw ▸ z.2)
  let ρ : abc_and_logarithmicRadicalBound E.e →+* abc_and_logarithmicRadicalBound E.e := ((g.1 : AlgebraicNumbers →+* AlgebraicNumbers).comp (abc_and_logarithmicRadicalBound E.e).subtype).codRestrict _ fun z => by
    simpa using add_mem (abcAndLogarithmicRadicalBoundIffIs.2 (hg z z.2).le) z.2
  have hρ : ρ.comp a = a := RingHom.ext fun z => Subtype.ext (g.2 _ z.1.2)
  obtain ⟨j, ⟨inj, surjectiveMulVec⟩, nat⟩ := bijectiveEqSubtype φ (a := a) rfl
  obtain ⟨x, hx⟩ := surjectiveMulVec P.hom
  have e : j (specInProof_8 ρ hρ ≫ x / x) = (g • P - P).hom := by
    rw [map_div, nat ρ g.1 hρ (algebraicNumbersEqAlgebraMap g) rfl, hx]
    rfl
  have one := pEqOne (P := specInProof_8 ρ hρ ≫ x / x) (n := n)
    (by_contra fun u => hn ((E.above _).2 (by simpa using isLocalRingIffNorm.1 u)))
    (inj (by
      rw [map_pow, e, map_one]
      change n • (g • P - P) = 0
      rw [smul_sub, smul_comm, hP, smul_zero, sub_zero]))
    (by
      rw [GrpObj.comp_div, div_eq_one, ← Category.assoc]
      exact congrArg (· ≫ x) (Over.OverMorphism.ext ((aevalIdentityIdentity_19 _ _).symm.trans (congrArg aevalIdentity_2 (RingHom.ext fun z =>
        Ideal.Quotient.eq.2 (isLocalRingIffNorm.2 (hg z z.2)))))))
  rw [one, map_one] at e
  exact sub_eq_zero.1 e.symm

end ExplicitAbelianVarieties
