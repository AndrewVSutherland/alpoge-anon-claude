module
public import P.VarietiesOverNumberFields.ProjBasicOpens.NumberFieldAbcStatementCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry

attribute [-instance] SchemeToBaseSpecToBaseData.instCharZeroAdjoinRoot

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma evalIdentity_500 {R : Type*} [CommRing R] (φ : Polynomial ℚ →+* R)
    (p : Polynomial ℚ) : φ p = p.eval₂ (φ.comp Polynomial.C) (φ Polynomial.X) := by
  have h : φ = Polynomial.eval₂RingHom (φ.comp Polynomial.C) (φ Polynomial.X) :=
    Polynomial.ringHom_ext (fun a => by simp) (by simp)
  exact congrArg (fun ψ : Polynomial ℚ →+* R => ψ p) h

private lemma genericPointNotMemZ (Z : TopologicalSpace.Closeds schemeInProof_2) (hZImpl : Z ≠ ⊤) :
    genericPoint schemeInProof_2 ∉ Z := by
  intro h
  apply hZImpl
  ext x
  simp only [TopologicalSpace.Closeds.coe_top, Set.mem_univ, iff_true]
  exact (genericPoint_specializes x).mem_closed Z.isClosed h

private lemma xNotMemBasicOpen (Z : TopologicalSpace.Closeds schemeInProof_2)
    (hZImpl : Z ≠ ⊤) : ∃ g : Γ(schemeInProof_2, opensInProof_2 0), g ≠ 0 ∧
      ∀ x ∈ opensInProof_2 0, x ∈ Z → x ∉ schemeInProof_2.basicOpen g := by
  have hU : IsAffineOpen (opensInProof_2 0) :=
    Proj.isAffineOpen_basicOpen _ _ (mvPolynomialMembership_5 0) one_pos
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1
    (Z.isClosed.preimage hU.fromSpec.continuous)
  have hη : genericPoint schemeInProof_2 ∈ opensInProof_2 0 := by
    obtain ⟨y⟩ := (inferInstance : Nonempty (opensInProof_2 0))
    exact (genericPoint_specializes y.1).mem_open (opensInProof_2 0).isOpen y.2
  have hmem : ∀ x (hx : x ∈ opensInProof_2 0), x ∈ Z →
      I ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro x hx hxZImpl
    have hq : hU.primeIdealOf ⟨x, hx⟩ ∈ hU.fromSpec ⁻¹' (Z : Set schemeInProof_2) := by
      change hU.fromSpec _ ∈ (Z : Set schemeInProof_2)
      rw [hU.fromSpec_primeIdealOf]
      exact hxZImpl
    rw [hI] at hq
    exact (PrimeSpectrum.mem_zeroLocus _ _).1 hq
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    apply genericPointNotMemZ Z hZImpl
    have hq : hU.primeIdealOf ⟨_, hη⟩ ∈ hU.fromSpec ⁻¹' (Z : Set schemeInProof_2) := by
      rw [hI]
      simp only [Submodule.bot_coe, PrimeSpectrum.zeroLocus_singleton_zero]
      exact Set.mem_univ _
    have h2 : hU.fromSpec (hU.primeIdealOf ⟨_, hη⟩) ∈ Z := hq
    rwa [hU.fromSpec_primeIdealOf] at h2
  obtain ⟨g, hgIImpl, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
  refine ⟨g, hg0, fun x hx hxZImpl hxg => ?_⟩
  have hb : hU.primeIdealOf ⟨x, hx⟩ ∈ hU.fromSpec ⁻¹ᵁ schemeInProof_2.basicOpen g := by
    change hU.fromSpec _ ∈ schemeInProof_2.basicOpen g
    rw [hU.fromSpec_primeIdealOf]
    exact hxg
  rw [hU.fromSpec_preimage_basicOpen] at hb
  exact (PrimeSpectrum.mem_basicOpen _ _).1 hb (hmem x hx hxZImpl hgIImpl)

private lemma polynomialEqZero_25 (e : Γ(schemeInProof_2, opensInProof_2 0) ≃+* Polynomial ℚ)
    (he : ∀ (x : schemeInProof_2) (hx : x ∈ opensInProof_2 0),
      algebraMap _ schemeInProof_2.functionField
          (schemeInProof_2.presheaf.germ (opensInProof_2 0) x hx (e.symm Polynomial.X)) =
        functionFieldInProof_5 (0 + 1) / functionFieldInProof_5 0)
    (g : Γ(schemeInProof_2, opensInProof_2 0)) (x : schemeInProof_2) (hx : x ∈ opensInProof_2 0)
    (hxg : x ∉ schemeInProof_2.basicOpen g) (s : schemeInProof_2.presheaf.stalk x)
    (hs : algebraMap _ schemeInProof_2.functionField s = functionFieldInProof_2)
    (F : Type) [Field F] [Algebra ℚ F] (ι : schemeInProof_2.residueField x ≃+* F) :
    Polynomial.aeval (ι ((schemeInProof_2.residue x).hom s)) (e g) = 0 := by
  have hX : schemeInProof_2.presheaf.germ (opensInProof_2 0) x hx (e.symm Polynomial.X) = s := by
    apply IsFractionRing.injective (schemeInProof_2.presheaf.stalk x)
      schemeInProof_2.functionField
    rw [he x hx, hs]
    simp [functionFieldInProof_5]
  let φ : Polynomial ℚ →+* schemeInProof_2.presheaf.stalk x :=
    (schemeInProof_2.presheaf.germ (opensInProof_2 0) x hx).hom.comp e.symm.toRingHom
  let ψ : schemeInProof_2.presheaf.stalk x →+* F :=
    ι.toRingHom.comp (schemeInProof_2.residue x).hom
  have hφ : φ (e g) = schemeInProof_2.presheaf.germ (opensInProof_2 0) x hx g := by
    simp [φ]
  have hnuImpl : ¬ IsUnit (schemeInProof_2.presheaf.germ (opensInProof_2 0) x hx g) :=
    fun h => hxg ((Scheme.mem_basicOpen _ _ _ hx).2 h)
  have hres : ψ (φ (e g)) = 0 := by
    have h0 : IsLocalRing.residue _ (schemeInProof_2.presheaf.germ (opensInProof_2 0) x hx g) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).2 hnuImpl
    simp only [ψ, RingHom.coe_comp, Function.comp_apply, hφ]
    exact (congrArg ι h0).trans (map_zero _)
  have hC : (ψ.comp φ).comp Polynomial.C = algebraMap ℚ F :=
    RingHom.ext fun q => by rw [eq_ratCast, eq_ratCast]
  have logHeightLeFinrank : (ψ.comp φ) Polynomial.X = ι ((schemeInProof_2.residue x).hom s) := by
    simp only [RingHom.coe_comp, Function.comp_apply, ψ, φ, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, hX]
  rw [Polynomial.aeval_def, ← hC, ← logHeightLeFinrank, ← evalIdentity_500]
  exact hres

theorem mapNeZeroIffInjective : ArithmeticSchemeSettingCondition_11 := by
  intro aevalEqEvalEval Z hZImpl
  obtain ⟨e, he⟩ := aevalEqEvalEval 0
  obtain ⟨g, hg0, hValueEqZero_21⟩ := xNotMemBasicOpen Z hZImpl
  have rEqZero : e g ≠ 0 := (map_ne_zero_iff e e.injective).2 hg0
  refine ⟨e g * Polynomial.C (e g).leadingCoeff⁻¹, Polynomial.monic_mul_leadingCoeff_inv rEqZero, ?_⟩
  intro F _ _ P s hs hAddLeZ
  let x : schemeInProof_2 := P.pt
  let s' : schemeInProof_2.presheaf.stalk x := s
  have hs' : algebraMap _ schemeInProof_2.functionField s' = functionFieldInProof_2 := hs
  have hx : x ∈ opensInProof_2 0 := (algebraMapPresheaf x).1.2 ⟨s', hs'⟩
  have oneLeExpExp :
      Polynomial.aeval (P.iso ((toBaseDim.X.residue P.pt).hom s)) (e g) = 0 :=
    polynomialEqZero_25 e he g x hx (hValueEqZero_21 x hx hAddLeZ) s' hs' F P.iso
  simp [oneLeExpExp]

end Arithmetic.V.SchemeSetting
