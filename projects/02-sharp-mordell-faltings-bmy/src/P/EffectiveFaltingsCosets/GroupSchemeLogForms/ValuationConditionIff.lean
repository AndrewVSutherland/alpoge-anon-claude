import P.EffectiveFaltingsCosets.GroupSchemeLogForms.Constants
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.RangeIffAeval2

namespace AbelianSetting.GrpOverSpecDomainData

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial Corollaries.LogCotangent

noncomputable section

namespace GroundMvPolynomialCondition

theorem fromSpecResidueFieldIff {X : Scheme} (x : X) (U : X.Opens) : x ∈ U ↔ ⊤ ≤ X.fromSpecResidueField x ⁻¹ᵁ U := by
  constructor
  · intro h s _
    change (X.fromSpecResidueField x) s ∈ U
    rwa [Scheme.fromSpecResidueField_apply]
  · intro h
    obtain ⟨s⟩ : Nonempty (Spec (X.residueField x)) := inferInstanceAs (Nonempty (PrimeSpectrum _))
    have hs := h (show s ∈ (⊤ : (Spec (X.residueField x)).Opens) from trivial)
    change (X.fromSpecResidueField x) s ∈ U at hs
    rwa [Scheme.fromSpecResidueField_apply] at hs

variable {K : Ground} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : GrpOverSpecDomainData K}
  {T : MvPolynomialGroupMapIdDualNumberData ρ}
  {ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.Pt R ≃+ Additive (Over.mk (specMap (algebraMap K R)) ⟶ G.X)}
  (hψ : NumberFieldIdealCondition_2 T ψ)

omit hψ in
theorem specMapIffTop_2 (x : G.X.left) : ∃ (L : Type) (_ : Field L) (_ : Algebra K L)
    (f : Spec (.of L) ⟶ G.X.left), f ≫ G.X.hom = specMap (algebraMap K L) ∧
      ∀ U : G.X.left.Opens, x ∈ U ↔ ⊤ ≤ f ⁻¹ᵁ U :=
  ⟨G.X.left.residueField x, inferInstance,
    RingHom.toAlgebra (Spec.preimage (G.X.left.fromSpecResidueField x ≫ G.X.hom)).hom,
    G.X.left.fromSpecResidueField x, (Spec.map_preimage _).symm, fromSpecResidueFieldIff x⟩

theorem opensEqTop_2 : ⨆ j : {j // T.CommGroupTopologicalSpaceOpenData j}, opensInProof_4 hψ j.1 = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨L, _, _, f, hK, hmem⟩ := specMapIffTop_2 (G := G) x
  have hP := toMulInProof (ψ := ψ) f hK
  obtain ⟨j, y, hy⟩ := T.cover (algHomLiftEquiv (ψ := ψ) f hK)
  have h := (toMulIffRelativeInequalityAt hψ _ j).2 ⟨y, hy⟩
  rw [hP] at h
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨j, T.rangeInProof hy⟩, (hmem _).2 h⟩

variable {j : Fin (r + 1)} (hj : T.CommGroupTopologicalSpaceOpenData j)

theorem opensEqBasicOpen {i : Fin (r + 1)} (hi : T.CommGroupTopologicalSpaceOpenData i) :
    opensInProof_4 hψ j ⊓ opensInProof_4 hψ i = G.X.left.basicOpen (matrixIdentity_3 hψ hj i) := by
  ext x
  obtain ⟨L, _, _, f, hK, hmem⟩ := specMapIffTop_2 (G := G) x
  have hP := toMulInProof (ψ := ψ) f hK
  rw [SetLike.mem_coe, SetLike.mem_coe, TopologicalSpace.Opens.mem_inf, hmem, hmem, hmem, ← hP]
  constructor
  · rintro ⟨hxj, hxi⟩
    exact (basicOpenIffIsUnit hxj _).2 ((toMulIffIsUnit hψ hj hi _ hxj).1 hxi)
  · intro hx
    have hxj : ⊤ ≤ _ ⁻¹ᵁ opensInProof_4 hψ j := 
      hx.trans (Scheme.Hom.preimage_mono _ (G.X.left.basicOpen_le (matrixIdentity_3 hψ hj i)))
    exact ⟨hxj, (toMulIffIsUnit hψ hj hi _ hxj).2 ((basicOpenIffIsUnit hxj _).1 hx)⟩

theorem valueIdentity_52 {i : Fin (r + 1)} (hi : T.CommGroupTopologicalSpaceOpenData i) {R : Type} [CommRing R]
    (P : Spec (.of R) ⟶ G.X.left) (h_i : ⊤ ≤ P ⁻¹ᵁ opensInProof_4 hψ i) (hTopLeOpens : ⊤ ≤ P ⁻¹ᵁ opensInProof_4 hψ j)
    (l : Fin (r + 1)) : value P _ (matrixIdentity_3 hψ hj l) = value P _ (matrixIdentity_3 hψ hj i) * value P _ (matrixIdentity_3 hψ hi l) := by
  letI : Algebra K R := (Spec.preimage (P ≫ G.X.hom)).hom.toAlgebra
  have hK : P ≫ G.X.hom = specMap (algebraMap K R) := (Spec.map_preimage _).symm
  have hP := toMulInProof (ψ := ψ) P hK
  have hFromSpecResidueField := relativeInequalityAtGtValue hψ hj (algHomLiftEquiv (ψ := ψ) P hK) (by rw [hP]; exact hTopLeOpens)
  have hFromSpecResidueField_2 := relativeInequalityAtGtValue hψ hi (algHomLiftEquiv (ψ := ψ) P hK) (by rw [hP]; exact h_i)
  rw [hP] at hFromSpecResidueField hFromSpecResidueField_2
  exact congrFun (T.hXIdentity hFromSpecResidueField hFromSpecResidueField_2) l

omit hj in
def valuationConditionIff : G.MatrixLinearIndependentCondition (r + 1) where
  CommGroupTopologicalSpaceOpenData := T.CommGroupTopologicalSpaceOpenData
  domain j := opensInProof_4 hψ j.1
  ratio j := matrixIdentity_3 hψ j.2
  affine j := isAffineOpenOpens j.2 hψ
  cover := opensEqTop_2 hψ
  matrixIdentityEqOne j := matrixIdentityEqOne hψ j.2
  inf_eq i j := opensEqBasicOpen hψ j.2 i.2
  ratio_mul _ _ P i j l hi hj := valueIdentity_52 hψ j.2 i.2 P hi hj l
  generate j s := by
    obtain ⟨p, hp⟩ := valueEqEval_4 hψ j.2 s
    exact ⟨p, fun R _ e P h => hp R e P.left (Over.w P) h⟩

omit hj in
theorem etaleCoordinatesIff (P : T.Pt Algebraic) (y : Fin (r + 1) → Algebraic) :
    T.SrcCompatAevalIffTgtData P y ↔ (valuationConditionIff hψ).EtaleCoordinates_2 (ψ Algebraic P).toMul y := by
  constructor
  · rintro ⟨j, hy, hat⟩
    have hj := T.rangeInProof hat
    have h := (toMulIffRelativeInequalityAt hψ P j).2 ⟨_, hat⟩
    refine ⟨⟨j, hj⟩, h, hy, fun i => ?_⟩
    have e := congrFun (T.hXIdentity hat (relativeInequalityAtGtValue hψ hj P h)) i
    simp only [Pi.smul_apply, smul_eq_mul] at e
    rw [inv_mul_cancel₀ hy, _root_.one_mul] at e
    change y i = y j * value _ _ (matrixIdentity_3 hψ hj i)
    rw [← e, ← _root_.mul_assoc, mul_inv_cancel₀ hy, _root_.one_mul]
  · rintro ⟨⟨j, hj⟩, h, hy, hvImpl⟩
    refine ⟨j, hy, ?_⟩
    convert relativeInequalityAtGtValue hψ hj P h using 1
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hvImpl i, ← _root_.mul_assoc, inv_mul_cancel₀ hy, _root_.one_mul]
    rfl

end GroundMvPolynomialCondition

open GroundMvPolynomialCondition in
theorem iffInProof : GroundMvPolynomialCondition := by
  intro K G r κ ρ T ψ hψ
  exact ⟨⟨valuationConditionIff hψ, fun _ => Iff.rfl, etaleCoordinatesIff hψ⟩, rangeIffAeval hψ⟩

end

end AbelianSetting.GrpOverSpecDomainData
