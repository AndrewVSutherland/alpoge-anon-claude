import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp
import P.EffectiveAbelianVarieties.RationalPeriodLattices.EvalIff
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.CoverForm
import P.EffectiveAbelianVarieties.ThetaValueHeights.AddEqSym

namespace ExplicitAbelianVarieties.ThetaHeights.RealCondition_3

open ThetaCharacteristics.K ChartsAndUniformization GaloisIsCommMonObjOfIsProperOfTheory CategoryTheory AlgebraicGeometry Matrix

open private wIdentityPair from P.EffectiveAbelianVarieties.AbelianVarietyEncoding.CoverForm

variable {K : snocLast} [NumberField K] {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {m k : ℕ} {c : MatrixLinearIndependentCondition A.X (Fin m)}
  {U : A.X.left.Opens} {t : Fin (dim A) → Γ(A.X.left, U)} {u : (Fin (dim A) → ℂ) →+ Pt A (e.comp (algebraMap K AlgebraicNumbers))}

omit [NumberField K] in
theorem subringCover_2 (hu : OpensSurjSurjectiveData (U := U) t u) (Z : MatrixLinearCoverActionData c u k) : ThetaConstants.repEqZero.subringInProof_7 (ThetaConstants.repEqZero.comapIffValuation A) Z.Ω Z.cover :=
  ⟨rfl, Z.pNeEval, ⟨fun a z => ComplexTori.T.addSubgroupIff.2 (Z.kernel a z), k, Z.ne_zero, fun _ hl =>
    (ComplexTori.T.addSubgroupIff.1 hl).elim fun l' h => h ▸ Z.exponent l'⟩, U, t, u, Z.linear, ⟨hu.1, hu.2, hu.3, hu.4⟩,
    Z.det_ne_zero, Z.baseIdentity⟩

omit [NumberField K] in
theorem symIdentity_5 (Z : MatrixLinearCoverActionData c u k)
    {φ : AlgebraicNumberSetting.submoduleMatrix_2 (e '' K) →* Module.End ℤ (Pt A (e.comp (algebraMap K AlgebraicNumbers)))} (ga : subgroupInProof_3.J.ValuationMvPolynomialCondition Z.Ω Z.cover φ)
    (mor : ∀ σ P, (φ σ P).xIdentity_2 = specMapImpl (σ.1 : ℂ →+* ℂ) ≫ P.xIdentity_2) (σ : AlgebraicNumberSetting.submoduleMatrix_2 (e '' K)) :
    ∃ F, OpensDifferentiableAtToMulData Z.Ω 1 F ∧ (∀ l, Z.cover l = 0 → algebraicIndependentEqZero 1 (16 • l) F = F) ∧ ∀ n : ℕ, n ≠ 0 →
      ∃ (U : V (Fin (dim A)) →ₗ[ℝ] V (Fin (dim A))) (d : ℂ), ∀ a, Z.cover (n • a) = 0 →
        φ σ (Z.cover a) = Z.cover (U a) ∧ σ.1 (intermediateFieldInProof Z.Ω (4 • a)) = d * F (4 • U a) ∧
          ∀ b, Z.cover (n • b) = 0 → σ.1 (ex (16 * sym a b)) = ex (16 * sym (U a) (U b)) := by
  have isHomogeneousIdentity : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  obtain ⟨B, F, int, differentiableAtGtTop, law⟩ := subgroupInProof_3.J.MatrixFrameConeData.conj ga isHomogeneousIdentity
  have pr := subgroupInProof_3.J.MatrixFrameConeData.mapPowMapNsmul isHomogeneousIdentity int fun n n₀ => (law n n₀).imp fun U ⟨_, h⟩ a o => ⟨(h a o).1, (h a o).2.2⟩
  obtain ⟨w, hw, period, conj⟩ := addEqSym Z ga mor isHomogeneousIdentity
  have pair := wIdentityPair ga isHomogeneousIdentity hw period conj
  obtain rfl := subgroupInProof_3.J.MatrixFrameConeData.bIdentity_9 ga isHomogeneousIdentity pr pair
  have eq (a b) : ComplexTori.T.ExtBasisNsmulRightInjectiveTheory.constantCoeffEqAdd (dim A) a b = 16 * sym a b := rfl
  refine ⟨F, (differentiableAtGtTop eq).1, (differentiableAtGtTop eq).2, fun n n₀ => (law n n₀).imp fun U => .imp fun d h a o =>
    ⟨(h a o).1.2, (h a o).2.1, fun b q => ((h a o).2.2 b q).trans ?_⟩⟩
  rw [eq, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem spaceNeZero (hu : OpensSurjSurjectiveData (U := U) t u) (Z : MatrixLinearCoverActionData c u k) :
    ∃ X : UniformlyEncardCondition (dim A) k (Pt A (e.comp (algebraMap K AlgebraicNumbers))) (submoduleMatrix_2 (e '' K)), X.Ω = Z.Ω ∧ X.map = Z.cover ∧
      ∀ σ P, (X.action σ P).xIdentity_2 = specMapImpl (σ.1 : ℂ →+* ℂ) ≫ P.xIdentity_2 := by
  obtain ⟨φ, ga, mor, -⟩ := actionIdentity (subringCover_2 hu Z)
  have statement_eq_proof_type : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K) = AlgebraicNumberSetting.submoduleMatrix_2 (e '' K) := by ext; rfl
  let f := (MulEquiv.subgroupCongr statement_eq_proof_type).toMonoidHom
  let X : UniformlyEncardCondition (dim A) k (Pt A (e.comp (algebraMap K AlgebraicNumbers))) (GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K)) :=
    { Ω := Z.Ω
      map := Z.cover
      action := φ.comp f
      pNeEval := Z.pNeEval
      ne_zero := Z.ne_zero
      surjective := (subringCover_2 hu Z).gEqInl
      integral := Z.kernel
      exponent := Z.exponent
      conjugate := fun σ => symIdentity_5 Z ga mor (f σ) }
  exact ⟨X, rfl, rfl, fun σ P => mor (f σ) P⟩

end ExplicitAbelianVarieties.ThetaHeights.RealCondition_3
