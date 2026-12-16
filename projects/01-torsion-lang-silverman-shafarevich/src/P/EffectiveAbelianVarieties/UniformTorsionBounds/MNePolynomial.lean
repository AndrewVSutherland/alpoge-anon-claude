import P.EffectiveAbelianVarieties.UniformTorsionBounds.ComplexToGrp
import P.EffectiveAbelianVarieties.UniformTorsionBounds.ZModIdentity
import P.EffectiveAbelianVarieties.RiemannForms.MulIdentityPeriodComplex
import P.EffectiveAbelianVarieties.RiemannForms.AlgebraMapAlgebraicNumbers

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.addSubmonoidInProof
open Matrix ExplicitAbelianVarieties

theorem cardEqSum {K : GaloisIsCommMonObjOfIsProperOfTheory.snocLast} {A : GaloisIsCommMonObjOfIsProperOfTheory.OverSpecGrpGaloisData K} {e : GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers →+* ℂ} {g : ℕ} (F : AlgebraicNumbersChartOpensComplex A e g) :
    ∃ E, MatrixAlternatingPosDefComplexData F.complex E 0 := by
  have d := F.dim_eq
  subst d
  have x : AllData.OpensSurjSurjectiveData (X := ThetaConstants.repEqZero.comapIffValuation A) F.parameter F.exp := ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩
  obtain ⟨H, h1, h2⟩ := ComplexTori.T.degreeLeGenus (B := ThetaConstants.repEqZero.comapIffValuation A) x (AllData.allData K (ThetaConstants.repEqZero.comapIffValuation A) _ _ _ _ x)
  have m : ∀ a, F.exp (F.period *ᵥ Pi.single a 1) = 0 := fun a => (F.kernel _).2 ⟨Pi.single a 1,
    congrArg _ (funext fun i => by simp [Pi.single_apply])⟩
  obtain ⟨E, a, p⟩ := natDegreeIdentity h1 F.periodComplex.1 F.periodComplex.2.1 fun a b => h2 _ (m a) _ (m b)
  exact ⟨E, a, p, 0, by simp⟩

theorem zModIff {K : GaloisIsCommMonObjOfIsProperOfTheory.snocLast} {χ : GaloisIsCommMonObjOfIsProperOfTheory.DualCondition K →* ZModCarrier} (h : AlgebraicNumbersCondition_2 χ) (s : GaloisIsCommMonObjOfIsProperOfTheory.DualCondition K) : χ s ∈ subringZMod := by
  simp only [subringZMod, Subring.mem_iInf]
  exact fun N N' d => zModIdentity s.1 (χ s) (h s) N N' d

theorem fderivIdentity {K : GaloisIsCommMonObjOfIsProperOfTheory.snocLast} [NumberField K] {A : GaloisIsCommMonObjOfIsProperOfTheory.OverSpecGrpGaloisData K} {e : GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers →+* ℂ} {g : ℕ}
    (F : AlgebraicNumbersChartOpensComplex A e g) {χ : GaloisIsCommMonObjOfIsProperOfTheory.DualCondition K →* ZModCarrier} (h : AlgebraicNumbersCondition_2 χ) :
    ∃ E, IsRiemannForm F.complex E ∧ ∀ s, ComplexCondition (F.law s) (χ s) E E := by
  obtain ⟨E, hE⟩ := cardEqSum F
  obtain ⟨c1, c2⟩ := mulIdentityPeriodComplex K A e g F χ h E 0 hE
  let v : ZModCarrier →+* ZMod (16 : ℕ+) := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  refine affineHeightLeAdd F.law χ ((v.mapMatrix.toMonoidHom.comp F.law).prod (v.toMonoidHom.comp χ)) E (IsRiemannForm F.complex)
    (fun a b p q => ⟨by rw [transpose_add, p.1, q.1, neg_add], ?_⟩)
    (fun s => (c1 s).imp fun D k => ⟨⟨k.1, k.2.1⟩, k.2.2⟩) fun s o => c2 s (congrArg Prod.fst o) (congrArg Prod.snd o)
  have := p.2.add q.2
  rw [← Matrix.mul_add] at this
  exact (congrArg (fun X => (F.complexᵀ * X).PosDef) (addIdentity_158 (R := ℝ) a b)).mpr this

end TorsionPoints.P.addSubmonoidInProof

open TorsionPoints.P.addSubmonoidInProof Matrix in
theorem TorsionPoints.P.mNePolynomial (_ : TorsionPoints.EvalDetLogCondition) : TorsionPoints.MvPolynomialTotalDegreeCondition_3 := by
  intro K _
  obtain ⟨χ, h⟩ := ExplicitAbelianVarieties.existsZModCarrier K
  refine ⟨fun s => ⟨χ (TorsionPoints.overSpec s), zModIff h _⟩, fun A e g Φ ⟨F, hj, hl, _⟩ => ?_⟩
  obtain ⟨E, r, c⟩ := fderivIdentity F h
  refine ⟨E, by rw [hj]; exact sNeMass F.periodComplex.1 F.periodComplex.2.1, by rw [hj]; exact r, fun s => ?_⟩
  have k : (F.law (TorsionPoints.overSpec s))ᵀ * E.map (↑) * F.law (TorsionPoints.overSpec s) = χ (TorsionPoints.overSpec s) • E.map (↑) := c (TorsionPoints.overSpec s)
  rw [← hl] at k
  have z : (TorsionPoints.adjoinEqA TorsionPoints.subringZMod E).map TorsionPoints.subringZMod.subtype = E.map (↑) := Matrix.ext fun i l => map_intCast TorsionPoints.subringZMod.subtype (E i l)
  apply Matrix.map_injective (f := TorsionPoints.subringZMod.subtype) Subtype.val_injective
  beta_reduce
  rw [Matrix.map_mul, Matrix.map_mul, z]
  refine k.trans ?_
  rw [← z]
  rfl
