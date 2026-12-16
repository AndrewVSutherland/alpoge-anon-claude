import P.EffectiveAbelianVarieties.ThetaValueIntegrality.ComputableEvalIdentityCondition
import P.EffectiveAbelianVarieties.RiemannForms.CEqOne
import P.EffectiveAbelianVarieties.RiemannForms.TorsionCondition
import P.EffectiveAbelianVarieties.CoordinateChartHeights.NumberFieldDimCondition

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory CategoryTheory

variable {K : snocLast} [NumberField K] {A A' : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {g k : ℕ} {ι : Type}

section
open Matrix

omit [NumberField K] in
private theorem AlgebraicNumbersChartOpensComplex.coeffEqMvPolynomial (F : AlgebraicNumbersChartOpensComplex A e g) (F' : AlgebraicNumbersChartOpensComplex A' e g)
    (T : Matrix (Fin g) (Fin g) ℂ) (kernel : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) :
    ∃ a : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ, T * F.period = F'.period * a.map ((↑) : ℤ → ℂ) := by
  choose c hc using fun l : ComplexCarrier g => (F'.kernel _).1 (kernel _ ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩))
  refine ⟨of fun i l => c l i, ?_⟩
  ext i l
  simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i

private theorem BijectiveCondition.cEqOne {P : Matrix (Fin g) (ComplexCarrier g) ℂ} {j : Matrix (ComplexCarrier g) (ComplexCarrier g) ℝ} (p : BijectiveCondition P j)
    {c : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ} (h : P * c.map ((↑) : ℤ → ℂ) = P) : c = 1 := by
  ext i l
  have := p.2.1 (a₁ := fun i => (c i l : ℝ)) (a₂ := fun i => ((1 : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ) i l : ℝ))
    (funext fun r => by
      simpa [mulVec, dotProduct, one_apply, mul_apply, apply_ite] using congrFun₂ h r l)
  exact_mod_cast congrFun this i

omit [NumberField K] in
private theorem AlgebraicNumbersChartOpensComplex.isOfFinAddOrderGt (F : AlgebraicNumbersChartOpensComplex A e g) (N : ℕ+) (m : ComplexCarrier g → ℤ) :
    IsOfFinAddOrder (F.torsion fun i => m i / N) := by
  have inj : Function.Injective (Pt.map A e rfl : MatrixMvPolynomialMatrixZeroLocus A →+ _) := AllData.injectiveInProof_3 (ThetaConstants.repEqZero.comapIffValuation A) e rfl
  refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N.pos, inj ?_⟩
  rw [map_zero, ← F.torsion.map_nsmul, F.map_torsion, F.kernel]
  exact ⟨m, congrArg _ (funext fun i => by simp [mul_div_cancel₀])⟩

theorem NumberFieldAlgebraicNumbersCondition.isomorphicInProof_2 (h : NumberFieldAlgebraicNumbersCondition) (F : AlgebraicNumbersChartOpensComplex A e g) (F' : AlgebraicNumbersChartOpensComplex A' e g)
    (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (kernel : ∀ z, F'.exp (T z) = 0 ↔ F.exp z = 0)
    (action : ∀ (s : DualCondition K) (P : MatrixMvPolynomialMatrixZeroLocus A) (P' : MatrixMvPolynomialMatrixZeroLocus A') z w, IsOfFinAddOrder P → Pt.map A e rfl P = F.exp z →
      Pt.map A' e rfl P' = F'.exp (T z) → Pt.map A e rfl (s • P) = F.exp w → Pt.map A' e rfl (s • P') = F'.exp (T w)) :
    IsomorphicImpl A A' := by
  obtain ⟨a, ha⟩ := F.coeffEqMvPolynomial F' (LinearMap.toMatrix' T.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel z).2 hz
  obtain ⟨b, hb⟩ := F'.coeffEqMvPolynomial F (LinearMap.toMatrix' T.symm.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel _).1 ((congrArg F'.exp (T.apply_symm_apply z)).trans hz)
  have unit : IsUnit a := by
    refine IsUnit.of_mul_eq_one_right b (F.periodComplex.cEqOne ?_)
    rw [show (b * a).map ((↑) : ℤ → ℂ) = b.map (↑) * a.map (↑) from Matrix.map_mul (f := Int.castRingHom ℂ),
      ← Matrix.mul_assoc, ← hb, Matrix.mul_assoc, ← ha, ← Matrix.mul_assoc, ← LinearMap.toMatrix'_comp]
    simp
  have linear := (iffMatrix F.periodComplex F'.periodComplex).2 ⟨_, ha⟩
  obtain ⟨φ, -, hφ⟩ := F.existsTorsionCondition F' linear
  have value : ∀ q, Pt.map A' e rfl (φ (F.torsion q)) = F'.exp (T (F.period *ᵥ fun i => (q i : ℂ))) := fun q => by
    have : T (F.period *ᵥ fun i => (q i : ℂ)) =
        LinearMap.toMatrix' T.toLinearMap *ᵥ F.period *ᵥ fun i => (q i : ℂ) := (LinearMap.toMatrix'_mulVec _ _).symm
    rw [hφ, F'.map_torsion, this, mulVec_mulVec, ha, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  have inj : Function.Injective (Pt.map A' e rfl : MatrixMvPolynomialMatrixZeroLocus A' →+ _) := AllData.injectiveInProof_3 (ThetaConstants.repEqZero.comapIffValuation A') e rfl
  obtain ⟨f, ψ, hf, -⟩ := (h K A A' e g F F' a linear).2 unit fun s =>
    (AlgebraicNumbersChartOpensComplex.torsionIdentity hφ hφ s).2 fun N m => by
      choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i => (m i : ZMod N)) i)
      have hs := (F.complexCarrier s N m n).2 (funext hn).symm
      refine inj ?_
      rw [hs, value]
      exact action s _ _ _ _ (F.isOfFinAddOrderGt N m) (F.map_torsion _) (value _) (hs ▸ F.map_torsion _)
  exact ⟨f, ψ, hf⟩

end

section
open AlgebraicGeometry

private theorem appIdentity_65 {R : Type} [CommRing R] {X Y : Scheme} (P : Spec (.of R) ⟶ X) (f : X ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : ev P (f ⁻¹ᵁ U) (f.app U s) = ev (P ≫ f) U s := by
  unfold ev
  by_cases h : ⊤ ≤ P ⁻¹ᵁ f ⁻¹ᵁ U
  · rw [dite_eq_left h, dite_eq_left (show ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from h), Scheme.Hom.comp_appLE]
    rfl
  · rw [dite_eq_right h, dite_eq_right (show ¬ ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from h)]

variable {F : Type} [Field F] {X Y : Over (Spec (.of F))} (c : MatrixLinearIndependentCondition Y ι) (f : X ≅ Y)

private instance : IsIso f.hom.left := ((Over.forget _).mapIso f).isIso_hom

private noncomputable def MatrixLinearIndependentCondition.comapSubmodule : MatrixLinearIndependentCondition X ι where
  domain j := f.hom.left ⁻¹ᵁ c.domain j
  ratio j i := f.hom.left.app _ (c.ratio j i)
  affine j := (c.affine j).preimage f.hom.left
  cover := by rw [← Scheme.Hom.preimage_iSup, c.cover, Scheme.Hom.preimage_top]
  matrixIdentityEqOne j := by rw [c.matrixIdentityEqOne, map_one]
  inf_eq i j := by rw [← Scheme.preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf]
  ratio_mul R _ P i j l hi hj := by
    rw [appIdentity_65, appIdentity_65, appIdentity_65]
    exact c.ratio_mul R (P ≫ f.hom.left) i j l hi hj
  generate j s := by
    obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso (f.hom.left.app (c.domain j))).2 s
    obtain ⟨p, hp⟩ := c.generate j s
    refine ⟨p, fun R _ e P hP => ?_⟩
    simp only [appIdentity_65]
    exact hp R e (P ≫ f.hom) hP

private theorem MatrixLinearIndependentCondition.comapSubmoduleIff_5 {R : Type} [CommRing R] (P : Spec (.of R) ⟶ X.left) (x : ι → R) :
    (c.comapSubmodule f).AevalIdentityCondition P x ↔ c.AevalIdentityCondition (P ≫ f.hom.left) x := by
  simp only [MatrixLinearIndependentCondition.AevalIdentityCondition, MatrixLinearIndependentCondition.comapSubmodule, appIdentity_65]
  rfl

end

omit [NumberField K] in
theorem XIdentityAlgebraicNumbersCondition.originPoints {H : ℕ} {p : K → Prop} (h : XIdentityAlgebraicNumbersCondition H p A') (i : IsomorphicImpl A A') :
    XIdentityAlgebraicNumbersCondition H p A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨m, hm, d, hd, c, o, S, origin, ho, hS, points⟩ := h
  have mor : ∀ P : MatrixMvPolynomialMatrixZeroLocus A, (φ P).xIdentity_2 = P.xIdentity_2 ≫ f.hom.left := fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨m, hm, d, hd, c.comapSubmodule f, o, S, ?_, ho, hS, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [c.comapSubmoduleIff_5, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (c.comapSubmoduleIff_5 f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.hom ≫ f.inv), (c.comapSubmoduleIff_5 f _ y).2 ?_⟩
    have : P.xIdentity_2 = ((P.hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rw [this] at hP
    exact hP

end ExplicitAbelianVarieties
