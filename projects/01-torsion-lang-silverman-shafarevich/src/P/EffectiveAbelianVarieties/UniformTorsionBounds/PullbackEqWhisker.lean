import P.EffectiveAbelianVarieties.UniformTorsionBounds.ComplexToGrp
import P.EffectiveAbelianVarieties.UniformTorsionBounds.PullbackGrp

set_option autoImplicit false
namespace TorsionPoints.P.MonoidalCategoryCompMulTheory
open AbelianSetting CategoryTheory AlgebraicGeometry MonObj Matrix Multiplicative Limits MonoidalCategory
open ExplicitAbelianVarieties (AlgebraicNumbersChartOpensComplex ComplexCarrier AllDataCondition)
variable {K : Ground} {A B : AbelianVariety K} {e : Algebraic →+* ℂ} {g g' : ℕ} {F : AlgebraicNumbersChartOpensComplex (avImpl A) e g} {F' : AlgebraicNumbersChartOpensComplex (avImpl B) e g'}
  {φ : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl A) →+ GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl B)} {a : Matrix (ComplexCarrier g') (ComplexCarrier g) ℤ}

theorem inj (A : AbelianVariety K) (e : Algebraic →+* ℂ) : Function.Injective (GaloisIsCommMonObjOfIsProperOfTheory.Pt.map (avImpl A) e rfl : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl A) →+ _) :=
  AllData.injectiveInProof_3 ⟨A.X, A.grp, A.proper, A.integral⟩ e rfl
theorem tor (h : subringInProof_28 F F' φ a) (n : ℕ+) (m : ComplexCarrier g → ℤ) : φ (F.torsion fun i => m i / n) = F'.torsion fun i => (a *ᵥ m) i / n :=
  inj B e (by
    rw [h _ (fun i => m i / n) ((F.map_torsion _).trans (by simp)), F'.map_torsion]
    congr 2
    funext i
    simp [mulVec, dotProduct, add_div, Finset.sum_div, mul_div_assoc])
theorem cardEqLinearMap (h : subringInProof_28 F F' φ a) {n : ℕ} (i : IsHomogeneousEvalCondition_4 a n) {P : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl A)} (z : φ P = 0) : n • P = 0 := by
  obtain ⟨-, b, hb⟩ := i
  obtain ⟨w, hw⟩ := F.parameterExp.surj (GaloisIsCommMonObjOfIsProperOfTheory.Pt.map (avImpl A) e rfl P)
  obtain ⟨x, rfl⟩ := F.periodComplex.2.2 w
  obtain ⟨m, hm⟩ := (F'.kernel _).1 ((h P x hw.symm).symm.trans (by rw [z, _root_.map_zero]))
  have e1 : adjoinEqA ℝ a *ᵥ x = fun i => (m i : ℝ) := F'.periodComplex.2.1 (hm.trans (by simp))
  have e2 : adjoinEqA ℝ b * adjoinEqA ℝ a = n • 1 := by
    have := congrArg (Int.castRingHom ℝ).mapMatrix hb
    rw [map_nsmul, _root_.map_one] at this
    exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans this
  have e3Impl := congrArg (adjoinEqA ℝ b *ᵥ ·) e1
  simp only [mulVec_mulVec, e2, smul_mulVec, one_mulVec] at e3Impl
  refine inj A e ?_
  rw [map_nsmul, ← hw, ← map_nsmul, _root_.map_zero, F.kernel]
  refine ⟨b *ᵥ m, (mulVec_smul _ n _).symm.trans (congrArg _ (funext fun i => ?_))⟩
  simpa [mulVec, dotProduct] using congrArg Complex.ofReal (congrFun e3Impl i)
theorem specMapIdentity_14 : specMap (RingHom.id Algebraic) = 𝟙 _ := by simp [specMap]
theorem fIdentity_14 {X : CategoryTheory.Over (Spec (.of Algebraic))} (h1 : LocallyOfFiniteType X.hom) (h2 : AlgebraicGeometry.IsReduced X.left) (f f' : X ⟶ (geometricGrp B).X)
    (h : ∀ P : CategoryTheory.Over.mk (specMap (RingHom.id Algebraic)) ⟶ X, P ≫ f = P ≫ f') : f = f' := by
  have := B.proper
  have : IsSeparated (geometricGrp B).X.hom := (inferInstance : IsSeparated (pullback.snd B.X.hom (specMap (algebraMap K Algebraic))))
  exact CategoryTheory.Over.OverMorphism.ext (AllData.R1Impl.fEqG_24 X.hom (geometricGrp B).X.hom ((CategoryTheory.Over.w f).trans (CategoryTheory.Over.w f').symm) fun s hs =>
    congrArg (fun z : CategoryTheory.Over.mk (specMap (RingHom.id Algebraic)) ⟶ (geometricGrp B).X => z.left) (h (CategoryTheory.Over.homMk s (hs.trans specMapIdentity_14.symm))))
theorem locallyOfFiniteTypePullback {X S : Scheme.{0}} {k : Type} [Field k] (f : X ⟶ S) (s : Spec (.of k) ⟶ S) (h1 : IsProper f) (h2 : GeometricallyIntegral f) :
    (LocallyOfFiniteType (pullback.snd f s) ∧ AlgebraicGeometry.IsReduced (pullback f s)) ∧
      LocallyOfFiniteType (pullback.fst (pullback.snd f s) (pullback.snd f s) ≫ pullback.snd f s) ∧
        AlgebraicGeometry.IsReduced (pullback (pullback.snd f s) (pullback.snd f s)) := by
  have : AlgebraicGeometry.IsIntegral (pullback f s) := GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)
  have : IsLocallyNoetherian (pullback f s) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f s)
  have : AlgebraicGeometry.IsIntegral (pullback (pullback.snd f s) (pullback.snd f s)) := inferInstance
  exact ⟨⟨inferInstance, inferInstance⟩, inferInstance, inferInstance⟩
theorem polynomialIdentity (A : AbelianVariety K) : (LocallyOfFiniteType (geometricGrp A).X.hom ∧ AlgebraicGeometry.IsReduced (geometricGrp A).X.left) ∧
    LocallyOfFiniteType ((geometricGrp A).X ⊗ (geometricGrp A).X).hom ∧ AlgebraicGeometry.IsReduced ((geometricGrp A).X ⊗ (geometricGrp A).X).left :=
  locallyOfFiniteTypePullback A.X.hom (specMap (algebraMap K Algebraic)) A.proper A.integral
section
variable (u : GeometricPoint A ≃* MvPolynomialAevalCondition (RingHom.id _) (geometricGrp A))
noncomputable def inrGtEqMatrix (P : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl A)) : MvPolynomialAevalCondition (RingHom.id _) (geometricGrp A) := u P.hom
theorem inrGtIdentity (P Q : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl A)) : inrGtEqMatrix u (P + Q) = inrGtEqMatrix u P * inrGtEqMatrix u Q := _root_.map_mul u P.hom Q.hom
theorem powIdentity_1030 (n : ℕ) (P : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl A)) : inrGtEqMatrix u (n • P) = inrGtEqMatrix u P ^ n := _root_.map_pow u P.hom n
theorem oneIdentity_58 : inrGtEqMatrix u 0 = 1 := _root_.map_one u
theorem bijectiveInProof_29 : Function.Bijective (inrGtEqMatrix u) := u.bijective
theorem pullbackIdentity_3 (P : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl A)) : (inrGtEqMatrix u P).left ≫ pullback.snd A.X.hom (specMap (algebraMap K Algebraic)) = 𝟙 _ :=
  (CategoryTheory.Over.w (inrGtEqMatrix u P)).trans specMapIdentity_14
end
variable {u : GeometricPoint A ≃* MvPolynomialAevalCondition (RingHom.id _) (geometricGrp A)} {u' : GeometricPoint B ≃* MvPolynomialAevalCondition (RingHom.id _) (geometricGrp B)} (hu : LimitsPullbackCondition u) (hu' : LimitsPullbackCondition u')
include hu hu'
theorem xIdentity_2 (h : AllDataCondition φ) : ∃ f : geometricGrp A ⟶ geometricGrp B, ∀ P, inrGtEqMatrix u P ≫ f.hom.hom = inrGtEqMatrix u' (φ P) := by
  obtain ⟨m, h1, h2⟩ := h
  obtain ⟨f, hf⟩ : ∃ f : (geometricGrp A).X ⟶ (geometricGrp B).X, f.left ≫ pullback.fst B.X.hom (specMap (algebraMap K Algebraic)) = m :=
    ⟨CategoryTheory.Over.homMk (pullback.lift m (pullback.snd _ _) h1) (pullback.lift_snd _ _ _), pullback.lift_fst _ _ _⟩
  subst hf
  have k : ∀ P, inrGtEqMatrix u P ≫ f = inrGtEqMatrix u' (φ P) := fun P => CategoryTheory.Over.OverMorphism.ext (pullback.hom_ext
    ((Category.assoc _ _ _).trans ((h2 P (inrGtEqMatrix u P).left (hu P.hom) (pullbackIdentity_3 u P)).symm.trans (hu' (φ P).hom).symm))
    ((CategoryTheory.Over.w (inrGtEqMatrix u P ≫ f)).trans (CategoryTheory.Over.w (inrGtEqMatrix u' (φ P))).symm))
  obtain ⟨f', rfl⟩ := optionEquivLeftEqZero (CategoryTheory.Over.mk (specMap (RingHom.id Algebraic))) f
    (fIdentity_14 (inferInstance : LocallyOfFiniteType (𝟙 (Spec (.of Algebraic)))) (inferInstance : AlgebraicGeometry.IsReduced (Spec (.of Algebraic))))
    (fIdentity_14 (polynomialIdentity A).2.1 (polynomialIdentity A).2.2) fun P Q => by
      obtain ⟨P, rfl⟩ := (bijectiveInProof_29 u).2 P
      obtain ⟨Q, rfl⟩ := (bijectiveInProof_29 u).2 Q
      rw [← inrGtIdentity, k, k, k, _root_.map_add, inrGtIdentity]
  exact ⟨f', k⟩
theorem vanishingIdealIff (f : geometricGrp A ⟶ geometricGrp B) : ∃ φ : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl A) →+ GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl B), AllDataCondition φ ∧ ∀ P, inrGtEqMatrix u P ≫ f.hom.hom = inrGtEqMatrix u' (φ P) := by
  choose ψ k using fun P => (bijectiveInProof_29 u').2 (inrGtEqMatrix u P ≫ f.hom.hom)
  refine ⟨AddMonoidHom.mk' ψ fun P Q => (bijectiveInProof_29 u').1 (by rw [inrGtIdentity, k, k, k, inrGtIdentity, houseBound_3]),
    ⟨f.hom.hom.left ≫ pullback.fst B.X.hom (specMap (algebraMap K Algebraic)), ?_, fun P s s1 s2 => ?_⟩, fun P => (k P).symm⟩
  · have w : f.hom.hom.left ≫ pullback.snd B.X.hom (specMap (algebraMap K Algebraic)) =
        pullback.snd A.X.hom (specMap (algebraMap K Algebraic)) := CategoryTheory.Over.w f.hom.hom
    exact (Category.assoc _ _ _).trans ((whisker_eq _ pullback.condition).trans ((Category.assoc _ _ _).symm.trans (eq_whisker w _)))
  · obtain rfl : s = (inrGtEqMatrix u P).left := pullback.hom_ext (s1.trans (hu (GaloisIsCommMonObjOfIsProperOfTheory.Pt.hom (A := avImpl A) P)).symm) (s2.trans (pullbackIdentity_3 u P).symm)
    exact (hu' (ψ P).hom).symm.trans ((eq_whisker (congrArg (fun z : MvPolynomialAevalCondition (RingHom.id _) (geometricGrp B) => z.left) (k P)) _).trans
      (Category.assoc _ _ _))
end TorsionPoints.P.MonoidalCategoryCompMulTheory

open CategoryTheory MonObj Matrix Multiplicative TorsionPoints.P.MonoidalCategoryCompMulTheory in
theorem TorsionPoints.P.torsionPoints_22 (lin : TorsionPoints.CardCondition_2) : TorsionPoints.ElimInrFrameCondition_4 := by
  rintro K _ A B e g g' Φ Φ' u u' ⟨F, j, -, t⟩ ⟨F', j', -, t'⟩ hu hu'
  obtain ⟨l1, l2Impl⟩ := lin K A B e g g' F F'
  have valuationBound : ∀ {f : geometricGrp A ⟶ geometricGrp B} {φ : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl A) →+ GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl B)} {a}, (∀ P, inrGtEqMatrix u P ≫ f.hom.hom = inrGtEqMatrix u' (φ P)) →
      subringInProof_28 F F' φ a → PrimrecConstCondition (Φ.up u) (Φ'.up u') f a := fun {f φ a} h r n p => by
    obtain ⟨m, rfl⟩ := (ZMod.intCast_surjective (n := n)).comp_left p
    have : adjoinEqA (ZMod n) a *ᵥ (fun i => (m i : ZMod n)) = fun i => ((a *ᵥ m) i : ZMod n) := funext fun i => by simp [mulVec, dotProduct]
    show u (Φ.t n (ofAdd fun i => (m i : ZMod n))) ≫ f.hom.hom = u' (Φ'.t n (ofAdd (adjoinEqA (ZMod n) a *ᵥ fun i => (m i : ZMod n))))
    rw [this, t, t', ← tor r]
    exact h _
  refine ⟨fun f => ?_, fun a m => ?_, fun f f' a h h' => ?_, fun f f' => ?_⟩
  · obtain ⟨φ, p, h⟩ := vanishingIdealIff hu hu' f
    obtain ⟨a, c, r⟩ := l2Impl φ p
    refine ⟨a, ⟨by rw [j, j']; exact c, fun s m => by
      rw [Subgroup.mem_bot.1 m, _root_.map_one, _root_.map_one, Matrix.mul_one, Matrix.one_mul]⟩, valuationBound h r, fun n i P z => ?_⟩
    obtain ⟨P, rfl⟩ := (bijectiveInProof_29 u).2 P
    rw [← powIdentity_1030, cardEqLinearMap r i ((bijectiveInProof_29 u').1 (((h P).symm.trans z).trans (oneIdentity_58 u').symm)), oneIdentity_58]
  · obtain ⟨φ, p, r⟩ := l1 a (by rw [← j, ← j']; exact m.1)
    obtain ⟨f, h⟩ := xIdentity_2 hu hu' p
    exact ⟨f, valuationBound h r⟩
  · obtain ⟨φ, p, k⟩ := vanishingIdealIff hu hu' f
    obtain ⟨φ', p', k'⟩ := vanishingIdealIff hu hu' f'
    have q : ∀ P : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl A), IsOfFinAddOrder P → φ P = φ' P := fun P o => by
      obtain ⟨n, n0, z⟩ := o.exists_nsmul_eq_zero
      obtain ⟨x, hx⟩ := ((Φ.mulEqIsOfFinOrder ⟨n, n0⟩).2 P.hom).2 z
      have : u (Φ.t ⟨n, n0⟩ x) ≫ f.hom.hom = u (Φ.t ⟨n, n0⟩ x) ≫ f'.hom.hom := (h ⟨n, n0⟩ x.toAdd).trans (h' ⟨n, n0⟩ x.toAdd).symm
      rw [hx] at this
      exact (bijectiveInProof_29 u').1 ((k P).symm.trans (this.trans (k' P)))
    obtain rfl : φ = φ' := ExplicitAbelianVarieties.addNegEqZeroIsAlgebraicEq p p' q
    refine fIdentity (fIdentity_14 (polynomialIdentity A).1.1 (polynomialIdentity A).1.2 _ _ fun P => ?_)
    obtain ⟨P, rfl⟩ := (bijectiveInProof_29 u).2 P
    exact (k P).trans (k' P).symm
  · obtain ⟨φ, p, k⟩ := vanishingIdealIff hu hu' f
    obtain ⟨φ', p', k'⟩ := vanishingIdealIff hu hu' f'
    obtain ⟨f'', h⟩ := xIdentity_2 hu hu' (φ := φ + φ') (AllData.CommuteSubmoduleCompletionData.add p p')
    refine ⟨f'', fIdentity_14 (polynomialIdentity A).1.1 (polynomialIdentity A).1.2 _ _ fun P => ?_⟩
    obtain ⟨P, rfl⟩ := (bijectiveInProof_29 u).2 P
    rw [MonObj.comp_mul, h, k, k', AddMonoidHom.add_apply, inrGtIdentity]
