import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.AckCondition
import P.EffectiveAbelianVarieties.SectionEvaluation.ToMulAdditive
import P.EffectiveAbelianVarieties.SectionEvaluation.ArithmeticAction
import P.EffectiveAbelianVarieties.ComplexUniformization.Chart
import P.EffectiveAbelianVarieties.ComplexUniformization.AddBound
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P.elimInr
open CategoryTheory AlgebraicGeometry AlgebraicNumberSetting ChartsAndUniformization Additive
open Arithmetic.AbelianHeights (AbelianVariety)
open Arithmetic.AbelianHeights.AbelianVariety (sectionValue)
theorem mvPolynomialInProof_9 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : sectionValue P U s = AllData.ev P U s := rfl
variable {K : Ground} {A : AbelianVariety K} {ι G : Type} (c : OverSpecOpensData A.toOver ι)
theorem comapIdentity_2 {R : Type} [Field R] {P : Spec (.of R) ⟶ A.toOver.left} {j : ι} (h : ⊤ ≤ P ⁻¹ᵁ c.U j) : c.IsHomogeneousCoordsOf P fun i => AllData.ev P (c.U j) (c.t j i) :=
  have o : AllData.ev P (c.U j) (c.t j j) = 1 := by rw [c.one, ← mvPolynomialInProof_9, DerivationIsTranscendenceBasisDual.sectionValueIdentity_10 P h, map_one]
  ⟨j, h, (congrArg IsUnit o).mpr isUnit_one, fun i => ((congrArg (· * AllData.ev P (c.U j) (c.t j i)) o).trans (one_mul _)).symm⟩
def supIdentity {m : ℕ} (σ : Fin m ≃ ι) : Embedding A m where
  U j := c.U (σ j)
  s j i := c.t (σ j) (σ i)
  cover := (σ.iSup_comp (g := c.U)).trans c.cover
  self _ := c.one _
  inf _ _ := c.inf _ _
  mul R _ _ P i j k h h' := c.mul R (toMul P).left (σ i) (σ j) (σ k) h h'
  inj R _ e P P' j h h' q := by
    have w : (fun i => AllData.ev (toMul P).left (c.U (σ j)) (c.t (σ j) i)) = fun i => AllData.ev (toMul P').left (c.U (σ j)) (c.t (σ j) i) := funext (σ.surjective.forall.2 q)
    exact OverSpecOpensData.IsHomogeneousCoordsOf.ext (c := c) (e := e) (P := toMul P) (Q := toMul P') (comapIdentity_2 c h) ((congrArg (c.IsHomogeneousCoordsOf (toMul P').left) w).mpr (comapIdentity_2 c h'))
variable [AddCommGroup G] {x : G → ι → Q} (θ : MatrixMvPolynomialMatrixZeroLocus A ≃+ G) (co : ∀ P : MatrixMvPolynomialMatrixZeroLocus A, c.IsHomogeneousCoordsOf P.xIdentity_2 (x (θ P)))
include co
theorem evalIffAeval {m : ℕ} (σ : Fin m ≃ ι) (y : MatrixMvPolynomialMatrixZeroLocus A → Fin m → Q) (hy : DerivationIsTranscendenceBasisDual (supIdentity c σ) y) (P : MatrixMvPolynomialMatrixZeroLocus A) : IdealIndRenameBindData (y P) (x (θ P) ∘ σ) := by
  obtain ⟨j, m, e⟩ := hy P
  have ch := OverSpecOpensData.IsHomogeneousCoordsOf.chartImpl (c := c) (co P) (σ j)
  have u := ch.1.1 m
  exact ⟨(x (θ P) (σ j))⁻¹, inv_ne_zero u.ne_zero, e.trans (funext fun i => (eq_inv_mul_iff_mul_eq₀ u.ne_zero).2 (ch.2 u (σ i)).symm)⟩
theorem totalDegreeEqAeval (a : G) (h : subringMvPolynomial_3 K (x a)) : ∃ P, θ (up A P) = a := by
  obtain ⟨y, isIntegralZMod, r, tendstoGtAtTop, e⟩ := h
  have h := co (θ.symm a)
  rw [θ.apply_symm_apply] at h
  have h' := (OverSpecOpensData.IsHomogeneousCoordsOf.smul (c := c) (y := y) h).2 ⟨(Units.mk0 r tendstoGtAtTop)⁻¹, eq_inv_smul_iff.2 e.symm⟩
  obtain ⟨P, -, w⟩ := OverSpecOpensData.IsHomogeneousCoordsOf.sizeBound (c := c) (RingHom.id K) (algebraMap K Q) (P := (θ.symm a).hom) (x := fun i => ⟨y i, isIntegralZMod i⟩) h'
  exact ⟨ofMul P, θ.eq_symm_apply.1 (AllData.Pt.ext w)⟩
theorem den [Fintype ι] (S : Set (RationalPointInProof A)) (hS : ∀ b, b ∈ isAlgClosedIsLocalRing x (θ '' (up A '' S))) (O : A.toOver.left.Opens) (n : Nonempty O) : ∃ P ∈ S, SubalgebraCondition P O := by
  obtain ⟨z, matrixMembership_4⟩ := n
  obtain ⟨j, mulMemAdjoin⟩ := TopologicalSpace.Opens.mem_iSup.1 (c.cover.ge trivial : z ∈ ⨆ j, c.U j)
  obtain ⟨s, le, logDetEqMax⟩ := (c.existsDifferentiableOnMetric j).exists_basicOpen_le (V := O) ⟨z, matrixMembership_4⟩ mulMemAdjoin
  obtain ⟨_, ⟨P₀, rfl⟩, sub⟩ := lNeCard (algebraMap K Q) A.toOver Set.univ _ isClosed_univ (A.toOver.left.basicOpen s).2 ⟨z, trivial, logDetEqMax⟩
  obtain ⟨p, hp⟩ := c.gen j s
  obtain ⟨e, q, hq⟩ := natDegreeIdentity (MvPolynomial.map (algebraMap K Q) p) j
  have key : ∀ P : MatrixMvPolynomialMatrixZeroLocus A, q ⬝ᵥ optionEquivLeftEqZero e (x (θ P)) ≠ 0 ↔ ⊤ ≤ P.xIdentity_2 ⁻¹ᵁ A.toOver.left.basicOpen s := fun P => by
    have ch := OverSpecOpensData.IsHomogeneousCoordsOf.chartImpl (c := c) (co P) j
    have w : ⊤ ≤ P.xIdentity_2 ⁻¹ᵁ c.U j → (q ⬝ᵥ optionEquivLeftEqZero e (x (θ P)) ≠ 0 ↔ ⊤ ≤ P.xIdentity_2 ⁻¹ᵁ A.toOver.left.basicOpen s) := fun m =>
      ((hq _).2 _ (ch.1.1 m).ne_zero (ch.2 (ch.1.1 m))).trans ((Eq.congr_left ((MvPolynomial.eval_map _ _ p).trans (hp Q _ P.hom m).symm)).not.trans
        (isUnit_iff_ne_zero.symm.trans (IsIntegralHomIsFiniteIffLocallyOfTheory.valuationIffCoeff m s).symm))
    exact ⟨fun n => (w (ch.1.2 ((hq _).1 n).isUnit)).1 n, fun n => (w (DerivationIsTranscendenceBasisDual.mono P.xIdentity_2 (A.toOver.left.basicOpen_le s) n)).2 n⟩
  by_contra h
  refine (key (ofMul P₀)).2 (fun y _ => (sub ⟨y, rfl⟩).2) (hS _ e q ?_)
  rintro _ ⟨_, ⟨P, m, rfl⟩, rfl⟩
  by_contra n
  exact h ⟨P, m, (DerivationIsTranscendenceBasisDual.subalgebraCondition P O).1 (DerivationIsTranscendenceBasisDual.mono (up A P).xIdentity_2 le ((key _).1 n))⟩
end CanonicalHeights.P.elimInr

open CanonicalHeights.P.elimInr in
theorem CanonicalHeights.P.existsArithmeticAbelianHeights : CanonicalHeights.NumberFieldSubalgebraCondition_5 := by
  intro k _ ι G _ _ x L isUnitComap iL inj proveClosedDistanceConstraints vanishingIdealEqIdeal ex
  obtain ⟨_, smImpl⟩ := arithmeticActionImpl (L := L) isUnitComap.ne isUnitComap.add (AlgebraicNumberSetting.DualCondition k) (fun g m p w => m _ (iL p w)) inj fun g m a => ex (.ofRingEquiv (f := g) fun z => m z z.2) a
  obtain ⟨⟨X, g, p, i⟩, c, θ, -, co, -⟩ := ChartsAndUniformization.MulActionAlgebraicNumbersInjAddData.addBound_34 (k := k) (x := x) ⟨⟨0⟩, isUnitComap.ne, fun a b r e => inj a b ⟨r, fun z => isUnitComap.ne a (by rw [e, z, zero_smul]), e⟩, smImpl,
    fun y n h => (proveClosedDistanceConstraints y n h).imp fun a u => u.imp fun _ v => v.2, vanishingIdealEqIdeal⟩ (bGt (L := L) isUnitComap.ne isUnitComap.add)
  let A : Arithmetic.AbelianHeights.AbelianVariety k := ⟨X, g, p, i⟩
  exact ⟨A, supIdentity (A := A) c (Fintype.equivFin ι).symm, θ, (Fintype.equivFin ι).symm, evalIffAeval (A := A) c θ co _, totalDegreeEqAeval (A := A) c θ co, den (A := A) c θ co⟩
