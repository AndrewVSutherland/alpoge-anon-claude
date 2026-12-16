import P.EffectiveAbelianVarieties.UniformTorsionBounds.ContainsSpecialLinearCondition
import P.EffectiveAbelianVarieties.UniformTorsionBounds.PNeNatDegree

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.NotInjectiveUncountableCountableTheory
open Matrix ExplicitAbelianVarieties CategoryTheory AlgebraicGeometry

theorem fieldIdentity {K : GaloisIsCommMonObjOfIsProperOfTheory.snocLast} {A : GaloisIsCommMonObjOfIsProperOfTheory.OverSpecGrpGaloisData K} {e : GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers →+* ℂ} (F : AlgebraicNumbersChartOpensComplex A e (GaloisIsCommMonObjOfIsProperOfTheory.dim A))
    {U : A.X.left.Opens} {t : Fin (GaloisIsCommMonObjOfIsProperOfTheory.dim A) → Γ(A.X.left, U)}
    {u : (Fin (GaloisIsCommMonObjOfIsProperOfTheory.dim A) → ℂ) →+ GaloisIsCommMonObjOfIsProperOfTheory.Pt A (e.comp (algebraMap K _))} (x : GaloisIsCommMonObjOfIsProperOfTheory.OpensSurjSurjectiveData t u) :
    ∃ P, IsPeriodBasis u.ker P F.complex ∧ ∀ z, u (P *ᵥ z) = F.exp (F.period *ᵥ z) := by
  have a : AllData.OpensSurjSurjectiveData (X := ThetaConstants.repEqZero.comapIffValuation A) t u := ⟨x.1, x.2, x.3, x.4⟩
  have b : AllData.OpensSurjSurjectiveData (X := ThetaConstants.repEqZero.comapIffValuation A) F.parameter F.exp := ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩
  obtain ⟨T, h⟩ := matrixMatrix_6 (A := ThetaConstants.repEqZero.comapIffValuation A) (e := e) a b
  obtain ⟨T', h'⟩ := matrixMatrix_6 (A := ThetaConstants.repEqZero.comapIffValuation A) (e := e) b a
  exact ⟨_, linearIndependentMemSubmodule u F.exp h h' ⟨F.periodComplex.2, F.kernel, F.periodComplex.1⟩, fun z =>
    (congrArg u (mulVec_mulVec _ _ _).symm).trans (h' _).symm⟩

theorem castGtNeSec {K : GaloisIsCommMonObjOfIsProperOfTheory.snocLast} {A : GaloisIsCommMonObjOfIsProperOfTheory.OverSpecGrpGaloisData K} {e : GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers →+* ℂ} {g : ℕ} (F : AlgebraicNumbersChartOpensComplex A e g)
    (s : GaloisIsCommMonObjOfIsProperOfTheory.DualCondition K) (τ : ℂ →+* ℂ) (h : ∀ x, e (s.1 x) = τ (e x)) (n : ℕ+) (m q : ComplexCarrier g → ℤ)
    (k : (F.exp (F.period *ᵥ fun i => q i / (n : ℕ))).xIdentity_2 =
      GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl τ ≫ (F.exp (F.period *ᵥ fun i => m i / (n : ℕ))).xIdentity_2) :
    (F.law s).map (· n) *ᵥ (fun i => (m i : ZMod n)) = fun i => (q i : ZMod n) := by
  have c : ∀ m : ComplexCarrier g → ℤ, F.exp (F.period *ᵥ fun i => m i / (n : ℕ)) =
      GaloisIsCommMonObjOfIsProperOfTheory.Pt.map A e rfl (F.torsion fun i => m i / n) := fun m => by
    rw [F.map_torsion]
    congr 2
    funext i
    simp
  have inj : Function.Injective (GaloisIsCommMonObjOfIsProperOfTheory.Pt.map A (i := algebraMap K GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers) e rfl) :=
    AllData.injectiveInProof_3 (ThetaConstants.repEqZero.comapIffValuation A) e rfl
  refine (F.complexCarrier s n m q).1 (inj (GaloisIsCommMonObjOfIsProperOfTheory.Pt.ext ?_))
  rw [c, c] at k
  refine Eq.trans ?_ k.symm
  generalize F.torsion _ = P
  have o : e.comp (s.1 : GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers →+* GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers) = τ.comp e := RingHom.ext h
  show GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl e ≫ GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl (s.1 : GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers →+* GaloisIsCommMonObjOfIsProperOfTheory.AlgebraicNumbers) ≫ P.xIdentity_2 =
    GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl τ ≫ GaloisIsCommMonObjOfIsProperOfTheory.specMapImpl e ≫ P.xIdentity_2
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, o]

end TorsionPoints.P.NotInjectiveUncountableCountableTheory

open TorsionPoints.P.NotInjectiveUncountableCountableTheory Matrix in
theorem TorsionPoints.P.torsionPoints_19 (res : TorsionPoints.MvPolynomialExpCondition) : TorsionPoints.ElimInrFrameCondition := by
  rintro K _ A _ e g Φ χ E u ⟨F, hj, hl, -⟩ cyc inv ⟨U, t, h1, h2, h3, h4⟩
  have d := F.dim_eq
  subst d
  obtain ⟨P, b, p⟩ := fieldIdentity F (U := U) (t := t) (u := u) ⟨h1, h2, h3, h4⟩
  refine ⟨P, by rw [hj]; exact b, fun τ fix n n0 m q k => ?_⟩
  obtain ⟨r, hr⟩ := res K e (K.map e.toRatAlgHom) fun x => ⟨x, x.2, rfl⟩
  have mem : τ ∈ TorsionPoints.subgroupRingAut (K.map e.toRatAlgHom) := (mem_fixingSubgroup_iff _).2 (by
    rintro _ ⟨x, hx, rfl⟩
    exact fix ⟨x, hx⟩)
  lift n to ℕ+ using Nat.pos_of_ne_zero n0
  refine pNeNatDegree e (r ⟨τ, mem⟩) τ (hr ⟨τ, mem⟩) n _ (cyc _ n) (evalEqZero (inv.2.2 (r ⟨τ, mem⟩)) n fun l => ?_)
  have := castGtNeSec F (TorsionPoints.overSpec (r ⟨τ, mem⟩)) τ (hr ⟨τ, mem⟩) n (m l) (q l) (by
    rw [← p, ← p]
    exact k l)
  rw [← hl] at this
  exact this
