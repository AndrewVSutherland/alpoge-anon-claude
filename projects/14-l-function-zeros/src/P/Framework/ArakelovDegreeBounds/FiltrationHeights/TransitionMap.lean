module

public import P.Framework.SubmoduleSystems.FiniteMassSystems.FiniteMassSubmoduleSystemLaxHom
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace AppSubTheory
open SubmoduleSystem SubmoduleSystem.Sub
variable {R : Type} [CommRing R] {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

open Classical in
def supportLeCard (μ : Type) (t : Matrix κ ι R) : Matrix (κ × μ) (ι × μ) R :=
  Matrix.kroneckerMap (· * ·) t (1 : Matrix μ μ R)

omit [Fintype κ] in
theorem arithmeticActionIdentity_65 {W : Type u} [AddCommGroup W] [Module R W] {μ : Type} [Fintype μ]
    (t : Matrix κ ι R) (x : ι × μ → W) (k : κ) (m : μ) :
    arithmeticAction W (supportLeCard μ t) x (k, m) = arithmeticAction W t (fun i => x (i, m)) k := by
  classical
  simp [arithmeticActionEqSum, supportLeCard, Matrix.one_apply, Fintype.sum_prod_type, ite_smul]

section FamElimInrDepNilData
variable {M N : SubmoduleSystem.{u} R}
def detEqFromCols (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) :=
  (Sub.pi Y).comap (selImpl R fun p : ι × J => (p.1, (), p.2))

theorem iffIffSubSub {Y : J → M.Sub ι} {x} :
    x ∈ (detEqFromCols Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 :=
  Sub.comapSubmoduleIff_2.trans Sub.submoduleSystemIff

private theorem subIdentity_151 (Y : J → M.Sub ι) :
    detEqFromCols Y = (Sub.pi Y).map (selImpl R fun q : ι × Unit × J => (q.1, q.2.2)) := by
  classical
  exact (Sub.comapSubmoduleIdentity ((selIdentity _ _).trans oneIdentity_6) ((selIdentity _ _).trans oneIdentity_6) _).symm

theorem monotoneSubLe {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : detEqFromCols Y ≤ detEqFromCols Z :=
  Sub.monotoneSetoid _ (Sub.subBound_5 h)

theorem subGt_2 (Y Z : J → M.Sub ι) : detEqFromCols (fun j => Y j ⊓ Z j) = detEqFromCols Y ⊓ detEqFromCols Z := by
  simp only [detEqFromCols, Sub.subIdentity_8, Sub.comapSubmoduleIdentity_3]

theorem leAntisymmSupLeGt (Y Z : J → M.Sub ι) : detEqFromCols (fun j => Y j ⊔ Z j) = detEqFromCols Y ⊔ detEqFromCols Z := by
  simp only [subIdentity_151, Sub.subIdentity_10, Sub.subDirectSumSubmodules]

theorem subIdentity_29 (U : J → M.Sub Unit) : (Sub.pi U).mvPolynomialIffEval ι = detEqFromCols fun j => (U j).pow ι := by
  ext x
  simp only [Sub.subIff_7, Sub.submoduleSystemIff, iffIffSubSub, Sub.aevalMemSubmodule_3]
  exact forall_comm

theorem comapSubmoduleIdentity_29 (t : Matrix κ ι R) (Y : J → M.Sub κ) : detEqFromCols (fun j => (Y j).comap t) =
    (detEqFromCols Y).comap (supportLeCard (Unit × J) t) := by
  ext x
  simp only [iffIffSubSub, Sub.submoduleSystemIffArithmeticAction, arithmeticActionIdentity_65]

theorem subGt_5 (t : Matrix κ ι R) (Y : J → M.Sub ι) : detEqFromCols (fun j => (Y j).map t) =
    (detEqFromCols Y).map (supportLeCard (Unit × J) t) := by
  ext y
  simp only [iffIffSubSub, Sub.specIffTop]
  refine ⟨fun hy => ?_, ?_⟩
  · choose x hx hxy using hy
    exact ⟨fun q => x q.2.2 q.1, hx,
      funext fun ⟨k, _, j⟩ => (arithmeticActionIdentity_65 t _ k _).trans (congrFun (hxy j) k)⟩
  · rintro ⟨x, hx, rfl⟩ j
    exact ⟨_, hx j, funext fun k => (arithmeticActionIdentity_65 t x k ((), j)).symm⟩

theorem appIdentity_21 (φ : M.Hom N) (Y : J → M.Sub ι) :
    φ.app _ (detEqFromCols Y) = detEqFromCols fun j => φ.app ι (Y j) := by
  simp only [detEqFromCols, φ.app_comap, Hom.appEqSub]

def transitionMapImpl (X : M.Sub (ι × Unit)) : M.Sub ι := X.comap (selImpl R Prod.fst)

theorem transitionMapIff {X : M.Sub (ι × Unit)} {x} :
    x ∈ (transitionMapImpl X).1 ↔ (fun p : ι × Unit => x p.1) ∈ X.1 := Sub.comapSubmoduleIff_2

private theorem transitionMapEqSel (X : M.Sub (ι × Unit)) :
    transitionMapImpl X = X.map (selImpl R fun i : ι => (i, ())) := by
  classical
  exact (Sub.comapSubmoduleIdentity ((selIdentity _ _).trans oneIdentity_6) ((selIdentity _ _).trans oneIdentity_6) _).symm

theorem transitionMapBound {X Y : M.Sub (ι × Unit)} (h : X ≤ Y) : transitionMapImpl X ≤ transitionMapImpl Y := Sub.monotoneSetoid _ h

theorem transitionMapIdentity_2 (X Y : M.Sub (ι × Unit)) : transitionMapImpl (X ⊓ Y) = transitionMapImpl X ⊓ transitionMapImpl Y := Sub.comapSubmoduleIdentity_3 _ _ _

theorem transitionMapIdentity_3 (X Y : M.Sub (ι × Unit)) : transitionMapImpl (X ⊔ Y) = transitionMapImpl X ⊔ transitionMapImpl Y := by
  simp only [transitionMapEqSel, Sub.subDirectSumSubmodules]

theorem transitionMapIdentity_5 (U : M.Sub Unit) : transitionMapImpl (U.mvPolynomialIffEval ι) = U.pow ι := by
  ext x
  simp only [transitionMapIff, Sub.subIff_7, Sub.aevalMemSubmodule_3]

theorem transitionMapEqS (S : M.Sub ι) : transitionMapImpl (S.comap (selImpl R fun i => (i, ()))) = S := by
  ext
  exact transitionMapIff.trans Sub.comapSubmoduleIff_2

private theorem arithmeticActionIdentity_183 {W : Type u} [AddCommGroup W] [Module R W] (t : Matrix κ ι R)
    (x : ι → W) : arithmeticAction W (supportLeCard Unit t) (fun p : ι × Unit => x p.1) = fun p => arithmeticAction W t x p.1 :=
  funext fun p => arithmeticActionIdentity_65 t _ p.1 p.2

theorem transitionMapIdentity_4 (t : Matrix κ ι R) (X : M.Sub (κ × Unit)) :
    transitionMapImpl (X.comap (supportLeCard Unit t)) = (transitionMapImpl X).comap t := by
  ext x
  simp only [transitionMapIff, Sub.submoduleSystemIffArithmeticAction, arithmeticActionIdentity_183]

theorem transitionMapIdentity (t : Matrix κ ι R) (X : M.Sub (ι × Unit)) :
    transitionMapImpl (X.map (supportLeCard Unit t)) = (transitionMapImpl X).map t := by
  ext y
  simp only [transitionMapIff, Sub.specIffTop]
  refine ⟨fun ⟨x, hx, hxy⟩ => ?_, ?_⟩
  · exact ⟨fun i => x (i, ()), hx,
      funext fun k => (arithmeticActionIdentity_65 t x k ()).symm.trans (congrFun hxy (k, ()))⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, arithmeticActionIdentity_183 t z⟩
end FamElimInrDepNilData

section absSubNonpos
open FiniteMassSubmoduleSystem
variable {M : FiniteMassSubmoduleSystem.{u} R}

theorem equivRefl_6 (Y : J → M.Sub ι) : rank (M := M) (detEqFromCols Y) = ∑ j, rank (Y j) :=
  (comapSubmoduleSel (M := M) ((Equiv.refl ι).prodCongr (Equiv.punitProd J)).symm _).trans (submoduleSystemEqSum Y)

theorem tendstoBound_4 (X : M.Sub (ι × Unit)) : rank (M := M) (transitionMapImpl X) = rank X :=
  comapSubmoduleSel (M := M) (Equiv.prodPUnit ι) X

variable {A B : M.Sub κ} {hBA : B ≤ A} {h : M.rel A B ≠ ∞}
theorem liftBound_5 (S : (M.toCompleteMeasuredSubmoduleSystem.sNeMass A B hBA h).Sub ι) : B.mvPolynomialIffEval ι ≤ CompleteMeasuredSubmoduleSystem.lift S :=
  CompleteMeasuredSubmoduleSystem.liftEqSucc.ge.trans (CompleteMeasuredSubmoduleSystem.liftIff.2 bot_le)

theorem liftBound_4 (S : (M.toCompleteMeasuredSubmoduleSystem.sNeMass A B hBA h).Sub ι) : CompleteMeasuredSubmoduleSystem.lift S ≤ A.mvPolynomialIffEval ι :=
  (CompleteMeasuredSubmoduleSystem.liftIff.2 le_top).trans CompleteMeasuredSubmoduleSystem.liftEqCastSucc.le

theorem liftIdentity (t : Matrix J ι R) (S : (M.toCompleteMeasuredSubmoduleSystem.sNeMass A B hBA h).Sub ι) :
    CompleteMeasuredSubmoduleSystem.lift (S.map t : (M.toCompleteMeasuredSubmoduleSystem.sNeMass A B hBA h).Sub J) =
      (CompleteMeasuredSubmoduleSystem.lift S).map (supportLeCard κ t) ⊔ B.mvPolynomialIffEval J :=
  CompleteMeasuredSubmoduleSystem.liftIdentity t S

theorem liftIdentity_6 (t : Matrix J ι R) (S : (M.toCompleteMeasuredSubmoduleSystem.sNeMass A B hBA h).Sub J) :
    CompleteMeasuredSubmoduleSystem.lift (S.comap t : (M.toCompleteMeasuredSubmoduleSystem.sNeMass A B hBA h).Sub ι) =
      (CompleteMeasuredSubmoduleSystem.lift S).comap (supportLeCard κ t) ⊓ A.mvPolynomialIffEval ι :=
  CompleteMeasuredSubmoduleSystem.liftIdentity_6 t S

theorem liftRelIdentityEq (S : (M.toCompleteMeasuredSubmoduleSystem.sNeMass A B hBA h).Sub ι) :
    rank S = rank (M := M) (CompleteMeasuredSubmoduleSystem.lift S) - rank (M := M) (B.mvPolynomialIffEval ι) := by
  rw [CompleteMeasuredSubmoduleSystem.relIdentity_19, relEqSub (liftBound_5 S)]
end absSubNonpos
end AppSubTheory

end ArithmeticProofFramework
