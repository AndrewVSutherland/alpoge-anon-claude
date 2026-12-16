module

public import P.Framework.PointHyperplaneModels.ModelAxioms.IsPointHyperplaneModel
public import P.Framework.PointHyperplaneModels.SL2Representations.HLMonoFibreGt
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule
public import P.Framework.PointHyperplaneModels.SL2Representations.AppGtGt
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OnePointStep
import P.Framework.PointHyperplaneModels.SpectralRepresentations.PowLeCard
import P.Framework.PointHyperplaneModels.SpectralRepresentations.FinrankBoundEqSetoid

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
    [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
open Classical in
def frobeniusLimitFp (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) : M.F :=
  frobeniusLimit p (Finset.univ.map (onePointEmbedding p)) (fun v => z (Function.invFun (onePointEmbedding p) v)) t
def matrixInProof_54 (z : OnePoint (ZMod p) → M.F) : ℝ := radius (frobeniusLimitFp z OnePoint.infty)
namespace PointHyperplaneModel
def star (X : PointHyperplaneModel a) (l : ℝ≥0) (t : OnePoint K) : M.F := frobeniusLimitFp (fun s => l • X.pointFiltration s) t
def S (X : PointHyperplaneModel a) : ℝ := radius (X.star 1 OnePoint.infty)
def IsStarExtremal (X : PointHyperplaneModel a) : Prop :=
  radius (X.star 1 OnePoint.infty) = (p - 1) * radius (X.pointFiltration OnePoint.infty)
def onePointInfty_3 (X : PointHyperplaneModel a) : M.F := frobeniusLimitFp (fun s => X.F (pointVector s)) OnePoint.infty
def aevalIdentity_4 (X : PointHyperplaneModel a) : ℝ := radius X.onePointInfty_3 ^ 2
def completionIdentity (X L : PointHyperplaneModel a) : ℝ :=
  dist (((p : ℝ≥0) + 1) • X.pointFiltration OnePoint.infty) ((2 : ℝ≥0) • L.pointFiltration OnePoint.infty)
structure ExpSymCondition (X P : PointHyperplaneModel a) : Prop where
  compat : Compatible X P
  placeInProof : P.IsStarExtremal
  eq : X.S = completionIdentity X P
end PointHyperplaneModel

section CoprimeCardCondition
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem invFunEqU (s : OnePoint (ZMod p)) : Function.invFun (onePointEmbedding (K := K) p) (onePointEmbedding p s) = s :=
    Function.leftInverse_invFun (onePointEmbedding p).injective s

theorem univInProof_11 : (Finset.univ.map (onePointEmbedding (K := K) p)).card = p + 1 := by rw [Finset.card_map,
    Finset.card_univ, onePointIdentity]

theorem sumMemUniv {A : Type*} [AddCommMonoid A] (f : OnePoint (ZMod p) → A) :
    ∑ v ∈ Finset.univ.map (onePointEmbedding (K := K) p), f (Function.invFun (onePointEmbedding p) v) = ∑ s, f s := by
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun s _ => by rw [invFunEqU]

private theorem univBound_8 : 3 ≤ (Finset.univ.map (onePointEmbedding (K := K) p)).card := by
  have := (Fact.out : p.Prime).two_le
  rw [univInProof_11]; omega

private theorem rangeBoundEqAdd : ((Finset.univ.map (onePointEmbedding (K := K) p)).card : ℝ) - 2 = p - 1 := by
  rw [univInProof_11]; push_cast; ring

private theorem univGtInvFun {z : OnePoint (ZMod p) → M.F} (ho : ∀ s t, s ≠ t → L2Filtration.IsOpposite (z s) (z t))
    {n : ℝ}
    (hn : ∀ s, radius (z s) = n) : OnePointTopNormConData (Finset.univ.map (onePointEmbedding p)) (fun v => z (Function.invFun (onePointEmbedding
        p) v)) n := ⟨by simpa [invFunEqU] using ho, by simpa [invFunEqU] using hn⟩

private theorem PointHyperplaneModel.univGtSetoid (X : PointHyperplaneModel a) : OnePointTopNormConData (Finset.univ.map (onePointEmbedding p))
    (fun v => X.pointFiltration (Function.invFun (onePointEmbedding p) v)) (radius (X.pointFiltration OnePoint.infty)) := univGtInvFun (fun _
        _ h => X.setoidInProof_4 h) fun s => X.setoidIdentity_4 s OnePoint.infty

end CoprimeCardCondition
theorem matrixEqSubmodule_2 (z : OnePoint (ZMod p) → M.F) :
    matrixInProof_54 z = radius (submoduleInProof_34 p (Finset.univ.map (onePointEmbedding p)) fun v => z (Function.invFun (onePointEmbedding p) v)) := (submoduleIdentity_7
        p _ _ OnePoint.infty).symm

theorem appOnePoint (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) (h : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) =
    FiniteMassSubmoduleSystem.rank A)
    (z : OnePoint (ZMod p) → M.F) : matrixInProof_54 (fun s => FiniteMassSubmoduleSystem.mapFiltration φ h (z s)) = matrixInProof_54 z := by
  simp only [matrixInProof_54, frobeniusLimitFp]
  rw [appRangeCondition]
  set x := frobeniusLimit p (Finset.univ.map (onePointEmbedding (K := K) p)) (fun v => z (Function.invFun (onePointEmbedding p) v))
      OnePoint.infty
  exact (L2Filtration.matrixIdentity_18 _ _ _ x x).2

theorem matrixIdentity_216 (γ : GL (Fin 2) (ZMod p)) (z : OnePoint (ZMod p) → M.F) : matrixInProof_54 (fun s => z (γ • s)) =
    matrixInProof_54 z := by
  classical
  set hBsInProof := (γ⁻¹).map (algebraMap (ZMod p) K) with hToSubfieldIdentity
  have hr : ∀ s, onePointEmbedding (K := K) p (γ⁻¹ • s) = hBsInProof • onePointEmbedding p s := fun s => OnePoint.map_smul _ γ⁻¹ s
  have hN : (Finset.univ.map (onePointEmbedding (K := K) p)).image (hBsInProof • ·) = Finset.univ.map (onePointEmbedding p) := by
    rw [Finset.map_eq_image, Finset.image_image]
    have e : ((hBsInProof • ·) ∘ onePointEmbedding (K := K) p) = onePointEmbedding p ∘ (γ⁻¹ • ·) := funext fun s => (hr s).symm
    rw [e, ← Finset.image_image, Finset.image_univ_of_surjective (MulAction.surjective γ⁻¹)]
  simp only [matrixInProof_54, frobeniusLimitFp]
  symm
  rw [← imageIdentity p _ (fun v => z (Function.invFun (onePointEmbedding p) v)) OnePoint.infty hBsInProof,
    sqEqSqValueNonnegEq p _ _ (hBsInProof • OnePoint.infty) OnePoint.infty, hN]
  refine congrArg radius (rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => ?_)
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hvImpl
  have e : hBsInProof⁻¹ • onePointEmbedding (K := K) p s = onePointEmbedding p (γ • s) := by
    rw [hToSubfieldIdentity, ← map_inv, inv_inv]; exact (OnePoint.map_smul _ γ s).symm
  simp only [e, invFunEqU]

theorem matrixIdentity_799 (z : OnePoint (ZMod p) → M.F) : matrixInProof_54 (fun s => (p : ℝ≥0) • z s) = p * matrixInProof_54 z := by
  have h := powIdentity_16 (p := p) (z := fun v => z (Function.invFun (onePointEmbedding p) v)) (s := OnePoint.infty)
    (C := Finset.univ) (e := 1)
  simp only [pow_one] at h
  simp only [matrixInProof_54, frobeniusLimitFp]
  rw [sqEqSqValueNonnegEq p _ _ OnePoint.infty (pNeNatDegree p 1 OnePoint.infty), h, valuationIdentity_3, NNReal.coe_natCast]

theorem PointHyperplaneModel.matrixIdentity_178 (X : PointHyperplaneModel a) : X.S = matrixInProof_54 X.pointFiltration := by simp only [S, star, matrixInProof_54, _root_.one_smul]

theorem PointHyperplaneModel.setoidIff_3 (X : PointHyperplaneModel a) : X.IsStarExtremal ↔ X.S = (p - 1) * radius (X.pointFiltration
    OnePoint.infty) := Iff.rfl

variable [IsAlgClosed K]
theorem matrixBound_16 (hM : M.mass = 1) (d : FiniteMassSubmoduleSystem.LaxHom M N) (z : OnePoint (ZMod p) → M.F) :
    matrixInProof_54 z ≤ matrixInProof_54 fun s => d.mapFiltration (z s) := smulContLe p _ _ _ d _

theorem matrixBound_82 (hM : M.mass = 1) (z z' : OnePoint (ZMod p) → M.F) :
    matrixInProof_54 z ≤ matrixInProof_54 z' + ∑ s, dist (z s) (z' s) := by
  set A := frobeniusLimit p (Finset.univ.map (onePointEmbedding (K := K) p)) (fun v => z (Function.invFun (onePointEmbedding p) v))
      OnePoint.infty
  set B := frobeniusLimit p (Finset.univ.map (onePointEmbedding (K := K) p)) (fun v => z' (Function.invFun (onePointEmbedding p) v))
      OnePoint.infty
  have t : radius A ≤ radius B + dist A B := (dist_triangle A B 0).trans_eq (add_comm _ _)
  have l := distBound_8 p (Finset.univ.map (onePointEmbedding (K := K) p)) (fun v => z (Function.invFun (onePointEmbedding p) v))
    (fun v => z' (Function.invFun (onePointEmbedding p) v)) OnePoint.infty
  rw [sumMemUniv (fun s => dist (z s) (z' s))] at l
  simp only [matrixInProof_54, frobeniusLimitFp]
  linarith

theorem matrixLePow_8 (hM : M.mass = 1) (z : OnePoint (ZMod p) → M.F) {n t : ℝ} (hn : ∀ s, radius
    (z s) ^ 2 = n)
    (ht : ∀ s s', s ≠ s' → conePairing (z s) (z s') = t) : matrixInProof_54 z ^ 2 ≤ (p ^ 2 + 1) * n + 2 * p * t :=
        powBoundInProof_325 (z := fun v => z (Function.invFun (onePointEmbedding p) v)) univInProof_11
    (Fact.out : p.Prime).pos (by simpa [invFunEqU] using hn) (by simpa [invFunEqU] using ht) _

theorem matrixIdentity_366 (hM : M.mass = 1) (z : OnePoint (ZMod p) → M.F) {n n' : M.F} (h : L2Filtration.IsOpposite
    n n')
    (hk : ∀ s, L2Filtration.PairingsCancelOnSteps n n' (z s)) (h0 : ∑ s, conePairing (z s) n = 0) :
    matrixInProof_54 (fun s => z s ⊞₂ n) ^ 2 = matrixInProof_54 z ^ 2 + (p + 1) ^ 2 * radius n ^ 2 := by
  have hk' : ∀ v ∈ Finset.univ.map (onePointEmbedding (K := K) p), L2Filtration.PairingsCancelOnSteps n n' (z (Function.invFun (onePointEmbedding p)
      v)) :=
    fun v _ => hk _
  have e := sumIdentity_6 p _ _ OnePoint.infty h hk' fun _ => 1
  simp only [one_smul, Finset.sum_const, nsmul_eq_mul, mul_one, univInProof_11] at e
  have i0 := matrixIdentity_468 h hk' OnePoint.infty
  rw [sumMemUniv (fun s => conePairing (z s) n), h0] at i0
  simp only [matrixInProof_54, frobeniusLimitFp]
  rw [e, powEqMatrix, matrixIdentity_2, i0, valuationIdentity_3]
  push_cast
  ring

theorem matrixEqZero_60 (hM : M.mass = 1) (z : OnePoint (ZMod p) → M.F) (ho : ∀ s t, s ≠ t → L2Filtration.IsOpposite (z s)
    (z t)) {n : ℝ}
    (hn : ∀ s, radius (z s) = n) (h : (p - 1) * n ≤ matrixInProof_54 z) : matrixInProof_54 (fun s => (2 / ((p : ℝ≥0) + 1)) • z s)
        = 0 := by
  rw [matrixEqSubmodule_2]
  refine (univGtInvFun ho hn).submoduleEqZero_7 univBound_8 (by rw [rangeBoundEqAdd, ← matrixEqSubmodule_2]; exact h)
      ?_
  rw [univInProof_11]; push_cast; field_simp

namespace PointHyperplaneModel
variable {X Y Z L : PointHyperplaneModel a} (hM : M.mass = 1)
include hM
theorem starIdentity_9 (X : PointHyperplaneModel a) (l : ℝ≥0) (t) : X.star l t = (l • X).star 1 t := by simp only
    [star, smulEqSetoid, _root_.one_smul]

theorem starIdentity_11 (X : PointHyperplaneModel a) (l : ℝ≥0) (t) : radius (X.star l t) = (l • X).S := by
  rw [starIdentity_9 hM, S, star, star, frobeniusLimitFp, frobeniusLimitFp, sqEqSqValueNonnegEq p _ _ t OnePoint.infty]

theorem Eqv.star (h : Eqv X Y) (l t) : X.star l t = Y.star l t := by simp only [PointHyperplaneModel.star, h.setoidInProof]

theorem Eqv.S (h : Eqv X Y) : X.S = Y.S := by rw [PointHyperplaneModel.S, PointHyperplaneModel.S, Eqv.star hM h]

theorem starIdentity_17 (i : SubAppZModLeComapData a b) (X : PointHyperplaneModel a) (l t) : (X.topNullCondition i).star l t = i.linearMapIff (X.star l t)
    := by
  simp only [star, frobeniusLimitFp, setoidIdentity_5, SubAppZModLeComapData.linearMapIff, ← coneIdentity_2]
  rw [appRangeCondition]

theorem starIdentityConeIdentityEq (i : SubAppZModLeComapData a b) (X : PointHyperplaneModel a) : (X.topNullCondition i).S = X.S := by
  rw [S, S, starIdentity_17 hM]
  exact coneIdentity_4 i.hom (i.logLeNatAbs Unit) _

theorem evalIdentityIdentity_16 (X : PointHyperplaneModel a) : X.evalIdentity_3.S = X.S := by
  obtain ⟨γ, hγ⟩ := evalIdentityEqSetoid (K := K) (p := p)
  rw [matrixIdentity_178, matrixIdentity_178, show X.evalIdentity_3.pointFiltration = fun s => X.pointFiltration (γ • s) from funext (hγ X), matrixIdentity_216]

theorem finrankBoundIdentity_9 (X : PointHyperplaneModel a) (ι) : (X.finrankBound ι).S = X.S := by
  obtain ⟨g, hg⟩ := finrankBoundEqSetoid (a := a) ι
  rw [matrixIdentity_178, matrixIdentity_178, show (X.finrankBound ι).pointFiltration = fun s => a.smul g (X.pointFiltration s) from funext (hg X)]
  exact appOnePoint _ _ _

theorem matrixIdentitySetoidLe {d : ZModSubAppLeComapData a b} {X' : PointHyperplaneModel b} (h : d.NullCondition X X') : X.S ≤ X'.S := by
  rw [matrixIdentity_178, matrixIdentity_178, show X'.pointFiltration = fun s => d.linearMapIff (X.pointFiltration s) from funext h.setoidInProof]
  exact matrixBound_16 hM d.toLaxHom X.pointFiltration

theorem redIdentity_5 (X : PointHyperplaneModel a) : X.aevalIdentity_4 = (p + 1) ^ 2 * radius (X.f 0) ^ 2 / 2 + X.S ^ 2 := by
  have e : X.onePointInfty_3 = frobeniusLimitFp (fun s => X.pointFiltration s ⊞₂ (1 / 2 : ℝ≥0) • X.V) OnePoint.infty := by
    rw [onePointInfty_3]; congr 1; funext s; exact (X.setoidIdentity_2 s).1.symm
  have key := matrixIdentity_366 hM X.pointFiltration (X.zeroNeOneSub.smul (1 / 2))
    (fun s => X.zeroNeOneSub.smulStepCondition ((topConstSmul X).setoidInProof_5 s).1 (1 / 2))
    (Finset.sum_eq_zero fun s _ => X.matrixEqZero_28 s)
  rw [aevalIdentity_4, e]
  change matrixInProof_54 _ ^ 2 = _
  rw [key, ← matrixIdentity_178, valuationIdentity_3, mul_pow, powIdentity_82]
  push_cast
  ring

theorem setoidBound (X : PointHyperplaneModel a) : X.S ≤ (p - 1) * radius (X.pointFiltration OnePoint.infty) := by
  rw [matrixIdentity_178, matrixEqSubmodule_2, ← rangeBoundEqAdd (K := K)]
  exact X.univGtSetoid.cardBound_34 (by have := univBound_8 (K := K) (p := p); omega)

theorem distBound_116 (X Y : PointHyperplaneModel a) : X.S ≤ Y.S + (p + 1) * dist (X.pointFiltration OnePoint.infty) (Y.pointFiltration
    OnePoint.infty) := by
  rw [matrixIdentity_178, matrixIdentity_178]
  refine (matrixBound_82 hM X.pointFiltration Y.pointFiltration).trans_eq ?_
  rw [Finset.sum_congr rfl fun s _ => distIdentity_45 X Y s OnePoint.infty, Finset.sum_const,
      Finset.card_univ,
    onePointIdentity, nsmul_eq_mul]
  push_cast
  ring

theorem mulIdentity_673 (X : PointHyperplaneModel a) : ((p : ℝ≥0) • X).S = p * X.S := by
  rw [matrixIdentity_178, matrixIdentity_178, ← matrixIdentity_799, show ((p : ℝ≥0) • X).pointFiltration = fun s => (p : ℝ≥0) • X.pointFiltration s from funext
      (smulEqSetoid _ X)]

omit [IsAlgClosed K] hM in
theorem completionIdentityEqPow (h : Compatible X L) : completionIdentity X L ^ 2 =
    ((p + 1) ^ 2 * radius (X.f 0) ^ 2 - 4 * (p + 1) * pairing X L + 4 * radius (L.f 0) ^ 2) / 2 := by
  rw [completionIdentity, integrableOnEqIoi, valuationIdentity_3, valuationIdentity_3, matrixIdentity_9, mul_pow, mul_pow, setoidEqPow, setoidEqPow,
    h.matrixIdentity_115]
  push_cast
  ring

theorem IsStarExtremal.addEqZero_2 (h : L.IsStarExtremal) : ((2 / ((p : ℝ≥0) + 1)) • L).S = 0 := by
  rw [matrixIdentity_178, show ((2 / ((p : ℝ≥0) + 1)) • L).pointFiltration = fun s => (2 / ((p : ℝ≥0) + 1)) • L.pointFiltration s from
    funext (smulEqSetoid _ L)]
  exact matrixEqZero_60 hM L.pointFiltration (fun _ _ hst => L.setoidInProof_4 hst) (fun s => L.setoidIdentity_4 s OnePoint.infty)
    (by rw [← matrixIdentity_178]; exact h.ge)

theorem completionIdentityBound (X : PointHyperplaneModel a) (h : L.IsStarExtremal) : X.S ≤ completionIdentity X L := by
  have hc : ((p : ℝ≥0) + 1) * (2 / ((p : ℝ≥0) + 1)) = 2 := by field_simp
  refine (distBound_116 hM X ((2 / ((p : ℝ≥0) + 1)) • L)).trans_eq ?_
  rw [h.addEqZero_2 hM, zero_add, completionIdentity, smulEqSetoid]
  conv_rhs => rw [← hc, ← _root_.smul_smul, RadialMetricAction.distIdentity]
  push_cast
  rfl

omit [IsAlgClosed K] hM in
private theorem IsStarExtremal.submoduleGtSetoid (h : X.IsStarExtremal) : ∃ w : MonotoneCharZeroCondition p M, submoduleInProof_80 (Finset.univ.map
    (onePointEmbedding p))
    (fun v => X.pointFiltration (Function.invFun (onePointEmbedding p) v)) (radius (X.pointFiltration OnePoint.infty)) w :=
        X.univGtSetoid.submoduleGtSetoid univBound_8
    (by rw [rangeBoundEqAdd, ← matrixEqSubmodule_2, ← matrixIdentity_178]; exact h.ge)

theorem leAntisymmSetoidBound (h : (p - 1) * radius (X.pointFiltration OnePoint.infty) ≤ X.S) : X.IsStarExtremal :=
    le_antisymm (setoidBound hM X) h

theorem leOfSqLeSqMulPow (h : (p - 1) ^ 2 * radius (X.pointFiltration OnePoint.infty) ^ 2 ≤ X.S ^ 2) :
    X.IsStarExtremal := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  refine leAntisymmSetoidBound hM ((pow_le_pow_iff_left₀ ?_ (show 0 ≤ X.S from valueNonneg _) two_ne_zero).1
    (by rw [mul_pow]; exact h))
  exact mul_nonneg (by linarith) (valueNonneg _)

open Classical in
theorem IsStarExtremal.aevalIdentity_8 (h : X.IsStarExtremal) (T : Finset (OnePoint (ZMod p))) (hT : T.card = 3) (s) :
    frobeniusLimit p (T.map (onePointEmbedding p)) (fun v => X.pointFiltration (Function.invFun (onePointEmbedding p) v)) (onePointEmbedding p s) = X.pointFiltration s := by
  obtain ⟨w, hw⟩ := h.submoduleGtSetoid
  have hT' : T.map (onePointEmbedding p) ⊆ Finset.univ.map (onePointEmbedding (K := K) p) := Finset.map_subset_map.2
      (Finset.subset_univ _)
  have hc : (T.map (onePointEmbedding (K := K) p)).card = 3 := by rw [Finset.card_map, hT]
  rw [← submoduleIdentity_2, (hw.mono hT').submoduleEqCard_2 (X.univGtSetoid.mono hT') (by omega), hc]
  have h1 : ((3 - 2 : ℕ) : ℝ≥0) = 1 := by norm_num
  rw [h1, _root_.one_smul, hw.ringHomBound (Finset.mem_map_of_mem _ (Finset.mem_univ s)) (X.setoidIdentity_4 _ _),
      invFunEqU]

theorem IsStarExtremal.congr (h : X.IsStarExtremal) (e : Eqv X Y) : Y.IsStarExtremal := by
  unfold IsStarExtremal at *
  rwa [← Eqv.star hM e, ← e.setoidInProof]

theorem iffCastNeZeroOut : ((p : ℝ≥0) • X).IsStarExtremal ↔ X.IsStarExtremal := by
  rw [setoidIff_3, setoidIff_3, mulIdentity_673 hM, smulEqSetoid, valuationIdentity_3, NNReal.coe_natCast,
    show ((p : ℝ) - 1) * (p * radius (X.pointFiltration OnePoint.infty)) = p * ((p - 1) * radius (X.pointFiltration
        OnePoint.infty)) by ring,
    mul_right_inj' (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]

theorem IsStarExtremal.powGe_2 (h : X.IsStarExtremal) (n : ℤ) : (((p : ℝ≥0) ^ n) • X).IsStarExtremal := by
  have hp : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, PointHyperplaneModel.xIdentity_5]; exact h
  | succ k ih =>
    rw [zpow_add_one₀ hp, mul_comm, ← PointHyperplaneModel.mulIdentity_29]
    exact (iffCastNeZeroOut hM).2 ih
  | pred k ih =>
    refine (iffCastNeZeroOut hM).1 ?_
    rw [PointHyperplaneModel.mulIdentity_29, zpow_sub_one₀ hp, mul_comm, mul_assoc, inv_mul_cancel₀ hp, mul_one]
    exact ih

theorem mulZeroValueNonnegGe (X : PointHyperplaneModel a) : ((0 : ℝ≥0) • X).IsStarExtremal := by
  rw [setoidIff_3, matrixIdentity_178, show ((0 : ℝ≥0) • X).pointFiltration = fun _ => 0 from
    funext fun s => by rw [smulEqSetoid, RadialMetricAction.valueEqZero_3]]
  simp only [matrixInProof_54, frobeniusLimitFp, valueEqZero_45, valueEqZero_8, mul_zero]

theorem IsStarExtremal.ecInProof {X : ℕ → PointHyperplaneModel a} (h : ∀ n, (X n).IsStarExtremal)
    (hf : Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0))) (hh : Tendsto (fun n => (X n).h 0) atTop
        (𝓝 (Y.h 0))) :
    Y.IsStarExtremal := by
  have hd : Tendsto (fun n => dist ((X n).pointFiltration OnePoint.infty) (Y.pointFiltration OnePoint.infty)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => distBound_115 _ _ _) (by
      simpa using ((tendsto_iff_dist_tendsto_zero.1 hf).add (tendsto_iff_dist_tendsto_zero.1
          hh)).div_const 2)
  have hS : Tendsto (fun n => (X n).S) atTop (𝓝 Y.S) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa using hd.const_mul ((p : ℝ) + 1)))
    have a₂ := distBound_116 hM Y (X n)
    rw [dist_comm] at a₂
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith [distBound_116 hM (X n) Y]
  exact tendsto_nhds_unique hS ((((tendsto_iff_dist_tendsto_zero.2 hd).dist
      tendsto_const_nhds).const_mul
    ((p : ℝ) - 1)).congr fun n => (h n).symm)

theorem IsStarExtremal.nullCondition {d : ZModSubAppLeComapData a b} {X' : PointHyperplaneModel b} (h : X.IsStarExtremal) (hd : d.NullCondition X X') :
    X'.IsStarExtremal := by
  refine leAntisymmSetoidBound (d.toLaxHom.eNNRealLeMetric.trans hM) ?_
  rw [hd.setoidInProof, ZModSubAppLeComapData.linearMapIff, FiniteMassSubmoduleSystem.LaxHom.matrixIdentityEq_3]
  exact h.ge.trans (matrixIdentitySetoidLe hM hd)

theorem iffSetoidIffSetoidIdentity (i : SubAppZModLeComapData a b) : (X.topNullCondition i).IsStarExtremal ↔ X.IsStarExtremal := by
  rw [setoidIff_3, setoidIff_3, starIdentityConeIdentityEq hM, setoidIdentity_5, SubAppZModLeComapData.linearMapIff, coneIdentity_4 i.hom (i.logLeNatAbs Unit)]

theorem IsStarExtremal.evalIdentity_3 (h : X.IsStarExtremal) : X.evalIdentity_3.IsStarExtremal := by
  obtain ⟨γ, hγ⟩ := evalIdentityEqSetoid (K := K) (p := p)
  rw [setoidIff_3, evalIdentityIdentity_16 hM, hγ, X.setoidIdentity_4 (γ • OnePoint.infty) OnePoint.infty]
  exact h

theorem IsStarExtremal.finrankBound (h : X.IsStarExtremal) (ι) : (X.finrankBound ι).IsStarExtremal := by
  obtain ⟨g, hg⟩ := finrankBoundEqSetoid (a := a) ι
  rw [setoidIff_3, finrankBoundIdentity_9 hM, hg, Action.smul, coneIdentity_4 (a.hom g) (a.rank_hom_app g Unit)]
  exact h

omit [IsAlgClosed K] hM [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem IsBoxSum.setoidEqPow (h : IsBoxSum X Y Z) (h0 : PointHyperplaneModel.pairing X Y = 0) (s) :
    radius (Z.pointFiltration s) ^ 2 = radius (X.pointFiltration s) ^ 2 + radius (Y.pointFiltration s) ^ 2 := by
  rw [h.setoidInProof, powEqMatrix, h.1.matrixEqZero_12 h0 s s]
  ring

theorem IsStarExtremal.mprInProof (h : IsBoxSum X Y Z) (h0 : pairing X Y = 0) (hX : X.IsStarExtremal) (hY : Y.IsStarExtremal) :
    Z.IsStarExtremal := by
  obtain ⟨hFibIdentity, hValuationIdentity_7⟩ := hX.submoduleGtSetoid
  obtain ⟨intermediateFieldSubsetAdjoin_3, hLamIdentity_11⟩ := hY.submoduleGtSetoid
  refine leOfSqLeSqMulPow hM ?_
  rw [IsBoxSum.setoidEqPow h h0, matrixIdentity_178, matrixEqSubmodule_2, ← rangeBoundEqAdd (K := K)]
  simpa only [h.setoidInProof] using
    hValuationIdentity_7.cardLeSubmodule_2 hLamIdentity_11 X.univGtSetoid Y.univGtSetoid univBound_8 fun _ _ _ _ => h.1.matrixEqZero_12 h0 _ _

theorem IsStarExtremal.zMemRange (h : IsBoxSum X Y Z) (h0 : pairing X Y = 0) (hZImpl : Z.IsStarExtremal) : X.IsStarExtremal := by
  have key := powLeCard_4 (p := p) (z := fun v => X.pointFiltration (Function.invFun (onePointEmbedding p) v)) hM
      Y.univGtSetoid
    (by have := univBound_8 (K := K) (p := p); omega) (fun _ _ _ _ => h.1.matrixEqZero_12 h0 _ _)
        OnePoint.infty
  simp only [← h.setoidInProof, rangeBoundEqAdd] at key
  change matrixInProof_54 Z.pointFiltration ^ 2 ≤ matrixInProof_54 X.pointFiltration ^ 2 + _ at key
  rw [← matrixIdentity_178, ← matrixIdentity_178, (setoidIff_3 Z).1 hZImpl, mul_pow, IsBoxSum.setoidEqPow h h0] at key
  exact leOfSqLeSqMulPow hM (by linarith)

theorem redIdentityNullCondition (h : (p ^ 2 + 1) * radius (X.f 0) ^ 2 ≤ X.aevalIdentity_4) : X.IsStarExtremal := by
  refine leOfSqLeSqMulPow hM ?_
  rw [redIdentity_5 hM] at h
  rw [setoidEqPow]
  nlinarith

theorem ExpSymCondition.nullCondition {d : ZModSubAppLeComapData a b} {P : PointHyperplaneModel a} {X' P' : PointHyperplaneModel b} (h : ExpSymCondition X P) (hX :
    d.NullCondition X X')
    (hP : d.NullCondition P P') : ExpSymCondition X' P' := by
  have hP' := h.placeInProof.nullCondition hM hP
  refine ⟨(hX.topBoxCondition hP h.compat).1, hP', le_antisymm (completionIdentityBound (d.toLaxHom.eNNRealLeMetric.trans hM) X' hP')
      ?_⟩
  have hg : completionIdentity X' P' ≤ completionIdentity X P := by
    rw [completionIdentity, completionIdentity, hX.setoidInProof, hP.setoidInProof, ZModSubAppLeComapData.linearMapIff, ZModSubAppLeComapData.linearMapIff, ← FiniteMassSubmoduleSystem.LaxHom.continuousContinuousEq_2, ←
        FiniteMassSubmoduleSystem.LaxHom.continuousContinuousEq_2]
    exact (d.toLaxHom.lipschitzWithInProof_2.dist_le_mul _ _).trans_eq (by rw [NNReal.coe_one, one_mul])
  exact hg.trans (h.eq.symm.trans_le (matrixIdentitySetoidLe hM hX))

end PointHyperplaneModel

end ArithmeticProofFramework.ResidueGeometry
