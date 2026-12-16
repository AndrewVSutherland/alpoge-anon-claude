module

public import P.Framework.PointHyperplaneModels.SpectralRepresentations.ZeroNeOneCompat
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Frame

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CosSinDistCondition
open RadialMetricAction IsCompleteCAT0 BinaryForms PointHyperplaneModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}

theorem onePointIdentity : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  Fintype.card_option.trans (by rw [ZMod.card])
theorem pBound : (2 : ℝ) ≤ p := mod_cast (Fact.out : p.Prime).two_le
theorem sDistinct_4 (s t : OnePoint (ZMod p)) : ∃ u, s ≠ u ∧ t ≠ u := by
  classical
  have := (Fact.out : p.Prime).two_le
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (Finset.card_le_two.trans_lt (by rw [Finset.card_univ, onePointIdentity]; omega) :
      ({s, t} : Finset _).card < Finset.univ.card)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  exact ⟨u, Ne.symm hu.1, Ne.symm hu.2⟩
theorem encodeIff (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  obtain ⟨t, hst, -⟩ := sDistinct_4 s s
  obtain ⟨u, hsuImpl, htu⟩ := sDistinct_4 s t
  exact ⟨t, u, hst, hsuImpl, htu⟩
theorem coeffEqRange (x : ℝ) : ∑ _s : OnePoint (ZMod p), x = (p + 1) * x := by
  simp [onePointIdentity]

variable {X Y Z L : PointHyperplaneModel a}

theorem matrixIdentityEq_4 (X Y : PointHyperplaneModel a) : pairing X Y = pairing Y X := matrixIdentity _ _
theorem mulIdentity_323 (s t : ℝ≥0) (X Y : PointHyperplaneModel a) :
    pairing (s • X) (t • Y) = s * t * pairing X Y := matrixIdentity_9 s t (X.f 0) (Y.f 0)
theorem mulIdentity_49 (s : ℝ≥0) (X Y : PointHyperplaneModel a) : pairing (s • X) Y = s * pairing X Y :=
  matrixIdentity_4 s (X.f 0) (Y.f 0)
theorem mulIdentity_86 (t : ℝ≥0) (X Y : PointHyperplaneModel a) : pairing X (t • Y) = t * pairing X Y :=
  matrixIdentity_2 t (X.f 0) (Y.f 0)
theorem tendstoGtAtTop_9 (X : PointHyperplaneModel a) : pairing X X = radius (X.f 0) ^ 2 := matrixEqPow _
theorem matrixIdentity_193 (h : Compatible X Y) (s) : conePairing (X.pointFiltration s) (Y.pointFiltration s) = pairing X Y / 2 := by
  classical
  rw [h.matrixIdentity_87, if_pos rfl]
theorem matrixIdentity_161 (h : Compatible X Y) {s t} (hst : s ≠ t) :
    conePairing (X.pointFiltration s) (Y.pointFiltration t) = -pairing X Y / 2 := by
  classical
  rw [h.matrixIdentity_87, if_neg hst]
theorem setoidEqPow (X : PointHyperplaneModel a) (s) : radius (X.pointFiltration s) ^ 2 = pairing X X / 2 := by
  rw [← matrixEqPow]
  exact matrixIdentity_193 X.topConstSmul s
theorem setoidInProof_6 (h : Compatible X Y) {s t} (hst : s ≠ t) : IdealIndRenameBindData (Y.pointFiltration s) (Y.pointFiltration t) (X.pointFiltration s) := by
  rw [IdealIndRenameBindData, matrixIdentity_193 h, matrixIdentity_161 h hst]
  ring
theorem distIdentity_57 (h : Compatible X Y) (s) :
    dist (X.pointFiltration s) (Y.pointFiltration s) ^ 2 = (pairing X X + pairing Y Y - 2 * pairing X Y) / 2 := by
  rw [integrableOnEqIoi, setoidEqPow, setoidEqPow, matrixIdentity_193 h]
  ring
theorem distIdentity_45 (h : Compatible X Y) (s t) :
    dist (X.pointFiltration s) (Y.pointFiltration s) = dist (X.pointFiltration t) (Y.pointFiltration t) :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [distIdentity_57 h, distIdentity_57 h])

variable [Algebra (ZMod p) K]

def lab (X : PointHyperplaneModel a) (v : OnePoint K) : M.F := X.pointFiltration (Function.invFun (onePointEmbedding p) v)

theorem labEqSetoid (X : PointHyperplaneModel a) (s) : lab X (onePointEmbedding p s) = X.pointFiltration s := by
  rw [lab, Function.leftInverse_invFun (onePointEmbedding p).injective]
variable [Infinite K] [CharP K p] [PerfectRing K p]

def aevalEqAlgebraMap (X : PointHyperplaneModel a) : MonotoneCharZeroCondition p M := submoduleInProof_34 p (Finset.univ.map (onePointEmbedding p)) (lab X)

def asIdealEqP (X : PointHyperplaneModel a) (η : MonotoneCharZeroCondition p M) : ℝ := submonoidEnd.TotalDegreeTopCondition (Finset.univ.map (onePointEmbedding p)) (lab X) η

theorem finsuppIdentity_4 (X : PointHyperplaneModel a) (η : MonotoneCharZeroCondition p M) :
    asIdealEqP X η = ∑ s, submonoidEnd.isIntegralToSubring (onePointEmbedding p s) (X.pointFiltration s) η - η.ringHomEqSupport := by
  rw [asIdealEqP, submonoidEnd.TotalDegreeTopCondition, Finset.sum_map]
  simp only [labEqSetoid]
theorem starIdentity_7 (X : PointHyperplaneModel a) (t) : (aevalEqAlgebraMap X).ringHomBound t = X.star 1 t := by
  simp [aevalEqAlgebraMap, submoduleIdentity_2, PointHyperplaneModel.star, frobeniusLimitFp]
  rfl
theorem powEqCard (X : PointHyperplaneModel a) : radius (aevalEqAlgebraMap X) = X.S := by
  rw [PointHyperplaneModel.S, ← starIdentity_7, submonoidEnd.matrixIdentityMatrixEq]
theorem univLab (X : PointHyperplaneModel a) : submonoidEnd.DegMatrixCondition (Finset.univ.map (onePointEmbedding p)) (lab X) (aevalEqAlgebraMap X) :=
  submoduleInProof_52 p _ _
theorem finrankPos (X : PointHyperplaneModel a) {η : MonotoneCharZeroCondition p M} (h : η.MatrixSubmonoidEndCondition) : asIdealEqP X η ≤ conePairing η (aevalEqAlgebraMap X) :=
  (univLab X).le η h
theorem powIdentity_55 (X : PointHyperplaneModel a) : asIdealEqP X (aevalEqAlgebraMap X) = X.S ^ 2 :=
  powEqCard X ▸ (univLab X).eq
theorem powLeDist_2 {R : PointHyperplaneModel a} (h : Compatible X R) :
    X.S ^ 2 - R.S ^ 2 - 2 * (asIdealEqP X (aevalEqAlgebraMap R) - asIdealEqP R (aevalEqAlgebraMap R)) ≤
      2 * ((p + 1) * dist (X.pointFiltration OnePoint.infty) (R.pointFiltration OnePoint.infty)) ^ 2 := by
  have e := ((univLab R).powLeDist_2 (univLab X)).2
  have hs : ∑ s, dist (lab R (onePointEmbedding p s)) (lab X (onePointEmbedding p s)) =
      (p + 1) * dist (X.pointFiltration OnePoint.infty) (R.pointFiltration OnePoint.infty) := by
    rw [← coeffEqRange]
    exact Finset.sum_congr rfl fun s _ => by rw [labEqSetoid, labEqSetoid, dist_comm, distIdentity_45 h]
  rw [Finset.sum_map, hs, powEqCard, powEqCard] at e
  exact e
end ArithmeticProofFramework.ResidueGeometry.CosSinDistCondition
