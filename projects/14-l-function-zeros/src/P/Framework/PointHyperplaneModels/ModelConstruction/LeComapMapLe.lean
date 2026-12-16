module
public import P.Framework.PointHyperplaneModels.ModelConstruction.Approx
@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingOnePointTheory
open RadialMetricAction IsCompleteCAT0

section State
variable {K : Type} [Field K] {M N P : FiniteMassSubmoduleSystem.{0} K}
def orderHomMapLe (M : FiniteMassSubmoduleSystem.{0} K) : FiniteMassSubmoduleSystem.LaxHom M M where
  app _ _ := OrderHom.id
  rank_app _ _ _ := rfl
  app_top _ _ := rfl
  map_le _ _ := le_rfl
  le_comap _ _ := le_rfl
  app_directSum _ _ := rfl
def mapLeMono (d : FiniteMassSubmoduleSystem.LaxHom M N) (d' : FiniteMassSubmoduleSystem.LaxHom N P) : FiniteMassSubmoduleSystem.LaxHom M P where
  app ι _ := (d'.app ι).comp (d.app ι)
  rank_app ι _ A := (d'.rank_app ι _).trans (d.rank_app ι A)
  app_top ι _ := by simp [d.app_top, d'.app_top]
  map_le t A := (d'.map_le t _).trans ((d'.app _).mono (d.map_le t A))
  le_comap t B := ((d'.app _).mono (d.le_comap t B)).trans (d'.le_comap t _)
  app_directSum A B := by simp [d.app_directSum, d'.app_directSum]
theorem leComapEq (d : FiniteMassSubmoduleSystem.LaxHom M N) (d' : FiniteMassSubmoduleSystem.LaxHom N P) (x) :
    (mapLeMono d d').mapFiltration x = d'.mapFiltration (d.mapFiltration x) := rfl
structure MvPolynomialSmallAevalIsLeftData (𝒢 : Set (M.F × M.F)) : Type 1 where
  N : FiniteMassSubmoduleSystem.{0} K
  d : FiniteMassSubmoduleSystem.LaxHom M N
  topInProof : ∀ g ∈ 𝒢, L2Filtration.IsOpposite (d.mapFiltration g.1) (d.mapFiltration g.2)
variable {𝒢 : Set (M.F × M.F)}
@[reducible] def MvPolynomialSmallAevalIsLeftData.init (h : ∀ g ∈ 𝒢, L2Filtration.IsOpposite g.1 g.2) : MvPolynomialSmallAevalIsLeftData 𝒢 := ⟨M, orderHomMapLe M, h⟩
theorem MvPolynomialSmallAevalIsLeftData.initEqX (h : ∀ g ∈ 𝒢, L2Filtration.IsOpposite g.1 g.2) (x) : (MvPolynomialSmallAevalIsLeftData.init h).d.mapFiltration x = x := rfl
theorem MvPolynomialSmallAevalIsLeftData.continuousContinuousEq (σ : MvPolynomialSmallAevalIsLeftData 𝒢) {n n' x : M.F} (h : (n, n') ∈ 𝒢) (hx : L2Filtration.PairingsCancelOnSteps n n' x) :
    σ.d.mapFiltration (x ⊞₂ n) = σ.d.mapFiltration x ⊞₂ σ.d.mapFiltration n ∧ σ.d.mapFiltration (x ⊞₂ n') = σ.d.mapFiltration x ⊞₂ σ.d.mapFiltration n' := by
  have o : L2Filtration.IsOpposite (σ.d.mapFiltration n) (σ.d.mapFiltration n') := σ.topInProof (n, n') h
  have := ((matrixIdentityMatrixBound σ.d o).sEqStep x).1 hx
  have := o.matrixNonpos (σ.d.mapFiltration x)
  constructor <;> apply σ.d.continuousContinuousEq <;> linarith [σ.d.matrixNonpos x n, σ.d.matrixNonpos x n']
theorem MvPolynomialSmallAevalIsLeftData.matrixIdentity_320 (σ : MvPolynomialSmallAevalIsLeftData 𝒢) {V : M.F} (hV : ∀ g ∈ 𝒢, L2Filtration.PairingsCancelOnSteps g.1 g.2 V) :
    ∃ τ : MvPolynomialSmallAevalIsLeftData 𝒢, (∀ x y, conePairing (σ.d.mapFiltration x) (σ.d.mapFiltration y) ≤ conePairing (τ.d.mapFiltration x) (τ.d.mapFiltration y)) ∧
      (∀ z, conePairing (τ.d.mapFiltration z) (τ.d.mapFiltration V) = conePairing (σ.d.mapFiltration z) (σ.d.mapFiltration V)) ∧
      ∀ z x, conePairing (τ.d.mapFiltration z) (τ.d.mapFiltration x ⊞₂ τ.d.mapFiltration V) =
        conePairing (τ.d.mapFiltration z) (τ.d.mapFiltration x) + conePairing (τ.d.mapFiltration z) (τ.d.mapFiltration V) := by
  obtain ⟨N', d', V', -, hg, -, -, ihInProof_2, -⟩ :=
    FiniteMassSubmoduleSystem.existsSub σ.N (σ.d.mapFiltration V) (FiniteMassSubmoduleSystem.ClosedAppSubAppData.triv Unit σ.N) fun _ => rfl
  refine ⟨⟨N', mapLeMono σ.d d', fun g hg' => ?_⟩, fun x y => ?_, fun z => ?_, fun z x => ?_⟩ <;>
    simp only [leComapEq]
  · have o := σ.topInProof g hg'
    refine ihInProof_2 _ _ o ((o.sEqStep _).2 (le_antisymm (o.matrixNonpos _) ?_))
    linarith [σ.d.matrixNonpos V g.1, σ.d.matrixNonpos V g.2, ((matrixIdentityMatrixBound σ.d o).sEqStep V).1 (hV g hg')]
  exacts [d'.matrixNonpos _ _, hg.lowIdentity _, hg.topInProof.matrixBound (hg.comapBound _) (hg.comapBound _)]
theorem stepInProof {L : Type*} [CompleteRankLattice L] {n n' x y : L2Filtration L} (h : L2Filtration.IsOpposite n n')
    (hx : L2Filtration.PairingsCancelOnSteps n n' x) (hy : L2Filtration.PairingsCancelOnSteps n n' y) : L2Filtration.PairingsCancelOnSteps n n' (x ⊞₂ y) := h.stepInProof hx hy

end State

section Frames
variable {p : ℕ} [Fact p.Prime]
def evalEqZero_13 : OnePoint (ZMod p) → FpSpace p
  | OnePoint.infty => e p 0
  | (_ : ZMod p) => -e p 1
def onePointZMod_36 : OnePoint (ZMod p) → FpDual p
  | OnePoint.infty => coordFunctional p 1
  | (_ : ZMod p) => coordFunctional p 0
theorem oneIdentity_185 (s : OnePoint (ZMod p)) : pointCovector s (evalEqZero_13 s) = 1 := by
  induction s using OnePoint.rec <;> simp [pointCovector, evalEqZero_13]
theorem valueNeZero_113 (s : OnePoint (ZMod p)) : pointCovector s (evalEqZero_13 s) ≠ 0 := by
  simp [oneIdentity_185]
theorem valueNeZero_135 (s : OnePoint (ZMod p)) : evalEqZero_13 s ≠ 0 := fun h =>
  valueNeZero_113 s (by rw [h, map_zero])
theorem valueEqZero_139 (s : OnePoint (ZMod p)) : pointCovector s (pointVector s) = 0 := iffSubgroupZModAtTop.2 rfl
theorem zModIdentity_16 : pointVector ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [pointVector]
theorem existsOnePointRec (s : OnePoint (ZMod p)) :
    ∃ g : eventuallyFixingGL p, g.1 (e p 0) = pointVector s ∧ g.1 (e p 1) = evalEqZero_13 s ∧
      toLinearMapOnePoint g (coordFunctional p 1) = pointCovector s := by
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity ![pointVector s, evalEqZero_13 s] ![onePointZMod_36 s, pointCovector s]
    (by induction s using OnePoint.rec <;>
      simp [Fin.forall_fin_two, onePointZMod_36, eventuallyGtAtTopMono, linearMapZeroApply])
    (by induction s using OnePoint.rec <;>
      simp [Fin.forall_fin_two, onePointZMod_36, pointVector, evalEqZero_13, pointCovector])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 1).2⟩
def onePointZMod_29 (s : OnePoint (ZMod p)) : eventuallyFixingGL p := (existsOnePointRec s).choose
theorem onePointZModEq (s : OnePoint (ZMod p)) : (onePointZMod_29 s).1 (e p 0) = pointVector s :=
  (existsOnePointRec s).choose_spec.1
theorem onePointZModEq_2 (s : OnePoint (ZMod p)) : (onePointZMod_29 s).1 (e p 1) = evalEqZero_13 s :=
  (existsOnePointRec s).choose_spec.2.1
theorem finsuppLapplyIdentity_8 (s : OnePoint (ZMod p)) : toLinearMapOnePoint (onePointZMod_29 s) (coordFunctional p 1) = pointCovector s :=
  (existsOnePointRec s).choose_spec.2.2
theorem submoduleIdentity_76 (s : OnePoint (ZMod p)) :
    Submodule.span (ZMod p) {e p 0, e p 1} = Submodule.span (ZMod p) {pointVector s, evalEqZero_13 s} := by
  induction s using OnePoint.rec with
  | infty => simp only [pointVector, evalEqZero_13]; rw [Set.pair_comm]
  | coe s =>
    simp only [pointVector, evalEqZero_13]
    apply le_antisymm <;>
      simp only [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff,
        SetLike.mem_coe, Submodule.mem_span_pair] <;>
      exact ⟨⟨1, s, by module⟩, ⟨0, -1, by module⟩⟩
theorem linearIndependentZMod_9 : LinearIndependent (ZMod p) ![e p 0, e p 1] := by
  refine LinearIndependent.pair_iff.2 fun s t h =>
    ⟨by simpa using congrArg (coordFunctional p 0) h, by simpa using congrArg (coordFunctional p 1) h⟩

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
open PointHyperplaneModel
theorem submoduleIdentityEqvEq (X : PointHyperplaneModel a) (s : OnePoint (ZMod p)) : X.V = X.F (pointVector s) ⊞₂ X.F (evalEqZero_13 s) :=
  X.smulEqCongEq linearIndependentZMod_9 (submoduleIdentity_76 s)
theorem boxIdentityBoxConditionEq {X Y : PointHyperplaneModel a} (h : Eqv X Y) : X.V = Y.V :=
  congrArg₂ (· ⊞₂ ·) h.1 (h.F (valueNeZero_3 1))
theorem flatMemEq (t : ℝ≥0) (X : PointHyperplaneModel a) : (t • X).V = t • X.V := (boxIdentity t _ _).symm
theorem topParEq {X Y Z : PointHyperplaneModel a} (h : IsBoxSum X Y Z) : Z.V = X.V ⊞₂ Y.V := by
  have o (U : PointHyperplaneModel a) (i : ℕ) : L2Filtration.IsOpposite (U.f i) (U.h i) := U.valueEqZero_32 (eventuallyGtAtTopMono i) (by simp)
  have k {U W : PointHyperplaneModel a} (hc : Compatible U W) (i j : ℕ) : W.IsBalancedAt j (U.f i) :=
    hc.impTopSmulEq (eventuallyGtAtTopMono j) (by simp) (valueNeZero_3 i) (by
      rcases eq_or_ne j i with rfl | hji
      exacts [Or.inr ⟨1, (one_smul _ _).symm⟩, Or.inl (by simp [hji])])
  show Z.F (e p 0) ⊞₂ Z.F (e p 1) = (X.f 0 ⊞₂ X.f 1) ⊞₂ (Y.f 0 ⊞₂ Y.f 1)
  rw [h.F (valueNeZero_3 0), h.F (valueNeZero_3 1),
    ← (o Y 1).elimShiftEq ((o Y 1).stepInProof (k h.1 0 1) (k Y.topConstSmul 0 1)) (k h.1 1 1),
    (o X 1).elimShiftEq (k X.topConstSmul 0 1) (k h.1.symm 0 1), boxMidIdentityEq (Y.f 0) (X.f 1),
    ← (o Y 0).elimShiftEq (k h.1 0 0) (k h.1 1 0),
    (o Y 1).elimShiftEq ((o Y 1).stepInProof (k h.1 0 1) (k h.1 1 1)) (k Y.topConstSmul 0 1)]
theorem distLeReal_2 {X Y : PointHyperplaneModel a} (h : Compatible X Y) : dist X.V Y.V ≤ 2 * dist (X.f 0) (Y.f 0) := by
  have hs : dist (X.F (e p 1)) (Y.F (e p 1)) = dist (X.f 0) (Y.f 0) := by
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [integrableOnEqIoi, integrableOnEqIoi, X.powIdentity_12 (valueNeZero_3 1), Y.powIdentity_12 (valueNeZero_3 1), h.matrixEqIntegral (valueNeZero_3 1)]
  exact (distBound _ _ _ _).trans_eq (by rw [hs]; ring)
open Classical in
theorem setoidEqPow (X : PointHyperplaneModel a) (s : OnePoint (ZMod p)) :
    radius (X.pointFiltration s) ^ 2 = radius (X.f 0) ^ 2 / 2 := by
  rw [← matrixEqPow, ← matrixEqPow, X.topConstSmul.matrixIdentity_87 s s]; simp [pairing]

end Frames

end ArithmeticProofFramework.ResidueGeometry.PerfectRingOnePointTheory
