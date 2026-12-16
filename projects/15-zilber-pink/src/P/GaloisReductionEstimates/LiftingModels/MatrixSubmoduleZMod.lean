module

public import P.PrimeDigitModels.WeightApproximation.SubmoduleMatrixCondition

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
export _root_.ArithmeticProofFramework.ResidueGeometry.LevelLift (unfoldFderivEqEq unionIdentity_3 isClosedBox subfieldGe generalPosition_2 subringInProof_29)
export _root_.ArithmeticProofFramework.ResidueGeometry.LevelLift (topInProof_4)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (grpOver distMeasureLeDist distMeasureNonneg distMeasureBound conePairing_eq_entropy_of_isDeterminedBy matrixBound_28)
export _root_.ArithmeticProofFramework.ResidueGeometry (grpOverBound_2)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry _root_.ArithmeticProofFramework.ResidueGeometry.LevelLift

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

abbrev submoduleZMod_9 (p j a b : ℕ) : MixedSampleSpace → ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)) := pairVariables (submoduleZMod_6 p j a) (submoduleZMod_6 p j b)

def submoduleZMod_60 (p j a b : ℕ) [Fact p.Prime] : MixedSampleSpace → (Fin (j + 1) → ZMod p) × (Fin (j + 1) → ZMod p) :=
  Prod.map (zMod_30 p (j + 1)) (zMod_30 p (j + 1)) ∘ submoduleZMod_9 p j a b

def submoduleZMod_24 (W : ResidueGaussianGeometry p) (j m m' : ℕ) : W.M.F :=
  generalPosition_2 W (flatInProof p j 0 1 ∪ flatInProof p j m m') (submoduleZMod_9 p j 0 1) (submoduleZMod_9 p j m m')

def submoduleZModMatrix_2 (W : ResidueGaussianGeometry p) (j m m' : ℕ) : W.M.F :=
  generalPosition_2 W (flatInProof p j 0 1 ∪ flatInProof p j m m') (submoduleZMod_60 p j 0 1) (submoduleZMod_60 p j m m')

def submoduleZModMatrix (j : ℕ) (θ : ℝ≥0) (u : W.M.F) (i : ℕ) : W.M.F := u ⊞₂ θ • submoduleZMod_24 W j (2 * i + 2) (2 * i + 3)

def matrixSubmoduleZMod_2 (W : ResidueGaussianGeometry p) (j : ℕ) : W.M.F := truncEntropySum W (j + 1) (submoduleZMod_6 p j 0) ⊞₂ truncEntropySum W (j + 1) (submoduleZMod_6 p j 1)

theorem generalPositionSubmoduleZMod_3 {a b : ℕ} (h : a ≠ b) : GeneralPositionImpl (flatInProof p j a b) (submoduleZMod_60 p j a b) := by
  unfold submoduleZMod_60
  exact (generalPositionSubmoduleZMod h).bijectiveGtSmoothCurve ((zMod_30 p (j + 1)).bijective.prodMap (zMod_30 p (j + 1)).bijective)

theorem singleIdentityEqSubmoduleZMod (D : PrimeDigitModel W) (γ γ' : ℕ → ℝ → ℝ≥0) (a b : ℕ) :
    singleIdentity_2 (zMod_16 D γ) (zMod_16 D γ') (submoduleZMod_60 p j a b) =
      digitFiltration D (j + 1) γ (submoduleZMod_6 p j a) ⊞₂ digitFiltration D (j + 1) γ' (submoduleZMod_6 p j b) := by
  simp only [singleIdentity_2, zMod_16, submoduleZMod_60]
  congr 2 <;> funext ω <;> simp [Function.comp]

omit [Fact p.Prime] in
theorem rangeImageInclusion {a b d : ℕ} (ha : a < d) (hb : b < d) :
    flatInProof p j a b ⊆ coordIndices (p ^ (j + 1)) evenEmbedding d := by
  intro x hx
  simp only [flatInProof, coordIndices, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_range] at hx ⊢
  rcases hx with rfl | rfl
  exacts [⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩]

theorem addGt_2 {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {e e' : MixedSampleSpace → Γ} (h : IsUniformLocal (pairVariables e e')) :
    IsUniformLocal (pairVariables (fun ω => e ω + e' ω) e') := by
  have hf : Function.Bijective fun q : Γ × Γ => (q.1 + q.2, q.2) :=
    Function.bijective_iff_has_inverse.2 ⟨fun q => (q.1 - q.2, q.2), fun q => by simp,
        fun q => by simp⟩
  exact equivOfBijective h hf

private theorem xInProof_8 {A B C : Type} {a : MixedSampleSpace → A} {b : MixedSampleSpace → B} (f : A → B → C) :
    IsDeterminedBy (fun ω => f (a ω) (b ω)) (pairVariables a b) :=
  fun _ _ h => congrArg (fun q : A × B => f q.1 q.2) h

private theorem submoduleMatrixMono_2 {Z : MixedSampleSpace → ZMod (p ^ (j + 1))} (hZImpl : Loc Z) {a b : ℕ} (hab : a ≠ b)
    (h : IsDeterminedBy Z (pairVariables (submoduleZMod_6 p j a) (submoduleZMod_6 p j b))) : RenamingDisjointCondition (flatInProof p j a b) (entropyFiltration W Z) :=
  ((submoduleMatrix_3 hZImpl).mono h).renamingZIdentity (generalPositionSubmoduleZMod hab).mvPolynomialEqZero

private theorem submoduleZMod_99 (c c' : ZMod p) (a b : ℕ) :
    IsDeterminedBy (natDegreeNeEval_2 c c' (submoduleZMod_6 p j a) (submoduleZMod_6 p j b)) (pairVariables (submoduleZMod_6 p j a) (submoduleZMod_6 p j b)) :=
  xInProof_8 fun x y => (zMod_30 p (j + 1)).symm (c • zMod_30 p (j + 1) x + c' • zMod_30 p (j + 1) y)

private theorem submoduleZMod_104 (a b : ℕ) : IsDeterminedBy (submoduleZMod_60 p j a b) (submoduleZMod_9 p j a b) := by
  unfold submoduleZMod_60; exact dependsOnGt _ _

private theorem submoduleZMod_103 (a b : ℕ) : IsDeterminedBy (submoduleZMod_9 p j a b) (submoduleZMod_60 p j a b) := fun ω ω' h => by
  simpa [submoduleZMod_60] using congrArg (Prod.map (zMod_30 p (j + 1)).symm (zMod_30 p (j + 1)).symm) h

variable [W.IsDense] {d : ℕ} {Ξ hyInProof_2 : W.M.F}

private theorem submoduleZModEqSpanRange (D : PrimeDigitModel W) : entropyFiltration W (submoduleZMod_60 p j 0 1) =
    digitFiltration D (j + 1) (fun _ => 1) (submoduleZMod_6 p j 0) ⊞₂ digitFiltration D (j + 1) (fun _ => 1) (submoduleZMod_6 p j 1) := by
  rw [spanRangeIdentity_2 (generalPositionSubmoduleZMod_2 0).valuationIdentity_2, spanRangeIdentity_2 (generalPositionSubmoduleZMod_2 1).valuationIdentity_2,
    ← ((generalPositionSubmoduleZMod_2 0).pEqZero (generalPositionSubmoduleZMod_2 1)
      (Finset.disjoint_singleton.2 (iffInjectivePrime.not.2 zero_ne_one)) |> entropyFiltration_pair_and_orthogonal_of_indep).1]
  exact leAntisymmSetoidBoundEq (submoduleZMod_104 0 1) (submoduleZMod_103 0 1)

theorem SubmoduleMatrixCondition_3.submoduleZMod_91 (R : SubmoduleMatrixCondition_3 W j d Ξ hyInProof_2) {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (entropyFiltration W (natDegreeNeEval_2 1 1 (submoduleZMod_6 p j a) (submoduleZMod_6 p j b))) := by
  obtain ⟨D⟩ := nonempty_primeDigitModel (W := W)
  have hU : IsUniformLocal (natDegreeNeEval_2 (1 : ZMod p) 1 (submoduleZMod_6 p j a) (submoduleZMod_6 p j b)) :=
    (indepGt_5 (zModInjectiveIffBijective one_ne_zero 1 (generalPositionSubmoduleZMod hab).valuationIdentity_2)).1
  have h := R.zMod_3 D (fun _ => 1) (fun _ => IsBoundedWeight.const 1) _ hU fun i hi => by
    rw [zModIdentity_14 1 1 _ _ hi]
    intro ω ω' h
    have ha' := congrFun h ⟨a, ha⟩
    have hb' := congrFun h ⟨b, hb⟩
    simp only at ha' hb'
    simp [ha', hb']
  rwa [spanRangeIdentity_2 hU] at h

omit [W.IsDense] in
theorem SubmoduleMatrixCondition_3.submoduleZMod_35 (R : SubmoduleMatrixCondition_3 W j d Ξ hyInProof_2) (D : PrimeDigitModel W) {γ : ℕ → ℝ → ℝ≥0}
    (hγ : ∀ i, IsBoundedWeight p (γ i)) {a : ℕ}
    (ha : a < d) : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (digitFiltration D (j + 1) γ (submoduleZMod_6 p j a)) := by
  refine R.zMod_3 D γ hγ _ (generalPositionSubmoduleZMod_2 a).valuationIdentity_2 fun i _ ω ω' h => ?_
  have := congrFun h ⟨a, ha⟩
  simpa using this

theorem SubmoduleMatrixCondition_3.submoduleZModGt_11 (R : SubmoduleMatrixCondition_3 W j d Ξ hyInProof_2) (hp : 3 ≤ p) {a b : ℕ} (ha : a < d) (hb : b < d)
    (hab : a ≠ b) :
    IsAsymptotic Ξ (entropyFiltration W fun ω => submoduleZMod_6 p j a ω + submoduleZMod_6 p j b ω) (entropyFiltration W (natDegreeNeEval_2 1 1 (submoduleZMod_6 p j a) (submoduleZMod_6 p j b))) := by
  have hU := (generalPositionSubmoduleZMod (p := p) (j := j) hab).valuationIdentity_2
  have hP : IsUniformLocal (natDegreeNeEval_2 (1 : ZMod p) 1 (submoduleZMod_6 p j a) (submoduleZMod_6 p j b)) :=
      (indepGt_5 (zModInjectiveIffBijective one_ne_zero 1 hU)).1
  have hS : IsUniformLocal fun ω => submoduleZMod_6 p j a ω + submoduleZMod_6 p j b ω := (indepGt_5 (addGt_2 hU)).1
  unfold IsAsymptotic
  rw [R.two a ha b hb hab _ _ (submoduleMatrixMono_2 hS.1 hab (xInProof_8 (· + ·)))
    (submoduleMatrixMono_2 hP.1 hab (submoduleZMod_99 1 1 a b))]
  exact matrixGtAdd_2 hp hU

theorem SubmoduleMatrixCondition_3.submoduleZMod_89 (R : SubmoduleMatrixCondition_3 W j d Ξ hyInProof_2) (hp : 3 ≤ p) {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m' ∧ m ≠ m')
    (hd : m < d ∧ m' < d)
    {u b : W.M.F} (hu : IsFixedByStabilizer (submoduleZMod_9 p j 0 1) u) (hb : IsFixedByStabilizer (submoduleZMod_9 p j 0 1) b) (cardFactorial : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 b)
    (isOpenMemTarget : IsAsymptotic (matrixSubmoduleZMod_2 W j) u b) (θ : ℝ≥0) :
    IsAsymptotic Ξ (u ⊞₂ θ • submoduleZMod_24 W j m m') (b ⊞₂ θ • submoduleZModMatrix_2 W j m m') ∧
      L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (b ⊞₂ θ • submoduleZModMatrix_2 W j m m') := by
  obtain ⟨hMulLtN, hInfApply_2, hmm⟩ := hm
  obtain ⟨hmdImpl, hInfApply⟩ := hd
  have d0 : 0 < d := by omega
  have d1 : 1 < d := by omega
  have hIJ : Disjoint (flatInProof p j 0 1) (flatInProof p j m m') := disjointInProof_3 (by omega)
  have traceEqMul_2 : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (negCoordinateFiltration W (flatInProof p j 0 1 ∪ flatInProof p j m m')) :=
    R.neg _ (Finset.union_subset (rangeImageInclusion d0 d1) (rangeImageInclusion hmdImpl hInfApply))
  have SubmoduleCardCondition_3 := evalIffSmul R.topInProof
  have i0 := (generalPositionSubmoduleZMod (p := p) (j := j) (show 0 ≠ m by omega)).pEqZero
      (generalPositionSubmoduleZMod (show 1 ≠ m' by omega))
    (disjointInProof_3 (by omega))
  have algebraMapIdeal : Indep (fun ω => submoduleZMod_6 p j 0 ω + submoduleZMod_6 p j m ω) (fun ω => submoduleZMod_6 p j 1 ω + submoduleZMod_6 p j m' ω) :=
    i0.mono (xInProof_8 (· + ·)) (xInProof_8 (· + ·))
  have hEvalDistinctEqPull : Indep (natDegreeNeEval_2 (1 : ZMod p) 1 (submoduleZMod_6 p j 0) (submoduleZMod_6 p j m))
      (natDegreeNeEval_2 (1 : ZMod p) 1 (submoduleZMod_6 p j 1) (submoduleZMod_6 p j m')) :=
    i0.mono (submoduleZMod_99 1 1 0 m) (submoduleZMod_99 1 1 1 m')
  have eSImpl : entropyFiltration W (fun ω => submoduleZMod_9 p j 0 1 ω + submoduleZMod_9 p j m m' ω) =
      entropyFiltration W (fun ω => submoduleZMod_6 p j 0 ω + submoduleZMod_6 p j m ω) ⊞₂ entropyFiltration W (fun ω => submoduleZMod_6 p j 1 ω + submoduleZMod_6 p j m' ω) :=
    (entropyFiltration_pair_and_orthogonal_of_indep algebraMapIdeal).1
  have eD : entropyFiltration W (fun ω => submoduleZMod_60 p j 0 1 ω + submoduleZMod_60 p j m m' ω) =
      entropyFiltration W (natDegreeNeEval_2 (1 : ZMod p) 1 (submoduleZMod_6 p j 0) (submoduleZMod_6 p j m)) ⊞₂
        entropyFiltration W (natDegreeNeEval_2 (1 : ZMod p) 1 (submoduleZMod_6 p j 1) (submoduleZMod_6 p j m')) := by
    rw [← (entropyFiltration_pair_and_orthogonal_of_indep hEvalDistinctEqPull).1]
    refine leAntisymmSetoidBoundEq (fun ω ω' h => ?_) (fun ω ω' h => ?_) <;>
      [have e := congrArg (Prod.map (zMod_30 p (j + 1)) (zMod_30 p (j + 1))) h;
        have e := congrArg (Prod.map (zMod_30 p (j + 1)).symm (zMod_30 p (j + 1)).symm) h] <;>
      exact Prod.ext (by simpa [natDegreeNeEval_2, submoduleZMod_60] using congrArg Prod.fst e)
        (by simpa [natDegreeNeEval_2, submoduleZMod_60] using congrArg Prod.snd e)
  have instFintypeInProof : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (entropyFiltration W (fun ω => submoduleZMod_60 p j 0 1 ω + submoduleZMod_60 p j m m' ω)) :=
    eD ▸ SubmoduleCardCondition_3.box _ (R.submoduleZMod_91 d0 hmdImpl (by omega)) _ (R.submoduleZMod_91 d1 hInfApply (by omega))
  have hLamEqLamSubmodule : IsAsymptotic Ξ (entropyFiltration W (fun ω => submoduleZMod_9 p j 0 1 ω + submoduleZMod_9 p j m m' ω))
      (entropyFiltration W (fun ω => submoduleZMod_60 p j 0 1 ω + submoduleZMod_60 p j m m' ω)) := by
    rw [eSImpl, eD]
    refine (matrixInProof_107 R.topInProof (R.submoduleZMod_91 d0 hmdImpl (by omega)) (R.submoduleZMod_91 d1 hInfApply (by omega))
      (R.submoduleZModGt_11 hp d0 hmdImpl (by omega)) (R.submoduleZModGt_11 hp d1 hInfApply (by omega))).2 (le_of_eq ?_)
    rw [(entropyFiltration_pair_and_orthogonal_of_indep algebraMapIdeal).2, (entropyFiltration_pair_and_orthogonal_of_indep hEvalDistinctEqPull).2]
  have hI := generalPositionSubmoduleZMod (p := p) (j := j) zero_ne_one
  have dotProductInProof := hI.evalEqZero (generalPositionSubmoduleZMod hmm) hIJ
  have hSubmoduleLoc : ∀ {Γ : Type} {Z : MixedSampleSpace → Γ}, Loc Z →
      IsDeterminedBy Z (pairVariables (submoduleZMod_9 p j 0 1) (submoduleZMod_9 p j m m')) →
      conePairing (entropyFiltration W Z) (negCoordinateFiltration W (flatInProof p j 0 1 ∪ flatInProof p j m m')) = -radius (entropyFiltration W Z) ^ 2 := by
    intro Γ Z hZImpl hf
    have hon : (FamElimInrDepNilData.cardLeMul (flatInProof p j 0 1 ∪ flatInProof p j m m')).subringInProof_3 (entropyFiltration W Z) :=
      subringInProof_29 dotProductInProof.is ((submoduleMatrix_3 hZImpl).mono hf)
    have := topInProof_4 hon
    rw [dotProductInProof.is.top (W := W), oneSmulDisjointEq] at this
    rw [radius_sq_entropyFiltration_eq_entropy (W := W) hZImpl, ← conePairing_eq_entropy_of_isDeterminedBy (W := W) dotProductInProof.valuationIdentity_2.1 hf]
    unfold RadialMetricAction.IdealIndRenameBindData at this
    linarith [RadialMetricAction.matrixIdentity (entropyFiltration W Z) (negCoordinateFiltration W (flatInProof p j 0 1 ∪ flatInProof p j m m')),
      RadialMetricAction.matrixIdentity (entropyFiltration W Z) (entropyFiltration W (pairVariables (submoduleZMod_9 p j 0 1) (submoduleZMod_9 p j m m')))]
  have liftInProof_8 : Loc fun ω => submoduleZMod_9 p j 0 1 ω + submoduleZMod_9 p j m m' ω := dotProductInProof.valuationIdentity_2.1.rootSharpMordellConjecture (xInProof_8 (· + ·))
  have mvPolynomialLam : IsDeterminedBy (fun ω => submoduleZMod_60 p j 0 1 ω + submoduleZMod_60 p j m m' ω) (pairVariables (submoduleZMod_9 p j 0 1) (submoduleZMod_9 p j m m')) :=
    xInProof_8 fun x y =>
      Prod.map (zMod_30 p (j + 1)) (zMod_30 p (j + 1)) x + Prod.map (zMod_30 p (j + 1)) (zMod_30 p (j + 1)) y
  have tNotMem : IsAsymptotic Ξ (submoduleZMod_24 W j m m') (submoduleZModMatrix_2 W j m m') := by
    refine (matrixInProof_107 R.topInProof instFintypeInProof traceEqMul_2 hLamEqLamSubmodule (leAntisymmTransEq _ _)).2 (le_of_eq ?_)
    rw [hSubmoduleLoc (dotProductInProof.valuationIdentity_2.1.rootSharpMordellConjecture mvPolynomialLam) mvPolynomialLam, hSubmoduleLoc liftInProof_8 (xInProof_8 (· + ·)), hLamEqLamSubmodule.castGtNeSec.2.1]
  have hBoxIdentity_6 : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (submoduleZModMatrix_2 W j m m') := SubmoduleCardCondition_3.box _ instFintypeInProof _ traceEqMul_2
  have finrankInProof_3 : IsAsymptotic Ξ u b := by
    unfold IsAsymptotic; rwa [R.two 0 d0 1 d1 zero_ne_one u b (hu.renamingZIdentity hI.mvPolynomialEqZero) (hb.renamingZIdentity hI.mvPolynomialEqZero)]
  have hSubmoduleZModIdentity_10 : entropyFiltration W (submoduleZMod_60 p j 0 1) = entropyFiltration W (submoduleZMod_9 p j 0 1) := leAntisymmSetoidBoundEq (submoduleZMod_104 0 1) (submoduleZMod_103 0 1)
  have hSubmoduleZModEqBy_2 : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (entropyFiltration W (submoduleZMod_9 p j 0 1)) := by
    obtain ⟨D⟩ := nonempty_primeDigitModel (W := W)
    rw [← hSubmoduleZModIdentity_10, submoduleZModEqSpanRange D]
    exact SubmoduleCardCondition_3.box _ (R.submoduleZMod_35 D (fun _ => IsBoundedWeight.const 1) d0) _
        (R.submoduleZMod_35 D (fun _ => IsBoundedWeight.const 1) d1)
  have hMatrixIdentity_32 := matrixBound_28 R.topInProof cardFactorial hSubmoduleZModEqBy_2 (x := u)
  rw [show asymptoticDist Ξ u b = 0 from finrankInProof_3, zero_mul, add_zero] at hMatrixIdentity_32
  obtain ⟨B, hB, hNatDegreeLeN_3⟩ := (unionIdentity_3 (W := W) hI (generalPositionSubmoduleZMod hmm) hIJ).1
  obtain ⟨B', hB', hHBUnionIdentity⟩ := (unionIdentity_3 (W := W) (generalPositionSubmoduleZMod_3 zero_ne_one) (generalPositionSubmoduleZMod_3 hmm) hIJ).1
  have algebraMapInProof_157 : IsFixedByStabilizer (submoduleZMod_60 p j 0 1) b := hb.mono (submoduleZMod_103 0 1)
  have pu := topInProof_4 (subringInProof_29 hB hu)
  have pb := topInProof_4 (subringInProof_29 hB' algebraMapInProof_157)
  unfold RadialMetricAction.IdealIndRenameBindData at pu pb
  rw [hB.top, hNatDegreeLeN_3] at pu
  rw [hB'.top, hHBUnionIdentity, hSubmoduleZModIdentity_10] at pb
  refine ⟨(matrixInProof_107 R.topInProof cardFactorial (SubmoduleCardCondition_3.smul θ _ hBoxIdentity_6) finrankInProof_3 (subfieldGe tNotMem θ)).2 ?_,
    SubmoduleCardCondition_3.box _ cardFactorial _ (SubmoduleCardCondition_3.smul θ _ hBoxIdentity_6)⟩
  rw [RadialMetricAction.matrixIdentity_2, RadialMetricAction.matrixIdentity_2]
  exact mul_le_mul_of_nonneg_left (by unfold submoduleZMod_24 submoduleZModMatrix_2; linarith) θ.coe_nonneg

omit [W.IsDense] in
theorem boxZeroNeOne {u : W.M.F} (hu : IsFixedByStabilizer (submoduleZMod_9 p j 0 1) u) (θ : ℝ≥0) (i : ℕ) :
    RenamingDisjointCondition (flatInProof p j 0 1 ∪ flatInProof p j (2 * i + 2) (2 * i + 3)) (submoduleZModMatrix j θ u i) := by
  have C := (isClosedInProof (X := W.M.F) (flatInProof p j 0 1 ∪ flatInProof p j (2 * i + 2) (2 * i + 3))).1
  exact C.box _ ((hu.renamingZIdentity (generalPositionSubmoduleZMod (by omega)).mvPolynomialEqZero).mono Finset.subset_union_left) _
    (C.smul θ _ (isClosedBox (generalPositionSubmoduleZMod (by omega)) (generalPositionSubmoduleZMod (by omega))
      (disjointInProof_3 (by omega))))

theorem logHeightLeFinrank_3 (D : PrimeDigitModel W) (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedWeight p (γ i))
    (hγ' : ∀ i, IsBoundedWeight p (γ' i)) (θ : ℝ≥0) {u ξ : W.M.F} (hu : IsFixedByStabilizer (submoduleZMod_9 p j 0 1) u)
    (isOpenMemTarget : IsAsymptotic (matrixSubmoduleZMod_2 W j) u (digitFiltration D (j + 1) γ (submoduleZMod_6 p j 0) ⊞₂ digitFiltration D (j + 1) γ' (submoduleZMod_6 p j 1)))
    (hξ : ξ = digitFiltration D (j + 1) (γ - fun _ _ => θ) (submoduleZMod_6 p j 0) ⊞₂
      digitFiltration D (j + 1) (γ' - fun _ _ => θ) (submoduleZMod_6 p j 1)) :
    ∃ C : ℝ, ∀ m N : ℕ, ∃ r, 0 ≤ r ∧
      radius (grpOver (fun i => submoduleZModMatrix j θ u (m + i)) N) ^ 2 + r ^ 2 ≤ radius ξ ^ 2 + C / (N + 1) ∧
      ∀ x, RenamingDisjointCondition (flatInProof p j 0 1) x →
        asymptoticDist (matrixSubmoduleZMod_2 W j) x ξ ≤ dist x (grpOver (fun i => submoduleZModMatrix j θ u (m + i)) N) + r + √(C / (N + 1)) := by
  have inlInProof_2 := generalPositionSubmoduleZMod_3 (p := p) (j := j) zero_ne_one
  have hU := (generalPositionSubmoduleZMod (p := p) (j := j) zero_ne_one).valuationIdentity_2
  have hs : ∀ {g : ℕ → ℝ → ℝ≥0}, (∀ i, IsBoundedWeight p (g i)) →
      (∀ i, IsBoundedWeight p ((g - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i)) ∧
        ∀ i, IsBoundedWeight p ((g ⊓ fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun h => ⟨fun i => (h i).intermediateFieldGt measurable_const, fun i => (h i).min measurable_const⟩
  obtain ⟨hα, hβ⟩ := hs hγ
  obtain ⟨hα', hβ'⟩ := hs hγ'
  have h1 : ∀ i, IsBoundedWeight p ((fun _ => 1 : ℕ → ℝ → ℝ≥0) i) := fun _ => IsBoundedWeight.const 1
  have PolynomialEvalCondition := (zMod_64 (n := j + 1) D hγ θ).singleIdentity_2 (zMod_64 (n := j + 1) D hγ' θ)
  have hMatrixDistinct := singleIdentityEqSubmoduleZMod (j := j) D (γ ⊓ fun _ _ => θ) (γ' ⊓ fun _ _ => θ) 0 1
  set PrimrecConstCondition := singleIdentity_2 (zMod_16 (n := j + 1) D (γ ⊓ fun _ _ => θ)) (zMod_16 D (γ' ⊓ fun _ _ => θ)) with hAevalEqZero
  have hb : digitFiltration D (j + 1) γ (submoduleZMod_6 p j 0) ⊞₂ digitFiltration D (j + 1) γ' (submoduleZMod_6 p j 1) =
      ξ ⊞₂ PrimrecConstCondition (submoduleZMod_60 p j 0 1) := by
    rw [hξ, hMatrixDistinct, ← (addEqMatrix D hα hα' hβ hβ' hU).1]
    congr 2 <;> funext i μ <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.inf_apply] <;>
      [rcases le_total (γ i μ) θ with h | h; rcases le_total (γ' i μ) θ with h | h] <;>
          simp [h, tsub_add_cancel_of_le, tsub_eq_zero_of_le]
  have hToRingEquivIdentity : IsFixedByStabilizer (submoduleZMod_60 p j 0 1) ξ := by
    rw [hξ, ← singleIdentityEqSubmoduleZMod]
    exact submoduleMatrix_18 (zMod_77 D hα).eqv (zMod_77 D hα').eqv inlInProof_2.valuationIdentity_2
  have hip : θ * conePairing ξ (entropyFiltration W (submoduleZMod_60 p j 0 1)) ≤ conePairing ξ (PrimrecConstCondition (submoduleZMod_60 p j 0 1)) := by
    rw [submoduleZModEqSpanRange D, hMatrixDistinct, hξ, (addEqMatrix D hα hα' h1 h1 hU).2, (addEqMatrix D hα hα' hβ hβ' hU).2,
      (spanRangeIdentity hα h1 0 (generalPositionSubmoduleZMod_2 0).valuationIdentity_2).2.2, (spanRangeIdentity hα' h1 0 (generalPositionSubmoduleZMod_2 1).valuationIdentity_2).2.2,
      (spanRangeIdentity hα hβ 0 (generalPositionSubmoduleZMod_2 0).valuationIdentity_2).2.2, (spanRangeIdentity hα' hβ' 0 (generalPositionSubmoduleZMod_2 1).valuationIdentity_2).2.2]
    apply le_of_eq
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
        rw [← MeasureTheory.integral_const_mul] <;>
      congr 1 <;> funext μ <;> simp only [Pi.sub_apply, Pi.inf_apply]
    all_goals
      rcases le_total (γ i μ) θ with h | h <;> rcases le_total (γ' i μ) θ with h' | h' <;>
        simp [tsub_eq_zero_of_le, h, h', mul_comm]
  refine ⟨radius (singleIdentity_2 (zMod_16 (n := j + 1) D ((fun _ _ => θ) - γ)) (zMod_16 D ((fun _ _ => θ) - γ'))
      (submoduleZMod_60 p j 0 1)) ^ 2, fun m N => ?_⟩
  obtain ⟨Ξ, hyInProof_2, R⟩ := existsSubmoduleZModSubgroupZMod W j (2 * (m + N) + 4)
  have B := PolynomialEvalCondition.grpOver inlInProof_2 (J := fun i => flatInProof p j (2 * (m + i) + 2) (2 * (m + i) + 3))
    (w := fun i => submoduleZMod_60 p j (2 * (m + i) + 2) (2 * (m + i) + 3)) (fun i => generalPositionSubmoduleZMod_3 (by omega))
    (fun i => disjointInProof_3 (by omega)) (fun i i' h => disjointInProof_3 (by omega)) hToRingEquivIdentity hip N
  have cardFactorial : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (ξ ⊞₂ PrimrecConstCondition (submoduleZMod_60 p j 0 1)) :=
    hb ▸ (evalIffSmul R.topInProof).box _ (R.submoduleZMod_35 D hγ (by omega)) _ (R.submoduleZMod_35 D hγ' (by omega))
  have hbf : IsFixedByStabilizer (submoduleZMod_9 p j 0 1) (ξ ⊞₂ PrimrecConstCondition (submoduleZMod_60 p j 0 1)) := by
    rw [← hb, ← singleIdentityEqSubmoduleZMod]
    exact (submoduleMatrix_18 (zMod_77 D hγ).eqv (zMod_77 D hγ').eqv inlInProof_2.valuationIdentity_2).mono (submoduleZMod_104 0 1)
  have signIdentity_2 : IsAsymptotic (matrixSubmoduleZMod_2 W j) u (ξ ⊞₂ PrimrecConstCondition (submoduleZMod_60 p j 0 1)) := hb ▸ isOpenMemTarget
  let y : ℕ → W.M.F := fun i => if i ≤ N then (ξ ⊞₂ PrimrecConstCondition (submoduleZMod_60 p j 0 1)) ⊞₂ θ • generalPosition_2 W (flatInProof p j 0 1 ∪
    flatInProof p j (2 * (m + i) + 2) (2 * (m + i) + 3)) (submoduleZMod_60 p j 0 1)
      (submoduleZMod_60 p j (2 * (m + i) + 2) (2 * (m + i) + 3)) else 0
  let x : ℕ → W.M.F := fun i => if i ≤ N then submoduleZModMatrix j θ u (m + i) else 0
  have hxy : ∀ i, IsAsymptotic Ξ (x i) (y i) ∧ L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (y i) := fun i => by
    by_cases hi : i ≤ N
    · simp only [x, y, if_pos hi]
      exact R.submoduleZMod_89 hp ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩ hu hbf cardFactorial signIdentity_2 θ
    · simp only [x, y, if_neg hi]
      exact ⟨leAntisymmTransEq _ _, (evalIffSmul R.topInProof).zero⟩
  have mulIdentityEqMatrix := grpOverBound_2 R.topInProof (fun i => (hxy i).2) (fun i => (hxy i).1) N
  have ex : grpOver x N = grpOver (fun i => submoduleZModMatrix j θ u (m + i)) N := unfoldFderivEqEq fun i hi => if_pos hi
  have eyImpl := unfoldFderivEqEq (u := y) (N := N) fun i hi => if_pos hi
  rw [ex] at mulIdentityEqMatrix
  rw [← eyImpl] at B
  refine ⟨asymptoticDist Ξ (grpOver (fun i => submoduleZModMatrix j θ u (m + i)) N) (grpOver y N), distMeasureNonneg _ _ _,
    by nlinarith [B.1, mulIdentityEqMatrix], ?_⟩
  intro z hz
  have hMulNeMulNeZero_3 : RenamingDisjointCondition (flatInProof p j 0 1) ξ := hToRingEquivIdentity.renamingZIdentity inlInProof_2.mvPolynomialEqZero
  have e2 : asymptoticDist (matrixSubmoduleZMod_2 W j) z ξ = asymptoticDist Ξ z ξ :=
    (R.two 0 (by omega) 1 (by omega) zero_ne_one z ξ hz hMulNeMulNeZero_3).symm
  have ltOfLeOfNeSubAddCancel := Real.abs_le_sqrt B.2
  rw [abs_of_nonneg dist_nonneg] at ltOfLeOfNeSubAddCancel
  linarith [distMeasureBound Ξ z (grpOver (fun i => submoduleZModMatrix j θ u (m + i)) N) ξ,
    distMeasureBound Ξ (grpOver (fun i => submoduleZModMatrix j θ u (m + i)) N) (grpOver y N) ξ,
    distMeasureLeDist Ξ z (grpOver (fun i => submoduleZModMatrix j θ u (m + i)) N), distMeasureLeDist Ξ (grpOver y N) ξ]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
