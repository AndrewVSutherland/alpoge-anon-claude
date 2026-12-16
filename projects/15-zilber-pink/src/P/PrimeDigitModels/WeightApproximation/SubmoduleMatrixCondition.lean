module

public import P.PrimeDigitModels.DigitModelConstruction.FlatEqv
public import P.PrimeDigitModels.StableGLModPrimePower.Congr

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
export _root_.ArithmeticProofFramework.ResidueGeometry.LevelLift (GeneralPositionImpl spanIdentity_6 distMeasureIdentity_3 evalIffSmul leAntisymmTransEq oneSmulDisjointEq)
export _root_.ArithmeticProofFramework.ResidueGeometry.LevelLift (evalIffSmul_2)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory (setoidIff locSubmoduleSize)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (matrixIdentity_97 matrixConditionMembership spanIdentity_4 isClosedInProof asymptoticDist isRatLeSqrt)
export _root_.ArithmeticProofFramework.ResidueGeometry (coordInProof rangeImageGtCoord submoduleSize_4 iffCardSubmoduleIndep)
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

theorem powBoundInProof_21 (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)
theorem zModGt_6 {R : Type} [CommRing R] [Fintype R] {E₁ E₂ : MixedSampleSpace → R} (h : IsUniformLocal (pairVariables E₁ E₂))
    {g : Matrix (Fin 2) (Fin 2) R} (hg : IsUnit g) :
    IsUniformLocal (pairVariables (natDegreeNeEval (g 0) ![E₁, E₂]) (natDegreeNeEval (g 1) ![E₁, E₂])) := by
  convert equivOfBijective h (f := fun x => (g.mulVec ![x.1, x.2] 0, g.mulVec ![x.1, x.2] 1))
    (Finite.injective_iff_bijective.1 fun x y e => by
      have := Matrix.mulVec_injective_of_isUnit hg (funext fun i => by
        fin_cases i; exacts [congrArg Prod.fst e, congrArg Prod.snd e])
      exact Prod.ext (congrFun this 0) (congrFun this 1)) using 1
  funext ω
  simp [natDegreeNeEval, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
private theorem zModEqOne_17 : digitAt p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
  haveI : Fact (1 < p ^ (j + 1)) := ⟨powBoundInProof_21 p j⟩
  simp [digitAt, ZMod.val_one]
section EtaleCoordinates
variable [W.IsDense] (D : PrimeDigitModel W) {E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))}
theorem isUnitEqDomain (hp : 3 ≤ p) (h : IsUniformLocal (pairVariables E₁ E₂))
    {g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))}
    (hg : IsUnit g) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedWeight p (γ i)) (hγ' : ∀ i, IsBoundedWeight p (γ' i)) :
    IsAsymptotic (truncEntropySum W (j + 1) E₁ ⊞₂ truncEntropySum W (j + 1) E₂)
      (digitFiltration D (j + 1) γ (natDegreeNeEval (g 0) ![E₁, E₂]) ⊞₂ digitFiltration D (j + 1) γ' (natDegreeNeEval (g 1) ![E₁, E₂]))
      (digitFiltration D (j + 1) γ (natDegreeNeEval_2 (digitAt p 0 (g 0 0)) (digitAt p 0 (g 0 1)) E₁ E₂) ⊞₂
        digitFiltration D (j + 1) γ' (natDegreeNeEval_2 (digitAt p 0 (g 1 0)) (digitAt p 0 (g 1 1)) E₁ E₂)) := by
  obtain ⟨u₀, u₁, -⟩ := indepIff.1 (zModGt_6 h hg)
  have := chartImpl (D := D) (finTwoArrowEquivFinCasesGt_2 h) g hg ![γ, γ'] (fun α => by fin_cases α <;> assumption)
    (fun α => digitFiltration D (j + 1) (![γ, γ'] α) (natDegreeNeEval (g α) ![E₁, E₂]))
    (fun α => by fin_cases α; exacts [(spanRange_5 hγ).eqv.aevalEqU u₀, (spanRange_5 hγ').eqv.aevalEqU u₁])
    (fun α => leAntisymmTransEq _ _) hp
  simp [spanUniv_4, spanIdentity_6] at this
  convert this using 2 <;>
  · unfold digitFiltration
    refine spanIdentity fun i hi => ?_
    rw [zModIdentity_14 _ _ _ _ (Finset.mem_range.1 hi)]
    congr 1
    funext ω
    simp [submoduleZMod_14, natDegreeNeEval, Fin.sum_univ_two]
theorem matrixGtAdd_2 (hp : 3 ≤ p) (h : IsUniformLocal (pairVariables E₁ E₂)) : IsAsymptotic (truncEntropySum W (j + 1) E₁ ⊞₂ truncEntropySum W (j + 1) E₂)
    (entropyFiltration W fun ω => E₁ ω + E₂ ω) (entropyFiltration W (natDegreeNeEval_2 1 1 E₁ E₂)) := by
  obtain ⟨D⟩ := nonempty_primeDigitModel (W := W)
  have d₀ : digitAt p 0 (0 : ZMod (p ^ (j + 1))) = 0 := by simp [digitAt]
  have hg : IsUnit (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) := by
    simp [Matrix.isUnit_iff_isUnit_det]
  obtain ⟨u₀, u₁, -⟩ := indepIff.1 (zModGt_6 h hg)
  have v₀ := (indepIff.1 (zModInjectiveIffBijective one_ne_zero 1 h)).1
  have v₁ := (indepIff.1 (zModInjectiveIffBijective one_ne_zero 0 h)).1
  have := isUnitEqDomain D hp h hg (γ := fun _ => 1) (γ' := 0) (fun _ => IsBoundedWeight.const 1)
    (fun _ => IsBoundedWeight.const 0)
  simp [zModEqOne_17, d₀] at this u₀ u₁
  rw [valueEqZero_78 D u₁, valueEqZero_78 D v₁, boxEqTop, boxEqTop, spanRangeIdentity_2 u₀, spanRangeIdentity_2 v₀] at this
  convert this using 2
  funext ω
  simp [natDegreeNeEval, Fin.sum_univ_two]
end EtaleCoordinates

abbrev oneLeMulOfOneLeOfOneLe_2 (p j l : ℕ) : MixedAlphabetIndex := coordIndex (p ^ (j + 1)) (evenEmbedding l)
abbrev submoduleZMod_6 (p j l : ℕ) : MixedSampleSpace → ZMod (p ^ (j + 1)) := evenForm (basisVec l : VectorModPow p j)
def flatInProof (p j a b : ℕ) : Finset MixedAlphabetIndex := {oneLeMulOfOneLeOfOneLe_2 p j a} ∪ {oneLeMulOfOneLeOfOneLe_2 p j b}

omit [Fact p.Prime] in
theorem iffInjectivePrime {a b : ℕ} : oneLeMulOfOneLeOfOneLe_2 p j a = oneLeMulOfOneLeOfOneLe_2 p j b ↔ a = b :=
  ⟨fun e => evenEmbedding.injective (congrArg Prod.snd e :), fun e => e ▸ rfl⟩
omit [Fact p.Prime] in
theorem submoduleZModEqCoord (l : ℕ) : submoduleZMod_6 p j l = coordVar _ (evenEmbedding l) := finsuppEqCoord evenEmbedding l
theorem zModEqFinsupp (l : ℕ) : reduceModP (basisVec l : VectorModPow p j) = Finsupp.single l 1 := by
  rw [reduceModP, Finsupp.mapRange_single, zModEqOne_17]
theorem zModNeZero_2 (l : ℕ) : reduceModP (basisVec l : VectorModPow p j) ≠ 0 := by
  rw [zModEqFinsupp]
  exact Finsupp.single_ne_zero.2 one_ne_zero
theorem generalPositionSubmoduleZMod_2 (l : ℕ) : GeneralPositionImpl {oneLeMulOfOneLeOfOneLe_2 p j l} (submoduleZMod_6 p j l) := by
  refine ⟨submoduleZMod_15 (zModNeZero_2 l), ?_⟩
  rw [submoduleZModEqCoord]
  exact coordInProof (powBoundInProof_21 p j) _
theorem generalPositionSubmoduleZMod {a b : ℕ} (h : a ≠ b) : GeneralPositionImpl (flatInProof p j a b) (pairVariables (submoduleZMod_6 p j a) (submoduleZMod_6 p j b)) :=
  (generalPositionSubmoduleZMod_2 a).evalEqZero (generalPositionSubmoduleZMod_2 b) (Finset.disjoint_singleton.2 fun e => h (iffInjectivePrime.1 e))
omit [Fact p.Prime] in
theorem disjointInProof_3 {a b c d : ℕ} (h : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) :
    Disjoint (flatInProof p j a b) (flatInProof p j c d) := by
  simp [flatInProof, iffInjectivePrime]
  tauto
structure SubmoduleMatrixCondition_3 (W : ResidueGaussianGeometry p) (j d : ℕ) (Ξ hyInProof_2 : W.M.F) : Prop where
  topInProof : L2Filtration.IsOpposite Ξ hyInProof_2
  inv : ∀ x : W.M.F, IsRenamingInvariant x → L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 x ∧ conePairing Ξ x = 0
  two : ∀ a < d, ∀ b < d, a ≠ b → ∀ x y : W.M.F, RenamingDisjointCondition (flatInProof p j a b) x →
    RenamingDisjointCondition (flatInProof p j a b) y →
    asymptoticDist Ξ x y = asymptoticDist (truncEntropySum W (j + 1) (submoduleZMod_6 p j a) ⊞₂ truncEntropySum W (j + 1) (submoduleZMod_6 p j b)) x y
  zMod_3 : ∀ (D : PrimeDigitModel W) (γ : ℕ → ℝ → ℝ≥0), (∀ i, IsBoundedWeight p (γ i)) → ∀ L, IsUniformLocal L →
    (∀ i < j + 1, IsDeterminedBy (digitAt p i ∘ L) fun ω (α : Fin d) => digitAt p i (submoduleZMod_6 p j α ω)) →
    L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (digitFiltration D (j + 1) γ L)
  neg : ∀ I ⊆ coordIndices (p ^ (j + 1)) evenEmbedding d, L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (negCoordinateFiltration W I)

variable [W.IsDense]
theorem matrixConditionMatrix {n : ℕ} {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    IsPolarToInvariants (truncEntropySum W n E) ∧ IsFixedByStabilizer E (truncEntropySum W n E) := by
  obtain ⟨E', -, ind⟩ := isRatLeSqrt Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.rangeIdentity ind.symm
  exact (matrixSpanRange (D := nonempty_primeDigitModel.some) hE hB).2.1
theorem existsSubmoduleZModSubgroupZMod (W : ResidueGaussianGeometry p) [W.IsDense] (j d : ℕ) : ∃ Ξ hyInProof_2, SubmoduleMatrixCondition_3 W j d Ξ hyInProof_2 := by
  classical
  have hq := powBoundInProof_21 p j
  haveI : NeZero (p ^ (j + 1)) := ⟨by omega⟩
  have hE : IsUniformLocal fun ω (α : Fin d) => submoduleZMod_6 p j α ω := by
    simpa [submoduleZModEqCoord] using coordGt hq (Fin.valEmbedding.trans evenEmbedding)
  obtain ⟨hyInProof_2, topInProof, ⟨hMatrixConditionIdentity_5, hTopInProof_51⟩, ⟨hTopKeep, hTopInProof_49⟩, -, hTopInProof_50⟩ :=
    existsSpanUnivMatrixCondition_2 (W := W) hE (by simpa [submoduleZModEqCoord] using rangeImageGtCoord evenEmbedding hq d)
  have subringInProof_24 := fun (y : W.M.F) => matrixIdentity_97 (p := y) topInProof ⟨hMatrixConditionIdentity_5, hTopInProof_51.monoSubsetUnionLeft⟩ ⟨hTopKeep, hTopInProof_49.monoSubsetUnionLeft⟩
  obtain ⟨D⟩ := nonempty_primeDigitModel (W := W)
  have dualNumberModel : ∀ I, GeneralPositionImpl I (submoduleSize I) := fun I => ⟨submoduleSize_4 I, ExportDependsOnTheory.setoidIff.2 (setoidIdentity I)⟩
  have traceEqMul_2 : ∀ I ⊆ coordIndices (p ^ (j + 1)) evenEmbedding d,
      L2Filtration.PairingsCancelOnSteps (spanUniv_4 W (j + 1) fun α : Fin d => submoduleZMod_6 p j α) hyInProof_2 (entropyFiltration W (submoduleSize I)) := by
    intro I
    induction I using Finset.induction_on with
    | empty => exact fun _ => (subringInProof_24 _ fun g => submoduleMatrix_3
        (ExportDependsOnTheory.locSubmoduleSize ∅) g (funext fun _ => funext fun ⟨_, h⟩ => absurd h (by simp))).1
    | insert n I hn ih =>
      intro hI
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (hI (Finset.mem_insert_self _ _))
      have existsCastSubmatrix := generalPositionSubmoduleZMod_2 (p := p) (j := j) l
      have hd := Finset.disjoint_singleton_left.2 hn
      rw [Finset.insert_eq, show entropyFiltration W (submoduleSize ({oneLeMulOfOneLeOfOneLe_2 p j l} ∪ I)) = _ from
        (existsCastSubmatrix.evalEqZero (dualNumberModel I) hd).is.top.trans (entropyFiltration_pair_and_orthogonal_of_indep (existsCastSubmatrix.pEqZero (dualNumberModel I) hd)).1]
      exact (evalIffSmul topInProof).box _ (spanRangeIdentity_2 (D := D) existsCastSubmatrix.valuationIdentity_2 ▸ (evalIffSmul topInProof).spanInProof
        fun i hi => by
          rw [Finset.mem_range] at hi
          exact hTopInProof_50 i hi _ (((D.eqv _ (IsBoundedWeight.const 1)).aevalEqU (existsCastSubmatrix.valuationIdentity_2.comp (zModZMod hi))).mono
            fun _ _ e => congrFun e ⟨l, Finset.mem_range.1 hl⟩)) _
        (ih fun m hm => hI (Finset.mem_insert_of_mem hm))
  have overLine : ∀ α : ℕ, RenamingDisjointCondition {oneLeMulOfOneLeOfOneLe_2 p j α} (truncEntropySum W (j + 1) (submoduleZMod_6 p j α)) := fun α =>
    (generalPositionSubmoduleZMod_2 α).renamingZIdentity (matrixConditionMatrix (generalPositionSubmoduleZMod_2 α).valuationIdentity_2).2
  refine ⟨_, hyInProof_2, topInProof, fun x hx => (subringInProof_24 x hx).imp_right And.left,
    fun a ha b hb hab x y hx hy => ?_, fun D γ hγ L hL hcongInProof_3 => (evalIffSmul topInProof).spanInProof
      fun i hi => by
        rw [Finset.mem_range] at hi
        exact hTopInProof_50 i hi _ (((D.eqv _ (hγ i)).aevalEqU (hL.comp (zModZMod hi))).mono (hcongInProof_3 i hi)),
    fun I hI => ?_⟩
  · obtain ⟨𝒦, flat, mem, topInProof_2⟩ := matrixConditionMembership (iffCardSubmoduleIndep.1 hE).2
      (x := fun α : Fin d => truncEntropySum W (j + 1) (submoduleZMod_6 p j α)) fun α => matrixConditionMatrix ((iffCardSubmoduleIndep.1 hE).1 α)
    have cone : SmulBoxSpanDisjointUnionRightData 𝒦 := ⟨flat.zero, flat.smul, flat.box⟩
    have := SmulBoxMatrixInfixlData.elimBoxEq flat (mem ⟨a, ha⟩) flat.zero (mem ⟨b, hb⟩)
      (cone.spanInProof (s := (Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩) fun α _ => mem α)
    rw [boxEqTop, xIdentity] at this
    rw [spanUniv_4, ← Finset.insert_erase (Finset.mem_univ (⟨a, ha⟩ : Fin d)), ← Finset.insert_erase
      (Finset.mem_erase.2 ⟨fun e => hab (congrArg Fin.val e).symm,
        Finset.mem_univ (⟨b, hb⟩ : Fin d)⟩),
      spanIdentity_4 flat (by simp [Fin.ext_iff, hab]) fun i _ => mem i,
      spanIdentity_4 flat (by simp) fun i _ => mem i]
    refine (congrArg (asymptoticDist · x y) this).trans (distMeasureIdentity_3
      (J := ((Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩).image fun α : Fin d => oneLeMulOfOneLeOfOneLe_2 p j (α : ℕ)) ?_
      (topInProof_2 _ (cone.spanInProof fun α _ => mem α)) ((isClosedInProof _).1.spanInProof fun α hα =>
        (overLine α).mono (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hα)))
      ((isClosedInProof _).1.box _ ((overLine a).mono Finset.subset_union_left) _
        ((overLine b).mono Finset.subset_union_right)) hx hy)
    simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_erase, flatInProof, Finset.mem_union,
      Finset.mem_singleton]
    rintro _ ⟨α, ⟨h₁, h₂, -⟩, rfl⟩ (e | e)
    exacts [h₂ (Fin.ext (iffInjectivePrime.1 e)), h₁ (Fin.ext (iffInjectivePrime.1 e))]
  ·
    rw [(dualNumberModel (coordIndices (p ^ (j + 1)) evenEmbedding d \ I)).unionIdentity Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hI]
    refine (evalIffSmul topInProof).box _ (traceEqMul_2 _ Finset.sdiff_subset) _ ?_
    have top := (topInProof.sEqStep _).1 (traceEqMul_2 _ subset_rfl)
    have p₁ := evalIffSmul_2 (FamElimInrDepNilData.topInProof _) (FamElimInrDepNilData.topInProof_3 (W := W) hTopInProof_51)
    have p₂ := evalIffSmul_2 (FamElimInrDepNilData.topInProof _) (FamElimInrDepNilData.topInProof_3 (W := W) hTopInProof_49)
    simp only [RadialMetricAction.IdealIndRenameBindData, oneSmulDisjointEq,
      show ∀ I, (FamElimInrDepNilData.cardLeMul I).top W = entropyFiltration W (submoduleSize I) from fun _ => rfl] at p₁ p₂
    rw [Set.mem_setOf_eq, topInProof.sEqStep, matrixIdentity (negCoordinateFiltration W _), matrixIdentity (negCoordinateFiltration W _)]
    rw [matrixIdentity (entropyFiltration W _), matrixIdentity (entropyFiltration W _)] at top
    linarith
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
