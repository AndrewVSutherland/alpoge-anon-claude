module
public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound3
public import P.GaloisReductionEstimates.RationalBoxSums.IsRatLeSuppLog
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
public import P.GaloisReductionEstimates.RationalBoxSums.MatrixEqZero2
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.GaloisReductionEstimates.CoordinateRenamings.PairwiseLeFoldr
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.GaloisReductionEstimates.EquivariantFamilies.MatrixDerivationCondition
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
import P.GaloisReductionEstimates.EquivariantFamilies.ZilberPinkHeightsIdentity
import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem isRatLeSpan (hI : ValuationSubringDistCondition w.toSubmoduleMaskElimMaskData) {Γ castAddSubmodule : Type} [Fintype Γ] [Fintype castAddSubmodule] (Θ : valuationSubringInProof L → Type)
    [∀ p, Fintype (Θ p)] [∀ p, Nonempty (Θ p)] (Ps : Finset (valuationSubringInProof L))
    (castAddInProof : (MixedSampleSpace → Γ) → w.W.M.F) (hBj : Eqv castAddInProof) (castAddInProof_8 : ∀ X, IsUniformLocal X → IsPolarToInvariants (castAddInProof X))
    {R D ε' ζ δ : ℝ}
    (hy₀ : ∀ X, IsUniformLocal X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (castAddInProof X) ≤ ε' ∧ radius (polynomialIff y₀) ≤ δ)
    (hζ : ∀ X, IsUniformLocal X → radius (castAddInProof X) ≤ ζ)
    (t : valuationSubringInProof L → (MixedSampleSpace → Γ × castAddSubmodule) → w.W.M.F) (ht : ∀ p, IsCenteredEquivariant (t p))
    (htp : ∀ p E, IsUniformLocal E → QuantitativeCondition w.toSubmoduleMaskElimMaskData (t p E))
    (r : (p : valuationSubringInProof L) → (MixedSampleSpace → Θ p) → w.W.M.F) (hr : ∀ p, Eqv (r p))
    (hr0 : ∀ p G, IsUniformLocal G → IsPolarToInvariants (r p G)) (γ ϱ : valuationSubringInProof L → ℝ)
    (hγ : ∀ p ∈ Ps, ∀ (X : MixedSampleSpace → Γ) (Rx : MixedSampleSpace → castAddSubmodule) (G : MixedSampleSpace → Θ p), IsUniformLocal (pairVariables (pairVariables X Rx) G) →
      γ p ≤ (w.surjectiveIffValuation p).b (castAddInProof X) ((w.surjectiveIffValuation p).isUnitIffEval (t p (pairVariables X Rx) ⊞₂ r p G)))
    (hLamBound_3 : ∀ p ∈ Ps, ∀ (X : MixedSampleSpace → Γ) (Rx : MixedSampleSpace → castAddSubmodule) (G : MixedSampleSpace → Θ p), IsUniformLocal (pairVariables (pairVariables X Rx) G) →
      radius (t p (pairVariables X Rx) ⊞₂ r p G) ≤ ϱ p ∧ radius (r p G) ≤ ϱ p)
    {N : ℕ} (hN : 1 ≤ N) (elimInProof_4 : Fin N → MixedSampleSpace → Γ) (submoduleInProof_680 : Fin N → MixedSampleSpace → castAddSubmodule)
    (hU : IsUniformLocal fun ω i => (elimInProof_4 i ω, submoduleInProof_680 i ω))
    (I : Fin N → Finset MixedAlphabetIndex) (hIn : ∀ i, DependsOn (pairVariables (elimInProof_4 i) (submoduleInProof_680 i)) (I i : Set MixedAlphabetIndex))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) (ν : w.CharZeroInjectiveCondition)
    (hMem_29 : ∀ p ∈ Ps, ν.n p = (w.surjectiveIffValuation p).isUnitIffEval (boxSum Finset.univ fun i => t p (pairVariables (elimInProof_4 i) (submoduleInProof_680 i)))) :
    ∃ (y : Fin N → w.W.M.F) (x : valuationSubringInProof L → w.W.M.F), (∀ p ∈ Ps, 0 ≤ ϱ p) ∧
      (∀ i, w.IsRat (y i) R D) ∧ (∀ i, radius (polynomialIff (y i)) ≤ δ) ∧
      dist (boxSum Finset.univ y) (boxSum Finset.univ fun i => castAddInProof (elimInProof_4 i)) ≤ √N * ε' + N * δ ∧
      radius (boxSum Finset.univ fun i => castAddInProof (elimInProof_4 i)) ≤ √N * ζ ∧ (∀ p, IsPolarToInvariants (x p)) ∧
      (∀ p ∈ Ps, ∀ i, γ p - ε' * ϱ p ≤ (w.surjectiveIffValuation p).b (y i) ((w.surjectiveIffValuation p).isUnitIffEval (x p))) ∧
      (∀ p ∈ Ps, radius (x p) ≤ 3 * N * ϱ p) ∧
      (∀ p ∈ Ps, dist ((w.surjectiveIffValuation p).isUnitIffEval (x p)) (ν.n p) ≤ ϱ p) := by
  haveI : w.W.IsDense := w.toSubmoduleMaskElimMaskData.isDense
  obtain ⟨hIndepEqAlgebraicIndependent, hENNRealBound⟩ := (iffCardSubmoduleIndep (E := fun i => pairVariables (elimInProof_4 i) (submoduleInProof_680 i))).mp hU
  obtain ⟨y, hyR, distInProof_13, hyp, hyb, hyo⟩ := matrixEqZero_30 w castAddInProof hBj castAddInProof_8 hy₀ hN elimInProof_4 submoduleInProof_680 hU I hIn hId
  classical
  choose G J hJdImpl hIdealIdentityNotMem hSymplecticGroupIdentity_2 using fun p => finsuppIdentity (Θ p) (Finset.univ.biUnion I)
  have hGLeJ : ∀ p, DependsOn (G p) (J p : Set MixedAlphabetIndex) := fun p => ExportDependsOnTheory.dependsOnInProof_2 (hSymplecticGroupIdentity_2 p)
  have adicAbvInProof : DependsOn (fun ω i => (elimInProof_4 i ω, submoduleInProof_680 i ω)) ((Finset.univ.biUnion I : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
    fun ω ω' h => funext fun i => hIn i fun n hn =>
      h n (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_coe.mp hn⟩))
  have hLe_48 : ∀ p, Indep (G p) fun ω i => (elimInProof_4 i ω, submoduleInProof_680 i ω) := fun p =>
    indepInProof (hGLeJ p) adicAbvInProof (hJdImpl p).symm
  have hG3 : ∀ p i, IsUniformLocal (pairVariables (pairVariables (elimInProof_4 i) (submoduleInProof_680 i)) (G p)) := fun p i =>
    indepIff.mpr ⟨hIndepEqAlgebraicIndependent i, hIdealIdentityNotMem p, ((hLe_48 p).symm.mono (fun ω ω' h => by
      have := congrFun h i; exact this) (fun ω ω' h => h))⟩
  have hValueNonneg_43 : ∀ p ∈ Ps, 0 ≤ ϱ p := by
    intro p hp
    have i0 : Fin N := ⟨0, hN⟩
    exact le_trans (valueNonneg _) (hLamBound_3 p hp (elimInProof_4 i0) (submoduleInProof_680 i0) (G p) (hG3 p i0)).2
  have hZT : ∀ α, IsDeterminedBy (pairVariables (elimInProof_4 α) (submoduleInProof_680 α)) (fun ω i => (elimInProof_4 i ω, submoduleInProof_680 i ω)) := fun α ω ω' h => congrFun h α
  have hIndepGt : ∀ p, Indep (fun ω α => pairVariables (elimInProof_4 α) (submoduleInProof_680 α) ω) (G p) := fun p => (hLe_48 p).symm
  let K : Fin N → Set w.W.M.F := fun α => {u | IsFixedByStabilizer (pairVariables (elimInProof_4 α) (submoduleInProof_680 α)) u ∧ IsPolarToInvariants u}
  have hK : ∀ α, SmulBoxSpanDisjointUnionRightData (K α) := fun α =>
    ⟨⟨MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _, IndepIsDenseTheory.matrixCondition_3⟩, fun c u hu => ⟨ENNRealIsDenseTheory.submoduleMatrix_7 hu.1 c,
      w.toSubmoduleMaskElimMaskData.isClosedMatrixCondition.2.2 c u hu.2⟩, fun u hu v hvImpl => ⟨ENNRealIsDenseTheory.submoduleMatrixGt hu.1 hvImpl.1,
      w.toSubmoduleMaskElimMaskData.isClosedMatrixCondition.2.1 u v hu.2 hvImpl.2⟩⟩
  have hKN : ∀ α, ∀ u ∈ K α, IsPolarToInvariants u ∧ IsFixedByStabilizer (pairVariables (elimInProof_4 α) (submoduleInProof_680 α)) u := fun α u hu => ⟨hu.2, hu.1⟩
  have h0K : ∀ α, (0 : w.W.M.F) ∈ K α := fun α => (hK α).zero
  have htKImpl : ∀ p α, t p (pairVariables (elimInProof_4 α) (submoduleInProof_680 α)) ∈ K α := fun p α =>
    ⟨(ht p).eqv.aevalEqU (hIndepEqAlgebraicIndependent α), (ht p).isCentered _ (hIndepEqAlgebraicIndependent α)⟩
  have hValueEqZero_18 : ∀ α, castAddInProof (elimInProof_4 α) ∈ K α := fun α =>
    ⟨(hBj.aevalEqU (indepIff.mp (hIndepEqAlgebraicIndependent α)).1).mono (fun ω ω' h => congrArg Prod.fst h),
      castAddInProof_8 _ (indepIff.mp (hIndepEqAlgebraicIndependent α)).1⟩
  have hBoxEqBy : boxSum (Finset.univ : Finset (Fin N)) (fun _ => (0 : w.W.M.F)) = 0 := LevelLift.spanEqZero_4 fun _ _ => rfl
  have hHsize : ∀ p, IsFixedByStabilizer (G p) (r p (G p)) := fun p => (hr p).aevalEqU (hIdealIdentityNotMem p)
  have hValueNonneg_54 : ∀ p, IsPolarToInvariants (r p (G p)) := fun p => hr0 p (G p) (hIdealIdentityNotMem p)
  have hSubmoduleMatrixIdentity_6 : ∀ p, IsFixedByStabilizer (G p) (0 : w.W.M.F) := fun p => (submoduleMatrixIsClosed _).1.zero
  have i0 : Fin N := ⟨0, hN⟩
  have hValueNonneg_2 : 0 ≤ ζ := le_trans (valueNonneg _) (hζ _ (indepIff.mp (hIndepEqAlgebraicIndependent i0)).1)
  have hb : radius (boxSum Finset.univ fun i => castAddInProof (elimInProof_4 i)) ≤ √N * ζ := by
    have h := (matrixConditionEqDist hENNRealBound (AbsSubLeExpectEqSumDivCardTheory.indepGt (Loc.productSubmodules hENNRealBound.1)) hK hKN (x := fun i => castAddInProof (elimInProof_4 i))
      (x' := fun _ => 0) hValueEqZero_18 h0K (y := 0) (y' := 0) (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _) (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _)).2.1
    simp only [hBoxEqBy, boxEqTop, dist_self] at h
    have hs : ∑ i, dist (castAddInProof (elimInProof_4 i)) 0 ^ 2 ≤ N * ζ ^ 2 := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ =>
        pow_le_pow_left₀ (valueNonneg _) (hζ _ (indepIff.mp (hIndepEqAlgebraicIndependent i)).1) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hsq : radius (boxSum Finset.univ fun i => castAddInProof (elimInProof_4 i)) ^ 2 ≤ (√N * ζ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      show dist _ 0 ^ 2 ≤ _
      nlinarith
    exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2
  refine ⟨y, fun p => (boxSum Finset.univ fun i => t p (pairVariables (elimInProof_4 i) (submoduleInProof_680 i))) ⊞₂ r p (G p), hValueNonneg_43, hyR, hyp, hyb,
    hb, ?_, ?_, ?_, ?_⟩
  · intro p
    exact w.toSubmoduleMaskElimMaskData.isClosedMatrixCondition.2.1 _ _ (matrixConditionEqDist hENNRealBound (hIndepGt p) hK hKN (x := fun i => t p (pairVariables (elimInProof_4 i) (submoduleInProof_680 i)))
      (x' := fun _ => 0) (htKImpl p) h0K (hHsize p) (hSubmoduleMatrixIdentity_6 p)).1 (hValueNonneg_54 p)
  · intro p hp i
    have hDistIdentity_5 : (y i).firstMoment = 0 := (hyR i).mean
    have hElimEqIndepIff : (castAddInProof (elimInProof_4 i)).firstMoment = 0 := (castAddInProof_8 _ (indepIff.mp (hIndepEqAlgebraicIndependent i)).1).eNNRealLeBall
    have hInvNonnegIdentity_3 : (t p (pairVariables (elimInProof_4 i) (submoduleInProof_680 i)) ⊞₂ r p (G p)).firstMoment = 0 :=
      (w.toSubmoduleMaskElimMaskData.isClosedMatrixCondition.2.1 _ _ (htKImpl p i).2 (hValueNonneg_54 p)).eNNRealLeBall
    have hlip := subLeDist_6 (w.surjectiveIffValuation p) hDistIdentity_5 hElimEqIndepIff (((w.surjectiveIffValuation p).integralIdentityIdentity
      (t p (pairVariables (elimInProof_4 i) (submoduleInProof_680 i)) ⊞₂ r p (G p)) 0).2.1)
    rw [(w.surjectiveIffValuation p).distIdentity_5, xIdentity_3 hInvNonnegIdentity_3] at hlip
    have hn := (hLamBound_3 p hp (elimInProof_4 i) (submoduleInProof_680 i) (G p) (hG3 p i)).1
    have hε : 0 ≤ ε' := le_trans dist_nonneg (distInProof_13 i)
    have hm : dist (y i) (castAddInProof (elimInProof_4 i)) * radius (t p (pairVariables (elimInProof_4 i) (submoduleInProof_680 i)) ⊞₂ r p (G p)) ≤ ε' * ϱ p :=
      mul_le_mul (distInProof_13 i) hn (valueNonneg _) hε
    have hg := hγ p hp (elimInProof_4 i) (submoduleInProof_680 i) (G p) (hG3 p i)
    have h1 : γ p - ε' * ϱ p ≤ (w.surjectiveIffValuation p).b (y i) ((w.surjectiveIffValuation p).isUnitIffEval (t p (pairVariables (elimInProof_4 i) (submoduleInProof_680 i)) ⊞₂ r p (G p))) := by
      have := (abs_le.mp hlip).1
      linarith
    refine h1.trans ?_
    have huf : ∀ j, IsFixedByStabilizer (submoduleSize (I j)) (t p (pairVariables (elimInProof_4 j) (submoduleInProof_680 j))) := fun j =>
      (htKImpl p j).1.mono (ILeSqrtOfSqLeTheory.submoduleSize_2 (hIn j))
    have hρ : IsFixedByStabilizer (submoduleSize (J p)) (r p (G p)) := (hHsize p).mono (ILeSqrtOfSqLeTheory.submoduleSize_2 (hGLeJ p))
    have hJI : ∀ j, Disjoint (J p) (I j) := fun j =>
      ((hJdImpl p).symm).mono_right (Finset.subset_biUnion_of_mem I (Finset.mem_univ j))
    exact pairwiseLeFoldr hI p hDistIdentity_5 (fun j => t p (pairVariables (elimInProof_4 j) (submoduleInProof_680 j))) I (fun j => htp p _ (hIndepEqAlgebraicIndependent j)) huf
      (fun j => (htKImpl p j).2) i (fun j hj => hyo i j (Ne.symm hj) _ (htKImpl p j).2 (htKImpl p j).1) (J p) (r p (G p))
      hρ (hValueNonneg_54 p) Finset.univ.toList (Finset.mem_toList.mpr (Finset.mem_univ i)) (Finset.nodup_toList _)
      (fun j _ => hJI j) ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ b _ hab => hId hab)
  · intro p hp
    have hsum := (matrixConditionEqDist hENNRealBound (hIndepGt p) hK hKN (x := fun i => t p (pairVariables (elimInProof_4 i) (submoduleInProof_680 i))) (x' := fun _ => 0)
      (htKImpl p) h0K (hHsize p) (hSubmoduleMatrixIdentity_6 p)).2.1
    simp only [hBoxEqBy, boxEqTop] at hsum
    have honeImpl : ∀ i, dist (t p (pairVariables (elimInProof_4 i) (submoduleInProof_680 i))) 0 ^ 2 ≤ ϱ p ^ 2 := by
      intro i
      have hi : Indep (pairVariables (elimInProof_4 i) (submoduleInProof_680 i)) (G p) := (hLe_48 p).symm.mono (hZT i) (fun ω ω' h => h)
      have hLtOfLeOfLtIdentity_2 : IsPolarToInvariants (0 : w.W.M.F) := IndepIsDenseTheory.matrixCondition_3
      have h2 := (distIdentity_2 (x := t p (pairVariables (elimInProof_4 i) (submoduleInProof_680 i))) (x' := 0)
        (y := r p (G p)) (y' := 0) hi (hKN i _ (htKImpl p i)).1 hLtOfLeOfLtIdentity_2 (by rw [boxEqTop]; exact (hKN i _ (htKImpl p i)).1)
        (htKImpl p i).1 (submoduleMatrixIsClosed _).1.zero (hHsize p) (hSubmoduleMatrixIdentity_6 p)).1
      simp only [boxEqTop] at h2
      have hn := (hLamBound_3 p hp (elimInProof_4 i) (submoduleInProof_680 i) (G p) (hG3 p i)).1
      have hn2 : dist (t p (pairVariables (elimInProof_4 i) (submoduleInProof_680 i)) ⊞₂ r p (G p)) 0 ^ 2 ≤ ϱ p ^ 2 :=
        pow_le_pow_left₀ (valueNonneg _) hn 2
      nlinarith [sq_nonneg (dist (r p (G p)) 0)]
    have hr2Impl : dist (r p (G p)) 0 ^ 2 ≤ ϱ p ^ 2 :=
      pow_le_pow_left₀ (valueNonneg _) (hLamBound_3 p hp (elimInProof_4 i0) (submoduleInProof_680 i0) (G p) (hG3 p i0)).2 2
    have hs : ∑ i, dist (t p (pairVariables (elimInProof_4 i) (submoduleInProof_680 i))) 0 ^ 2 ≤ N * ϱ p ^ 2 := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ => honeImpl i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hsq : radius ((boxSum Finset.univ fun i => t p (pairVariables (elimInProof_4 i) (submoduleInProof_680 i))) ⊞₂ r p (G p)) ^ 2 ≤
        (3 * N * ϱ p) ^ 2 := by
      show dist _ 0 ^ 2 ≤ _
      have e : dist ((boxSum Finset.univ fun i => t p (pairVariables (elimInProof_4 i) (submoduleInProof_680 i))) ⊞₂ r p (G p)) 0 ^ 2 =
          ∑ i, dist (t p (pairVariables (elimInProof_4 i) (submoduleInProof_680 i))) 0 ^ 2 + dist (r p (G p)) 0 ^ 2 := hsum
      have hq : 0 ≤ ϱ p ^ 2 := sq_nonneg _
      have hN2 : (N : ℝ) ≤ N ^ 2 := by nlinarith
      have a1 : (N : ℝ) * ϱ p ^ 2 ≤ N ^ 2 * ϱ p ^ 2 := mul_le_mul_of_nonneg_right hN2 hq
      have a2 : ϱ p ^ 2 ≤ N ^ 2 * ϱ p ^ 2 := by nlinarith
      have a3 : (3 * N * ϱ p) ^ 2 = 9 * (N ^ 2 * ϱ p ^ 2) := by ring
      rw [e, a3]
      nlinarith
    exact abs_le_of_sq_le_sq' hsq (by have := hValueNonneg_43 p hp; positivity) |>.2
  · intro p hp
    have hadmImpl := (matrixConditionEqDist hENNRealBound (hIndepGt p) hK hKN (x := fun i => t p (pairVariables (elimInProof_4 i) (submoduleInProof_680 i))) (x' := fun _ => 0)
      (htKImpl p) h0K (hHsize p) (hSubmoduleMatrixIdentity_6 p)).1
    have eReal_10 : IsFixedByStabilizer (fun ω i => (elimInProof_4 i ω, submoduleInProof_680 i ω)) (boxSum Finset.univ fun i => t p (pairVariables (elimInProof_4 i) (submoduleInProof_680 i))) :=
      (submoduleMatrixIsClosed _).1.spanInProof fun i _ => (htKImpl p i).1.mono (hZT i)
    have hc := (distIdentity_3 (hIndepGt p) hadmImpl eReal_10 (hHsize p) (hSubmoduleMatrixIdentity_6 p)).1
    rw [boxEqTop] at hc
    rw [hMem_29 p hp]
    refine le_trans ((w.surjectiveIffValuation p).integralIdentityIdentity _ _).1 ?_
    rw [xIdentity_3 (w.toSubmoduleMaskElimMaskData.isClosedMatrixCondition.2.1 _ _ hadmImpl (hValueNonneg_54 p)).eNNRealLeBall, xIdentity_3 hadmImpl.eNNRealLeBall, hc]
    exact (hLamBound_3 p hp (elimInProof_4 i0) (submoduleInProof_680 i0) (G p) (hG3 p i0)).2

end ZeroFreeHalfPlane.Field.QuantitativeImpl
