module

public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound4
public import P.GaloisPrimeEstimates.ScaleParameters.IsRatLeSuppLog
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
public import P.GaloisReductionEstimates.RationalBoxSums.MatrixEqZero
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.GaloisReductionEstimates.CoordinateRenamings.PairwiseLeFoldr2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry

variable (w : PairMemDomUpperData)

theorem isRatLeSpan (hI : ValuationSubringDistCondition w.A) {Γ castAddSubmodule : Type} [Fintype Γ] [Fintype castAddSubmodule] (Θ : Nat.Primes → Type)
    [∀ P, Fintype (Θ P)] [∀ P, Nonempty (Θ P)] (Ps : Finset Nat.Primes)
    (castAddInProof : (MixedSampleSpace → Γ) → w.A.M.F) (hBj : Eqv castAddInProof) (castAddInProof_8 : ∀ X, IsUniformLocal X → (castAddInProof X).firstMoment = 0)
    {R D ε' ζ : ℝ}
    (hy₀ : ∀ X, IsUniformLocal X → ∃ y₀, IsRat w.d y₀ R D ∧ dist y₀ (castAddInProof X) ≤ ε') (hζ : ∀ X, IsUniformLocal X → radius (castAddInProof X) ≤ ζ)
    (t : Nat.Primes → (MixedSampleSpace → Γ × castAddSubmodule) → w.A.M.F) (ht : ∀ P, IsCenteredEquivariant (t P))
    (htp : ∀ P E, IsUniformLocal E → QuantitativeCondition w.A (t P E))
    (r : (P : Nat.Primes) → (MixedSampleSpace → Θ P) → w.A.M.F) (hr : ∀ P, Eqv (r P))
    (hr0 : ∀ P G, IsUniformLocal G → (r P G).firstMoment = 0) (γ ϱ : Nat.Primes → ℝ)
    (hγ : ∀ P ∈ Ps, ∀ (X : MixedSampleSpace → Γ) (Rx : MixedSampleSpace → castAddSubmodule) (G : MixedSampleSpace → Θ P), IsUniformLocal (pairVariables (pairVariables X Rx) G) →
      γ P ≤ (w.A.pl P).b (castAddInProof X) ((w.A.pl P).isUnitIffEval (t P (pairVariables X Rx) ⊞₂ r P G)))
    (hLamBound_3 : ∀ P ∈ Ps, ∀ (X : MixedSampleSpace → Γ) (Rx : MixedSampleSpace → castAddSubmodule) (G : MixedSampleSpace → Θ P), IsUniformLocal (pairVariables (pairVariables X Rx) G) →
      radius (t P (pairVariables X Rx) ⊞₂ r P G) ≤ ϱ P ∧ radius (r P G) ≤ ϱ P)
    {N : ℕ} (hN : 1 ≤ N) (elimInProof_4 : Fin N → MixedSampleSpace → Γ) (submoduleInProof_680 : Fin N → MixedSampleSpace → castAddSubmodule)
    (hU : IsUniformLocal fun ω i => (elimInProof_4 i ω, submoduleInProof_680 i ω))
    (I : Fin N → Finset MixedAlphabetIndex) (hIn : ∀ i, DependsOn (pairVariables (elimInProof_4 i) (submoduleInProof_680 i)) (I i : Set MixedAlphabetIndex))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) (ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition w.A)
    (hMem_29 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).isUnitIffEval (boxSum Finset.univ fun i => t P (pairVariables (elimInProof_4 i) (submoduleInProof_680 i)))) :
    ∃ (y : Fin N → w.A.M.F) (x : Nat.Primes → w.A.M.F), (∀ P ∈ Ps, 0 ≤ ϱ P) ∧
      (∀ i, IsRat w.d (y i) R D) ∧
      dist (boxSum Finset.univ y) (boxSum Finset.univ fun i => castAddInProof (elimInProof_4 i)) ≤ √N * ε' ∧
      radius (boxSum Finset.univ fun i => castAddInProof (elimInProof_4 i)) ≤ √N * ζ ∧ (∀ P, (x P).firstMoment = 0) ∧
      (∀ P ∈ Ps, ∀ i, γ P - ε' * ϱ P ≤ (w.A.pl P).b (y i) ((w.A.pl P).isUnitIffEval (x P))) ∧
      (∀ P ∈ Ps, radius (x P) ≤ 3 * N * ϱ P) ∧
      (∀ P ∈ Ps, dist ((w.A.pl P).isUnitIffEval (x P)) (ν.n P) ≤ ϱ P) := by
  obtain ⟨hIndepEqAlgebraicIndependent, hENNRealBound⟩ := (iffCardSubmoduleIndep (E := fun i => pairVariables (elimInProof_4 i) (submoduleInProof_680 i))).mp hU
  obtain ⟨y, hyR, distInProof_13, hyb, hyo⟩ := matrixEqZero_30 w castAddInProof hBj castAddInProof_8 hy₀ hN elimInProof_4 submoduleInProof_680 hU I hIn hId
  classical
  choose G J hJdImpl hIdealIdentityNotMem hSymplecticGroupIdentity_2 using fun P => finsuppIdentity (Θ P) (Finset.univ.biUnion I)
  have hGLeJ : ∀ P, DependsOn (G P) (J P : Set MixedAlphabetIndex) := fun P => ExportDependsOnTheory.dependsOnInProof_2 (hSymplecticGroupIdentity_2 P)
  have adicAbvInProof : DependsOn (fun ω i => (elimInProof_4 i ω, submoduleInProof_680 i ω)) ((Finset.univ.biUnion I : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
    fun ω ω' h => funext fun i => hIn i fun n hn =>
      h n (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_coe.mp hn⟩))
  have hLe_48 : ∀ P, Indep (G P) fun ω i => (elimInProof_4 i ω, submoduleInProof_680 i ω) := fun P =>
    indepInProof (hGLeJ P) adicAbvInProof (hJdImpl P).symm
  have hG3 : ∀ P i, IsUniformLocal (pairVariables (pairVariables (elimInProof_4 i) (submoduleInProof_680 i)) (G P)) := fun P i =>
    indepIff.mpr ⟨hIndepEqAlgebraicIndependent i, hIdealIdentityNotMem P, ((hLe_48 P).symm.mono (fun ω ω' h => by
      have := congrFun h i; exact this) (fun ω ω' h => h))⟩
  have hValueNonneg_43 : ∀ P ∈ Ps, 0 ≤ ϱ P := by
    intro P hP
    have i0 : Fin N := ⟨0, hN⟩
    exact le_trans (valueNonneg _) (hLamBound_3 P hP (elimInProof_4 i0) (submoduleInProof_680 i0) (G P) (hG3 P i0)).2
  have hZT : ∀ α, IsDeterminedBy (pairVariables (elimInProof_4 α) (submoduleInProof_680 α)) (fun ω i => (elimInProof_4 i ω, submoduleInProof_680 i ω)) := fun α ω ω' h => congrFun h α
  have hIndepGt : ∀ P, Indep (fun ω α => pairVariables (elimInProof_4 α) (submoduleInProof_680 α) ω) (G P) := fun P => (hLe_48 P).symm
  let K : Fin N → Set w.A.M.F := fun α => {u | IsFixedByStabilizer (pairVariables (elimInProof_4 α) (submoduleInProof_680 α)) u ∧ u.firstMoment = 0}
  have hK : ∀ α, SmulBoxSpanDisjointUnionRightData (K α) := fun α =>
    ⟨⟨(submoduleMatrixIsClosed _).1.zero, L2Filtration.valueEqZero_6⟩, fun c u hu => ⟨(submoduleMatrixIsClosed _).1.smul c u hu.1, by
      rw [L2Filtration.mulIdentity_2, hu.2, mul_zero]⟩, fun u hu v hvImpl => ⟨(submoduleMatrixIsClosed _).1.box u hu.1 v hvImpl.1, by
      rw [L2Filtration.addIdentity, hu.2, hvImpl.2, add_zero]⟩⟩
  have hKN : ∀ α, ∀ u ∈ K α, IsPolarToInvariants u ∧ IsFixedByStabilizer (pairVariables (elimInProof_4 α) (submoduleInProof_680 α)) u := fun α u hu => ⟨matrixCondition_2 hu.2, hu.1⟩
  have h0K : ∀ α, (0 : w.A.M.F) ∈ K α := fun α => (hK α).zero
  have htKImpl : ∀ P α, t P (pairVariables (elimInProof_4 α) (submoduleInProof_680 α)) ∈ K α := fun P α =>
    ⟨(ht P).eqv.aevalEqU (hIndepEqAlgebraicIndependent α), ((ht P).isCentered _ (hIndepEqAlgebraicIndependent α)).eNNRealLeBall⟩
  have hValueEqZero_18 : ∀ α, castAddInProof (elimInProof_4 α) ∈ K α := fun α =>
    ⟨(hBj.aevalEqU (indepIff.mp (hIndepEqAlgebraicIndependent α)).1).mono (fun ω ω' h => congrArg Prod.fst h), castAddInProof_8 _ (indepIff.mp (hIndepEqAlgebraicIndependent α)).1⟩
  have hBoxEqBy : boxSum (Finset.univ : Finset (Fin N)) (fun _ => (0 : w.A.M.F)) = 0 := LevelLift.spanEqZero_4 fun _ _ => rfl
  have hHsize : ∀ P, IsFixedByStabilizer (G P) (r P (G P)) := fun P => (hr P).aevalEqU (hIdealIdentityNotMem P)
  have hValueNonneg_54 : ∀ P, (r P (G P)).firstMoment = 0 := fun P => hr0 P (G P) (hIdealIdentityNotMem P)
  have hSubmoduleMatrixIdentity_6 : ∀ P, IsFixedByStabilizer (G P) (0 : w.A.M.F) := fun P => (submoduleMatrixIsClosed _).1.zero
  have i0 : Fin N := ⟨0, hN⟩
  have hValueNonneg_2 : 0 ≤ ζ := le_trans (valueNonneg _) (hζ _ (indepIff.mp (hIndepEqAlgebraicIndependent i0)).1)
  have hb : radius (boxSum Finset.univ fun i => castAddInProof (elimInProof_4 i)) ≤ √N * ζ := by
    have BinaryPolynomialImpl : Nat.Primes := ⟨2, Nat.prime_two⟩
    have h := (matrixConditionEqDist hENNRealBound (hIndepGt BinaryPolynomialImpl) hK hKN (x := fun i => castAddInProof (elimInProof_4 i)) (x' := fun _ => 0) hValueEqZero_18 h0K (hSubmoduleMatrixIdentity_6 BinaryPolynomialImpl)
      (hSubmoduleMatrixIdentity_6 BinaryPolynomialImpl)).2.1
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
  refine ⟨y, fun P => (boxSum Finset.univ fun i => t P (pairVariables (elimInProof_4 i) (submoduleInProof_680 i))) ⊞₂ r P (G P), hValueNonneg_43, hyR, hyb, hb,
    ?_, ?_, ?_, ?_⟩
  · intro P
    have := (matrixConditionEqDist hENNRealBound (hIndepGt P) hK hKN (x := fun i => t P (pairVariables (elimInProof_4 i) (submoduleInProof_680 i))) (x' := fun _ => 0)
      (htKImpl P) h0K (hHsize P) (hSubmoduleMatrixIdentity_6 P)).1
    rw [L2Filtration.addIdentity, this.eNNRealLeBall, hValueNonneg_54, add_zero]
  · intro P hP i
    have hDistIdentity_5 : (y i).firstMoment = 0 := (hyR i).mean
    have hElimEqIndepIff : (castAddInProof (elimInProof_4 i)).firstMoment = 0 := castAddInProof_8 _ (indepIff.mp (hIndepEqAlgebraicIndependent i)).1
    have hInvNonnegIdentity_3 : (t P (pairVariables (elimInProof_4 i) (submoduleInProof_680 i)) ⊞₂ r P (G P)).firstMoment = 0 := by
      rw [L2Filtration.addIdentity, (htKImpl P i).2, hValueNonneg_54, add_zero]
    have hlip := subLeDist_6 (w.A.pl P) hDistIdentity_5 hElimEqIndepIff (((w.A.pl P).integralIdentityIdentity
      (t P (pairVariables (elimInProof_4 i) (submoduleInProof_680 i)) ⊞₂ r P (G P)) 0).2.1)
    rw [(w.A.pl P).distIdentity_5, xIdentity_3 hInvNonnegIdentity_3] at hlip
    have hn := (hLamBound_3 P hP (elimInProof_4 i) (submoduleInProof_680 i) (G P) (hG3 P i)).1
    have hε : 0 ≤ ε' := le_trans dist_nonneg (distInProof_13 i)
    have hm : dist (y i) (castAddInProof (elimInProof_4 i)) * radius (t P (pairVariables (elimInProof_4 i) (submoduleInProof_680 i)) ⊞₂ r P (G P)) ≤ ε' * ϱ P :=
      mul_le_mul (distInProof_13 i) hn (valueNonneg _) hε
    have hg := hγ P hP (elimInProof_4 i) (submoduleInProof_680 i) (G P) (hG3 P i)
    have h1 : γ P - ε' * ϱ P ≤ (w.A.pl P).b (y i) ((w.A.pl P).isUnitIffEval (t P (pairVariables (elimInProof_4 i) (submoduleInProof_680 i)) ⊞₂ r P (G P))) := by
      have := (abs_le.mp hlip).1
      linarith
    refine h1.trans ?_
    have huf : ∀ j, IsFixedByStabilizer (submoduleSize (I j)) (t P (pairVariables (elimInProof_4 j) (submoduleInProof_680 j))) := fun j =>
      (htKImpl P j).1.mono (ILeSqrtOfSqLeTheory.submoduleSize_2 (hIn j))
    have hρ : IsFixedByStabilizer (submoduleSize (J P)) (r P (G P)) := (hHsize P).mono (ILeSqrtOfSqLeTheory.submoduleSize_2 (hGLeJ P))
    have hJI : ∀ j, Disjoint (J P) (I j) := fun j =>
      ((hJdImpl P).symm).mono_right (Finset.subset_biUnion_of_mem I (Finset.mem_univ j))
    exact pairwiseLeFoldr hI P hDistIdentity_5 (fun j => t P (pairVariables (elimInProof_4 j) (submoduleInProof_680 j))) I (fun j => htp P _ (hIndepEqAlgebraicIndependent j)) huf
      (fun j => (htKImpl P j).2) i (fun j hj => hyo i j (Ne.symm hj) _ (htKImpl P j).1) (J P) (r P (G P)) hρ (hValueNonneg_54 P)
      Finset.univ.toList (Finset.mem_toList.mpr (Finset.mem_univ i)) (Finset.nodup_toList _)
      (fun j _ => hJI j) ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ b _ hab => hId hab)
  · intro P hP
    have hsum := (matrixConditionEqDist hENNRealBound (hIndepGt P) hK hKN (x := fun i => t P (pairVariables (elimInProof_4 i) (submoduleInProof_680 i))) (x' := fun _ => 0)
      (htKImpl P) h0K (hHsize P) (hSubmoduleMatrixIdentity_6 P)).2.1
    simp only [hBoxEqBy, boxEqTop] at hsum
    have honeImpl : ∀ i, dist (t P (pairVariables (elimInProof_4 i) (submoduleInProof_680 i))) 0 ^ 2 ≤ ϱ P ^ 2 := by
      intro i
      have hi : Indep (pairVariables (elimInProof_4 i) (submoduleInProof_680 i)) (G P) := (hLe_48 P).symm.mono (hZT i) (fun ω ω' h => h)
      have hLtOfLeOfLtIdentity_2 : IsPolarToInvariants (0 : w.A.M.F) := matrixCondition_2 L2Filtration.valueEqZero_6
      have h2 := (distIdentity_2 (x := t P (pairVariables (elimInProof_4 i) (submoduleInProof_680 i))) (x' := 0)
        (y := r P (G P)) (y' := 0) hi (hKN i _ (htKImpl P i)).1 hLtOfLeOfLtIdentity_2 (by rw [boxEqTop]; exact (hKN i _ (htKImpl P i)).1)
        (htKImpl P i).1 (submoduleMatrixIsClosed _).1.zero (hHsize P) (hSubmoduleMatrixIdentity_6 P)).1
      simp only [boxEqTop] at h2
      have hn := (hLamBound_3 P hP (elimInProof_4 i) (submoduleInProof_680 i) (G P) (hG3 P i)).1
      have hn2 : dist (t P (pairVariables (elimInProof_4 i) (submoduleInProof_680 i)) ⊞₂ r P (G P)) 0 ^ 2 ≤ ϱ P ^ 2 :=
        pow_le_pow_left₀ (valueNonneg _) hn 2
      nlinarith [sq_nonneg (dist (r P (G P)) 0)]
    have hr2Impl : dist (r P (G P)) 0 ^ 2 ≤ ϱ P ^ 2 :=
      pow_le_pow_left₀ (valueNonneg _) (hLamBound_3 P hP (elimInProof_4 i0) (submoduleInProof_680 i0) (G P) (hG3 P i0)).2 2
    have hs : ∑ i, dist (t P (pairVariables (elimInProof_4 i) (submoduleInProof_680 i))) 0 ^ 2 ≤ N * ϱ P ^ 2 := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ => honeImpl i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hsq : radius ((boxSum Finset.univ fun i => t P (pairVariables (elimInProof_4 i) (submoduleInProof_680 i))) ⊞₂ r P (G P)) ^ 2 ≤ (3 * N * ϱ P) ^ 2 := by
      show dist _ 0 ^ 2 ≤ _
      have e : dist ((boxSum Finset.univ fun i => t P (pairVariables (elimInProof_4 i) (submoduleInProof_680 i))) ⊞₂ r P (G P)) 0 ^ 2 =
          ∑ i, dist (t P (pairVariables (elimInProof_4 i) (submoduleInProof_680 i))) 0 ^ 2 + dist (r P (G P)) 0 ^ 2 := hsum
      have hq : 0 ≤ ϱ P ^ 2 := sq_nonneg _
      have hN2 : (N : ℝ) ≤ N ^ 2 := by nlinarith
      have a1 : (N : ℝ) * ϱ P ^ 2 ≤ N ^ 2 * ϱ P ^ 2 := mul_le_mul_of_nonneg_right hN2 hq
      have a2 : ϱ P ^ 2 ≤ N ^ 2 * ϱ P ^ 2 := by nlinarith
      have a3 : (3 * N * ϱ P) ^ 2 = 9 * (N ^ 2 * ϱ P ^ 2) := by ring
      rw [e, a3]
      nlinarith
    exact abs_le_of_sq_le_sq' hsq (by have := hValueNonneg_43 P hP; positivity) |>.2
  · intro P hP
    have hadmImpl := (matrixConditionEqDist hENNRealBound (hIndepGt P) hK hKN (x := fun i => t P (pairVariables (elimInProof_4 i) (submoduleInProof_680 i))) (x' := fun _ => 0)
      (htKImpl P) h0K (hHsize P) (hSubmoduleMatrixIdentity_6 P)).1
    have eReal_10 : IsFixedByStabilizer (fun ω i => (elimInProof_4 i ω, submoduleInProof_680 i ω)) (boxSum Finset.univ fun i => t P (pairVariables (elimInProof_4 i) (submoduleInProof_680 i))) :=
      (submoduleMatrixIsClosed _).1.spanInProof fun i _ => (htKImpl P i).1.mono (hZT i)
    have hc := (distIdentity_3 (hIndepGt P) hadmImpl eReal_10 (hHsize P) (hSubmoduleMatrixIdentity_6 P)).1
    rw [boxEqTop] at hc
    rw [hMem_29 P hP]
    refine le_trans ((w.A.pl P).integralIdentityIdentity _ _).1 ?_
    rw [xIdentity_3 (by rw [L2Filtration.addIdentity, hadmImpl.eNNRealLeBall, hValueNonneg_54, add_zero]), xIdentity_3 hadmImpl.eNNRealLeBall, hc]
    exact (hLamBound_3 P hP (elimInProof_4 i0) (submoduleInProof_680 i0) (G P) (hG3 P i0)).2

end ZeroFreeHalfPlane
