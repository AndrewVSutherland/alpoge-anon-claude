module

public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixEqMul

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0 FiniteMassSubmoduleSystem

variable {K : Type} [Field K] {W : GaussianGeometry K} {ι : Type} [Fintype ι]

section Normal

variable {L : Type*} [CompleteRankLattice L] {x y : L2Filtration L} {p q r : ℝ}

private abbrev γ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

private theorem gaussianRealEqOne : ∫ t, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
  simpa [variance_eq_integral measurable_id'.aemeasurable] using
    variance_fun_id_gaussianReal (μ := 0) (v := 1)

private theorem cardGt_18 (α β : ℝ) : ∫ z, (α * z.1 + β * z.2) ^ 2 ∂γ₂ = α ^ 2 + β ^ 2 := by
  have i2Impl : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have i1Impl : Integrable (fun t : ℝ => t) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have c : Integrable (fun _ : ℝ => (1 : ℝ)) (gaussianReal 0 1) := integrable_const 1
  have e : (fun z : ℝ × ℝ => (α * z.1 + β * z.2) ^ 2) = fun z =>
      α ^ 2 * (z.1 ^ 2 * 1) + (2 * α * β * (z.1 * z.2) + β ^ 2 * (1 * z.2 ^ 2)) := by
    funext z; ring
  have j : Integrable (fun z : ℝ × ℝ => 2 * α * β * (z.1 * z.2) + β ^ 2 * (1 * z.2 ^ 2)) γ₂ :=
    ((i1Impl.mul_prod i1Impl).const_mul _).add ((c.mul_prod i2Impl).const_mul _)
  rw [e, integral_add ((i2Impl.mul_prod c).const_mul _) j,
    integral_add ((i1Impl.mul_prod i1Impl).const_mul _) ((c.mul_prod i2Impl).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_prod_mul (fun t : ℝ => t ^ 2) (fun _ : ℝ => (1 : ℝ)),
    integral_prod_mul (fun t : ℝ => t) (fun t : ℝ => t),
    integral_prod_mul (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => t ^ 2), gaussianRealEqOne,
    integral_id_gaussianReal]
  simp

theorem stepIdentity_79 (h : ∀ a b, val (x.step a ⊓ y.step b) = bivariateGaussianTail p q r a b)
    (h0 : conePairing x y = 0) (a b : ℝ) :
    val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b) := by
  set T : ℝ × ℝ → ℝ × ℝ := fun z => (p * z.1, q * z.1 + r * z.2)
  have : IsProbabilityMeasure (γ₂.map T) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hm : ∀ s, MeasurableSet s → (γ₂.map T).real s = γ₂.real (T ⁻¹' s) := fun s hs => by
    rw [Measure.real, Measure.real, Measure.map_apply (by fun_prop) hs]
  have hl : L2Filtration.jointRankMeasure x y = γ₂.map T := L2Filtration.measureIdentity x y fun a b => by
    rw [h, bivariateGaussianTail, hm _ (measurableSet_Ici.prod measurableSet_Ici)]; rfl
  have hpq : p * q = 0 := by
    have e1 : radius x ^ 2 = p ^ 2 := by
      rw [L2Filtration.powEqIntegral, ← L2Filtration.map_fst_jointRankMeasure x y, hl, Measure.map_map (by fun_prop) (by fun_prop),
        integral_map (by fun_prop) (by fun_prop)]
      simpa [T] using cardGt_18 p 0
    have e2 : radius y ^ 2 = q ^ 2 + r ^ 2 := by
      rw [L2Filtration.powEqIntegral, ← L2Filtration.map_snd_jointRankMeasure x y, hl, Measure.map_map (by fun_prop) (by fun_prop),
        integral_map (by fun_prop) (by fun_prop)]
      exact cardGt_18 q r
    have e3Impl : dist x y ^ 2 = (p - q) ^ 2 + r ^ 2 := by
      rw [L2Filtration.dist_sq_eq_integral_sq_sub, hl, integral_map (by fun_prop) (by fun_prop)]
      convert cardGt_18 (p - q) (-r) using 2
      · funext z; simp only [T]; ring
      · ring
    have := h0; rw [conePairing, e1, e2, e3Impl] at this; linarith
  rw [← L2Filtration.measureEqStep_2 x y a, ← L2Filtration.measureEqStep_3 x y b, ← L2Filtration.jointRankMeasure_Ici_prod_Ici, hl,
    hm _ (measurableSet_Ici.prod measurableSet_Ici),
    hm _ (measurableSet_Ici.prod MeasurableSet.univ),
    hm _ (MeasurableSet.univ.prod measurableSet_Ici)]
  rcases mul_eq_zero.1 hpq with rfl | rfl
  · by_cases ha : a ≤ 0 <;> simp [T, Set.preimage, ha]
  · have e : ∀ (s t : Set ℝ),
        T ⁻¹' (s ×ˢ t) = ((fun u => p * u) ⁻¹' s) ×ˢ ((fun u => r * u) ⁻¹' t) :=
      fun s t => by ext z; simp [T]
    simp only [e, Set.preimage_univ, Measure.real, Measure.prod_prod, measure_univ,
      ENNReal.toReal_mul, mul_one, one_mul]

end Normal

private theorem valuationBoundIdentity_47 {g : mixedRenamingGroup} {I I' : Finset MixedAlphabetIndex} (h : EquivPermCondition g I I') :
    (coordinatePartition I).move g.1 = coordinatePartition I' ∧ (outsidePartition I).move g.1 = outsidePartition I' := by
  obtain ⟨τ, hg, hinv, himgImpl, -⟩ := h
  have key : ∀ n, n ∈ I ↔ equivPerm_4 τ n ∈ I' := fun n => by
    rw [← himgImpl, Finset.mem_image]
    refine ⟨fun hn => ⟨n, hn, rfl⟩, fun ⟨m, hm, e⟩ => ?_⟩
    have := congrArg (equivPerm_4 τ) e
    rw [hinv, hinv] at this
    exact this ▸ hm
  have singleMembership : ∀ {J : Finset MixedAlphabetIndex} {ω ω' : MixedSampleSpace}, coordinatePartition J ω ω' ↔ ∀ n ∈ J, ω n = ω' n := fun {_ _ _} =>
    ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩
  have sumMemMulCommMem : ∀ {J : Finset MixedAlphabetIndex} {ω ω' : MixedSampleSpace}, outsidePartition J ω ω' ↔ ∀ n ∉ J, ω n = ω' n := fun {_ _ _} =>
    ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩
  refine ⟨?_, ?_⟩ <;> ext a b
  · change coordinatePartition I (g.1.symm a) (g.1.symm b) ↔ coordinatePartition I' a b
    rw [singleMembership, singleMembership, hg]
    simp only [ExportDependsOnTheory.equivPermIdentity]
    exact ⟨fun H m hm => hinv m ▸ H (equivPerm_4 τ m) ((key _).2 (by rwa [hinv])),
      fun H n hn => H _ ((key n).1 hn)⟩
  · change outsidePartition I (g.1.symm a) (g.1.symm b) ↔ outsidePartition I' a b
    rw [sumMemMulCommMem, sumMemMulCommMem, hg]
    simp only [ExportDependsOnTheory.equivPermIdentity]
    exact ⟨fun H m hm =>
      hinv m ▸ H (equivPerm_4 τ m) fun h => hm (by simpa [hinv] using (key _).1 h),
      fun H n hn => H _ fun h => hn ((key n).2 h)⟩

theorem stepIdentity_84 {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex} (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I')
    (hd : Disjoint I I') (a b : ℝ) :
    rank ((W.F x).step a ⊓ (W.F x').step b) = rank ((W.F x).step a) * rank ((W.F x').step b) := by
  obtain ⟨p, q, r, hn⟩ := W.normal x x' ⟨I, h⟩ ⟨I', h'⟩
  exact stepIdentity_79 (L := W.M.Sub Unit) hn (W.matrixEqZero_14 h h' hd) a b

theorem pairwiseGtDisjoint_3 {I : Finset MixedAlphabetIndex} {x : PartitionPath MixedAlphabetIndex} (h : x.IsFiltrationOn I) :
    ∃ (g : ℕ → mixedRenamingGroup) (J : ℕ → Finset MixedAlphabetIndex), Pairwise (fun i j => Disjoint (J i) (J j)) ∧
      ∀ i, (x.move (g i).1).IsFiltrationOn (J i) := by
  obtain ⟨σ, J, hc, -⟩ := integralEqSum (Finset.disjoint_empty_left I) ∅
  exact ⟨σ, J, hc.disjointSpan, fun i =>
    h.move (valuationBoundIdentity_47 (hc.elimNeZero i)).1 (valuationBoundIdentity_47 (hc.elimNeZero i)).2⟩

theorem disjointRange {J : ℕ → Finset MixedAlphabetIndex} (h : Pairwise fun i j => Disjoint (J i) (J j))
    (N : ℕ) : Disjoint ((Finset.range N).biUnion J) (J N) :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun _ hi => h (Finset.mem_range.mp hi).ne

theorem matrixCondition_32 {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) : IsPolarToInvariants (W.F x) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, J, hJImpl, hgx⟩ := pairwiseGtDisjoint_3 hI
  have homogeneousComponentMemMove : ∀ i, g i • W.F x = W.F (PartitionPath.move (g i : Equiv.Perm MixedSampleSpace) x) :=
    fun i => W.moveIdentity (g i) ⟨I, hI⟩
  have hsum : ∀ n, ∃ y : PartitionPath MixedAlphabetIndex, y.IsFiltrationOn ((Finset.range n).biUnion J) ∧
      ResidueGeometry.succBoxMem (fun i => g i • W.F x) n = W.F y := by
    intro n; induction n with
    | zero => exact ⟨PartitionPath.zero, PartitionPath.aevalIff_6, by rw [W.valueEqZero_25]; rfl⟩
    | succ n ih =>
      obtain ⟨y, hy, hy'⟩ := ih
      refine ⟨y.add (PartitionPath.move (g n : Equiv.Perm MixedSampleSpace) x), ?_, ?_⟩
      · rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
        exact hy.add (hgx n) (disjointRange hJImpl n)
      · rw [W.add _ _ _ _ hy (hgx n) (disjointRange hJImpl n), ← hy', ← homogeneousComponentMemMove]; rfl
  refine rNonposRoot g fun N => ?_
  obtain ⟨y, hy, hy'⟩ := hsum N
  rw [hy', homogeneousComponentMemMove]
  exact W.matrixEqZero_14 hy (hgx N) (disjointRange hJImpl N)

theorem matrixEqZero_87 {I : Finset MixedAlphabetIndex} {x : PartitionPath MixedAlphabetIndex} (h : x.IsFiltrationOn I) {y : W.M.F}
    (hy : StepIntegrableCondition W I y) : conePairing (W.F x) y = 0 := by
  refine matrixEqZero_31 (matrixCondition_32 ⟨I, h⟩) (moveIdentity_13 h) ?_ hy
  rintro U ⟨I', hd, x', b, -, hx', rfl⟩
  rw [matrixEqMul_18 fun a => by rw [inf_comm, mul_comm]; exact stepIdentity_84 h hx' hd a b,
    (W.normIdentity ⟨I, h⟩).1, mul_zero]

def natAbsInProof_14 (U : W.M.Sub Unit) : W.M.F := (L2Filtration.ofLatticeElement U).shift (-rank U)

private theorem matrixEqMul_86 (U V : W.M.Sub Unit) :
    conePairing (L2Filtration.ofLatticeElement U) (natAbsInProof_14 V) = rank (U ⊓ V) - rank U * rank V := by
  rw [natAbsInProof_14, L2Filtration.matrixIdentity_26, L2Filtration.matrixIdentity_29, L2Filtration.matrixIdentityEq]
  change val (U ⊓ V) + -rank V * val U = val (U ⊓ V) - val U * rank V; ring

theorem natAbsIdentity_24 (g : mixedRenamingGroup) (U : W.M.Sub Unit) : g • natAbsInProof_14 U = natAbsInProof_14 ((W.act.hom g).app Unit U) :=
  L2Filtration.ext <| funext fun a => by
    simp only [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.stepEqAct, natAbsInProof_14, L2Filtration.natAbsEqStep, L2Filtration.stepEqBot_2,
      W.rank_act g Unit U]
    split_ifs <;> first | rfl | exact SubmoduleSystem.Hom.appEqTop _ | exact SubmoduleSystem.Hom.appEqBot _

theorem natAbsIdentity_29 (U : W.M.Sub Unit) (S : W.M.Sub ι) :
    stepSub (natAbsInProof_14 U) S = rank (M := W.M) (S ⊓ U.pow ι) - rank S * rank U := by
  rw [natAbsInProof_14, natAbsIdentity_19]; ring

theorem matrixIdentity_691 (U : W.M.Sub Unit) (y : W.M.F) :
    conePairing (natAbsInProof_14 U) y = conePairing (L2Filtration.ofLatticeElement U) y - rank U * y.firstMoment := by
  rw [natAbsInProof_14, L2Filtration.matrixIdentity_33]; ring

theorem matrixEqZero_119 {U V : W.M.Sub Unit} (h : rank (U ⊓ V) = rank U * rank V) :
    conePairing (natAbsInProof_14 U) (natAbsInProof_14 V) = 0 := by
  rw [matrixIdentity_691, matrixEqMul_86, h, natAbsInProof_14, L2Filtration.natAbsEqAdd, L2Filtration.matrixIdentityEq,
    show ArithmeticProofFramework.totalRank (W.M.Sub Unit) = 1 from W.mass]
  change rank U * rank V - rank U * rank V - rank U * (rank V + -rank V * 1) = 0
  ring

theorem natAbsStep {I : Finset MixedAlphabetIndex} {y : W.M.F} (h : RenamingDisjointCondition I y) (a : ℝ) :
    RenamingDisjointCondition I (natAbsInProof_14 (y.step a)) := by
  intro g I' hg hd
  rw [natAbsIdentity_24, ← stepEqAct_2, h g I' hg hd]

theorem matrixIdentity_660 {I : Finset MixedAlphabetIndex} {x : PartitionPath MixedAlphabetIndex} (h : x.IsFiltrationOn I) (a : ℝ) {y z : W.M.F}
    (hy : StepIntegrableCondition W I y) (hz : StepIntegrableCondition W I z) :
    conePairing (natAbsInProof_14 ((W.F x).step a)) (y ⊞₂ z) =
      conePairing (natAbsInProof_14 ((W.F x).step a)) y + conePairing (natAbsInProof_14 ((W.F x).step a)) z := by
  have hF : conePairing (W.F x) (y ⊞₂ z) = conePairing (W.F x) y + conePairing (W.F x) z := by
    rw [matrixEqZero_87 h ((isClosedInProof_5 I).1.box y hy z hz), matrixEqZero_87 h hy, matrixEqZero_87 h hz, add_zero]
  rw [matrixIdentity_691, matrixIdentity_691, matrixIdentity_691, L2Filtration.addIdentity, L2Filtration.matrixIdentity_373 hF a]; ring

variable [W.IsDense]

theorem matrixConditionNatAbs {I : Finset MixedAlphabetIndex} {x : PartitionPath MixedAlphabetIndex} (h : x.IsFiltrationOn I) (a : ℝ) :
    IsPolarToInvariants (natAbsInProof_14 ((W.F x).step a)) := by
  obtain ⟨g, J, hJImpl, hgx⟩ := pairwiseGtDisjoint_3 h
  have hz : ∀ i, g i • natAbsInProof_14 ((W.F x).step a) = natAbsInProof_14 ((W.F (PartitionPath.move (g i) x)).step a) :=
    fun i => by rw [natAbsIdentity_24, W.act_step_eq_step_move (g i) x a ⟨I, h⟩]
  have off : ∀ {N i}, i ≠ N → StepIntegrableCondition W (J N) (g i • natAbsInProof_14 ((W.F x).step a)) := fun hi => by
    rw [hz]
    exact RenamingDisjointCondition.existsMvPolynomialAeval (natAbsStep (moveIdentity_4 (hgx _)) a) (hJImpl hi.symm)
  refine rNonposRoot g fun N => ?_
  rw [matrixIdentity, hz N]
  suffices ∀ n ≤ N, conePairing (natAbsInProof_14 ((W.F (PartitionPath.move (g N) x)).step a))
      (ResidueGeometry.succBoxMem (fun i => g i • natAbsInProof_14 ((W.F x).step a)) n) = 0 from this N le_rfl
  intro n hn
  induction n with
  | zero => exact matrixEqZero _
  | succ n ih =>
    rw [ResidueGeometry.succBoxMem, matrixIdentity_660 (hgx N) a
      (SmulBoxSpanDisjointUnionRightData.succBoxMem (isClosedInProof_5 _).1 fun i hi => off (by omega))
      (off (by omega)), ih (by omega), hz n,
      matrixEqZero_119 (stepIdentity_84 (hgx N) (hgx n) (hJImpl (by omega)) a a), add_zero]

theorem stepWord {I : Finset MixedAlphabetIndex} {U : W.M.Sub Unit} (hU : U ∈ stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F I)
    {S : W.M.Sub ι} (hS : StepIntegrableCondition_2 W I S) : rank (M := W.M) (S ⊓ U.pow ι) = rank S * rank U := by
  obtain ⟨x, a, -, hx, rfl⟩ := hU
  set X := SubmoduleSystem.Sub.pow ι ((W.F x).step a)
  set l := rank ((W.F x).step a)
  have word : ∀ B, SubmoduleSystem.GeneratedBy (subInProof_66 W I) ι B → rank (B ⊓ X) = rank B * l := fun B hB =>
    sub_eq_zero.1 <| (natAbsIdentity_29 _ B).symm.trans <| valueEqZero_304 (matrixConditionNatAbs hx a)
      (natAbsStep (moveIdentity_4 hx) a) (by
        rintro V ⟨I', hd, x', b, -, hx', rfl⟩
        rw [matrixEqMul_86, stepIdentity_84 hx' hx hd.symm b a, sub_self]) hB
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨B, hB, hd⟩ := hS (ε / (1 + |l|)) (by positivity)
  have h1 : |rank (S ⊓ X) - rank (B ⊓ X)| ≤ _ :=
    (RealValuedLattice.subBound _ _).trans (RealValuedLattice.relIdentityAddLeAddLe S B X)
  have h2 : |rank S - rank B| * |l| ≤ _ :=
    mul_le_mul_of_nonneg_right (RealValuedLattice.subBound S B) (abs_nonneg l)
  have h3 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + |l|)).1 hd
  nlinarith [abs_sub (rank (S ⊓ X) - rank (B ⊓ X)) ((rank S - rank B) * l), abs_mul (rank S - rank B) l,
    congrArg abs (show rank (S ⊓ X) - rank S * l = rank (S ⊓ X) - rank (B ⊓ X) - (rank S - rank B) * l by
      rw [word B hB]; ring)]

theorem matrixEqZero_36 {I : Finset MixedAlphabetIndex} {x y : W.M.F} (hN : IsPolarToInvariants x) (hx : RenamingDisjointCondition I x)
    (hy : StepIntegrableCondition W I y) : conePairing x y = 0 := by
  refine matrixEqZero_31 hN hx (fun U hU => ?_) hy
  obtain ⟨I', hd, hU⟩ := hU
  rw [matrixEqMul_18 (fun a => ?_), valueEqZero_92 hN, mul_zero]
  simpa [SubmoduleSystem.Sub.nIdentity, inf_comm, mul_comm] using stepWord hU (RenamingDisjointCondition.existsMvPolynomialAeval hx hd.symm a)

end ArithmeticProofFramework.ResidueGeometry
