module
public import P.GaloisGeometryBaseChange.FixedSubsystems.SubCondition
public import P.GaloisReductionEstimates.LiftingModels.Height
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisGeometryBaseChange.FixedSubsystems.AevalIdentity
public import P.GaloisGeometryBaseChange.FixedSubsystems.Gen
public import P.GaloisGeometryBaseChange.FixedSubsystems.AntiAntitoneTopInfLeOfRightLeData
public import P.GaloisGeometryBaseChange.FixedSubsystems.MatrixIdentity
public import P.GaloisGeometryBaseChange.FixedSubsystems.HeightLeMul
public import P.Framework.GaussianModelRealization.PartitionPaths.DisjointEqMove
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MoveAct
public import P.Framework.GaussianModelRealization.PartitionPaths.Renaming
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.IsClosed
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace DisjointOfSubsetRightOneSubDivTheory
open ArithmeticProofFramework

theorem memRestrictTotalDegree {R : Type} [CommRing R] {M : SubmoduleSystem R} {U V : Set (M.Sub Unit)} (hUV : U ⊆ V) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : SubmoduleSystem.GeneratedBy U ι S) : SubmoduleSystem.GeneratedBy V ι S := by
  induction hS with
  | gen hU => exact .gen (hUV hU)
  | bot ι => exact .bot ι
  | inf _ _ ha hb => exact .inf ha hb
  | sup _ _ ha hb => exact .sup ha hb
  | map t _ ha => exact .map t ha
  | comap t _ hb => exact .comap t hb

theorem submoduleSystemApp {R : Type} [CommRing R] {M N : SubmoduleSystem R} (φ : M.Hom N) {U : Set (M.Sub Unit)}
    {V : Set (N.Sub Unit)} (hUV : ∀ S ∈ U, φ.app Unit S ∈ V) {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : SubmoduleSystem.GeneratedBy U ι S) : SubmoduleSystem.GeneratedBy V ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact .gen (hUV _ hU)
  | bot ι => rw [map_bot]; exact .bot ι
  | inf _ _ ha hb => rw [map_inf]; exact .inf ha hb
  | sup _ _ ha hb => rw [map_sup]; exact .sup ha hb
  | map t _ ha => rw [φ.app_map]; exact .map t ha
  | comap t _ hb => rw [φ.app_comap]; exact .comap t hb

theorem relativeInequalityAtGtInl (I : Finset MixedAlphabetIndex) : ∀ (k : ℕ) (I₀ : Finset MixedAlphabetIndex),
    ∃ (g : Fin k → renamingGroup MixedAlphabetIndex) (J : Fin k → Finset MixedAlphabetIndex),
      (∀ j, ∃ I', I ⊆ I' ∧ (coordinatePartition I').move (g j).1 = coordinatePartition (J j) ∧ (outsidePartition I').move (g j).1 = outsidePartition (J j)) ∧
      (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧ ∀ j, Disjoint (J j) I₀
  | 0, _ => ⟨Fin.elim0, Fin.elim0, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0⟩
  | k + 1, I₀ => by
    obtain ⟨g, J, hm, hd, h0⟩ := relativeInequalityAtGtInl I k I₀
    obtain ⟨I', g', hdisj, -, hf, ho⟩ :=
      ArithmeticProofFramework.KerMkEqBijectiveOfFiniteTheory.disjointEqMove (I ∪ I₀ ∪ Finset.univ.biUnion J)
    have hJImpl : ∀ j, Disjoint (J j) I' := fun j =>
      Finset.disjoint_of_subset_left
        ((Finset.subset_biUnion_of_mem J (Finset.mem_univ j)).trans Finset.subset_union_right) hdisj
    refine ⟨Fin.snoc (α := fun _ => renamingGroup MixedAlphabetIndex) g g', Fin.snoc (α := fun _ => Finset MixedAlphabetIndex) J I', ?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · exact ⟨_, Finset.subset_union_left.trans Finset.subset_union_left, by simpa using hf,
          by simpa using ho⟩
      · simpa using hm j
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j => simpa using (hJImpl j).symm
      | cast i =>
        induction j using Fin.lastCases with
        | last => simpa using hJImpl i
        | cast j =>
          simpa using hd i j (fun e => hij (by rw [e]))
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa using (Finset.disjoint_of_subset_left
          (Finset.subset_union_right.trans Finset.subset_union_left) hdisj).symm
      · simpa using h0 j

theorem spanEqSum_8 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (f : X → ℝ) (h0 : f 0 = 0)
    (haddImpl : ∀ x y, f (x ⊞₂ y) = f x + f y) {σ : Type} (s : Finset σ) (u : σ → X) :
    f (boxSum s u) = ∑ i ∈ s, f (u i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList s (fun i => f (u i))]
  generalize s.toList = l
  induction l with
  | nil => simpa using h0
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, List.sum_cons, haddImpl, ih]

theorem stepMemD {L' : Type} [CompleteRankLattice L'] {D : Set L'} (hD : TopBotSupIInfSubtypeData D) {S : L'} (hS : S ∈ D) (t : ℝ) :
    (L2Filtration.ofLatticeElement S).step t ∈ D := by
  rw [L2Filtration.stepEqBot_2]
  split_ifs
  exacts [hD.top, hS, hD.bot]

theorem spanMemD {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)
    {D : Set (h.W.M.Sub Unit)} (hD : TopBotSupIInfSubtypeData D) {k : ℕ} (u : Fin k → h.W.M.F)
    (hu : ∀ j t, (u j).step t ∈ D) (t : ℝ) : (boxSum Finset.univ u).step t ∈ D := by
  have hc : SmulBoxSpanDisjointUnionRightData {y : h.W.M.F | ∀ t, y.step t ∈ D} :=
    ⟨fun t => hD.stepEqBot t, fun c y hy => hD.stepBoundInProof c hy, fun x hx y hy => hD.stepEqIcc hx hy⟩
  exact (hc.spanInProof (fun j _ => hu j)) t

end DisjointOfSubsetRightOneSubDivTheory

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem disjointLeCard {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.SubFixedNeBotHiiData k A) :
    ∃ algebraMapInProof : ℝ, ∀ I₀ : Finset MixedAlphabetIndex, ∃ (T : Fin k → h.W.M.Sub Unit) (J : Fin k → Finset MixedAlphabetIndex),
      (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧ (∀ j, Disjoint (J j) I₀) ∧
      ∀ j, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration h.W.F (J j)) Unit (T j) ∧
        RealValuedLattice.rankDistance (T j) (A j) ≤ 1 / (10 * (Fintype.card h.D : ℝ) ^ 2) ∧ -h.onePoint (T j) ≤ algebraMapInProof := by
  have hε : (0 : ℝ) < 1 / (10 * (Fintype.card h.D : ℝ) ^ 2) := by
    have : 0 < Fintype.card h.D := Fintype.card_pos_iff.mpr h.b.index_nonempty
    positivity
  choose powerSeries powerSeriesDense hPowerSeriesEqBy using fun j => h.dense Unit (A j) _ hε
  choose I hI using fun j => existsSubmoduleSystem (W := h.W) (powerSeriesDense j)
  refine ⟨∑ j, |h.onePoint (powerSeries j)|, fun I₀ => ?_⟩
  obtain ⟨g, J, hm, hdisj, h0⟩ := DisjointOfSubsetRightOneSubDivTheory.relativeInequalityAtGtInl (Finset.univ.biUnion I) k I₀
  refine ⟨fun j => (h.W.act.hom (g j)).app Unit (powerSeries j), J, hdisj, h0, fun j => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨I', disjointInProof_23, hf, ho⟩ := hm j
    refine DisjointOfSubsetRightOneSubDivTheory.submoduleSystemApp _ (fun S hS => actMembership hf ho hS) ?_
    exact DisjointOfSubsetRightOneSubDivTheory.memRestrictTotalDegree
      (moveSubset ((Finset.subset_biUnion_of_mem I (Finset.mem_univ j)).trans disjointInProof_23)) (hI j)
  · have hfix := hA.fixed j (g j)
    calc RealValuedLattice.rankDistance ((h.W.act.hom (g j)).app Unit (powerSeries j)) (A j)
        = RealValuedLattice.rankDistance ((h.W.act.hom (g j)).app Unit (powerSeries j)) ((h.W.act.hom (g j)).app Unit (A j)) := by
          rw [hfix]
      _ ≤ RealValuedLattice.rankDistance (powerSeries j) (A j) :=
          RealValuedLattice.subBound_4 (OrderHomClass.mono _)
            (fun a => by rw [FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq]; exact h.W.rank_act _ _ _) _ _
      _ = RealValuedLattice.rankDistance (A j) (powerSeries j) := RealValuedLattice.supCommInfCommEq _ _
      _ ≤ _ := (hPowerSeriesEqBy j).le
  · have hdegImpl : h.onePoint ((h.W.act.hom (g j)).app Unit (powerSeries j)) = h.onePoint (powerSeries j) := by
      simp only [Ext.onePoint]
      rw [h.eqvInProof_3, h.deg.act _ _ (h.submoduleSystemFinrank _ (powerSeriesDense j))]
    rw [hdegImpl]
    exact (neg_le_abs _).trans
      (Finset.single_le_sum (f := fun i => |h.onePoint (powerSeries i)|) (fun i _ => abs_nonneg _) (Finset.mem_univ j))

theorem disjointIdentity_2 : ∃ c : ℝ, ∀ (x : h.W.M.F) (I₀ : Finset MixedAlphabetIndex), x.firstMoment = 0 →
    ∃ (φ : h.W.M.F) (J : Finset MixedAlphabetIndex), h.RangeStepCondition φ ∧ φ.firstMoment = 0 ∧ RenamingDisjointCondition J φ ∧ Disjoint J I₀ ∧
      StepCondition φ (8 * (Fintype.card h.D : ℝ) ^ 2 * radius (polynomialIff x)) ∧ IsPolarToInvariants (x ⊞₂ φ) ∧
      h.heightImpl φ ≤ c * radius (polynomialIff x) := by
  classical
  have hd1Impl : (1 : ℝ) ≤ (Fintype.card h.D : ℝ) := by
    have : 0 < Fintype.card h.D := Fintype.card_pos_iff.mpr h.b.index_nonempty
    exact_mod_cast this
  generalize hd : (Fintype.card h.D : ℝ) = d at hd1Impl ⊢
  have hd0Impl : (0 : ℝ) < d := by linarith
  obtain ⟨k, hk, A, hA⟩ := h.existsCardSub
  have factorialInProof_2 : (k : ℝ) ≤ d := by rw [← hd]; exact_mod_cast hk
  obtain ⟨algebraMapInProof, hT⟩ := h.disjointLeCard hA
  obtain ⟨T, J, -, -, hTj⟩ := hT ∅
  rw [hd] at hTj
  set quantitativeCarrier := Finset.univ.biUnion J with matrixDetEncodeBound
  have existsSmall : stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration h.W.F quantitativeCarrier ⊆ h.W.stepSubspaces := by
    rintro U ⟨y, a, hy, -, rfl⟩
    exact ⟨y, a, hy, rfl⟩
  have hIdealIdentity : ∀ j, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration h.W.F quantitativeCarrier) Unit (T j) := fun j =>
    DisjointOfSubsetRightOneSubDivTheory.memRestrictTotalDegree (moveSubset (Finset.subset_biUnion_of_mem J (Finset.mem_univ j))) (hTj j).1
  have hPointSubmoduleBound : ∀ j, h.W.IsStepGenerated (T j) := fun j => DisjointOfSubsetRightOneSubDivTheory.memRestrictTotalDegree existsSmall (hIdealIdentity j)
  obtain ⟨F, hContinuousIdentity, hF⟩ := PowersetMonoImage2SubsetTheory.valuationDistinct_4 h T hPointSubmoduleBound
  set c' : ℝ := ∑ U ∈ F, |h.onePoint U| with hc'
  have hValueNonneg_36 : 0 ≤ c' := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have coreInProof_96 : ∀ U ∈ F, -h.onePoint U ≤ c' := fun U hU =>
    (neg_le_abs _).trans (Finset.single_le_sum (f := fun U => |h.onePoint U|) (fun _ _ => abs_nonneg _) hU)
  refine ⟨16 * d ^ 2 * c', fun x I₀ hx => ?_⟩
  set θ := radius (polynomialIff x) with hθ
  have hValuePos_26 : 0 ≤ θ := dist_nonneg
  have hlg : ∀ i, 1 / d ≤ val (A i) := fun i => by
    rw [FiniteMassSubmoduleSystem.subCardEq, ← hd]; exact h.cardBound_76 _ (hA.fixed i) (hA.ne_bot i)
  have hValueNonneg_53 : ∀ i, 0 < val (A i) := fun i => lt_of_lt_of_le (by positivity) (hlg i)
  have hSizeIdentity_5 : ∀ i, 1 ≤ val (A i) * d := fun i => (div_le_iff₀ hd0Impl).1 (hlg i)
  have hmxImpl : ∀ i, |conePairing x (L2Filtration.ofLatticeElement (A i))| ≤ θ := fun i => (h.matrixConditionLePolynomialIff hA x x).2.2 i
  have hb : ∀ i, |conePairing x (L2Filtration.ofLatticeElement (A i)) / val (A i)| ≤ d * θ := by
    intro i
    rw [abs_div, abs_of_pos (hValueNonneg_53 i), div_le_iff₀ (hValueNonneg_53 i)]
    calc |conePairing x (L2Filtration.ofLatticeElement (A i))| ≤ θ * 1 := by rw [mul_one]; exact hmxImpl i
      _ ≤ θ * (val (A i) * d) := mul_le_mul_of_nonneg_left  (hSizeIdentity_5 i) hValuePos_26
      _ = d * θ * val (A i) := by ring
  have mulLeAdd : ∀ i j, |val (T j ⊓ A i) / val (A i) - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤
      RealValuedLattice.rankDistance (T j) (A j) / val (A i) := by
    intro i j
    have hl := hValueNonneg_53 i
    rw [Matrix.one_apply]
    split_ifs with hij
    · subst hij
      have hmono : val (T i ⊓ A i) ≤ val (A i) := RealValuedLattice.strict.monotone inf_le_right
      have hrel : val (A i) - val (T i ⊓ A i) ≤ RealValuedLattice.rankDistance (T i) (A i) := by
        have : val (A i) ≤ val (T i ⊔ A i) := RealValuedLattice.strict.monotone le_sup_right
        unfold RealValuedLattice.rankDistance; linarith
      rw [abs_sub_comm, abs_of_nonneg (by rw [sub_nonneg, div_le_one hl]; exact hmono),
        one_sub_div hl.ne']
      exact div_le_div_of_nonneg_right hrel hl.le
    · rw [sub_zero, abs_of_nonneg (div_nonneg (CompleteRankLattice.padicValRatNonneg _) hl.le)]
      apply div_le_div_of_nonneg_right _ hl.le
      have hbot : T j ⊓ A i ⊓ A j = ⊥ := by rw [inf_assoc, hA.disjointSpan i j hij, inf_bot_eq]
      have hmodImpl := RealValuedLattice.val_sup_add_val_inf (T j ⊓ A i) (A j)
      rw [hbot, CompleteRankLattice.val_bot] at hmodImpl
      have h1 : val (T j ⊓ A i ⊔ A j) ≤ val (T j ⊔ A j) :=
        RealValuedLattice.strict.monotone (sup_le_sup_right inf_le_left _)
      have h2 : val (T j ⊓ A j) ≤ val (A j) := RealValuedLattice.strict.monotone inf_le_right
      unfold RealValuedLattice.rankDistance; linarith
  have hSumGtMatrix : ∀ i, ∑ j, |(fun i j => val (T j ⊓ A i) / val (A i) : Matrix (Fin k) (Fin k) ℝ) i j -
      (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤ 1 / 10 := by
    intro i
    have htermImpl : ∀ j, |val (T j ⊓ A i) / val (A i) - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤
        d * (1 / (10 * d ^ 2)) := by
      intro j
      refine (mulLeAdd i j).trans ?_
      rw [div_le_iff₀ (hValueNonneg_53 i)]
      calc RealValuedLattice.rankDistance (T j) (A j) ≤ 1 / (10 * d ^ 2) * 1 := by rw [mul_one]; exact (hTj j).2.1
        _ ≤ 1 / (10 * d ^ 2) * (val (A i) * d) := mul_le_mul_of_nonneg_left (hSizeIdentity_5 i) (by positivity)
        _ = d * (1 / (10 * d ^ 2)) * val (A i) := by ring
    calc _ ≤ ∑ _j : Fin k, d * (1 / (10 * d ^ 2)) := Finset.sum_le_sum fun j _ => htermImpl j
      _ = k * (d * (1 / (10 * d ^ 2))) := by simp
      _ ≤ d * (d * (1 / (10 * d ^ 2))) := mul_le_mul_of_nonneg_right factorialInProof_2 (by positivity)
      _ = 1 / 10 := by
          have := hd0Impl.ne'
          first | (field_simp; done) | (field_simp; ring)
  obtain ⟨c, hNBound_5, hc⟩ := NormEqZeroMulVecSurjectiveIffIsTheory.aevalIdentity_30 _ hSumGtMatrix
    (fun i => conePairing x (L2Filtration.ofLatticeElement (A i)) / val (A i)) (mul_nonneg hd0Impl.le hValuePos_26) hb
  set cc : Fin k → ℝ≥0 := fun j => ⟨c j, (hc j).1⟩ with hcc
  have hLastCases_2 : ∀ j, (cc j : ℝ) = c j := fun j => rfl
  set rangeIff : h.W.M.F := boxSum Finset.univ fun j => cc j • L2Filtration.ofLatticeElement (T j) with huvInProof
  have hMatrixIdentity_6 : ∀ z : h.W.M.F, conePairing (0 : h.W.M.F) z = 0 := fun z => by
    simp [RadialMetricAction.conePairing, RadialMetricAction.radius, dist_comm]
  have hLinearIndependentSmulIdentity : ∀ i, conePairing rangeIff (L2Filtration.ofLatticeElement (A i)) = -conePairing x (L2Filtration.ofLatticeElement (A i)) + 2 * (d * θ) * val (A i) := by
    intro i
    rw [huvInProof, DisjointOfSubsetRightOneSubDivTheory.spanEqSum_8 (fun y => conePairing y (L2Filtration.ofLatticeElement (A i))) (hMatrixIdentity_6 _)
      (fun y z => (h.matrixConditionLePolynomialIff hA y z).2.1 i)]
    have hi := hNBound_5 i
    beta_reduce at hi
    simp only [matrixIdentity_4, L2Filtration.matrixIdentity_29, hLastCases_2]
    have hl := (hValueNonneg_53 i).ne'
    have : ∑ j, c j * val (T j ⊓ A i) =
        val (A i) * ∑ j, val (T j ⊓ A i) / val (A i) * c j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; field_simp
    rw [this, hi]
    first | (field_simp; done) | (field_simp; ring)
  have hRangeEqInfinitePlace_2 : ∑ i, val (A i) = 1 := by
    have := hA.sum ⊤
    simp only [top_inf_eq] at this
    have hm1 : FiniteMassSubmoduleSystem.rank (⊤ : h.W.M.Sub Unit) = 1 := h.W.mass
    simp only [FiniteMassSubmoduleSystem.subCardEq]
    rw [this, hm1]
  have hμ : rangeIff.firstMoment = 2 * (d * θ) := by
    rw [← IntegralFinsetSumTopInfEqTheory.matrixIdentity_300 h hA rangeIff]
    simp only [hLinearIndependentSmulIdentity, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, hRangeEqInfinitePlace_2,
      IntegralFinsetSumTopInfEqTheory.matrixIdentity_300 h hA x, hx]
    ring
  have hIteratedPreimageMembership : ∑ j, (cc j : ℝ) ≤ 4 * d ^ 2 * θ := by
    calc ∑ j, (cc j : ℝ) ≤ ∑ _j : Fin k, 4 * (d * θ) := Finset.sum_le_sum fun j _ => (hc j).2
      _ = k * (4 * (d * θ)) := by simp
      _ ≤ d * (4 * (d * θ)) := mul_le_mul_of_nonneg_right factorialInProof_2 (by positivity)
      _ = 4 * d ^ 2 * θ := by ring
  obtain ⟨hr0, hr1⟩ := OneLtDivDivNonposOfNonposOfNonnegTheory.spanEqBot h T cc
  have hRangeIffEqBy_2 : h.RangeStepCondition rangeIff := by
    unfold Ext.RangeStepCondition
    exact ⟨F.finite_toSet.subset (by rintro _ ⟨a, rfl⟩; exact hF cc a), fun a => hContinuousIdentity _ (hF cc a)⟩
  have hctr : rangeIff.shiftByNegFirstMoment = ((1 : ℝ≥0) • rangeIff).shift (-rangeIff.firstMoment) := by rw [one_smul]; rfl
  have hToAffineEqSubset : h.RangeStepCondition rangeIff.shiftByNegFirstMoment := by rw [hctr]; exact h.natAbsInProof_4 1 _ hRangeIffEqBy_2
  have hENNRealGt : ArithmeticProofFramework.totalRank (h.W.M.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact h.W.mass
  have hStepIdentity_9 : ∀ t, rangeIff.shiftByNegFirstMoment.step t = rangeIff.step (t + 2 * (d * θ)) := fun t => by
    rw [hctr, one_smul, L2Filtration.natAbsEqStep, hμ, sub_neg_eq_add]
  have hD := topBot_7 (W := h.W) (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration h.W.F quantitativeCarrier)
  have hRangeIffEqBy : RenamingDisjointCondition quantitativeCarrier rangeIff.shiftByNegFirstMoment := by
    apply moveIdentity_3
    intro t
    rw [hStepIdentity_9]
    rw [huvInProof]
    exact DisjointOfSubsetRightOneSubDivTheory.spanMemD h hD _ (fun j t => hD.stepBoundInProof (cc j)
      (DisjointOfSubsetRightOneSubDivTheory.stepMemD hD
        (FiniteMassSubmoduleSystem.aMembership_11 (M := h.W.M) (𝒰 := stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration h.W.F quantitativeCarrier) (hIdealIdentity j))) t) _
  obtain ⟨g, I', hExistsDisjoint, hSubmoduleDependsOn⟩ := existsDisjoint quantitativeCarrier I₀
  refine ⟨g • rangeIff.shiftByNegFirstMoment, I', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [GaussianGeometry.arithmeticActionLeftMulMatrix]; exact h.isRatInProof_3 g hToAffineEqSubset
  · rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.subgroupEquivMatrixEq]; exact L2Filtration.valueEqZero_13 hENNRealGt rangeIff
  · have := RenamingDisjointCondition.elimNeZero (I := ∅) (by simpa using hRangeIffEqBy) hSubmoduleDependsOn (Finset.disjoint_empty_left _)
    simpa using this
  · exact Finset.disjoint_of_subset_right Finset.subset_union_right hExistsDisjoint
  · unfold StepCondition
    refine ⟨?_, fun a ha => ?_⟩
    · have h4 : (0 : ℝ) ≤ 4 * d - 1 := by linarith
      have hle : -(8 * d ^ 2 * θ) + 2 * (d * θ) ≤ 0 := by
        nlinarith [mul_nonneg hd0Impl.le hValuePos_26, mul_nonneg (mul_nonneg hd0Impl.le hValuePos_26) h4]
      rw [stepEqAct_2, hStepIdentity_9, hr0 _ hle, map_top]
    · have hlt : ∑ j, (cc j : ℝ) < a + 2 * (d * θ) := by
        nlinarith [hIteratedPreimageMembership, ha, mul_nonneg (sq_nonneg d) hValuePos_26, mul_nonneg hd0Impl.le hValuePos_26]
      rw [stepEqAct_2, hStepIdentity_9, hr1 _ hlt, map_bot]
  · refine (h.matrixConditionLePolynomialIff hA (x ⊞₂ g • rangeIff.shiftByNegFirstMoment) x).1.2 fun i => ?_
    have hfix : g • L2Filtration.ofLatticeElement (A i) = L2Filtration.ofLatticeElement (A i) := by
      refine L2Filtration.ext (funext fun t => ?_)
      rw [stepEqAct_2, L2Filtration.stepEqBot_2]
      split_ifs
      · exact map_top ((h.W.act.hom g).app Unit)
      · exact hA.fixed i g
      · exact map_bot ((h.W.act.hom g).app Unit)
    have hmgImpl : conePairing (g • rangeIff.shiftByNegFirstMoment) (L2Filtration.ofLatticeElement (A i)) = conePairing rangeIff.shiftByNegFirstMoment (L2Filtration.ofLatticeElement (A i)) := by
      conv_lhs => rw [← hfix]
      rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.matrixIdentity_34]
    rw [(h.matrixConditionLePolynomialIff hA x (g • rangeIff.shiftByNegFirstMoment)).2.1 i, hmgImpl, L2Filtration.shiftByNegFirstMoment, L2Filtration.matrixIdentity_33, L2Filtration.matrixIdentityEq, hLinearIndependentSmulIdentity, hμ]
    ring
  · rw [GaussianGeometry.arithmeticActionLeftMulMatrix, h.heightIdentity_2 g hToAffineEqSubset, hctr, h.heightIdentity_4, NNReal.coe_one, one_mul]
    have hR0Impl : 0 ≤ ∑ j, (cc j : ℝ) := Finset.sum_nonneg fun j _ => (cc j).2
    have hR : StepCondition rangeIff (∑ j, (cc j : ℝ)) := by
      unfold StepCondition
      exact ⟨hr0 _ (neg_nonpos.2 hR0Impl), fun a ha => hr1 a ha⟩
    refine (VolumeRealIccOfLeIntegralNegTheory.heightLeMul_4 h rangeIff hRangeIffEqBy_2 hR0Impl hValueNonneg_36 hR fun a => coreInProof_96 _ (hF cc a)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hIteratedPreimageMembership hValueNonneg_36, mul_nonneg (mul_nonneg (sq_nonneg d) hValuePos_26) hValueNonneg_36]

end Ext

end ZeroFreeHalfPlane.Field
