module
public import P.Framework.GaussianModels.StepRankIntegrals.TendstoGtDist
import P.Framework.GaussianModels.StepRankIntegrals.TendstoGtAtTop
import P.Framework.GaussianModels.StepRankIntegrals.MatrixEqInl
import P.Framework.GaussianModels.CentralLimitModels.ExistsSubmoduleEval
import P.Framework.GaussianModels.StepRankIntegrals.TendstoGtStep

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.CongrDistLimUnderTheory
open RadialMetricAction PartitionPath RealValuedLattice

variable {I : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}

theorem aevalIffIdentity_12 (k : ℕ) : (zero : PartitionPath MixedAlphabetIndex).pull k = zero := by
  funext t
  simp only [PartitionPath.pull, PartitionPath.zero, PartitionPath.F]
  split_ifs
  · rfl
  all_goals exact Setoid.ext fun _ _ => by simp [Setoid.comap_rel]

theorem pullInProof_2 (hx : x.IsNonnegativeFiltration) (k : ℕ) : (x.pull k).IsNonnegativeFiltration :=
  (pullSubmoduleCard k hx hx.1.choose_spec).1

private theorem leRfl_31 {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I : Finset N} {y : PartitionPath N}
    (h : y.IsFiltrationOn I) : OnCommonChain I y y := by
  simpa only [h.valuationEqZero] using (h.liftValuationBound le_rfl le_rfl).1

theorem leTotalImp (h : x.IsFiltrationOn I) : OnCommonChain I x x := leRfl_31 h

theorem tendstoGtPull_3 (hx : x.IsNonnegativeFiltration) : Tendsto (fun k => (x.pull k).norm) atTop (𝓝 x.norm) := by
  obtain ⟨I, hI⟩ := hx.1
  have lim := (tendstoGtSubmoduleCard hx hx (leTotalImp hI)).sqrt
  rw [← hI.normEqValuationBound, Real.sqrt_sq (PartitionPath.normNonneg x)] at lim
  refine lim.congr fun k => ?_
  rw [← (pullSubmoduleCard k hx hI).2.normEqValuationBound, Real.sqrt_sq (PartitionPath.normNonneg _)]

theorem subLeSum_7 {M : FiniteMassSubmoduleSystem.{0} ℚ} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ)
    (U V : κ → M.Sub Unit) : |FiniteMassSubmoduleSystem.rank (columnSpan v U) - FiniteMassSubmoduleSystem.rank (columnSpan v V)| ≤ ∑ i,
        rankDistance (U i) (V i) := by
  have h1 := FromColsISupSumTheory.subLeRel v U V
  have h2 := FromColsISupSumTheory.subLeRel v V U
  have s : ∑ i, rankDistance (U i) (V i) = ∑ i, RealValuedLattice.rel (U i) (V i) + ∑ i, RealValuedLattice.rel (V i) (U i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => relIdentity_2 _ _
  have n1 : 0 ≤ ∑ i, RealValuedLattice.rel (U i) (V i) := Finset.sum_nonneg fun i _ => relNonneg _ _
  have n2Impl : 0 ≤ ∑ i, RealValuedLattice.rel (V i) (U i) := Finset.sum_nonneg fun i _ => relNonneg _ _
  rw [abs_sub_le_iff]
  constructor <;> linarith

variable (m : GaussianSeedModel BinaryIndex)

def limUnderAtTop_4 (x : PartitionPath MixedAlphabetIndex) : m.M.F := limUnder atTop fun k => m.F (x.pull k)

theorem tendstoGtPull (hx : x.IsNonnegativeFiltration) : Tendsto (fun k => m.F (x.pull k)) atTop (𝓝 (limUnderAtTop_4 m x)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (m.cauchySeqGtPull hx))

theorem aevalIffIdentity_17 : limUnderAtTop_4 m zero = m.F zero := by
  simp only [limUnderAtTop_4, aevalIffIdentity_12]
  exact tendsto_const_nhds.limUnder_eq

private theorem stepEqNorm_3 {y : PartitionPath BinaryIndex} (hy : y.IsNonnegativeFiltration) (b : ℝ) :
    FiniteMassSubmoduleSystem.rank ((m.F y).step b) = gaussianRealReal y.norm b := by
  obtain ⟨J, hJImpl⟩ := hy.1
  have h := m.normal J y y hy hy (leRfl_31 hJImpl) y.norm y.norm 0 hJImpl.normEqValuationBound
    (by rw [← sq, hJImpl.normEqValuationBound]) (by rw [hJImpl.normEqValuationBound]; ring) b b
  rw [inf_idem] at h
  rw [h, bivariateGaussianTail, gaussianRealReal]
  have e : {z : ℝ × ℝ | b ≤ y.norm * z.1 ∧ b ≤ y.norm * z.1 + 0 * z.2} =
      {z : ℝ | b ≤ y.norm * z} ×ˢ Set.univ := by
    ext z
    simp
  rw [e, measureReal_prod_prod, probReal_univ, mul_one]

theorem stepEqNorm_2 (hx : x.IsNonnegativeFiltration) (ne : x ≠ zero) (b : ℝ) : val ((limUnderAtTop_4 m x).step b) =
    gaussianRealReal x.norm b := by
  have hm : totalRank (m.M.Sub Unit) = 1 := m.mass
  have hd : x.norm ≠ 0 := fun h => ne ((hx.1.normIff_4).1 h)
  refine L2Filtration.stepIdentity_36 hm (tendstoGtPull m hx) ?_ (fun c => ?_) b
  · exact continuous_iff_continuousAt.2 fun c =>
      (continuousAtGt_2 hd c).comp (continuousAt_const.prodMk continuousAt_id)
  · have := (continuousAtGt_2 hd c).tendsto.comp
      ((tendstoGtPull_3 hx).prodMk_nhds tendsto_const_nhds)
    exact this.congr fun k => (stepEqNorm_3 m (pullInProof_2 hx k) c).symm

structure IsHomogeneousSubalgebraCondition (y : ℕ → PartitionPath BinaryIndex) (x : PartitionPath MixedAlphabetIndex) : Prop where
  chain : x.IsNonnegativeFiltration
  tendsto : Tendsto (fun k => m.F (y k)) atTop (𝓝 (limUnderAtTop_4 m x))
  zero : x = zero → ∀ k, y k = zero

theorem pullGt (hx : x.IsNonnegativeFiltration) : IsHomogeneousSubalgebraCondition m (fun k => x.pull k) x :=
  ⟨hx, tendstoGtPull m hx, fun h k => by rw [h, aevalIffIdentity_12]⟩

variable {m} in
theorem IsHomogeneousSubalgebraCondition.tendstoGtStep_2 {y : ℕ → PartitionPath BinaryIndex} (h : IsHomogeneousSubalgebraCondition m y x) (b : ℝ) :
    Tendsto (fun k => rankDistance ((m.F (y k)).step b) ((limUnderAtTop_4 m x).step b)) atTop (𝓝 0) := by
  by_cases hz : x = PartitionPath.zero
  · subst hz
    simp only [h.zero rfl, aevalIffIdentity_17, valueEqZero_30, tendsto_const_nhds]
  have hd : x.norm ≠ 0 := fun e => hz ((h.chain.1.normIff_4).1 e)
  have hm : totalRank (m.M.Sub Unit) = 1 := m.mass
  refine L2Filtration.tendstoGtStep_9 hm h.tendsto ?_
  have e : (fun c => val ((limUnderAtTop_4 m x).step c)) = fun c => gaussianRealReal x.norm c :=
    funext (stepEqNorm_2 m h.chain hz)
  rw [e]
  exact (continuousAtGt_2 hd b).comp (continuousAt_const.prodMk continuousAt_id)

theorem equivGtPull {κ : Type} [Finite κ] {x : κ → PartitionPath MixedAlphabetIndex} (hx : ∀ i, (x i).IsNonnegativeFiltration)
    {g : Equiv.Perm (SampleSpace MixedAlphabetIndex)} (hg : IsRenaming g) : ∃ h : ℕ → Equiv.Perm (SampleSpace BinaryIndex),
      (∀ k, IsRenaming (h k)) ∧ ∀ i,
          IsHomogeneousSubalgebraCondition m (fun k => ((x i).pull k).move (h k)) ((x i).move g) := by
  obtain ⟨I₀, hI₀⟩ := hg
  obtain ⟨I, hI⟩ := polynomialNeNum x fun i => (hx i).1
  obtain ⟨h, hh, lim⟩ := m.tendstoGtDist_9 (hI₀.mono (Finset.subset_union_left (s₂ := I)))
  refine ⟨h, hh, fun i => ?_⟩
  have hxg : ((x i).move g).IsNonnegativeFiltration := leTopImpMap.move (hx i) ⟨I₀, hI₀⟩
  refine ⟨hxg, (tendstoGtPull m hxg).congr_dist
      (lim (x i) (hx i) ((hI i).elimConditionMonoFinite Finset.subset_union_right)), ?_⟩
  intro e k
  have : x i = zero := ((hx i).1.normIff_4).1 (by
    rw [← (hx i).1.moveEqNorm ⟨I₀, hI₀⟩, e, aevalIffEqZero])
  simp only [this, aevalIffIdentity_12, aevalIffIdentity_2]

theorem tendstoGtStep_15 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    {x : κ → PartitionPath MixedAlphabetIndex}
    {y : κ → ℕ → PartitionPath BinaryIndex} (h : ∀ i, IsHomogeneousSubalgebraCondition m (y i) (x i)) (a : κ → ℝ) :
    Tendsto (fun k => FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (m.F (y i k)).step (a i))) atTop
      (𝓝 (FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (limUnderAtTop_4 m (x i)).step (a i)))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have lim := tendsto_finsetSum Finset.univ fun i _ => (h i).tendstoGtStep_2 (a i)
  rw [Finset.sum_const_zero] at lim
  exact squeeze_zero (fun _ => dist_nonneg) (fun k => (Real.dist_eq _ _).trans_le
    (subLeSum_7 v _ _)) lim

theorem moveEqStep_2 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → PartitionPath MixedAlphabetIndex)
    (a : κ → ℝ)
    (g : Equiv.Perm (SampleSpace MixedAlphabetIndex)) (hx : ∀ i, (x i).IsNonnegativeFiltration) (hg : IsRenaming g) :
    FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (limUnderAtTop_4 m ((x i).move g)).step (a i)) =
      FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (limUnderAtTop_4 m (x i)).step (a i)) := by
  obtain ⟨h, hh, ap⟩ := equivGtPull m hx hg
  refine tendsto_nhds_unique (tendstoGtStep_15 m v ap a) ?_
  refine (tendstoGtStep_15 m v (fun i => pullGt m (hx i)) a).congr fun k => ?_
  exact (m.move v (fun i => (x i).pull k) a (h k) (fun i => pullInProof_2 (hx i) k) (hh k)).symm

private theorem addBound_31 {L : Type*} [Lattice L] [RealValuedLattice L] (A A' B B' : L) :
    rankDistance (A ⊓ B) (A' ⊓ B') ≤ rankDistance A A' + rankDistance B B' := by
  have e : rankDistance (A' ⊓ B) (A' ⊓ B') ≤ rankDistance B B' := by
    rw [inf_comm A', inf_comm A']
    exact relIdentityAddLeAddLe _ _ _
  linarith [relBound_4 (A ⊓ B) (A' ⊓ B) (A' ⊓ B'), relIdentityAddLeAddLe A A' B]

private theorem addBound_39 {L : Type*} [Lattice L] [RealValuedLattice L] (A A' B B' : L) :
    rankDistance (A ⊔ B) (A' ⊔ B') ≤ rankDistance A A' + rankDistance B B' := by
  have e : rankDistance (A' ⊔ B) (A' ⊔ B') ≤ rankDistance B B' := by
    rw [sup_comm A', sup_comm A']
    exact relIdentityAddLeAddLe_2 _ _ _
  linarith [relBound_4 (A ⊔ B) (A' ⊔ B) (A' ⊔ B'), relIdentityAddLeAddLe_2 A A' B]

private theorem subBound {L : Type*} [Lattice L] [RealValuedLattice L] (A B : L) : |val A - val B| ≤
    rankDistance A B := by
  rw [abs_sub_le_iff, rankDistance]
  constructor <;> linarith [strictMonotoneLe (le_sup_left : A ≤ A ⊔ B), strictMonotoneLe (le_sup_right : B ≤ A ⊔ B),
    strictMonotoneLe (inf_le_left : A ⊓ B ≤ A), strictMonotoneLe (inf_le_right : A ⊓ B ≤ B)]

private theorem tendstoAtTop_22 {f g h : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (le : ∀ k, f k ≤ g k + h k)
    (hg : Tendsto g atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have lim := hg.add hh
  rw [add_zero] at lim
  exact squeeze_zero hf le lim

private theorem tendstoGtEval_5 {ι : Type} [Fintype ι] (w : submoduleInProof_72 ℚ ({x : PartitionPath MixedAlphabetIndex // x.IsNonnegativeFiltration} × ℝ) ι) :
    Tendsto (fun k => rankDistance (w.eval (M := m.M.toSubmoduleSystem) (subInProof_62 PartitionPath.IsNonnegativeFiltration fun x => m.F (x.pull k)))
      (w.eval (subInProof_62 PartitionPath.IsNonnegativeFiltration (limUnderAtTop_4 m)))) atTop (𝓝 0) := by
  induction w with
  | gen p => exact (pullGt m p.1.2).tendstoGtStep_2 p.2
  | bot ι => simp only [submoduleInProof_72.eval, valueEqZero_30, tendsto_const_nhds]
  | inf w w' ih ih' =>
    exact tendstoAtTop_22 (fun _ => valueNonneg_8 _ _) (fun _ => addBound_31 _ _ _ _) ih ih'
  | sup w w' ih ih' =>
    exact tendstoAtTop_22 (fun _ => valueNonneg_8 _ _) (fun _ => addBound_39 _ _ _ _) ih ih'
  | map t w ih => exact squeeze_zero (fun _ => valueNonneg_8 _ _) (fun _ => FiniteMassSubmoduleSystem.subBound_7 t _ _) ih
  | comap t w ih => exact squeeze_zero (fun _ => valueNonneg_8 _ _) (fun _ => FiniteMassSubmoduleSystem.comapSubmoduleBound t _ _) ih

theorem tendstoGt_8 {ι : Type} [Fintype ι] (w : submoduleInProof_72 ℚ ({x : PartitionPath MixedAlphabetIndex // x.IsNonnegativeFiltration} × ℝ) ι) :
    Tendsto (fun k => FiniteMassSubmoduleSystem.rank (M := m.M)
        (w.eval (subInProof_62 PartitionPath.IsNonnegativeFiltration fun x => m.F (x.pull k)))) atTop
      (𝓝 (FiniteMassSubmoduleSystem.rank (M := m.M) (w.eval (subInProof_62 PartitionPath.IsNonnegativeFiltration (limUnderAtTop_4 m))))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun k => (Real.dist_eq _ _).trans_le (by
    rw [← FiniteMassSubmoduleSystem.subCardEq, ← FiniteMassSubmoduleSystem.subCardEq]; exact subBound _ _)) (tendstoGtEval_5 m w)

theorem normIdentity_50 {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I : Finset N} {x x' : PartitionPath N}
    (hc : OnCommonChain I x x') : x.norm ^ 2 = entropyProfilePairing I x x ∧ x.norm * (entropyProfilePairing I x x' / x.norm) =
        entropyProfilePairing I x x' ∧
      (entropyProfilePairing I x x' / x.norm) ^ 2 + √(entropyProfilePairing I x' x' - (entropyProfilePairing I x x' / x.norm) ^ 2) ^ 2 =
          entropyProfilePairing I x' x' := by
  have hA := hc.1.normEqValuationBound
  have hC := hc.2.1.normEqValuationBound
  rw [← Real.sqrt_sq (PartitionPath.normNonneg x), hA]
  exact powIdentity_56 (hA ▸ sq_nonneg _) (hC ▸ sq_nonneg _) (valuationBoundBound_3 hc.1 hc.2.1)

theorem tendstoGtPull_2 (hx : x.IsNonnegativeFiltration) (hx' : x'.IsNonnegativeFiltration) (hc : OnCommonChain I x x') :
    Tendsto (fun k => entropyProfilePairing (MixedAlphabetIndex.submoduleCard_2 k I) (x.pull k) (x'.pull k) / (x.pull k).norm) atTop
      (𝓝 (entropyProfilePairing I x x' / x.norm)) := by
  by_cases h0 : x.norm = 0
  · obtain rfl : x = zero := (hx.1.normIff_4).1 h0
    simp only [aevalIffIdentity_12, aevalIffEqZero, div_zero]
    exact tendsto_const_nhds
  · exact (tendstoGtSubmoduleCard hx hx' hc).div (tendstoGtPull_3 hx) h0

private theorem tendstoGtAtTop_89 {L : Type*} [Lattice L] [RealValuedLattice L] {U V : ℕ → L} {U' V' : L}
    (hU : Tendsto (fun k => rankDistance (U k) U') atTop (𝓝 0))
        (hV : Tendsto (fun k => rankDistance (V k) V') atTop (𝓝 0)) :
    Tendsto (fun k => val (U k ⊓ V k)) atTop (𝓝 (val (U' ⊓ V'))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendstoAtTop_22 (fun _ => dist_nonneg)
    (fun k => ((Real.dist_eq _ _).trans_le (subBound _ _)).trans
        (addBound_31 _ _ _ _)) hU hV

theorem hxLaw : HasGaussianChainLaw PartitionPath.IsNonnegativeFiltration (limUnderAtTop_4 m) := by
  intro I x x' hx hx' hc p q r hp hq hr a b
  obtain ⟨c₁, c₂, c₃⟩ := normIdentity_50 hc
  rw [← realIdentity_2, linearCombinationEq (hp.trans c₁.symm) (hq.trans c₂.symm)
      (hr.trans c₃.symm)]
  have corner : ∀ k a b, val ((m.F (x.pull k)).step a ⊓ (m.F (x'.pull k)).step b) =
      bivariateGaussianTail (x.pull k).norm (entropyProfilePairing (MixedAlphabetIndex.submoduleCard_2 k I) (x.pull k) (x'.pull k)
          / (x.pull k).norm)
        √(entropyProfilePairing (MixedAlphabetIndex.submoduleCard_2 k I) (x'.pull k) (x'.pull k) -
          (entropyProfilePairing (MixedAlphabetIndex.submoduleCard_2 k I) (x.pull k) (x'.pull k) / (x.pull k).norm) ^ 2) a b :=
              fun k a b => by
    have hk := submoduleCardPull k hx hx' hc
    obtain ⟨d₁, d₂, d₃⟩ := normIdentity_50 hk
    exact m.normal _ _ _ (pullInProof_2 hx k) (pullInProof_2 hx' k) hk _ _ _ d₁ d₂ d₃ a b
  have hq' := tendstoGtPull_2 hx hx' hc
  have hr' := ((tendstoGtSubmoduleCard hx' hx' (leTotalImp hc.2.1)).sub (hq'.pow 2)).sqrt
  have law : L2Filtration.jointRankMeasure (limUnderAtTop_4 m x) (limUnderAtTop_4 m x') = measureInProof_5 x.norm (entropyProfilePairing I x x' / x.norm)
      √(entropyProfilePairing I x' x' - (entropyProfilePairing I x x' / x.norm) ^ 2) := by
    refine leAntisymmContEq (fun k => measureInProof_5 _ _ _) (fun a b => ?_)
      (fun f hf valuationLePow => tendstoGtAtTop_31 (tendstoGtPull_3 hx) hq' hr' hf valuationLePow)
    simp only [L2Filtration.jointRankMeasure_Ici_prod_Ici, realIdentity_2, ← corner]
    exact tendstoGtAtTop_89 ((pullGt m hx).tendstoGtStep_2 a) ((pullGt m hx').tendstoGtStep_2 b)
  rw [← law, L2Filtration.jointRankMeasure_Ici_prod_Ici]
  rfl

theorem tendstoNhdsUniqueHxEq (I I' : Finset MixedAlphabetIndex) (x x' : PartitionPath MixedAlphabetIndex) (hx : x.IsNonnegativeFiltration) (hx' : x'.IsNonnegativeFiltration)
    (on : x.IsFiltrationOn I)
    (hcovInProof : x'.IsFiltrationOn I') (hd : Disjoint I I') : limUnderAtTop_4 m (x.add x') = limUnderAtTop_4 m x ⊞₂ limUnderAtTop_4 m x' := by
  refine tendsto_nhds_unique (tendstoGtPull m (leTopImpMap.add hx hx' on hcovInProof hd)) ?_
  refine ((RadialMetricAction.continuousGt.tendsto _).comp
      ((tendstoGtPull m hx).prodMk_nhds (tendstoGtPull m hx'))).congr
    fun k => ?_
  obtain ⟨c, o⟩ := pullSubmoduleCard k hx on
  obtain ⟨c', o'⟩ := pullSubmoduleCard k hx' hcovInProof
  rw [Function.comp_apply, pullIdentity_5, m.add _ _ _ _ c c' o o' (disjointSubmoduleCard k hd k)]

theorem stepPull : IndependentRanksMultiply PartitionPath.IsNonnegativeFiltration (limUnderAtTop_4 m) := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, hw⟩ := existsSubmoduleEval hS
  obtain ⟨w', rfl, hw'⟩ := existsSubmoduleEval hT
  obtain ⟨v, hvImpl⟩ := submoduleInProof_72.subEqEval.{0} w w'
  have lim := tendstoGt_8 m v
  simp only [hvImpl] at lim
  refine tendsto_nhds_unique lim (((tendstoGt_8 m w).mul (tendstoGt_8 m w')).congr fun k => ?_)
  have steps : ∀ {J : Finset MixedAlphabetIndex} (x : PartitionPath MixedAlphabetIndex) (a : ℝ), x.IsNonnegativeFiltration → x.IsFiltrationOn J →
      (m.F (x.pull k)).step a ∈ stepSubspacesOn PartitionPath.IsNonnegativeFiltration m.F (MixedAlphabetIndex.submoduleCard_2 k J) := fun x a hx on =>
    ⟨x.pull k, a, pullInProof_2 hx k, (pullSubmoduleCard k hx on).2, rfl⟩
  exact (m.prod _ _ (disjointSubmoduleCard k hd k) _ _ (hw m.M _ _ steps) (hw' m.M _ _ steps)).symm

end ArithmeticProofFramework.CongrDistLimUnderTheory
