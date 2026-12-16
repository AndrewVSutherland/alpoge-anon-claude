module
public import P.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas
public import P.Framework.GaussianModelRealization.PartitionPaths.RenamingGroup
import P.Framework.GaussianModelRealization.PartitionPaths.DisjointSdiffLeTopEq
import P.Framework.GaussianModelRealization.PartitionPaths.IocMemNhdsLEFinite

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {N : Type} [CoordinateAlphabet N] [DecidableEq N]

theorem sizeGtQuotient (I : Finset N) (Y : SamplePartition N) :
    partitionEntropy I Y = ContinuousDifferentiableCondition.H fun a : (n : I) → Fin (CoordinateAlphabet.size (n : N)) => Quotient.mk Y (extendByZero I a) :=
  DisjointUnusedSectionVarsTheory.sizeGtQuotient I Y
theorem topEqZero_2 (I : Finset N) : partitionEntropy I (⊤ : SamplePartition N) = 0 := DisjointUnusedSectionVarsTheory.topEqZero_2 I
theorem quotientSoundLe (I : Finset N) {Y Y' : SamplePartition N} (h : Y ≤ Y') : partitionEntropy I Y' ≤ partitionEntropy I Y := DisjointUnusedSectionVarsTheory.quotientSoundLe I h
theorem valueNonneg_43 (I : Finset N) (Y : SamplePartition N) : 0 ≤ partitionEntropy I Y := (topEqZero_2 I).symm.le.trans (quotientSoundLe I le_top)
theorem yIdentity_13 {I : Finset N} {Y Y' : SamplePartition N} (hY : Y.IsSupportedOn I) (h : Y ≤ Y') (e : partitionEntropy I Y ≤ partitionEntropy I Y') :
    Y = Y' := DisjointUnusedSectionVarsTheory.yIdentity_13 hY h e
theorem disjointSdiffLeTopEq {I I' : Finset N} (h : I ⊆ I') {Y : SamplePartition N} (hY : Y.IsSupportedOn I) : partitionEntropy I' Y = partitionEntropy I Y :=
  DisjointUnusedSectionVarsTheory.disjointSdiffLeTopEq h hY
theorem unionEqAdd_2 {I I' : Finset N} (h : Disjoint I I') {Y Y' : SamplePartition N} (hY : Y.IsSupportedOn I)
    (hY' : Y'.IsSupportedOn I') : partitionEntropy (I ∪ I') (Y ⊓ Y') = partitionEntropy I Y + partitionEntropy I' Y' := DisjointUnusedSectionVarsTheory.unionEqAdd_2 h hY hY'

namespace PartitionPath
open DisjointUnusedSectionVarsTheory
variable {I I' : Finset N} {x x' y : PartitionPath N}
theorem IsFiltrationOn.elimConditionMonoFinite (h : x.IsFiltrationOn I) (le : I ⊆ I') : x.IsFiltrationOn I' := ElimCondition.monoFinite h le
theorem IsFiltrationOn.aevalIdentity_24 (h : x.IsFiltrationOn I) (h' : x.IsFiltrationOn I') : x.IsFiltrationOn (I ∩ I') := monoFinite_3 h h'
theorem polynomialNeNum {κ : Type} [Finite κ] (x : κ → PartitionPath N) (h : ∀ i, (x i).IsFinitelySupportedFiltration) : ∃ I, ∀ i, (x i).IsFiltrationOn I := by
  have := Fintype.ofFinite κ
  choose I hI using h
  exact ⟨Finset.univ.biUnion I, fun i => (hI i).elimConditionMonoFinite (Finset.subset_biUnion_of_mem I (Finset.mem_univ i))⟩
theorem zeroLeOneMove {Y : SamplePartition N} (h : Y.IsSupportedOn I) : (F Y).IsFiltrationOn I := by
  rw [diteEqLeftConstEq_2 Y I]; exact (valuationBoundGt_2 h 0 1 zero_le_one).moveInProof
theorem submoduleCondition_2 {Y : SamplePartition N} (h : Y.IsSupportedOn I) : (negativeStep Y I).IsFiltrationOn I := by
  rw [valuationBoundIdentity_26 Y I]; exact (valuationBoundGt_2 h (-1) 0 (by norm_num)).moveInProof
theorem aevalIff_6 : (zero : PartitionPath N).IsFiltrationOn I := ElimCondition.aevalIff_6.elimConditionMonoFinite (Finset.empty_subset I)
theorem iteEqLeftEvalIff {Y : SamplePartition N} (h : Y.IsSupportedOn I) : (F Y).IsNonnegativeFiltration :=
  ⟨⟨I, zeroLeOneMove h⟩, fun t ht => by simp [F, ht]⟩
theorem IsFiltrationOn.evalIff (h : x.IsFiltrationOn I) {ξ : ℝ} (hξ : 0 < ξ) : (x.dilate ξ).IsFiltrationOn I := by
  rw [← xIdentity_45 h, evalIffIdentity_13 hξ]
  exact ((ofApplyValuationBound h).comp (continuous_id.div_const ξ) (fun a b hab => div_le_div_of_nonneg_right hab hξ.le)
    fun t => ⟨t * ξ, by simp [hξ.ne']⟩).moveInProof
theorem IsFiltrationOn.add (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I') (hd : Disjoint I I') : (x.add x').IsFiltrationOn (I ∪ I') := by
  rw [unionIdentity_5 h h' hd]; exact ((ofApplyValuationBound h).degreeOfLeN (ofApplyValuationBound h')).moveInProof
theorem IsFiltrationOn.move (h : x.IsFiltrationOn I) {g : Equiv.Perm (SampleSpace N)} (h₁ : (coordinatePartition I).move g = coordinatePartition I')
    (h₂ : (outsidePartition I).move g = outsidePartition I') : (x.move g).IsFiltrationOn I' := by
  rw [← xIdentity_45 h, moveIdentity_18 h₂]; exact ((ofApplyValuationBound h).move h₁).moveInProof
theorem IsFinitelySupportedFiltration.move (h : x.IsFinitelySupportedFiltration) {g : Equiv.Perm (SampleSpace N)} (hg : IsRenaming g) : (x.move g).IsFinitelySupportedFiltration := by
  obtain ⟨J, hJImpl⟩ := hg
  exact ElimCondition.moveInProof_5 h ⟨J, hJImpl⟩ ⟨J, hJImpl.fderivIdentity⟩
theorem IsFiltrationOn.moveEqX (h : x.IsFiltrationOn I') {g : Equiv.Perm (SampleSpace N)} (hg : Renaming g I)
    (hd : Disjoint I I') : x.move g = x := by
  funext t
  show SamplePartition.move g (x t) = x t
  rcases lt_or_ge 0 t with ht | ht
  · exact Renaming.moveEqX hg hd (h.pos t ht)
  · rw [h.neg t ht, SamplePartition.moveIdentity_7, Renaming.moveEqX hg hd (subringInProof_69 x I' t), moveIdentity_14 hg hd]
theorem IsFiltrationOn.lift (h : x.IsFiltrationOn I) {ϱ : ℝ} (hLamBound_3 : 0 ≤ ϱ) : (x.lift ϱ I).IsFiltrationOn I := by
  rw [polynomialIdentity_16]
  exact ((ofApplyValuationBound h).comp (continuous_id.sub continuous_const) (fun a b hab => sub_le_sub_right hab ϱ)
    fun t => ⟨t + ϱ, by simp⟩).moveInProof
theorem IsFiltrationOn.atTopLift (h : x.IsFiltrationOn I) : ∀ᶠ ϱ : ℝ in atTop, (x.lift ϱ I).IsNonnegativeFiltration := by
  obtain ⟨t₀, ht₀⟩ := h.low
  filter_upwards [eventually_ge_atTop (max 0 (-t₀))] with ϱ hLamBound_3
  refine ⟨⟨I, h.lift (le_of_max_le_left hLamBound_3)⟩, fun t ht => ?_⟩
  have hs : x (t - ϱ) = ⊥ := le_bot_iff.1 (ht₀ ▸ h.mono (by linarith [le_of_max_le_right hLamBound_3]))
  simp only [PartitionPath.lift, ht, ↓reduceIte, PartitionPath.restrict, hs, bot_sup_eq, valuationBoundEqBot]
theorem add_comm' (x x' : PartitionPath N) : x.add x' = x'.add x := by
  funext t; simp only [PartitionPath.add]; rw [sup_comm, inf_comm]
theorem aevalIffEqX (x : PartitionPath N) : x.add zero = x := by
  funext t; simp only [PartitionPath.add, ElimCondition.aevalIffEqBot]; split_ifs <;> simp
theorem evalIffEqX (x : PartitionPath N) : x.dilate 1 = x := by funext t; simp [PartitionPath.dilate]
theorem evalIffIdentity (ξ finiteIndexInProof : ℝ) (x : PartitionPath N) : (x.dilate finiteIndexInProof).dilate ξ = x.dilate (ξ * finiteIndexInProof) := by
  funext t; simp only [PartitionPath.dilate, div_div]
theorem aevalIffIdentity_6 {ξ : ℝ} (hξ : 0 < ξ) : (zero : PartitionPath N).dilate ξ = zero := by
  funext t; simp only [PartitionPath.dilate, ElimCondition.aevalIffEqBot, iffDivLeIffZeroMul hξ]
theorem addEqMul_14 {ξ : ℝ} (hξ : 0 < ξ) (x x' : PartitionPath N) : (x.add x').dilate ξ = (x.dilate ξ).add (x'.dilate ξ) := by
  funext t; simp only [PartitionPath.dilate, PartitionPath.add, iffDivLeIffZeroMul hξ]
theorem evalIffEqMove (g : Equiv.Perm (SampleSpace N)) (ξ : ℝ) (x : PartitionPath N) :
    (x.dilate ξ).move g = (x.move g).dilate ξ := rfl
theorem move_add (g : Equiv.Perm (SampleSpace N)) (x x' : PartitionPath N) :
    (x.add x').move g = (x.move g).add (x'.move g) := by
  funext t; simp only [PartitionPath.move, PartitionPath.add]; split_ifs <;> simp only [SamplePartition.moveIdentity_12, SamplePartition.moveIdentity_7]
theorem aevalIffIdentity_2 (g : Equiv.Perm (SampleSpace N)) : (zero : PartitionPath N).move g = zero := by
  funext t; simp only [PartitionPath.move, ElimCondition.aevalIffEqBot]; split_ifs <;> simp only [elimInrEqBot, elimInrEqTop]
theorem moveIdentity_6 (g : Equiv.Perm (SampleSpace N)) (Y : SamplePartition N) : (F Y).move g = F (Y.move g) := by
  funext t; simp only [PartitionPath.move, PartitionPath.F]; split_ifs <;> simp only [elimInrEqBot, elimInrEqTop]
theorem IsFiltrationOn.valuationEqZero (h : x.IsFiltrationOn I) : x.lift 0 I = x := by
  rw [polynomialIdentity_16]; simp only [sub_zero]; exact xIdentity_45 h
theorem IsFiltrationOn.liftIdentity_10 (h : x.IsFiltrationOn I) (ϱ realInProof_38 : ℝ) : (x.lift ϱ I).lift realInProof_38 I = x.lift (ϱ + realInProof_38) I := by
  rw [polynomialIdentity_16 realInProof_38 I, polynomialIdentity_16 ϱ I x, polynomialIdentity_16 (ϱ + realInProof_38) I x, yIdentity_23 fun t => subringInProof_69 x I _]
  congr 1; funext t; simp only [sub_sub, add_comm realInProof_38 ϱ]
theorem submoduleConditionEqAevalIff : (negativeStep ⊤ I).lift 1 I = (zero : PartitionPath N) := by
  funext t
  simp only [PartitionPath.lift, PartitionPath.restrict, PartitionPath.negativeStep, ElimCondition.aevalIffEqBot]
  split_ifs <;> first | (exfalso; linarith) | (simp [valuationBoundEqBot]; done) |
    simpa using valuationBoundEqY (I := I) (Y := (⊤ : SamplePartition N)) le_top
theorem liftIdentity_9 (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I') (hd : Disjoint I I') {ϱ : ℝ} (hLamBound_3 : 0 ≤ ϱ) :
    (x.add x').lift ϱ (I ∪ I') = (x.lift ϱ I).add (x'.lift ϱ I') := by
  rw [unionIdentity_5 h h' hd, polynomialIdentity_16 ϱ (I ∪ I'), yIdentity_23 fun t => subringInProof_130 (subringInProof_69 x I t) (subringInProof_69 x' I' t),
    polynomialIdentity_16 ϱ I x, polynomialIdentity_16 ϱ I' x', unionIdentity_9 (fun t => subringInProof_69 x I _) (fun t => subringInProof_69 x' I' _) hd]
theorem liftEqEvalIff {ξ : ℝ} (hξ : 0 < ξ) (ϱ : ℝ) (x : PartitionPath N) :
    (x.lift ϱ I).dilate ξ = (x.dilate ξ).lift (ξ * ϱ) I := by
  funext t
  have e : (t - ξ * ϱ) / ξ = t / ξ - ϱ := by field_simp
  simp only [PartitionPath.dilate, PartitionPath.lift, PartitionPath.restrict, iffDivLeIffZeroMul hξ, e]
theorem liftEqMove {g : Equiv.Perm (SampleSpace N)} (hg : Renaming g I) (ϱ : ℝ) (x : PartitionPath N) :
    (x.lift ϱ I).move g = (x.move g).lift ϱ I := by
  funext t
  simp only [PartitionPath.move, PartitionPath.lift, PartitionPath.restrict]
  split_ifs <;> simp only [SamplePartition.moveIdentity_7, SamplePartition.moveIdentity_12, (Renaming.valuationBoundIdentity hg).1, (Renaming.valuationBoundIdentity hg).2]

def mprInProof {J : Type} (s : Finset J) (x : J → PartitionPath N) : PartitionPath N :=
  fun t => if t ≤ 0 then s.sup fun j => x j t else s.inf fun j => x j t
theorem emptyEqAevalIff {J : Type} (x : J → PartitionPath N) : mprInProof ∅ x = zero := by
  funext t; simp only [mprInProof, Finset.sup_empty, Finset.inf_empty, ElimCondition.aevalIffEqBot]
theorem insertIdentity {J : Type} [DecidableEq J] (s : Finset J) (j : J) (x : J → PartitionPath N) :
    mprInProof (insert j s) x = (x j).add (mprInProof s x) := by
  funext t; simp only [mprInProof, PartitionPath.add, Finset.sup_insert, Finset.inf_insert]; split_ifs <;> rfl
private theorem disjointBiUnion_3 {J : Type} [DecidableEq J] {s : Finset J} {j : J} {A : J → Finset N}
    (hj : j ∉ s) (hd : ((insert j s : Finset J) : Set J).PairwiseDisjoint A) : Disjoint (A j) (s.biUnion A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun i hi =>
    hd (by simp) (by simp [hi]) fun e => hj (e ▸ hi)
theorem biUnionInProof {J : Type} (s : Finset J) (x : J → PartitionPath N) (A : J → Finset N) (h : ∀ j ∈ s, (x j).IsFiltrationOn (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (mprInProof s x).IsFiltrationOn (s.biUnion A) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [emptyEqAevalIff]; exact aevalIff_6
  | insert j s hj ih =>
    rw [insertIdentity, Finset.biUnion_insert]
    exact (h j (by simp)).add (ih (fun i hi => h i (by simp [hi]))
      (hd.subset (by simp))) (disjointBiUnion_3 hj hd)
private theorem supCongrInfCongrEq {J : Type} {s : Finset J} {x y : J → PartitionPath N} (h : ∀ j ∈ s, x j = y j) :
    mprInProof s x = mprInProof s y := by
  funext t; simp only [mprInProof]; rw [Finset.sup_congr rfl fun j hj => congrFun (h j hj) t,
    Finset.inf_congr rfl fun j hj => congrFun (h j hj) t]
private theorem iccLePow {J : Type} (s : Finset J) : mprInProof s (fun _ => (zero : PartitionPath N)) = zero := by
  funext t; simp only [mprInProof, ElimCondition.aevalIffEqBot]; split_ifs <;> simp
private theorem infinitePlaceIdentity_3 {J : Type} (s : Finset J) (x : J → PartitionPath N) {ξ : ℝ} (hξ : 0 < ξ) :
    mprInProof s (fun j => (x j).dilate ξ) = (mprInProof s x).dilate ξ := by
  funext t; simp only [mprInProof, PartitionPath.dilate, iffDivLeIffZeroMul hξ]
private theorem spanIdentity_57 {J : Type} (s : Finset J) (x y : J → PartitionPath N) :
    mprInProof s (fun j => (x j).add (y j)) = (mprInProof s x).add (mprInProof s y) := by
  funext t; simp only [mprInProof, PartitionPath.add]
  split_ifs
  · exact Finset.sup_sup
  · exact Finset.inf_inf
private theorem evalIffIdentity_19 (ξ finiteIndexInProof : ℝ) (x : PartitionPath N) : (x.dilate finiteIndexInProof).dilate ξ = (x.dilate ξ).dilate finiteIndexInProof := by
  rw [evalIffIdentity, evalIffIdentity, mul_comm]
private theorem moveIdentity_26 {J : Type} (s : Finset J) (A : J → Finset N)
    (hd : (s : Set J).PairwiseDisjoint A) (g : J → Equiv.Perm (SampleSpace N)) (hg : ∀ j ∈ s, Renaming (g j) (A j)) :
    ∃ g', Renaming g' (s.biUnion A) ∧ ∀ x : J → PartitionPath N, (∀ j ∈ s, (x j).IsFiltrationOn (A j)) →
      mprInProof s (fun j => (x j).move (g j)) = (mprInProof s x).move g' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.ackMembership _, fun x _ => by rw [emptyEqAevalIff, emptyEqAevalIff, PartitionPath.tagIdentity_3]⟩
  | insert j s hj ih =>
    obtain ⟨g'', hAlgebraicIndependentEqBy, e⟩ := ih (hd.subset (by simp)) fun i hi => hg i (by simp [hi])
    have hdj := disjointBiUnion_3 hj hd
    have hgjImpl := hg j (by simp)
    rw [Finset.biUnion_insert]
    refine ⟨g j * g'', (hgjImpl.mono Finset.subset_union_left).mul (hAlgebraicIndependentEqBy.mono Finset.subset_union_right),
      fun x hx => ?_⟩
    have hS := biUnionInProof s x A (fun i hi => hx i (by simp [hi])) (hd.subset (by simp))
    have hxj := hx j (by simp)
    rw [insertIdentity, insertIdentity, e x fun i hi => hx i (by simp [hi]), PartitionPath.move_mul, move_add,
      hxj.moveEqX hAlgebraicIndependentEqBy hdj.symm, move_add,
      (hS.move (Renaming.valuationBoundIdentity hAlgebraicIndependentEqBy).1 (Renaming.valuationBoundIdentity hAlgebraicIndependentEqBy).2).moveEqX hgjImpl hdj]

end PartitionPath

structure PlusAevalIffScaleMoveAddData (Q : PartitionPath N → Prop) : Prop where
  plus : ∀ {x}, Q x → x.IsFinitelySupportedFiltration
  zero : Q PartitionPath.zero
  scale : ∀ {x} {ξ : ℝ}, Q x → 0 < ξ → Q (x.dilate ξ)
  add : ∀ {x x' I I'}, Q x → Q x' → x.IsFiltrationOn I → x'.IsFiltrationOn I' → Disjoint I I' → Q (x.add x')
  move : ∀ {x g}, Q x → IsRenaming g → Q (x.move g)
theorem leTopImpMap : PlusAevalIffScaleMoveAddData (PartitionPath.IsNonnegativeFiltration : PartitionPath N → Prop) where
  plus h := h.1
  zero := PartitionPath.iteEqLeftEvalIff (I := ∅) le_top
  scale {x ξ} h hξ := ⟨h.1.elim fun I hI => ⟨I, hI.evalIff hξ⟩, fun t ht =>
    h.2 _ ((DisjointUnusedSectionVarsTheory.iffDivLeIffZeroMul hξ).2 ht)⟩
  add h h' hI hI' hd := ⟨⟨_, hI.add hI' hd⟩, fun t ht => by simp [PartitionPath.add, ht, h.2 t ht, h'.2 t ht]⟩
  move h hg := ⟨h.1.move hg, fun t ht => by simp [PartitionPath.move, h.2 t ht, DisjointUnusedSectionVarsTheory.elimInrEqBot]⟩
theorem aevalIffImpMap : PlusAevalIffScaleMoveAddData (PartitionPath.IsFinitelySupportedFiltration : PartitionPath N → Prop) where
  plus h := h
  zero := ⟨∅, PartitionPath.aevalIff_6⟩
  scale h hξ := h.elim fun I hI => ⟨I, hI.evalIff hξ⟩
  add _ _ hI hI' hd := ⟨_, hI.add hI' hd⟩
  move h hg := h.move hg

namespace PartitionPath
variable {I : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}
def listSum (l : List (PartitionPath MixedAlphabetIndex)) : PartitionPath MixedAlphabetIndex := l.foldr PartitionPath.add PartitionPath.zero
theorem ofFnEqUniv {n : ℕ} (x : Fin n → PartitionPath MixedAlphabetIndex) : listSum (List.ofFn x) = mprInProof Finset.univ x := by
  induction n with
  | zero => simp [listSum, emptyEqAevalIff]
  | succ n ih =>
    rw [List.ofFn_succ]
    show (x 0).add (listSum (List.ofFn fun i => x i.succ)) = _
    rw [ih, Fin.univ_succ, Finset.cons_eq_insert, insertIdentity]
    congr 1; funext t; simp only [mprInProof, Finset.sup_map, Finset.inf_map]; rfl
theorem IsFiltrationOn.mvPolynomialIffAeval_2 (h : x.IsFiltrationOn I) (c : ℕ) : (x.mvPolynomialIffAeval_2 c).IsFiltrationOn (I.image (MixedAlphabetIndex.supIdentity c)) := by
  obtain ⟨g, h₁, h₂, h₃⟩ := moveIdentity_5 c I
  rw [h₃ x h]; exact h.move h₁ h₂
theorem aevalIffIdentity_8 (c : ℕ) : (zero : PartitionPath MixedAlphabetIndex).mvPolynomialIffAeval_2 c = zero := by
  obtain ⟨g, -, -, h₃⟩ := moveIdentity_5 c ∅
  rw [h₃ _ ElimCondition.aevalIff_6, aevalIffIdentity_2]
theorem evalIffIdentity_20 (c : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (x : PartitionPath MixedAlphabetIndex) : (x.dilate ξ).mvPolynomialIffAeval_2 c = (x.mvPolynomialIffAeval_2 c).dilate ξ := by
  funext t; simp only [PartitionPath.mvPolynomialIffAeval_2, PartitionPath.dilate, DisjointUnusedSectionVarsTheory.iffDivLeIffZeroMul hξ]
theorem subsetUnionLeftSubsetUnionRightEq (c : ℕ) {I' : Finset MixedAlphabetIndex} (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I') (hd : Disjoint I I') :
    (x.add x').mvPolynomialIffAeval_2 c = (x.mvPolynomialIffAeval_2 c).add (x'.mvPolynomialIffAeval_2 c) := by
  obtain ⟨g, -, -, h₃⟩ := moveIdentity_5 c (I ∪ I')
  rw [h₃ _ (h.add h' hd), h₃ _ (h.elimConditionMonoFinite Finset.subset_union_left),
    h₃ _ (h'.elimConditionMonoFinite Finset.subset_union_right), move_add]
end PartitionPath

structure BlockCopies (m : ℕ) where
  I : Fin m → Finset MixedAlphabetIndex
  pairwise_disjoint_blocks : Pairwise fun j j' => Disjoint (I j) (I j')
  q : Fin m → ℕ
  pos : ∀ j, 0 < q j
  g : ∀ j, Fin (q j) → renamingGroup MixedAlphabetIndex
  I' : ∀ j, Fin (q j) → Finset MixedAlphabetIndex
  move_coordinatePartition : ∀ j k, SamplePartition.move (g j k).1 (coordinatePartition (I j)) = coordinatePartition (I' j k)
  move_outsidePartition : ∀ j k, SamplePartition.move (g j k).1 (outsidePartition (I j)) = outsidePartition (I' j k)
  pairwise_disjoint_copies : Pairwise fun a b : Σ j, Fin (q j) => Disjoint (I' a.1 a.2) (I' b.1 b.2)

def BlockCopies.pow {m : ℕ} (c : BlockCopies m) (x : Fin m → PartitionPath MixedAlphabetIndex) : PartitionPath MixedAlphabetIndex :=
  PartitionPath.listSum (List.ofFn fun j =>
    (PartitionPath.listSum (List.ofFn fun k => (x j).move (c.g j k).1)).dilate (1 / √(c.q j)))

namespace BlockCopies
open PartitionPath
variable {m : ℕ} (c : BlockCopies m) {x : Fin m → PartitionPath MixedAlphabetIndex}
private theorem logPos_5 (j : Fin m) : 0 < 1 / √(c.q j : ℝ) :=
  one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))
theorem ofFnInProof (h : ∀ j, (x j).IsFiltrationOn (c.I j)) : (c.pow x).IsFinitelySupportedFiltration ∧ (PartitionPath.listSum (List.ofFn x)).IsFinitelySupportedFiltration := by
  refine ⟨⟨Finset.univ.biUnion fun j => Finset.univ.biUnion (c.I' j), ?_⟩, ⟨Finset.univ.biUnion c.I, ?_⟩⟩
  · rw [BlockCopies.pow, ofFnEqUniv]
    refine biUnionInProof _ _ (fun j => Finset.univ.biUnion (c.I' j)) (fun j _ => ?_) ?_
    · rw [ofFnEqUniv]
      exact (biUnionInProof _ _ _ (fun k _ => (h j).move (c.move_coordinatePartition j k) (c.move_outsidePartition j k))
        fun k _ k' _ hk => @c.pairwise_disjoint_copies ⟨j, k⟩ ⟨j, k'⟩ fun e => hk (eq_of_heq (Sigma.mk.inj_iff.1 e).2)).evalIff
          (c.logPos_5 j)
    · intro j _ j' _ hj
      simp only [Function.onFun, Finset.disjoint_biUnion_left, Finset.disjoint_biUnion_right]
      exact fun k _ k' _ => @c.pairwise_disjoint_copies ⟨j, k'⟩ ⟨j', k⟩ fun e => hj (congrArg Sigma.fst e)
  · rw [ofFnEqUniv]; exact biUnionInProof _ _ c.I (fun j _ => h j) fun j _ j' _ hj => c.pairwise_disjoint_blocks hj
theorem evalIffIdentity_9 {ξ : ℝ} (hξ : 0 < ξ) (x : Fin m → PartitionPath MixedAlphabetIndex) :
    c.pow (fun j => (x j).dilate ξ) = (c.pow x).dilate ξ ∧
      PartitionPath.listSum (List.ofFn fun j => (x j).dilate ξ) = (PartitionPath.listSum (List.ofFn x)).dilate ξ := by
  refine ⟨?_, by rw [ofFnEqUniv, ofFnEqUniv, infinitePlaceIdentity_3 _ _ hξ]⟩
  simp only [BlockCopies.pow, ofFnEqUniv]
  rw [← infinitePlaceIdentity_3 _ _ hξ]
  refine supCongrInfCongrEq fun j _ => ?_
  rw [evalIffIdentity_19 ξ, ← infinitePlaceIdentity_3 _ _ hξ]; rfl
theorem aevalIffIdentity_4 : c.pow (fun _ => PartitionPath.zero) = PartitionPath.zero ∧
    PartitionPath.listSum (List.ofFn fun _ : Fin m => PartitionPath.zero) = PartitionPath.zero := by
  refine ⟨?_, by rw [ofFnEqUniv, iccLePow]⟩
  simp only [BlockCopies.pow, ofFnEqUniv, aevalIffIdentity_2, iccLePow]
  rw [supCongrInfCongrEq fun j _ => aevalIffIdentity_6 (c.logPos_5 j), iccLePow]
end BlockCopies

structure PosMoveAddData where
  s : Finset ℕ
  w : ℕ → ℝ
  pos : ∀ c ∈ s, 0 < w c
  sq : ∑ c ∈ s, w c ^ 2 = 1

namespace PosMoveAddData
open PartitionPath
variable (W : PosMoveAddData) {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}
def matrixInProof_44 (x : PartitionPath MixedAlphabetIndex) : PartitionPath MixedAlphabetIndex := PartitionPath.mprInProof W.s fun c => (x.mvPolynomialIffAeval_2 c).dilate (W.w c)
def cardLeMul (I : Finset MixedAlphabetIndex) : Finset MixedAlphabetIndex := W.s.biUnion fun c => I.image (MixedAlphabetIndex.supIdentity c)
private theorem pairwiseDisjointGtImage (I : Finset MixedAlphabetIndex) :
    (W.s : Set ℕ).PairwiseDisjoint fun c => I.image (MixedAlphabetIndex.supIdentity c) := by
  intro c _ c' _ hc
  simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
  exact hc (MixedAlphabetIndex.supIdentityIff e).1.symm
theorem matrixBiUnion (h : x.IsFiltrationOn I) : (W.matrixInProof_44 x).IsFiltrationOn (W.cardLeMul I) :=
  biUnionInProof _ _ _ (fun c hc => (h.mvPolynomialIffAeval_2 c).evalIff (W.pos c hc)) (W.pairwiseDisjointGtImage I)
theorem disjointInProof_4 (h : Disjoint I I') : Disjoint (W.cardLeMul I) (W.cardLeMul I') := by
  simp only [cardLeMul, Finset.disjoint_left, Finset.mem_biUnion, Finset.mem_image]
  rintro _ ⟨c, -, n, hn, rfl⟩ ⟨c', -, n', hn', e⟩
  exact Finset.disjoint_left.1 h hn ((MixedAlphabetIndex.supIdentityIff e).2 ▸ hn')
theorem matrixEqZero_19 : W.matrixInProof_44 PartitionPath.zero = PartitionPath.zero := by
  rw [matrixInProof_44, supCongrInfCongrEq fun c hc => by rw [aevalIffIdentity_8, aevalIffIdentity_6 (W.pos c hc)], iccLePow]
theorem matrixIdentity_210 {ξ : ℝ} (hξ : 0 < ξ) (x : PartitionPath MixedAlphabetIndex) : W.matrixInProof_44 (x.dilate ξ) = (W.matrixInProof_44 x).dilate ξ := by
  rw [matrixInProof_44, matrixInProof_44, ← infinitePlaceIdentity_3 _ _ hξ]
  exact supCongrInfCongrEq fun c _ => by rw [evalIffIdentity_20 c hξ, evalIffIdentity_19]
theorem matrixIdentity_224 (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I') (hd : Disjoint I I') :
    W.matrixInProof_44 (x.add x') = (W.matrixInProof_44 x).add (W.matrixInProof_44 x') := by
  rw [matrixInProof_44, matrixInProof_44, matrixInProof_44, ← spanIdentity_57]
  exact supCongrInfCongrEq fun c hc => by rw [subsetUnionLeftSubsetUnionRightEq c h h' hd, addEqMul_14 (W.pos c hc)]
theorem zModIdentity_3 {g : Equiv.Perm (SampleSpace MixedAlphabetIndex)} (hg : Renaming g I) :
    ∃ g', IsRenaming g' ∧ ∀ x : PartitionPath MixedAlphabetIndex, x.IsFiltrationOn I → W.matrixInProof_44 (x.move g) = (W.matrixInProof_44 x).move g' := by
  choose e h₁ h₂ h₃ using fun c => moveIdentity_5 c I
  obtain ⟨g', hg', he⟩ := moveIdentity_26 W.s _ (W.pairwiseDisjointGtImage I) (fun c => (e c).1 * g * (e c).1⁻¹)
    fun c _ => DisjointUnusedSectionVarsTheory.renamingI hg (h₁ c) (h₂ c)
  refine ⟨g', ⟨_, hg'⟩, fun x hx => ?_⟩
  have hxg := hx.move (Renaming.valuationBoundIdentity hg).1 (Renaming.valuationBoundIdentity hg).2
  rw [matrixInProof_44, matrixInProof_44, ← he _ fun c hc => (hx.mvPolynomialIffAeval_2 c).evalIff (W.pos c hc)]
  refine supCongrInfCongrEq fun c _ => ?_
  rw [h₃ c _ hxg, h₃ c _ hx, evalIffEqMove, ← PartitionPath.move_mul, ← PartitionPath.move_mul, inv_mul_cancel_right]
end PosMoveAddData

end ArithmeticProofFramework
