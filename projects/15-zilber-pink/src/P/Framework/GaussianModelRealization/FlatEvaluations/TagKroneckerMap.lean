module

public import P.Framework.GaussianModelRealization.FlatEvaluations.IdealMemAdjoin
public import P.Framework.GaussianModelRealization.FlatEvaluations.SignIdentityWittVectorCondition

@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatRecTheory

variable {I I' J : Finset BinaryIndex} {ι κ : Type} [Fintype ι] [Fintype κ] {F : Flat}

def val (F : Flat) (I : Finset BinaryIndex) (b : κ → Tag (PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex))
    (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (adjoinIdentity 1 (fun k => (cMFieldProperties_2 I j (b k).c).up (-(b k).h)) (fun i => (cMFieldProperties_2 I j (a i).c).up (a i).h)
    m).ex F 1

theorem elimDistinctLeAtTop : (elimDistinct : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

private theorem tagEq {A B : Type} (e : mvPolynomialMatrix A) (f : mvPolynomialMatrix B) (c : ℝ) :
    (e.mul f).up c = (e.up c).mul f := by
  simp only [mvPolynomialMatrix.mul, mvPolynomialMatrix.up]; congr 1; ring

private theorem uLeV_3 {u v : ℝ} (h : ∀ η > (1 : ℝ), u ≤ η * v) : u ≤ v := by
  have ht : Tendsto (fun η : ℝ => η * v) (𝓝[>] 1) (𝓝 v) := by
    simpa using ((tendsto_id (x := 𝓝 (1 : ℝ))).mul_const v).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall h)

private theorem tendstoGtAevalIff (I' : Finset BinaryIndex) {b : κ → Tag (PartitionPath BinaryIndex)}
    {a : ι → Tag (PartitionPath BinaryIndex)} {m : Matrix κ ι ℚ} {v : ℝ} (h : Tendsto (val F I b a m) elimDistinct (𝓝 v)) :
    Tendsto (fun j => (adjoinIdentity 1
      (fun k : κ × Unit => ((cMFieldProperties_2 I j (b k.1).c).mul (cMFieldProperties_2 I' j .zero)).up (-(b k.1).h))
      (fun i : ι × Unit => ((cMFieldProperties_2 I j (a i.1).c).mul (cMFieldProperties_2 I' j .zero)).up (a i.1).h)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))).ex F 1) elimDistinct (𝓝 v) := by
  have finrankIdentity_2 : ∀ {A : Type} (e : mvPolynomialMatrix A), 0 ≤ e.idealMembership := fun e => Real.iSup_nonneg fun _ => norm_nonneg _
  have s0 : ∀ j, 0 ≤ ∑ k, (cMFieldProperties_2 I j (b k).c).idealMembership := fun j => sum_nonneg fun _ _ => finrankIdentity_2 _
  have s1 : ∀ j, 0 ≤ ∑ i, (cMFieldProperties_2 I j (a i).c).idealMembership := fun j => sum_nonneg fun _ _ => finrankIdentity_2 _
  have hR := ((tendsto_finsetSum univ fun k _ => tendstoGtAtTop_12 I (b k).c).add
    (tendsto_finsetSum univ fun i _ => tendstoGtAtTop_12 I (a i).c)).mono_left elimDistinctLeAtTop
  have hupImpl : Tendsto (fun j => val F I b a m j * Real.exp (7 * (∑ k, (cMFieldProperties_2 I j (b k).c).idealMembership +
      ∑ i, (cMFieldProperties_2 I j (a i).c).idealMembership) * (Real.log (Fintype.card (ι × Unit)) +
      Real.log (Fintype.card (κ × Unit))) / 1)) elimDistinct (𝓝 v) := by
    simpa using h.mul ((Real.continuous_exp.tendsto _).comp (((hR.const_mul 7).mul_const
      (Real.log (Fintype.card (ι × Unit)) + Real.log (Fintype.card (κ × Unit)))).div_const 1))
  simp only [tagEq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h hupImpl ?_ ?_
  all_goals
    filter_upwards [(eventually_ge_atTop (max #I #I')).filter_mono elimDistinctLeAtTop] with j hj
    have := UniformDyadicSample.nonempty_of_isPushforward (le_of_max_le_left hj)
    have := UniformDyadicSample.nonempty_of_isPushforward (le_of_max_le_right hj)
    obtain ⟨h1, h2⟩ := adjoinIdentityMatrix F one_pos (fun k => (cMFieldProperties_2 I j (b k).c).up (-(b k).h))
      (fun i => (cMFieldProperties_2 I j (a i).c).up (a i).h) m (fun _ : Unit => mvPolynomialMatrix.subInProof_9 (UniformDyadicSample I' j))
      (fun _ => mvPolynomialMatrix.subInProof_9 _) (1 : Matrix Unit Unit ℚ) (add_nonneg (s0 j) (s1 j))
      (fun k => (single_le_sum (f := fun k => (cMFieldProperties_2 I j (b k).c).idealMembership) (fun k _ => finrankIdentity_2 _)
        (mem_univ k)).trans (le_add_of_nonneg_right (s1 j)))
      (fun i => (single_le_sum (f := fun i => (cMFieldProperties_2 I j (a i).c).idealMembership) (fun i _ => finrankIdentity_2 _)
        (mem_univ i)).trans (le_add_of_nonneg_left (s0 j)))
      (fun _ => (idealMembershipEqZero _).trans_le (add_nonneg (s0 j) (s1 j)))
      (fun _ => (idealMembershipEqZero _).trans_le (add_nonneg (s0 j) (s1 j)))
    rw [adjoinIdentityIdentity, oneIdentity_13 F zero_le_one, mul_one] at h1 h2
    first
    | exact h1.trans (kroneckerMapTraceEnd.ZXCondition.sumLeCard F (matrixComapSubmodule (fun k => (mvPolynomialMatrix.ZXCondition.reflImpl _).mul aevalIff_13.2)
        (fun i => (mvPolynomialMatrix.ZXCondition.reflImpl _).mul aevalIff_13.2) _) one_pos)
    | exact (kroneckerMapTraceEnd.ZXCondition.sumLeCard F (matrixComapSubmodule (fun k => (mvPolynomialMatrix.ZXCondition.reflImpl _).mul aevalIff_13.1)
        (fun i => (mvPolynomialMatrix.ZXCondition.reflImpl _).mul aevalIff_13.1) _) one_pos).trans h2

private theorem vIdentity_42 (hd : Disjoint I I') {b : κ → Tag (PartitionPath BinaryIndex)} {a : ι → Tag (PartitionPath BinaryIndex)}
    {m : Matrix κ ι ℚ} (hb : ∀ k, TagCondition I (b k).c) (ha : ∀ i, TagCondition I (a i).c) {v v' : ℝ}
    (h : Tendsto (val F I b a m) elimDistinct (𝓝 v))
    (h' : Tendsto (val F (I ∪ I') (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))) elimDistinct (𝓝 v')) : v' = v := by
  have hc := fun {η : ℝ} (hη : 1 < η) => atTopInProof_2 F hd
    (fun k : κ × Unit => ⟨((b k.1).c, .zero), (b k.1).h⟩)
    (fun i : ι × Unit => ⟨((a i.1).c, .zero), (a i.1).h⟩) (Matrix.kroneckerMap (· * ·) m 1)
    (fun k => ⟨hb k.1, aevalIff_10 I'⟩) (fun i => ⟨ha i.1, aevalIff_10 I'⟩) hη
  simp only [(aevalIffEqX _).1] at hc
  have hq := tendstoGtAevalIff I' h
  refine le_antisymm (uLeV_3 fun η hη => ?_) (uLeV_3 fun η hη => ?_)
  · exact le_of_tendsto_of_tendsto h' (hq.const_mul η)
      (((hc hη).filter_mono elimDistinctLeAtTop).mono fun j hj => hj.1)
  · exact le_of_tendsto_of_tendsto hq (h'.const_mul η)
      (((hc hη).filter_mono elimDistinctLeAtTop).mono fun j hj => hj.2)

set_option warn.classDefReducibility false in
open Classical in
def aevalIff_42 (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : PartitionPath BinaryIndex := if TagCondition I x then x else .zero

theorem aevalIff_41 (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : TagCondition I (aevalIff_42 I x) := by
  unfold aevalIff_42; split_ifs with h
  exacts [h, aevalIff_10 I]

theorem aevalIffEqX_3 {x : PartitionPath BinaryIndex} (h : TagCondition I x) : aevalIff_42 I x = x := by
  simp [aevalIff_42, h]

structure FlatLimTagData (F : Flat) (I : Finset BinaryIndex) (r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)) : Prop where
  lim : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex))
    (m : Matrix κ ι ℚ),
    Tendsto (val F I (Tag.map (aevalIff_42 I) ∘ b) (Tag.map (aevalIff_42 I) ∘ a) m) elimDistinct (𝓝 (r.N b a m))

theorem existsElimDistinctFilter_2 (F : Flat) (I : Finset BinaryIndex) : ∃ r, FlatLimTagData F I r ∧ r.LocSubmoduleCondition_2 := by
  obtain ⟨r, hr, hs⟩ := existsDataAtToNNReal F (elimDistinct : Ultrafilter ℕ) one_pos (fun c j => cMFieldProperties_2 I j (aevalIff_42 I c))
    (fun c j => cMFieldProperties_2 I j (aevalIff_42 I c)) (fun c => (tendstoGtAtTop_12 I _).mono_left elimDistinctLeAtTop)
    (fun c => (tendstoGtAtTop_12 I _).mono_left elimDistinctLeAtTop)
    fun c r => (atTopLeB F (aevalIff_41 I c) (aevalIff_41 I r) one_pos).imp fun B hB => elimDistinctLeAtTop hB
  exact ⟨r, ⟨fun b a m => (hr b a m).congr fun j => by simp [val, Tag.map]⟩, hs⟩

omit [Fintype ι] in
private theorem tagEqA {a : ι → Tag (PartitionPath BinaryIndex)} (ha : ∀ i, TagCondition I (a i).c) :
    Tag.map (aevalIff_42 I) ∘ a = a :=
  funext fun i => Tag.ext (aevalIffEqX_3 (ha i)) rfl

theorem FlatLimTagData.tendstoGtAtTop_5 {r} (h : FlatLimTagData F I r) {b : κ → Tag (PartitionPath BinaryIndex)} {a : ι → Tag (PartitionPath BinaryIndex)}
    (hb : ∀ k, TagCondition I (b k).c) (ha : ∀ i, TagCondition I (a i).c) (m : Matrix κ ι ℚ) :
    Tendsto (val F I b a m) elimDistinct (𝓝 (r.N b a m)) := by
  simpa only [tagEqA hb, tagEqA ha] using h.lim b a m

theorem FlatLimTagData.tendstoElimDistinct {r} (h : FlatLimTagData F J r) (hJImpl : I ⊆ J) {b : κ → Tag (PartitionPath BinaryIndex)}
    {a : ι → Tag (PartitionPath BinaryIndex)} (hb : ∀ k, TagCondition I (b k).c) (ha : ∀ i, TagCondition I (a i).c)
    (m : Matrix κ ι ℚ) : Tendsto (val F I b a m) elimDistinct (𝓝 (r.N b a m)) := by
  obtain ⟨r', h', -⟩ := existsElimDistinctFilter_2 F I
  have hu := h.tendstoGtAtTop_5 (b := fun k : κ × Unit => b k.1) (a := fun i : ι × Unit => a i.1)
    (fun k => TagCondition.mono (hb k.1) hJImpl) (fun i => TagCondition.mono (ha i.1) hJImpl)
    (Matrix.kroneckerMap (· * ·) m 1)
  rw [← union_sdiff_of_subset hJImpl] at hu
  have hk : Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ) =
      m.submatrix (Equiv.prodPUnit κ) (Equiv.prodPUnit ι) := by
    ext ⟨k, ⟨⟩⟩ ⟨i, ⟨⟩⟩; simp
  have e : r.N (fun k : κ × Unit => b k.1) (fun i : ι × Unit => a i.1)
      (Matrix.kroneckerMap (· * ·) m 1) = r.N b a m := by
    rw [hk]; exact PreorderMatrixColTagData.reindexImpl r b a m (Equiv.prodPUnit ι) (Equiv.prodPUnit κ)
  rw [← e, vIdentity_42 disjoint_sdiff hb ha (h'.tendstoGtAtTop_5 hb ha m) hu]
  exact h'.tendstoGtAtTop_5 hb ha m

private theorem aevalIffIdentity_15 (x : PartitionPath BinaryIndex) :
    ∃ I x', TagCondition I x' ∧ ∀ J, I ⊆ J → aevalIff_42 J x = x' := by
  by_cases h : ∃ I, TagCondition I x
  · obtain ⟨I, hI⟩ := h
    exact ⟨I, x, hI, fun J hJImpl => aevalIffEqX_3 (TagCondition.mono hI hJImpl)⟩
  · exact ⟨∅, .zero, aevalIff_10 ∅, fun J _ => by simp [aevalIff_42, show ¬TagCondition J x from fun hJImpl => h ⟨J, hJImpl⟩]⟩

private theorem atTopEqV {r : Finset BinaryIndex → CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)}
    (h : ∀ J, FlatLimTagData F J (r J)) (b : κ → Tag (PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex))
    (m : Matrix κ ι ℚ) : ∃ v, ∀ᶠ J in atTop, (r J).N b a m = v := by
  choose submoduleHb submoduleInProof_41 hb evalIdentity using fun k => aevalIffIdentity_15 (b k).c
  choose Ia xa ha singleIdentity using fun i => aevalIffIdentity_15 (a i).c
  let I₀ := univ.biUnion submoduleHb ∪ univ.biUnion Ia
  have constantCoeffEqAdd : ∀ k, submoduleHb k ⊆ I₀ := fun k =>
    (subset_biUnion_of_mem submoduleHb (mem_univ k)).trans subset_union_left
  have mulBoundInProof : ∀ i, Ia i ⊆ I₀ := fun i =>
    (subset_biUnion_of_mem Ia (mem_univ i)).trans subset_union_right
  let b' : κ → Tag (PartitionPath BinaryIndex) := fun k => ⟨submoduleInProof_41 k, (b k).h⟩
  let a' : ι → Tag (PartitionPath BinaryIndex) := fun i => ⟨xa i, (a i).h⟩
  have hb' : ∀ k, TagCondition I₀ (b' k).c := fun k => TagCondition.mono (hb k) (constantCoeffEqAdd k)
  have ha' : ∀ i, TagCondition I₀ (a' i).c := fun i => TagCondition.mono (ha i) (mulBoundInProof i)
  refine ⟨(r I₀).N b' a' m, eventually_atTop.2 ⟨I₀, fun J hJImpl => ?_⟩⟩
  have l1 := (h J).lim b a m
  rw [show Tag.map (aevalIff_42 J) ∘ b = b' from funext fun k => Tag.ext (evalIdentity k J ((constantCoeffEqAdd k).trans hJImpl)) rfl,
    show Tag.map (aevalIff_42 J) ∘ a = a' from
      funext fun i => Tag.ext (singleIdentity i J ((mulBoundInProof i).trans hJImpl)) rfl] at l1
  have l2Impl := (h J).tendstoGtAtTop_5 (fun k => TagCondition.mono (hb' k) hJImpl)
    (fun i => TagCondition.mono (ha' i) hJImpl) m
  exact NNReal.coe_injective ((tendsto_nhds_unique l1 l2Impl).trans
    (tendsto_nhds_unique ((h J).tendstoElimDistinct hJImpl hb' ha' m) ((h I₀).tendstoGtAtTop_5 hb' ha' m)))

theorem existsUltrafilterOfLe (F : Flat) : ∃ r, TagMatrixCondition_4 F r ∧ r.LocSubmoduleCondition_2 := by
  choose r hr hs using existsElimDistinctFilter_2 F
  let U := Ultrafilter.of (atTop : Filter (Finset BinaryIndex))
  have hU : (U : Filter (Finset BinaryIndex)) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨r', hr'⟩ := PreorderMatrixColTagData.existsTendstoFilter U r fun b a => by
    obtain ⟨v, hvImpl⟩ := atTopEqV hr (fun _ : Unit => b) (fun _ : Unit => a) 1
    exact ⟨v, (hvImpl.filter_mono hU).mono fun J hJImpl => by simp [PreorderMatrixColTagData.ackMembership, hJImpl]⟩
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (PartitionPath BinaryIndex))
      (a : ι → Tag (PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ),
      ∀ᶠ J in (U : Filter _), (r J).N b a m = r'.N b a m := by
    intro ι κ _ _ b a m
    obtain ⟨v, hvImpl⟩ := atTopEqV hr b a m
    have e := tendsto_nhds_unique (hr' b a m)
      (tendsto_const_nhds.congr' ((hvImpl.filter_mono hU).mono fun J hJImpl => hJImpl.symm))
    exact (hvImpl.filter_mono hU).mono fun J hJImpl => hJImpl.trans e.symm
  refine ⟨r', ?_, ⟨?_, ?_⟩⟩
  · intro I ι κ _ _ b a m hb ha
    obtain ⟨J, hJImpl, e⟩ := (((eventually_ge_atTop I).filter_mono hU).and (key b a m)).exists
    rw [← e]; exact (hr J).tendstoElimDistinct hJImpl hb ha m
  all_goals
    intro ι κ _ _ b a m c
    obtain ⟨J, e1, e2⟩ := ((key _ _ m).and (key b a m)).exists
    rw [← e1, ← e2]
    first | exact (hs J).col b a m c | exact (hs J).row b a m c

theorem tagTranspose_3 {F F' : Flat} (hm : ExpMulCondition F F') {r} (h : TagMatrixCondition_4 F r) :
    TagMatrixCondition_4 F' r.matrixGeneralLinearGroup := by
  intro I ι κ _ _ b a m hb ha
  rw [PreorderMatrixColTagData.tagIdentity]
  refine (h I (Tag.existsCharZeroIsAlgClosed ∘ a) (Tag.existsCharZeroIsAlgClosed ∘ b) m.transpose ha hb).congr fun j => ?_
  rw [transposeIdentity hm]
  have primeInProof : ∀ (e : mvPolynomialMatrix (UniformDyadicSample I j)) c, (e.up c).matrixGeneralLinearGroup = e.matrixGeneralLinearGroup.up c := fun _ _ => rfl
  simp only [Function.comp, Tag.existsCharZeroIsAlgClosed, neg_neg, primeInProof]
  exact le_antisymm
    (kroneckerMapTraceEnd.ZXCondition.sumLeCard F (matrixComapSubmodule (fun i => eqvInProof_12.2.up le_rfl) (fun k => eqvInProof_12.2.up le_rfl) _)
      one_pos)
    (kroneckerMapTraceEnd.ZXCondition.sumLeCard F (matrixComapSubmodule (fun i => eqvInProof_12.1.up le_rfl) (fun k => eqvInProof_12.1.up le_rfl) _)
      one_pos)

end ArithmeticProofFramework.FlatRealization.FlatRecTheory
