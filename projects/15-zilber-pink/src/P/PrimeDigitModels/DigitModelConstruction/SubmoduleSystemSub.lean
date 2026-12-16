module

public import P.PrimeDigitModels.DigitModelConstruction.PrimeDigitModel
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (moveIdentity_2)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction

section Graph

variable {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K}

def submoduleSystemSub_17 {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) (y : κ → M.F) (a : κ → ℝ) : ℝ :=
  FiniteMassSubmoduleSystem.rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i) ((y i).step (a i)))

theorem existsSub_2 (R : Set (M.F × N.F)) (h0 : (0, 0) ∈ R)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → M.F × N.F)
      (a : κ → ℝ), (∀ i, z i ∈ R) → submoduleSystemSub_17 v (fun i => (z i).1) a = submoduleSystemSub_17 v (fun i => (z i).2) a) :
    ∃ (M₀ : FiniteMassSubmoduleSystem.{0} K) (φ : M₀.toSubmoduleSystem.Hom M.toSubmoduleSystem) (ψ : M₀.toSubmoduleSystem.Hom N.toSubmoduleSystem)
      (hφ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := M) (φ.app Unit S) = FiniteMassSubmoduleSystem.rank S)
      (hψ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (ψ.app Unit S) = FiniteMassSubmoduleSystem.rank S),
      ∀ z ∈ R, ∃ x, FiniteMassSubmoduleSystem.mapFiltration φ hφ x = z.1 ∧ FiniteMassSubmoduleSystem.mapFiltration ψ hψ x = z.2 := by
  classical
  let T := {t : (M.F × N.F) × ℝ // t.1 ∈ R}
  let rangeEqTop : Set (M.Sub Unit) := Set.range fun t : T => t.1.1.1.step t.1.2
  let φ := M.genInProof_3 rangeEqTop
  have hφ : ∀ (ι : Type) [Fintype ι] (A : (M.gen rangeEqTop).Sub ι), FiniteMassSubmoduleSystem.rank (φ.app ι A) = FiniteMassSubmoduleSystem.rank A :=
    fun _ _ => FiniteMassSubmoduleSystem.genApp M rangeEqTop
  choose S hS using fun t : T => (FiniteMassSubmoduleSystem.rangeIff_4 M rangeEqTop).2
    (FiniteMassSubmoduleSystem.aMembership_11 M rangeEqTop (.gen ⟨t, rfl⟩))
  let U : Option T → (M.gen rangeEqTop).Sub Unit := fun o => o.elim ⊤ S
  let V : Option T → N.Sub Unit := fun o => o.elim ⊤ fun t => t.1.1.2.step t.1.2
  have hgen : ∀ (ι : Type) [Fintype ι], (M.gen rangeEqTop).genClosure (Set.range U) ι = Set.univ := fun ι _ =>
    FiniteMassSubmoduleSystem.genEqUniv fun _ ⟨t, ht⟩ => ⟨S t, ⟨some t, rfl⟩, (hS t).trans ht⟩
  let pair : Option T → M.F × N.F := fun o => o.elim (0, 0) fun t => t.1.1
  let level : Option T → ℝ := fun o => o.elim 0 fun t => t.1.2
  have pairInProof_27 : ∀ o, pair o ∈ R := by rintro (_ | t); exacts [h0, t.2]
  have hU : ∀ o, φ.app Unit (U o) = (pair o).1.step (level o) := by
    rintro (_ | t)
    exacts [by simpa [U, pair, level, L2Filtration.stepEqBot] using φ.appEqTop, hS t]
  have hV : ∀ o, V o = (pair o).2.step (level o) := by
    rintro (_ | t) <;> simp [V, pair, level, L2Filtration.stepEqBot]
  have hspanImpl : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι K),
      FiniteMassSubmoduleSystem.rank (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) (U (a i))) =
        FiniteMassSubmoduleSystem.rank (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) (V (a i))) := by
    intro ι κ _ _ a t
    rw [← hφ κ (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) (U (a i))), FiniteMassSubmoduleSystem.appIdentity_14]
    simp only [SubmoduleSystem.Hom.appIdentity_6, hU, hV]
    exact h t (fun i => pair (a i)) (fun i => level (a i)) fun i => pairInProof_27 (a i)
  obtain ⟨ψ, hSubmoduleIdentity_17, hψ⟩ := FiniteMassSubmoduleSystem.toRingHomEqAlgebraMap (M.gen rangeEqTop) N U V rfl rfl hgen hspanImpl
  refine ⟨M.gen rangeEqTop, φ, ψ, hφ Unit, hψ Unit, fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := FiniteMassSubmoduleSystem.coneEqY φ (hφ Unit) (y := z.1) fun a => ⟨S ⟨(z, a), hz⟩, hS _⟩
  exact ⟨x, hx, L2Filtration.ext (funext fun a => (congrArg (ψ.app Unit) (FiniteMassSubmoduleSystem.appInjective φ (hφ Unit)
    ((congrArg (L2Filtration.step · a) hx).trans (hS ⟨(z, a), hz⟩).symm))).trans (hSubmoduleIdentity_17 (some ⟨(z, a), hz⟩)))⟩

end Graph

theorem rangeGt_3 {p : ℕ} [Fact p.Prime] {M₀ M N : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (φ : M₀.toSubmoduleSystem.Hom M.toSubmoduleSystem)
    (ψ : M₀.toSubmoduleSystem.Hom N.toSubmoduleSystem) (hφ) (hψ) :
    SmulBoxClosedConeData (Set.range fun x => (FiniteMassSubmoduleSystem.mapFiltration φ hφ x, FiniteMassSubmoduleSystem.mapFiltration ψ hψ x)) := by
  refine
    { zero := ⟨0, Prod.ext (FiniteMassSubmoduleSystem.coneEqZero φ hφ) (FiniteMassSubmoduleSystem.coneEqZero ψ hψ)⟩
      smul := ?_, box := ?_, closed := ?_, fib := ?_ }
  · rintro c _ _ ⟨x, ⟨⟩⟩
    exact ⟨c • x, Prod.ext (FiniteMassSubmoduleSystem.coneIdentity_2 φ hφ c x) (FiniteMassSubmoduleSystem.coneIdentity_2 ψ hψ c x)⟩
  · rintro _ _ _ _ ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩
    exact ⟨RadialMetricAction.box x y, Prod.ext (FiniteMassSubmoduleSystem.coneIdentity φ hφ x y) (FiniteMassSubmoduleSystem.coneIdentity ψ hψ x y)⟩
  · exact (Isometry.of_dist_eq fun x y => by
      rw [Prod.dist_eq, (FiniteMassSubmoduleSystem.isometryCone φ hφ).dist_eq, (FiniteMassSubmoduleSystem.isometryCone ψ hψ).dist_eq,
        max_self]).isClosedEmbedding.isClosed_range
  · classical
    intro nodes z z' s hz
    choose x hx using hz
    let y : OnePoint (ZMod p) → M₀.F := fun v => if h : v ∈ nodes then x v h else 0
    refine ⟨fibZMod p nodes y s, Prod.ext ?_ ?_⟩ <;> dsimp only <;> rw [fibZMod, fibZMod, ← appRangeCondition] <;>
      refine rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => ?_ <;>
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hvImpl <;>
      rw [Function.leftInverse_invFun (onePointEmbedding p).injective u] <;>
      simp [y, hu, Prod.mk.inj (hx u hu)]

section Power

variable {K : Type} [Field K] {W : GaussianGeometry K}

private theorem rangeEqZero_3 {J : Type} [DecidableEq J] (s : Finset J) {x : J → PartitionPath MixedAlphabetIndex}
    (hx : ∀ i ∈ s, x i = PartitionPath.zero) : PartitionPath.mprInProof s x = PartitionPath.zero := by
  induction s using Finset.induction_on with
  | empty => exact PartitionPath.emptyEqAevalIff x
  | insert j s hj ih => rw [PartitionPath.insertIdentity, hx j (Finset.mem_insert_self j s),
      ih fun i hi => hx i (Finset.mem_insert_of_mem hi), PartitionPath.aevalIffEqX]

private theorem toFinsetEqFoldr_2 {J : Type} [DecidableEq J] (x : J → PartitionPath MixedAlphabetIndex) (l : List J)
    (hl : l.Nodup) : PartitionPath.mprInProof l.toFinset x = l.foldr (fun j y => (x j).add y) PartitionPath.zero := by
  induction l with
  | nil => exact PartitionPath.emptyEqAevalIff x
  | cons j l ih => rw [List.toFinset_cons, PartitionPath.insertIdentity, ih hl.of_cons, List.foldr_cons]

private theorem foldrIdentity_8 {J : Type} [DecidableEq J] (x : J → PartitionPath MixedAlphabetIndex) (A : J → Finset MixedAlphabetIndex)
    (hx : ∀ j, (x j).IsFiltrationOn (A j)) (hA : Pairwise fun i j => Disjoint (A i) (A j)) (l : List J)
    (hl : l.Nodup) : W.F (l.foldr (fun j y => (x j).add y) PartitionPath.zero) =
      (l.map fun j => W.F (x j)).foldr RadialMetricAction.box 0 := by
  induction l with
  | nil => exact W.valueEqZero_25
  | cons j l ih =>
    have hj : j ∉ l := (List.nodup_cons.1 hl).1
    have hrestImpl : (l.foldr (fun j y => (x j).add y) PartitionPath.zero).IsFiltrationOn (l.toFinset.biUnion A) := by
      rw [← toFinsetEqFoldr_2 x l hl.of_cons]
      exact PartitionPath.biUnionInProof _ x A (fun i _ => hx i) fun i _ k _ ne => hA ne
    have hdisj : Disjoint (A j) (l.toFinset.biUnion A) := Finset.disjoint_biUnion_right _ _ _
      |>.2 fun i hi => hA fun e => hj (e ▸ List.mem_toFinset.1 hi)
    rw [List.foldr_cons, W.add _ _ _ _ (hx j) hrestImpl hdisj, ih hl.of_cons, List.map_cons,
      List.foldr_cons]

theorem spanIdentity_86 {J : Type} (s : Finset J) (x : J → PartitionPath MixedAlphabetIndex) (A : J → Finset MixedAlphabetIndex)
    (h : ∀ j, (x j).IsFiltrationOn (A j)) (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    W.F (PartitionPath.mprInProof s x) = boxSum s fun j => W.F (x j) := by
  classical
  conv_lhs => rw [← Finset.toList_toFinset s]
  rw [toFinsetEqFoldr_2 x _ s.nodup_toList, foldrIdentity_8 x A h hd _ s.nodup_toList]
  rfl

theorem finsuppIdentity_7 {J : Type} [Fintype J] [DecidableEq J] (j : J) {x : J → PartitionPath MixedAlphabetIndex}
    (h : ∀ i ≠ j, x i = PartitionPath.zero) : PartitionPath.mprInProof Finset.univ x = x j := by
  rw [← Finset.insert_erase (Finset.mem_univ j), PartitionPath.insertIdentity,
    rangeEqZero_3 _ fun i hi => h i (Finset.ne_of_mem_erase hi), PartitionPath.aevalIffEqX]

theorem updateEqNNReal {m : ℕ} (c : BlockCopies m) (j : Fin m) {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFiltrationOn (c.I j)) :
    W.F (c.pow (Function.update (fun _ => .zero) j x)) =
      (NNReal.sqrt (c.q j))⁻¹ • boxSum Finset.univ fun k => c.g j k • W.F x := by
  have hpowImpl : c.pow (Function.update (fun _ => PartitionPath.zero) j x) =
      (PartitionPath.mprInProof Finset.univ fun k => x.move (c.g j k).1).dilate (1 / √(c.q j : ℝ)) := by
    rw [BlockCopies.pow, PartitionPath.ofFnEqUniv, finsuppIdentity_7 j fun i hi => ?_]
    · rw [Function.update_self, PartitionPath.ofFnEqUniv]
    · rw [Function.update_of_ne hi, PartitionPath.ofFnEqUniv]
      simp only [PartitionPath.aevalIffIdentity_2]
      rw [rangeEqZero_3 _ fun _ _ => rfl, PartitionPath.aevalIffIdentity_6
        (one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos i))))]
  have hSmulIdentity : ∀ k, (x.move (c.g j k).1).IsFiltrationOn (c.I' j k) := fun k =>
    hx.move (c.move_coordinatePartition j k) (c.move_outsidePartition j k)
  have hd : Pairwise fun k k' => Disjoint (c.I' j k) (c.I' j k') := fun k k' ne =>
    c.pairwise_disjoint_copies (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e => ne (by simpa using e)
  have hcoe : ((NNReal.sqrt (c.q j))⁻¹ : NNReal) = (1 / √(c.q j : ℝ) : ℝ) := by simp
  rw [hpowImpl, ← hcoe,
    W.scale _ _ (by simpa using (c.pos j).ne')
      ⟨_, PartitionPath.biUnionInProof _ _ _ (fun k _ => hSmulIdentity k) fun k _ k' _ ne => hd ne⟩,
    spanIdentity_86 _ _ (c.I' j) hSmulIdentity hd]
  congr 2
  funext k
  exact (moveIdentity_2 (c.g j k) ⟨_, hx⟩).symm

private noncomputable def cardInProof_77 {σ : Type} [Fintype σ] {I : σ → Finset MixedAlphabetIndex}
    (hI : Pairwise fun α β => Disjoint (I α) (I β)) {q : σ → ℕ} (hq : ∀ α, 0 < q α)
    {g : ∀ α, Fin (q α) → mixedRenamingGroup}
    {I' : ∀ α, Fin (q α) → Finset MixedAlphabetIndex}
    (hg : ∀ α k, (coordinatePartition (I α)).move (g α k).1 = coordinatePartition (I' α k) ∧
      (outsidePartition (I α)).move (g α k).1 = outsidePartition (I' α k))
    (hI' : Pairwise fun a b : Σ α, Fin (q α) => Disjoint (I' a.1 a.2) (I' b.1 b.2)) :
    BlockCopies (Fintype.card σ) where
  I j := I ((Fintype.equivFin σ).symm j)
  pairwise_disjoint_blocks j j' ne := hI ((Fintype.equivFin σ).symm.injective.ne ne)
  q j := q ((Fintype.equivFin σ).symm j)
  pos j := hq _
  g j k := g _ k
  I' j k := I' _ k
  move_coordinatePartition j k := (hg _ k).1
  move_outsidePartition j k := (hg _ k).2
  pairwise_disjoint_copies := by
    rintro ⟨a, k⟩ ⟨b, l⟩ ne
    refine hI' (i := ⟨_, k⟩) (j := ⟨_, l⟩) fun e => ne ?_
    obtain ⟨e₁, e₂⟩ := Sigma.mk.inj_iff.1 e
    obtain rfl := (Fintype.equivFin σ).symm.injective e₁
    rw [eq_of_heq e₂]

theorem equivFinCardGt {σ : Type} [Fintype σ] {I : σ → Finset MixedAlphabetIndex}
    (disjointSpan : Pairwise fun α β => Disjoint (I α) (I β))
    {q : σ → ℕ} (pos : ∀ α, 0 < q α) {g : ∀ α, Fin (q α) → mixedRenamingGroup} {I' : ∀ α, Fin (q α) → Finset MixedAlphabetIndex}
    (atTopAlgebraMap : ∀ α k, (coordinatePartition (I α)).move (g α k).1 = coordinatePartition (I' α k) ∧
      (outsidePartition (I α)).move (g α k).1 = outsidePartition (I' α k))
    (hPairwiseGtDisjoint : Pairwise fun a b : Σ α, Fin (q α) => Disjoint (I' a.1 a.2) (I' b.1 b.2))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → W.M.F × W.M.F) (a : κ → ℝ)
    (hz : ∀ i, z i = (0, 0) ∨ ∃ α x, PartitionPath.IsFiltrationOn x (I α) ∧
      z i = (W.F x, (NNReal.sqrt (q α))⁻¹ • boxSum Finset.univ fun k => g α k • W.F x)) :
    submoduleSystemSub_17 v (fun i => (z i).1) a = submoduleSystemSub_17 v (fun i => (z i).2) a := by
  classical
  set c := cardInProof_77 disjointSpan pos atTopAlgebraMap hPairwiseGtDisjoint
  have hCard_4 : ∀ i, ∃ x : Fin (Fintype.card σ) → PartitionPath MixedAlphabetIndex, (∀ j, (x j).IsFiltrationOn (c.I j)) ∧
      z i = (W.F (PartitionPath.listSum (List.ofFn x)), W.F (c.pow x)) := by
    intro i
    rcases hz i with hzeroImpl | ⟨α, x, hx, hzi⟩
    · refine ⟨fun _ => PartitionPath.zero, fun _ => PartitionPath.aevalIff_6, ?_⟩
      rw [hzeroImpl, c.aevalIffIdentity_4.1, c.aevalIffIdentity_4.2, W.valueEqZero_25]
    · obtain ⟨j, rfl⟩ := (Fintype.equivFin σ).symm.surjective α
      refine ⟨Function.update (fun _ => PartitionPath.zero) j x, fun j' => ?_, ?_⟩
      · by_cases h : j' = j <;> simp [h, PartitionPath.aevalIff_6]
        exact hx
      · rw [hzi, PartitionPath.ofFnEqUniv, finsuppIdentity_7 j fun i hi => Function.update_of_ne hi _ _,
          Function.update_self, updateEqNNReal c j hx]
        rfl
  choose x hx hzx using hCard_4
  simp only [hzx]
  exact (W.power c v x a hx).symm

end Power

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
