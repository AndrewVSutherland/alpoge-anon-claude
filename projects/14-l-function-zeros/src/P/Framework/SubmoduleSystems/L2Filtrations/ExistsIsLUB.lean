module
public import P.Framework.SubmoduleSystems.L2Filtrations.NcardEqAlgebraMap

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace CofiniteLatticeTheory
open RealValuedLattice
variable {K : Type} [Field K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

private theorem relBound_86 {L : Type*} [Lattice L] [RealValuedLattice L] {a b : L} (c : L) (h : a ≤ b) :
    rel a c ≤ rankDistance c b := by
  linarith [relBound_2 a b c, relEqZero h, relIdentity_2 b c, supCommInfCommEq b c, relNonneg c b]

private theorem relBound_80 {L : Type*} [Lattice L] [RealValuedLattice L] (a : L) {b c : L} (h : b ≤ c) :
    rel a c ≤ rankDistance a b := by
  linarith [relBound_2 a b c, relEqZero h, relIdentity_2 a b, relNonneg b a]

theorem sGt (S : M.Sub Unit) : SubmonoidEndOnePointCondition Λ fun _ => S := fun ε hε =>
  ⟨0, SaturatedFamily.const S, (SaturatedFamily.constEqZero S).1, fun s => by simp [SaturatedFamily.at, SaturatedFamily.constEqS, valueEqZero_30, hε.le]⟩

theorem strictMonoSubmonoidEnd : StrictMono (submonoidEnd_2.finrankLeMinpoly : submonoidEnd_2 Λ M → ℝ) := fun x y h => by
  have hle : ∀ s, x.1 s ≤ y.1 s := fun s => h.le s
  refine lt_of_le_of_ne ?_ fun he => h.ne (submonoidEnd_2.ext fun s => aEqB_3 (hle s) ?_)
  · simpa only [aevalEqEval_2] using strictMonotoneLe (hle OnePoint.infty)
  · rw [aevalEqEval_2, aevalEqEval_2, he]

theorem tendstoOnePoint {g : OnePoint K → M.Sub Unit} {a : ℕ → submonoidEnd_2 Λ M}
    (lim : ∀ s, Tendsto (fun n => (a n).finrankLeMinpoly) atTop (𝓝 (val (g s))))
    (h : ∀ n s, rankDistance (g s) ((a n).1 s) = |val (g s) - (a n).finrankLeMinpoly|) : SubmonoidEndOnePointCondition Λ g := by
  have hvImpl : ∀ s, val (g s) = val (g OnePoint.infty) := fun s => tendsto_nhds_unique (lim s) (lim _)
  refine halfPos fun ε hε => ?_
  obtain ⟨n, hn⟩ := ((lim OnePoint.infty).eventually (Metric.ball_mem_nhds _ hε)).exists
  have hn' := Metric.mem_ball.1 hn
  rw [Real.dist_eq] at hn'
  exact ⟨a n, fun s => by rw [h, hvImpl, abs_sub_comm]; exact hn'.le⟩

theorem tendstoBound_5 (a : ℕ → submonoidEnd_2 Λ M) (h : Monotone a) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => (a n).finrankLeMinpoly) atTop (𝓝 b.finrankLeMinpoly) := by
  let g : OnePoint K → M.Sub Unit := fun s => ⨆ n, (a n).1 s
  have le : ∀ n s, (a n).1 s ≤ g s := fun n s => le_iSup (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).finrankLeMinpoly) atTop (𝓝 (val (g s))) := fun s => by
    simpa only [aevalEqEval_2] using
      CompleteRankLattice.tendstoGtAtTop_7 (fun m n hmn => h hmn s : Monotone fun n => (a n).1 s)
  let b : submonoidEnd_2 Λ M := ⟨g, tendstoOnePoint lim fun n s => by
    rw [supCommInfCommEq, subIdentity_3 (le n s), aevalEqEval_2,
      abs_of_nonneg (sub_nonneg.2 (aevalEqEval_2 (a n) s ▸ strictMonotoneLe (le n s)))]⟩
  exact ⟨b, fun n s => le n s, aevalEqEval_2 b OnePoint.infty ▸ lim _⟩

theorem tendstoBound_13 (a : ℕ → submonoidEnd_2 Λ M) (h : Antitone a) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => (a n).finrankLeMinpoly) atTop (𝓝 b.finrankLeMinpoly) := by
  let g : OnePoint K → M.Sub Unit := fun s => ⨅ n, (a n).1 s
  have le : ∀ n s, g s ≤ (a n).1 s := fun n s => iInf_le (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).finrankLeMinpoly) atTop (𝓝 (val (g s))) := fun s => by
    simpa only [aevalEqEval_2] using
      CompleteRankLattice.tendstoGtAtTop_6 (fun m n hmn => h hmn s : Antitone fun n => (a n).1 s)
  let b : submonoidEnd_2 Λ M := ⟨g, tendstoOnePoint lim fun n s => by
    rw [subIdentity_3 (le n s), aevalEqEval_2, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (aevalEqEval_2 (a n) s ▸ strictMonotoneLe (le n s)))]⟩
  exact ⟨b, fun n s => le n s, aevalEqEval_2 b OnePoint.infty ▸ lim _⟩

theorem tendstoGtCofinite_5 {c : submonoidEnd_2 Λ M} {g : OnePoint K → M.Sub Unit}
    (h : Tendsto (fun s => rankDistance (c.1 s) (g s)) cofinite (𝓝 0)) : Tendsto (fun s => val (g s)) cofinite (𝓝 c.finrankLeMinpoly) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h
  rw [Real.norm_eq_abs, ← aevalEqEval_2 c s, abs_sub_comm]
  exact subBound _ _

variable [Infinite K]

section GenusConditionSubmoduleCondition
variable {𝔞 𝔟 : SaturatedFamily M} (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree) (f : ℕ)
include ha hb

theorem tendstoGtCofinite :
    Tendsto (fun s => rankDistance ((𝔞.degreeOfLeN 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have e : ∀ s, rankDistance ((𝔞.degreeOfLeN 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) =
      val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) - (𝔞.degreeOfLeN 𝔟).rank := fun s => by
    have hle : (𝔞.degreeOfLeN 𝔟).at Λ f s ≤ 𝔞.at Λ f s ⊓ 𝔟.at Λ f s :=
      le_inf (SaturatedFamily.iSupMonoSubmoduleSystemLe (SaturatedFamily.iffIffConst.2 fun e => inf_le_left) _)
        (SaturatedFamily.iSupMonoSubmoduleSystemLe (SaturatedFamily.iffIffConst.2 fun e => inf_le_right) _)
    rw [subIdentity_3 hle, cofiniteEq]
  simp only [e]
  simpa using (tendstoGtCofinite_4 ha hb f).sub_const (𝔞.degreeOfLeN 𝔟).rank

theorem tendstoGtCofinite_3 :
    Tendsto (fun s => rankDistance ((𝔞.algebraicIndependentAlgebraic 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have e : ∀ s, rankDistance ((𝔞.algebraicIndependentAlgebraic 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) =
      val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) - (𝔞.degreeOfLeN 𝔟).rank := fun s => by
    have hle : 𝔞.at Λ f s ⊔ 𝔟.at Λ f s ≤ (𝔞.algebraicIndependentAlgebraic 𝔟).at Λ f s :=
      sup_le (SaturatedFamily.iSupMonoSubmoduleSystemLe SaturatedFamily.leSupLeftLeSupRightLe _) (SaturatedFamily.iSupMonoSubmoduleSystemLe SaturatedFamily.leSupRightLe_2 _)
    rw [supCommInfCommEq, subIdentity_3 hle]
    linarith [RealValuedLattice.val_sup_add_val_inf (𝔞.at Λ f s) (𝔟.at Λ f s), cofiniteEq (Λ := Λ) (𝔞.algebraicIndependentAlgebraic 𝔟) f s,
      cofiniteEq (Λ := Λ) 𝔞 f s, cofiniteEq (Λ := Λ) 𝔟 f s, SaturatedFamily.addIdentity_132 ha hb]
  simp only [e]
  simpa using (tendstoGtCofinite_4 ha hb f).sub_const (𝔞.degreeOfLeN 𝔟).rank
end GenusConditionSubmoduleCondition

theorem tendstoGtCofinite_11 (x y : submonoidEnd_2 Λ M) : ∃ m : submonoidEnd_2 Λ M, Tendsto (fun s => rankDistance (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) := by
  refine ncardEqAlgebraMap fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ⟨ha, ha'⟩, hb, hb'⟩ := existsHaLeMaxLeft x y (by positivity : 0 < ε / 3)
  refine ⟨submonoidEnd_2.gen Λ f _ (ha.degreeOfLeN hb), ?_⟩
  filter_upwards [(tendstoGtCofinite (Λ := Λ) ha hb f).eventually
    (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 3))] with s hs
  show rankDistance ((𝔞.degreeOfLeN 𝔟).at Λ f s) _ ≤ ε
  linarith [relBound_4 ((𝔞.degreeOfLeN 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) (x.1 s ⊓ y.1 s), ha' s, hb' s,
    addBound_31 (𝔞.at Λ f s) (x.1 s) (𝔟.at Λ f s) (y.1 s), supCommInfCommEq (x.1 s) (𝔞.at Λ f s),
    supCommInfCommEq (y.1 s) (𝔟.at Λ f s), Set.mem_Iic.1 hs]

theorem grpOverEqENNReal (x y : submonoidEnd_2 Λ M) : ∃ j : submonoidEnd_2 Λ M, Tendsto (fun s => rankDistance (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) := by
  refine ncardEqAlgebraMap fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ⟨ha, ha'⟩, hb, hb'⟩ := existsHaLeMaxLeft x y (by positivity : 0 < ε / 3)
  refine ⟨submonoidEnd_2.gen Λ f _ (ha.algebraicIndependentAlgebraic hb), ?_⟩
  filter_upwards [(tendstoGtCofinite_3 (Λ := Λ) ha hb f).eventually
    (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 3))] with s hs
  show rankDistance ((𝔞.algebraicIndependentAlgebraic 𝔟).at Λ f s) _ ≤ ε
  linarith [relBound_4 ((𝔞.algebraicIndependentAlgebraic 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) (x.1 s ⊔ y.1 s), ha' s, hb' s,
    addBound_39 (𝔞.at Λ f s) (x.1 s) (𝔟.at Λ f s) (y.1 s), supCommInfCommEq (x.1 s) (𝔞.at Λ f s),
    supCommInfCommEq (y.1 s) (𝔟.at Λ f s), Set.mem_Iic.1 hs]

theorem isGLBInProof {x y m : submonoidEnd_2 Λ M} (h : Tendsto (fun s => rankDistance (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0)) :
    IsGLB {x, y} m := by
  have hx : m ≤ x := xLeY_3 h fun s => relBound_80 _ inf_le_left
  have hy : m ≤ y := xLeY_3 h fun s => relBound_80 _ inf_le_right
  refine ⟨by rintro z (rfl | rfl) <;> assumption, fun w hw => xLeY_3 h fun s => ?_⟩
  exact relBound_86 _ (le_inf (hw (Set.mem_insert _ _) s) (hw (Set.mem_insert_of_mem _ rfl) s))

theorem isLUBInProof {x y j : submonoidEnd_2 Λ M} (h : Tendsto (fun s => rankDistance (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0)) :
    IsLUB {x, y} j := by
  have hx : x ≤ j := xLeY_3 h fun s => relBound_86 _ le_sup_left
  have hy : y ≤ j := xLeY_3 h fun s => relBound_86 _ le_sup_right
  refine ⟨by rintro z (rfl | rfl) <;> assumption, fun w hw => xLeY_3 h fun s => ?_⟩
  exact relBound_80 _ (sup_le (hw (Set.mem_insert _ _) s) (hw (Set.mem_insert_of_mem _ rfl) s))

theorem tendstoGtCofinite_8 {x y m : submonoidEnd_2 Λ M} (h : IsGLB {x, y} m) :
    Tendsto (fun s => rankDistance (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨m', hm'⟩ := tendstoGtCofinite_11 x y
  rwa [h.unique (isGLBInProof hm')]

theorem tendstoGtCofinite_10 {x y j : submonoidEnd_2 Λ M} (h : IsLUB {x, y} j) :
    Tendsto (fun s => rankDistance (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨j', hj'⟩ := grpOverEqENNReal x y
  rwa [h.unique (isLUBInProof hj')]

theorem addIdentity_152 {x y j m : submonoidEnd_2 Λ M} (hj : IsLUB {x, y} j) (hm : IsGLB {x, y} m) :
    j.finrankLeMinpoly + m.finrankLeMinpoly = x.finrankLeMinpoly + y.finrankLeMinpoly := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  refine tendsto_nhds_unique ((tendstoGtCofinite_5 (tendstoGtCofinite_10 hj)).add
    (tendstoGtCofinite_5 (tendstoGtCofinite_8 hm))) ?_
  simp only [RealValuedLattice.val_sup_add_val_inf, aevalEqEval_2]
  exact tendsto_const_nhds

theorem existsIsLUB (S : Set (submonoidEnd_2 Λ M)) : ∃ b, IsLUB S b := by
  let _ : Lattice (submonoidEnd_2 Λ M) :=
    { (inferInstance : PartialOrder (submonoidEnd_2 Λ M)) with
      sup := fun x y => (grpOverEqENNReal x y).choose
      inf := fun x y => (tendstoGtCofinite_11 x y).choose
      le_sup_left := fun x y => (isLUBInProof (grpOverEqENNReal x y).choose_spec).1 (Set.mem_insert _ _)
      le_sup_right := fun x y =>
        (isLUBInProof (grpOverEqENNReal x y).choose_spec).1 (Set.mem_insert_of_mem _ rfl)
      sup_le := fun x y z hx hy =>
        (isLUBInProof (grpOverEqENNReal x y).choose_spec).2 (by rintro w (rfl | rfl) <;> assumption)
      inf_le_left := fun x y => (isGLBInProof (tendstoGtCofinite_11 x y).choose_spec).1 (Set.mem_insert _ _)
      inf_le_right := fun x y =>
        (isGLBInProof (tendstoGtCofinite_11 x y).choose_spec).1 (Set.mem_insert_of_mem _ rfl)
      le_inf := fun x y z hy hz =>
        (isGLBInProof (tendstoGtCofinite_11 y z).choose_spec).2 (by rintro w (rfl | rfl) <;> assumption) }
  let _ : RealValuedLattice (submonoidEnd_2 Λ M) := ⟨submonoidEnd_2.finrankLeMinpoly,
    fun a b => addIdentity_152 (isLUBInProof (grpOverEqENNReal a b).choose_spec)
      (isGLBInProof (tendstoGtCofinite_11 a b).choose_spec),
    strictMonoSubmonoidEnd, fun a h _ => tendstoBound_5 a h, fun a h _ => tendstoBound_13 a h⟩
  let _ : BoundedOrder (submonoidEnd_2 Λ M) :=
    { top := ⟨_, sGt ⊤⟩, le_top := fun _ _ => le_top,
      bot := ⟨_, sGt ⊥⟩, bot_le := fun _ _ => bot_le }
  exact RealValuedLattice.existsIsLUB_2 S

end CofiniteLatticeTheory
end BinaryForms
end ArithmeticProofFramework
