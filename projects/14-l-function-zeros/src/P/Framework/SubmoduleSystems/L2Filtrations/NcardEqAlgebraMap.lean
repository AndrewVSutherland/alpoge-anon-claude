module
public import P.Framework.SubmoduleSystems.L2Filtrations.OnePointPartialOrder
import P.Framework.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace CofiniteLatticeTheory
open RealValuedLattice
variable {K : Type} [Field K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}
private theorem valueNeZero_4 (s : OnePoint K) : homogeneousCoords s ≠ 0 := by
  induction s using OnePoint.rec <;> simp [homogeneousCoords]

theorem pullIdentity_14 (𝔟 : SaturatedFamily M) (f : ℕ) : (𝔟.pull Λ).at Λ (f + 1) = 𝔟.at Λ f := by
  funext s
  simp only [SaturatedFamily.at]
  rw [𝔟.pullIdentity_3 Λ _ (valueNeZero_4 _)]
  congr 1
  induction s using OnePoint.rec <;>
    simp [homogeneousCoords, Frobenius.down, -Function.iterate_succ, Function.iterate_succ_apply']

private theorem pullInProof_19 {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedFamily M} {ε : ℝ} (h : CondSuccCondition Λ x f 𝔟 ε) :
    CondSuccCondition Λ x (f + 1) (𝔟.pull Λ) ε :=
  ⟨(𝔟.pullIdentity_2 Λ).2.1.2 h.1, fun s => by rw [pullIdentity_14]; exact h.2 s⟩

theorem existsReflStep {x : OnePoint K → M.Sub Unit} {f g : ℕ} {𝔟 : SaturatedFamily M} {ε : ℝ} (h : CondSuccCondition Λ x f 𝔟 ε)
    (hfg : f ≤ g) : ∃ 𝔠, CondSuccCondition Λ x g 𝔠 ε := by
  induction g, hfg using Nat.le_induction with
  | base => exact ⟨𝔟, h⟩
  | succ g _ ih => obtain ⟨𝔠, hMulRightApply⟩ := ih; exact ⟨_, pullInProof_19 hMulRightApply⟩

theorem existsHaLeMaxLeft (x y : submonoidEnd_2 Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ f 𝔞 𝔟, CondSuccCondition Λ x.1 f 𝔞 ε ∧ CondSuccCondition Λ y.1 f 𝔟 ε := by
  obtain ⟨⟨f, 𝔞, ha⟩, ⟨g, 𝔟, hb⟩⟩ := And.intro (x.2 ε hε) (y.2 ε hε)
  obtain ⟨⟨hHaSingleIdentity, ha'⟩, ⟨limInProof_3, hb'⟩⟩ :=
    And.intro (existsReflStep ha (le_max_left f g)) (existsReflStep hb (le_max_right f g))
  exact ⟨_, hHaSingleIdentity, limInProof_3, ha', hb'⟩

theorem cofiniteEq (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) : val (𝔟.at Λ f s) = 𝔟.rank := 𝔟.tendstoNhdsUniqueEq (valueNeZero_4 _)
theorem aevalEqEval_2 (x : submonoidEnd_2 Λ M) (s : OnePoint K) : val (x.1 s) = x.finrankLeMinpoly := by
  show val (x.1 s) = val (x.1 OnePoint.infty)
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨f, 𝔟, h⟩ := x.2 (ε / 2) (half_pos hε)
  have h1 := abs_le.1 ((subBound (x.1 s) _).trans (h.2 s))
  have h2 := abs_le.1 ((subBound (x.1 OnePoint.infty) _).trans (h.2 OnePoint.infty))
  rw [cofiniteEq] at h1 h2
  exact (Real.dist_eq _ _).le.trans (abs_le.2 ⟨by linarith, by linarith⟩)

theorem halfPos {g : OnePoint K → M.Sub Unit} (h : ∀ ε > 0, ∃ c : submonoidEnd_2 Λ M, ∀ s, rankDistance (g s) (c.1 s) ≤ ε) :
    SubmonoidEndOnePointCondition Λ g := by
  intro ε hε
  obtain ⟨c, hc⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨f, 𝔟, hConstBound⟩ := c.2 (ε / 2) (half_pos hε)
  exact ⟨f, 𝔟, hConstBound.1, fun s => (relBound_4 _ (c.1 s) _).trans (by linarith [hc s, hConstBound.2 s])⟩
theorem existsSubmonoidEnd (c : ℕ → submonoidEnd_2 Λ M) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ m n s, rankDistance ((c m).1 s) ((c n).1 s) ≤ δ m + δ n) :
    ∃ b : submonoidEnd_2 Λ M, ∀ n s, rankDistance (b.1 s) ((c n).1 s) ≤ δ n := by
  have hC : ∀ ε > 0, ∃ k, ∀ n ≥ k, δ n < ε / 2 := fun ε hε =>
    eventually_atTop.1 (hδ.eventually (gt_mem_nhds (half_pos hε)))
  choose b hb using fun s => existsLimSig (fun n => (c n).1 s) fun ε hε => by
    obtain ⟨k, hk⟩ := hC ε hε
    exact ⟨k, fun m hm n hn => (h m n s).trans_lt (by linarith [hk m hm, hk n hn])⟩
  have key : ∀ n s, rankDistance (b s) ((c n).1 s) ≤ δ n := fun n s => by
    have := ge_of_tendsto' ((hb s).add (hδ.add_const (δ n))) fun m =>
      (relBound_4 (b s) ((c m).1 s) ((c n).1 s)).trans (by rw [supCommInfCommEq (b s)]; exact add_le_add le_rfl (h m n s))
    simpa using this
  refine ⟨⟨b, halfPos fun ε hε => ?_⟩, key⟩
  obtain ⟨k, hk⟩ := hC ε hε
  exact ⟨c k, fun s => (key k s).trans (by linarith [hk k le_rfl])⟩

theorem addBound_31 {L : Type*} [Lattice L] [RealValuedLattice L] (a b a' b' : L) :
    rankDistance (a ⊓ a') (b ⊓ b') ≤ rankDistance a b + rankDistance a' b' := by
  linarith [addBound_35 a b a' b', valueNonneg_8 (a ⊔ a') (b ⊔ b')]
theorem addBound_39 {L : Type*} [Lattice L] [RealValuedLattice L] (a b a' b' : L) :
    rankDistance (a ⊔ a') (b ⊔ b') ≤ rankDistance a b + rankDistance a' b' := by
  linarith [addBound_35 a b a' b', valueNonneg_8 (a ⊓ a') (b ⊓ b')]

theorem tendstoCofinite_3 (f : ℕ) : Tendsto (Λ.down f) cofinite cofinite :=
  Function.Injective.tendsto_cofinite (Option.map_injective (Λ.φ.symm.injective.iterate f))

variable [Infinite K]

theorem tendstoGtCofinite_4 {𝔞 𝔟 : SaturatedFamily M} (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree) (f : ℕ) :
    Tendsto (fun s => val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 (𝔞.degreeOfLeN 𝔟).rank) :=
  (SaturatedFamily.tendstoGt_2 ha hb).comp (tendstoCofinite_3 f)

theorem cBound_21 (x y : submonoidEnd_2 Λ M) {c : ℝ} (h : ∀ᶠ s in cofinite, c ≤ val (x.1 s ⊓ y.1 s))
    (s : OnePoint K) : c ≤ val (x.1 s ⊓ y.1 s) := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := existsHaLeMaxLeft x y (show 0 < ε / 4 by positivity)
  have isOpenMemTarget : ∀ t, |val (x.1 t ⊓ y.1 t) - val (𝔞.at Λ f t ⊓ 𝔟.at Λ f t)| ≤ ε / 2 := fun t =>
    (subBound _ _).trans ((addBound_31 _ _ _ _).trans (by linarith [ha.2 t, hb.2 t]))
  have hrk : c - ε / 2 ≤ (𝔞.degreeOfLeN 𝔟).rank := ge_of_tendsto (tendstoGtCofinite_4 (Λ := Λ) ha.1 hb.1 f)
    (h.mono fun t ht => by linarith [(abs_le.1 (isOpenMemTarget t)).2])
  have hs : (𝔞.degreeOfLeN 𝔟).rank ≤ val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) := SaturatedFamily.leInfInfLeLeftLe_2 𝔞 𝔟 (valueNeZero_4 _)
  linarith [(abs_le.1 (isOpenMemTarget s)).1]

theorem relBound_64 (x y : submonoidEnd_2 Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, rel (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : rel (x.1 s) (y.1 s) ≤ ε := by
  have key : ∀ t, rel (x.1 t) (y.1 t) = x.finrankLeMinpoly - val (x.1 t ⊓ y.1 t) := fun t => by rw [RealValuedLattice.rel, aevalEqEval_2]
  have := cBound_21 x y (c := x.finrankLeMinpoly - ε) (h.mono fun t ht => by linarith [key t]) s
  linarith [key s]

theorem cBoundMonoLe (x y : submonoidEnd_2 Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, rankDistance (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : rankDistance (x.1 s) (y.1 s) ≤ ε := by
  have key : ∀ t, rankDistance (x.1 t) (y.1 t) = x.finrankLeMinpoly + y.finrankLeMinpoly - 2 * val (x.1 t ⊓ y.1 t) := fun t => by
    rw [addIdentity_27, aevalEqEval_2, aevalEqEval_2]
  have := cBound_21 x y (c := (x.finrankLeMinpoly + y.finrankLeMinpoly - ε) / 2) (h.mono fun t ht => by linarith [key t]) s
  linarith [key s]

theorem xLeY_3 {x y : submonoidEnd_2 Λ M} {δ : OnePoint K → ℝ} (hδ : Tendsto δ cofinite (𝓝 0))
    (h : ∀ s, rel (x.1 s) (y.1 s) ≤ δ s) : x ≤ y := fun s =>
  aLeB (le_of_forall_gt_imp_ge_of_dense fun _ hε =>
    relBound_64 x y ((hδ.eventually (eventually_le_nhds hε)).mono fun t ht => (h t).trans ht) s)

theorem ncardEqAlgebraMap {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : submonoidEnd_2 Λ M, ∀ᶠ s in cofinite, rankDistance (c.1 s) (g s) ≤ ε) :
    ∃ c : submonoidEnd_2 Λ M, Tendsto (fun s => rankDistance (c.1 s) (g s)) cofinite (𝓝 0) := by
  choose c hc using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨b, hb⟩ := existsSubmonoidEnd c tendsto_one_div_add_atTop_nhds_zero_nat fun m n s => by
    show _ ≤ 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1)
    exact cBoundMonoLe _ _ (((hc m).and (hc n)).mono fun t ht =>
      (relBound_4 _ (g t) _).trans (by rw [supCommInfCommEq (g t)]; linarith [ht.1, ht.2])) s
  refine ⟨b, tendsto_order.2 ⟨fun a ha => .of_forall fun s => ha.trans_le (valueNonneg_8 _ _), fun a ha => ?_⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos ha)
  exact (hc n).mono fun s hs => by
    have h1 : rankDistance (b.1 s) ((c n).1 s) ≤ 1 / ((n : ℝ) + 1) := hb n s
    linarith [relBound_4 (b.1 s) ((c n).1 s) (g s)]

end CofiniteLatticeTheory
end BinaryForms
end ArithmeticProofFramework
