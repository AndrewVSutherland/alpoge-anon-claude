module

public import P.Framework.PointHyperplaneModels.SL2Representations.StepHz
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DerivationIntermediateFieldCondition
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SIdentity

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {I : Type} [Fintype I]

def analyticAtIdentity (S : M.Sub Unit) : Submodule K M.W := S.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem iffIffSub_4 {S : M.Sub Unit} {w : M.W} : w ∈ analyticAtIdentity S ↔ (fun _ : Unit => w) ∈ S.1 := Iff.rfl
theorem uLeV {S T : M.Sub Unit} (h : ∀ w ∈ analyticAtIdentity S, w ∈ analyticAtIdentity T) : S ≤ T := fun x hx => h (x ()) hx
theorem hALe {S T : M.Sub Unit} (h : S ≤ T) {w : M.W} (hw : w ∈ analyticAtIdentity S) : w ∈ analyticAtIdentity T := h hw
theorem wMemSub (w : M.W) : w ∈ analyticAtIdentity (⊤ : M.Sub Unit) := Submodule.mem_top
theorem subIff_11 {w : M.W} : w ∈ analyticAtIdentity (⊥ : M.Sub Unit) ↔ w = 0 :=
  (Submodule.mem_bot K).trans ⟨fun h => congrFun h (), fun h => h ▸ rfl⟩
theorem iffIffAddIff {S T : M.Sub Unit} {w : M.W} : w ∈ analyticAtIdentity (S ⊓ T) ↔ w ∈ analyticAtIdentity S ∧ w ∈ analyticAtIdentity T := Iff.rfl
theorem addIff_6 {S T : M.Sub Unit} {w : M.W} :
    w ∈ analyticAtIdentity (S ⊔ T) ↔ ∃ u ∈ analyticAtIdentity S, ∃ v ∈ analyticAtIdentity T, u + v = w := by
  refine ⟨fun hw => ?_, fun ⟨u, hu, v, hvImpl, e⟩ => Submodule.mem_sup.2 ⟨_, hu, _, hvImpl, e ▸ rfl⟩⟩
  obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 hw
  exact ⟨y (), hy, z (), hz, congrFun e ()⟩
theorem supLeT {J : Type} {s : Finset J} {A : J → M.Sub Unit} {T : Submodule K M.W}
    (h : ∀ j ∈ s, analyticAtIdentity (A j) ≤ T) : analyticAtIdentity (s.sup A) ≤ T := by
  refine Finset.sup_induction (p := fun S : M.Sub Unit => analyticAtIdentity S ≤ T) ?_ ?_ h
  · intro w hw; rw [subIff_11.1 hw]; exact T.zero_mem
  · intro S hS S' hS' w hw
    obtain ⟨u, hu, v, hvImpl, rfl⟩ := addIff_6.1 hw; exact T.add_mem (hS hu) (hS' hvImpl)
theorem uIdentity (S : M.Sub Unit) : piSubspace (fun _ : Unit => S) = S :=
  SubmoduleSystem.Sub.ext fun x => (iffEquivIdentity _ x).trans ⟨fun h => h (), fun h _ => h⟩
theorem submoduleSystemIff_5 {u : M.toSubmoduleSystem.subalgebraEnd} (hu : u * u = u) {w : M.W} :
    w ∈ analyticAtIdentity (SubmoduleSystem.Sub.subInProof_3 u ⊤) ↔ u.1 w = w := by
  refine ⟨fun ⟨x, _, e⟩ => ?_, fun h => ⟨fun _ => w, Submodule.mem_top, funext fun _ => h⟩⟩
  obtain rfl : u.1 (x ()) = w := congrFun e ()
  exact LinearMap.congr_fun (congrArg Subtype.val hu) _
macro "tiles" : tactic => `(tactic| (intros; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff,
  Set.mem_compl_iff, Set.mem_univ, Pi.neg_apply, true_and] at *; omega))
structure SubalgebraEndIdemSupportIdentityData_3 (M : FiniteMassSubmoduleSystem.{0} K) (I : Type) [Fintype I] where
  pr : I → M.toSubmoduleSystem.subalgebraEnd
  idem : ∀ k, pr k * pr k = pr k
  supportIdentity : ∀ k l, k ≠ l → pr k * pr l = 0
  sum : ∑ k, pr k = 1

namespace SubalgebraEndIdemSupportIdentityData_3
variable (F : SubalgebraEndIdemSupportIdentityData_3 M I) {A B : Set I} {w : M.W}
open Classical in
def P (A : Set I) : M.toSubmoduleSystem.subalgebraEnd := ∑ k, if k ∈ A then F.pr k else 0
def p (A : Set I) : M.W →ₗ[K] M.W := (F.P A).1
def E (A : Set I) : M.Sub Unit := SubmoduleSystem.Sub.subInProof_3 (F.P A) ⊤
theorem mulEqInter_2 (A B : Set I) : F.P A * F.P B = F.P (A ∩ B) := by
  classical
  simp only [P, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun l _ hl => by split_ifs <;> simp [F.supportIdentity, hl]) (by simp)]
  split_ifs <;> simp_all [F.idem]
theorem univEqOne_5 : F.P Set.univ = 1 := by simp [P, F.sum]
theorem emptyEqZero_5 : F.P ∅ = 0 := by simp [P]
theorem addIdentity_488 (A B : Set I) : F.P (A ∩ B) + F.P (A ∩ Bᶜ) = F.P A := by
  classical
  simp only [P, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp_all
theorem sumEqInter {J : Type} (h : I → J) (s : Finset J) (A : Set I) :
    ∑ m ∈ s, F.P (A ∩ {k | h k = m}) = F.P (A ∩ {k | h k ∈ s}) := by
  classical
  simp only [P]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ A <;> simp [hk, Finset.sum_ite_eq]
theorem interIdentity (A B : Set I) (w : M.W) : F.p A (F.p B w) = F.p (A ∩ B) w := by
  rw [p, p, p, ← mulEqInter_2]; rfl
theorem univEqW (w : M.W) : F.p Set.univ w = w := by rw [p, univEqOne_5]; rfl
theorem emptyEqZero_3 (w : M.W) : F.p ∅ w = 0 := by rw [p, emptyEqZero_5]; rfl
theorem addIdentity_164 (A B : Set I) (w : M.W) : F.p (A ∩ B) w + F.p (A ∩ Bᶜ) w = F.p A w := by
  rw [p, p, p, ← F.addIdentity_488 A B]; rfl
theorem univIdentity_11 {J : Type} [DecidableEq J] (h : I → J) (A : Set I) (w : M.W) :
    ∑ m ∈ Finset.univ.image h, F.p (A ∩ {k | h k = m}) w = F.p A w := by
  have e := F.sumEqInter h (Finset.univ.image h) A
  rw [show A ∩ {k | h k ∈ Finset.univ.image h} = A by ext; simp] at e
  simp only [p, ← e, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
theorem stepIff : w ∈ analyticAtIdentity (F.E A) ↔ F.p A w = w :=
  submoduleSystemIff_5 (by rw [mulEqInter_2, Set.inter_self])
theorem zModMembership (A : Set I) (w : M.W) : F.p A w ∈ analyticAtIdentity (F.E A) :=
  F.stepIff.2 (by rw [interIdentity, Set.inter_self])
variable {F}
private theorem interIdentity_8 (hw : w ∈ analyticAtIdentity (F.E A)) : F.p B w = F.p (B ∩ A) w := by
  rw [← F.interIdentity, F.stepIff.1 hw]
theorem stepIffInterIdentityEq (hw : w ∈ analyticAtIdentity (F.E A)) {B B' : Set I} (h : ∀ k ∈ A, k ∈ B ↔ k ∈ B') :
    F.p B w = F.p B' w := by
  rw [interIdentity_8 hw, interIdentity_8 (B := B') hw, show B ∩ A = B' ∩ A from Set.ext fun k =>
    ⟨fun ⟨h1, h2⟩ => ⟨(h k h2).1 h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(h k h2).2 h1, h2⟩⟩]
theorem valueEqZero_53 (hw : w ∈ analyticAtIdentity (F.E A)) (h : ∀ k ∈ A, k ∉ B) : F.p B w = 0 := by
  rw [stepIffInterIdentityEq hw (B' := ∅) fun k hk => iff_false_intro (h k hk), F.emptyEqZero_3]
theorem wIdentity_16 (hw : w ∈ analyticAtIdentity (F.E A)) (h : ∀ k ∈ A, k ∈ B) : F.p B w = w := by
  rw [stepIffInterIdentityEq hw (B' := Set.univ) fun k hk => iff_true_intro (h k hk), F.univEqW]
theorem stepIffWIdentityLe (h : A ⊆ B) : F.E A ≤ F.E B :=
  uLeV fun _ hw => F.stepIff.2 (wIdentity_16 hw fun _ hk => h hk)
theorem stepIffInterIdentityMem (hw : w ∈ analyticAtIdentity (F.E A)) {B C : Set I} (h : ∀ k ∈ A, k ∈ B → k ∈ C) :
    F.p B w ∈ analyticAtIdentity (F.E C) := by
  rw [F.stepIff, F.interIdentity, interIdentity_8 hw, interIdentity_8 (B := B) hw, show C ∩ B ∩ A = B ∩ A from Set.ext fun k =>
    ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h k h2 h1, h1⟩, h2⟩⟩]
theorem wMembership_4 (hw : w ∈ analyticAtIdentity (F.E A)) (h0 : F.p B w = 0) {C : Set I}
    (h : ∀ k ∈ A, k ∉ B → k ∈ C) : w ∈ analyticAtIdentity (F.E C) := by
  have e : F.p Bᶜ w = w := by
    have := F.addIdentity_164 Set.univ B w
    rwa [Set.univ_inter, Set.univ_inter, h0, zero_add, F.univEqW] at this
  rw [F.stepIff, ← e, F.interIdentity]
  exact stepIffInterIdentityEq hw fun k hk => ⟨fun h' => h'.2, fun h' => ⟨h k hk h', h'⟩⟩
variable (F)
theorem univEqTop_2 : F.E Set.univ = ⊤ := by rw [E, univEqOne_5, SubmoduleSystem.Sub.aIdentity_4]
theorem emptyEqBot_3 : F.E ∅ = ⊥ := by rw [E, emptyEqZero_5, SubmoduleSystem.Sub.botIdentity]
theorem interIdentity_2 (A B : Set I) : F.E (A ∩ B) = F.E A ⊓ F.E B := by
  refine le_antisymm (le_inf (stepIffWIdentityLe Set.inter_subset_left) (stepIffWIdentityLe Set.inter_subset_right)) ?_
  refine uLeV fun w hw => F.stepIff.2 ?_
  rw [← F.interIdentity, F.stepIff.1 (iffIffAddIff.1 hw).2, F.stepIff.1 (iffIffAddIff.1 hw).1]
theorem unionIdentity_12 (A B : Set I) : F.E (A ∪ B) = F.E A ⊔ F.E B := by
  refine le_antisymm (uLeV fun w hw => addIff_6.2 ⟨_, stepIffInterIdentityMem hw fun k _ h => h.2, _,
    stepIffInterIdentityMem hw fun k hk h => hk.resolve_left h.2, (F.addIdentity_164 _ A w).trans (F.stepIff.1 hw)⟩)
    (sup_le (stepIffWIdentityLe Set.subset_union_left) (stepIffWIdentityLe Set.subset_union_right))
theorem topIdentity_20 (h : ∀ k, k ∈ A) : F.E A = ⊤ := by rw [Set.eq_univ_of_forall h, univEqTop_2]
theorem botIdentity_26 (h : ∀ k, k ∉ A) : F.E A = ⊥ := by rw [Set.eq_empty_of_forall_notMem h, emptyEqBot_3]
theorem isComplInProof (A : Set I) : IsCompl (F.E A) (F.E Aᶜ) :=
  ⟨disjoint_iff.2 (by rw [← interIdentity_2, Set.inter_compl_self, emptyEqBot_3]),
    codisjoint_iff.2 (by rw [← unionIdentity_12, Set.union_compl_self, univEqTop_2])⟩
theorem interIdentityUnionIdentity (A B : Set I) : LowOrbitRangeActionData (F.E A) (F.E Aᶜ) (F.E B) := by
  rw [LowOrbitRangeActionData, ← interIdentity_2, ← interIdentity_2, ← unionIdentity_12, Set.inter_union_compl]
theorem unionLeAdd (A B : Set I) : val (F.E (A ∪ B)) ≤ val (F.E A) + val (F.E B) := by
  rw [unionIdentity_12, ← RealValuedLattice.val_sup_add_val_inf]; linarith [CompleteRankLattice.padicValRatNonneg (F.E A ⊓ F.E B)]
theorem interEqSub (h : B ⊆ A) : val (F.E (A ∩ Bᶜ)) = val (F.E A) - val (F.E B) := by
  have e := RealValuedLattice.val_sup_add_val_inf (F.E B) (F.E (A ∩ Bᶜ))
  have u : B ∪ A ∩ Bᶜ = A := Set.union_diff_cancel h
  rw [← unionIdentity_12, ← interIdentity_2, F.botIdentity_26 (A := B ∩ (A ∩ Bᶜ)) fun k hk => hk.2.2 hk.1,
    CompleteRankLattice.val_bot, u] at e
  linarith
theorem ackBound_10 {S : M.Sub Unit} (h : ∀ k ∈ A, F.E {k} ≤ S) : F.E A ≤ S := by
  classical
  refine uLeV fun w hw => ?_
  rw [← F.stepIff.1 hw, ← F.univIdentity_11 id A w]
  refine Submodule.sum_mem _ fun m _ => hALe ?_ (F.zModMembership _ w)
  by_cases hm : m ∈ A
  · exact (stepIffWIdentityLe fun k hk => hk.2).trans (h m hm)
  · exact (F.botIdentity_26 (A := A ∩ {k | id k = m}) fun k ⟨h1, h2⟩ => hm (h2 ▸ h1)).trans_le bot_le
private theorem univIdentity_107 (A : Set I) : F.E A = ⨆ k ∈ Finset.univ, ⨆ _ : k ∈ A, F.E {k} :=
  le_antisymm (F.ackBound_10 fun k hk => le_iSup₂_of_le k (Finset.mem_univ k) (le_iSup_of_le hk le_rfl))
    (iSup₂_le fun _ _ => iSup_le fun hk => stepIffWIdentityLe (Set.singleton_subset_iff.2 hk))

def InlCondition (c : BinaryForms.TopIntSmulSubData M) (f : I → ℤ) : Prop :=
  ∀ a : ℝ, c.z.step a = F.E {k | a ≤ f k} ∧ c.z'.step a = F.E {k | a ≤ -f k}
theorem readGt_4 {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) :
    IsL2Filtration fun a : ℝ => F.E {k | a ≤ f k} := by
  rw [show (fun a : ℝ => F.E {k | a ≤ f k}) = _ from funext fun a => F.univIdentity_107 _]
  exact L2Filtration.stepGt_3 _ _ _ (by simpa [univEqTop_2] using (F.univIdentity_107 Set.univ).symm)
theorem readGt_5 {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) :
    IsIntegerStepWithin (F.readGt_4 hf).toL2Filtration R := by
  refine ⟨fun a => ?_, F.topIdentity_20 fun k => ?_, F.botIdentity_26 fun k => ?_⟩
  · simp only [IsL2Filtration.stepEqApp, Int.cast_le, Int.ceil_le]
  · simp only [Set.mem_ofPred_eq]; exact_mod_cast (abs_le.1 (hf k)).1
  · simp only [Set.mem_ofPred_eq, not_le]
    exact_mod_cast Int.lt_add_one_of_le (abs_le.1 (hf k)).2
theorem idealBound_2 {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) :
    ∃ c : BinaryForms.TopIntSmulSubData M, c.R = R ∧ F.InlCondition c f := by
  have hf' : ∀ k, |(-f) k| ≤ R := fun k => (abs_neg (f k)).trans_le (hf k)
  refine ⟨⟨(F.readGt_4 hf).toL2Filtration, (F.readGt_4 hf').toL2Filtration, R, ?_, F.readGt_5 hf⟩, rfl,
    fun a => ⟨rfl, by simp⟩⟩
  refine L2Filtration.matrixInProof_166 ((Set.countable_range (Int.cast : ℤ → ℝ)).dense_compl ℝ) fun a ha => ?_
  have e : {k | -a ≤ ((-f) k : ℝ)} = {k | a ≤ (f k : ℝ)}ᶜ := Set.ext fun k => by
    simp only [Pi.neg_apply, Int.cast_neg, neg_le_neg_iff, Set.mem_ofPred_eq, Set.mem_compl_iff,
      not_le]
    exact (le_iff_lt_or_eq).trans (or_iff_left fun e => ha ⟨f k, e⟩)
  show IsCompl (F.E {k | a ≤ (f k : ℝ)}) (F.E {k | -a ≤ ((-f) k : ℝ)})
  rw [e]; exact F.isComplInProof _
theorem ptsLeEval (f : I → ℤ) : ∃ R : ℕ, ∀ k, |f k| ≤ R := by
  refine ⟨∑ k, (f k).natAbs, fun k => ?_⟩
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Finset.single_le_sum (f := fun k => (f k).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ k)
theorem existsSupportMonomialInlCondition (f : I → ℤ) : ∃ c : BinaryForms.TopIntSmulSubData M, F.InlCondition c f := by
  obtain ⟨R, hR⟩ := ptsLeEval f
  exact (F.idealBound_2 hR).imp fun _ h => h.2
end SubalgebraEndIdemSupportIdentityData_3
end ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
