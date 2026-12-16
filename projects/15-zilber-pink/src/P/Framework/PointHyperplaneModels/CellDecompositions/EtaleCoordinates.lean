module

public import P.Framework.PointHyperplaneModels.CellDecompositions.TilesHz
public import P.Framework.PointHyperplaneModels.CellDecompositions.IcoGe

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {I J : Type} [Fintype I] [Fintype J]

theorem iffSubSubalgebraEnd {S : M.Sub Unit} {u : Module.End K M.W} :
    S.DerivationIntermediateFieldCondition u ↔ ∀ w ∈ analyticAtIdentity S, u w ∈ analyticAtIdentity S :=
  ⟨fun h w hw => h _ hw, fun h x hx => h (x ()) hx⟩
theorem iffSubEnd {ι : Type} [Fintype ι] {S : M.Sub ι} {u : M.toSubmoduleSystem.subalgebraEnd} :
    S.DerivationIntermediateFieldCondition u.1 ↔ S.subInProof_3 u ≤ S := by
  refine ⟨fun h y hy => ?_, fun h x hx => h (SubmoduleSystem.Sub.iffIffSub.2 ⟨x, hx, rfl⟩)⟩
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.iffIffSub.1 hy
  exact h x hx
theorem iffSubIffInfEqBot {P N : M.Sub Unit} {q : Module.End K M.W} (hP : ∀ w, w ∈ analyticAtIdentity P ↔ q w = w)
    (hq : ∀ w, q w ∈ analyticAtIdentity P) (h : IsCompl P N) (hN : N.DerivationIntermediateFieldCondition q) (w : M.W) :
    w ∈ analyticAtIdentity N ↔ q w = 0 := by
  have hN' := iffSubSubalgebraEnd.1 hN
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have := iffIffAddIff.2 ⟨hq w, hN' w hw⟩
    rw [h.inf_eq_bot] at this
    exact subIff_11.1 this
  · obtain ⟨a, ha, b, hb, rfl⟩ := addIff_6.1 (h.sup_eq_top ▸ wMemSub w)
    rw [map_add, (hP a).1 ha] at hw
    rw [eq_neg_of_add_eq_zero_left hw]
    exact (analyticAtIdentity N).add_mem ((analyticAtIdentity N).neg_mem (hN' b hb)) hb
theorem commuteInProof_32 {P N : M.Sub Unit} {q u : M.toSubmoduleSystem.subalgebraEnd} (hq : q * q = q)
    (hP : ∀ w, w ∈ analyticAtIdentity P ↔ q.1 w = w) (hN : ∀ w, w ∈ analyticAtIdentity N ↔ q.1 w = 0) (h : P.DerivationIntermediateFieldCondition u.1)
    (h' : N.DerivationIntermediateFieldCondition u.1) :
    Commute u q := by
  have qq : ∀ w, q.1 (q.1 w) = q.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val hq) w
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  have h1 : q.1 (u.1 (q.1 w)) = u.1 (q.1 w) := (hP _).1 (iffSubSubalgebraEnd.1 h _ ((hP _).2 (qq w)))
  have h2 : q.1 (u.1 (w - q.1 w)) = 0 :=
    (hN _).1 (iffSubSubalgebraEnd.1 h' _ ((hN _).2 (by rw [map_sub, qq, sub_self])))
  rw [map_sub, map_sub, h1, sub_eq_zero] at h2
  exact h2.symm
private theorem subEnd {S : M.Sub Unit} {f g : Module.End K M.W} (hf : S.DerivationIntermediateFieldCondition f)
    (hg : S.DerivationIntermediateFieldCondition g) : S.DerivationIntermediateFieldCondition (f * g) := fun x hx => hf _ (hg x hx)
private theorem subMemSumEqSingle {S : M.Sub Unit} {f g : Module.End K M.W} (hf : S.DerivationIntermediateFieldCondition f)
    (hg : S.DerivationIntermediateFieldCondition g) : S.DerivationIntermediateFieldCondition (f - g) := fun x hx => S.1.sub_mem (hf x hx) (hg x hx)
private theorem SubalgebraEndIdemSupportIdentityData_3.sumEqSingleIfNegEq (F : SubalgebraEndIdemSupportIdentityData_3 M I) (k : I) : F.P {k} = F.pr k := by
  classical
  exact (Finset.sum_eq_single k (fun l _ hl => if_neg hl)
    (fun h => absurd (Finset.mem_univ k) h)).trans (if_pos (Set.mem_singleton k))
private theorem SubalgebraEndIdemSupportIdentityData_3.iffHkWMembership (F : SubalgebraEndIdemSupportIdentityData_3 M I) (A : Set I) (w : M.W) :
    w ∈ analyticAtIdentity (F.E Aᶜ) ↔ F.p A w = 0 :=
  ⟨fun hw => SubalgebraEndIdemSupportIdentityData_3.valueEqZero_53 hw fun k hk hk' => hk hk', fun h0 =>
    SubalgebraEndIdemSupportIdentityData_3.wMembership_4 (A := Set.univ) (F.univEqTop_2 ▸ wMemSub w) h0 fun k _ hk => hk⟩
private theorem submoduleSystemEqS {u : M.toSubmoduleSystem.subalgebraEnd} (hu : u * u = u) {S : M.Sub Unit}
    (h : ∀ w, w ∈ analyticAtIdentity S ↔ u.1 w = w) : SubmoduleSystem.Sub.subInProof_3 u ⊤ = S :=
  le_antisymm (uLeV fun w hw => (h w).2 ((submoduleSystemIff_5 hu).1 hw))
    (uLeV fun w hw => (submoduleSystemIff_5 hu).2 ((h w).1 hw))
private theorem existsIccStep (c : BinaryForms.TopIntSmulSubData M) : ∃ F : SubalgebraEndIdemSupportIdentityData_3 M (Finset.Icc (-c.R : ℤ) c.R),
    (∀ m : ℤ, c.z.step m = F.E {k | m ≤ (k : ℤ)}) ∧
    (∀ m : ℤ, c.z'.step (-m) = F.E {k | (k : ℤ) ≤ m}) ∧ (∀ k, F.E {k} = iteratedPreimage c k) ∧
    ∀ S : M.Sub Unit, L2Filtration.PairingsCancelAt c.z c.z' S → ∀ k, S.DerivationIntermediateFieldCondition (F.pr k).1 := by
  obtain ⟨π, idem, supportIdentity, sum, evalDistinct, hz, hz', comapBound⟩ := c.iccIff
  have zero : ∀ m ∉ Finset.Icc (-c.R : ℤ) c.R, π m = 0 := fun m hm => by
    rw [← mul_one (π m), ← sum, Finset.mul_sum]
    exact Finset.sum_eq_zero fun i hi => supportIdentity m i fun e => hm (e ▸ hi)
  let F : SubalgebraEndIdemSupportIdentityData_3 M (Finset.Icc (-c.R : ℤ) c.R) :=
    ⟨fun k => π k, fun k => idem k, fun k l h => supportIdentity k l fun e => h (Subtype.ext e),
      (Finset.sum_coe_sort (Finset.Icc _ _) π).trans sum⟩
  have one : ∀ k, F.E {k} = SubmoduleSystem.Sub.subInProof_3 (π k) ⊤ := fun k =>
    congrArg (SubmoduleSystem.Sub.subInProof_3 · ⊤) (SubalgebraEndIdemSupportIdentityData_3.sumEqSingleIfNegEq F k)
  have sup : ∀ r : ℤ → Prop, ⨆ i, ⨆ (_ : r i), SubmoduleSystem.Sub.subInProof_3 (π i) ⊤ = F.E {k | r k} := by
    refine fun r => le_antisymm (iSup₂_le fun i hi => ?_) (F.ackBound_10 fun k hk => ?_)
    · by_cases hm : i ∈ Finset.Icc (-c.R : ℤ) c.R
      · rw [← one ⟨i, hm⟩]
        exact SubalgebraEndIdemSupportIdentityData_3.stepIffWIdentityLe fun k hk => by rw [Set.mem_singleton_iff.1 hk]; exact hi
      · rw [zero i hm]
        refine SubmoduleSystem.Sub.xMembership_4.2 fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := SubmoduleSystem.Sub.iffIffSub.1 hx
        exact (F.E _).1.zero_mem
    · rw [one k]
      exact le_iSup₂_of_le (k : ℤ) hk le_rfl
  exact ⟨F, fun m => (hz m).trans (sup fun i => m ≤ i), fun m => (hz' m).trans (sup fun i => i ≤ m),
    fun k => (one k).trans (evalDistinct k), fun S hS k => iffSubEnd.2 ((comapBound S).1 hS k)⟩
theorem isComplStep (c : BinaryForms.TopIntSmulSubData M) (n : ℤ) :
    IsCompl (c.z.step (n + 1 : ℤ)) (c.z'.step (-n : ℤ)) := by
  obtain ⟨F, hz, hz', -, -⟩ := existsIccStep c
  rw [hz, Int.cast_neg, hz']
  have : {k : Finset.Icc (-c.R : ℤ) c.R | (k : ℤ) ≤ n} =
      {k : Finset.Icc (-c.R : ℤ) c.R | n + 1 ≤ (k : ℤ)}ᶜ := by
    ext k
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
    omega
  rw [this]
  exact F.isComplInProof _
namespace SubalgebraEndIdemSupportIdentityData_3
private theorem sIdentity_66 (F : SubalgebraEndIdemSupportIdentityData_3 M I) {B : Set I} {S : M.Sub Unit} (h : IsCompl (F.E B) S)
    (hS : ∀ A, S.DerivationIntermediateFieldCondition (F.p A)) : S = F.E Bᶜ := by
  refine le_antisymm (uLeV fun w hw => (iffHkWMembership F B w).2 ?_) (uLeV fun w hw => ?_)
  · have := iffIffAddIff.2 ⟨F.zModMembership B w, iffSubSubalgebraEnd.1 (hS B) w hw⟩
    rw [h.inf_eq_bot] at this
    exact subIff_11.1 this
  · obtain ⟨b, hb, s, hs, rfl⟩ := addIff_6.1 (h.sup_eq_top ▸ wMemSub w)
    rw [← F.stepIff.1 hw, map_add, valueEqZero_53 (B := Bᶜ) hb fun k hk hk' => hk' hk, zero_add]
    exact iffSubSubalgebraEnd.1 (hS _) s hs
theorem inlCondition_5 (F : SubalgebraEndIdemSupportIdentityData_3 M I) {c : BinaryForms.TopIntSmulSubData M} {f : I → ℤ}
    (hz : ∀ n : ℤ, c.z.step n = F.E {k | n ≤ f k})
    (hz' : ∀ a A, (c.z'.step a).DerivationIntermediateFieldCondition (F.p A)) : F.InlCondition c f := by
  intro a
  refine ⟨by rw [c.int.1 a, hz]; congr 1; ext k; simp only [Set.mem_setOf_eq, Int.ceil_le], ?_⟩
  have hc := isComplStep c (-⌈a⌉)
  rw [neg_neg, hz] at hc
  rw [c.isIntegralIff.1 a, sIdentity_66 F hc (hz' _)]
  congr 1
  ext k
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le, ← Int.cast_neg, ← Int.ceil_le]
  omega
theorem sIdentity_37 (F : SubalgebraEndIdemSupportIdentityData_3 M I) {S : M.Sub Unit} {m : I → ℤ} (hS : F.finrankIdentityLowRange m S)
    {A : ℤ → Set I} (h : ∀ k, S ⊓ F.E {l | m l = m k} = F.E (A (m k)) ⊓ F.E {l | m l = m k}) :
    S = F.E {k | k ∈ A (m k)} := by
  classical
  have e := fun w => F.univIdentity_11 m Set.univ w
  simp only [Set.univ_inter, univEqW] at e
  refine le_antisymm (uLeV fun w hw => ?_) (uLeV fun w hw => ?_) <;> rw [← e w] <;>
    refine Submodule.sum_mem _ fun n hn => ?_ <;> obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hn
  · have h1 := iffIffAddIff.2 ⟨hS (m k) w hw, F.zModMembership _ w⟩
    rw [h k, ← interIdentity_2] at h1
    exact hALe (stepIffWIdentityLe fun l hl => by
      rw [Set.mem_setOf_eq, (show m l = m k from hl.2)]; exact hl.1) h1
  · have h1 := stepIffInterIdentityMem (B := {l | m l = m k}) (C := A (m k) ∩ {l | m l = m k}) hw
      fun l hl hl' => ⟨(show m l = m k from hl') ▸ hl, hl'⟩
    rw [interIdentity_2, ← h k] at h1
    exact (iffIffAddIff.1 h1).1
theorem addSubmonoidClassCoeFinsetSum (F : SubalgebraEndIdemSupportIdentityData_3 M I) {S : M.Sub Unit} (h : ∀ k, S.DerivationIntermediateFieldCondition (F.pr k).1) (A : Set I) :
    S.DerivationIntermediateFieldCondition (F.p A) := by
  show S.DerivationIntermediateFieldCondition (F.P A).1
  refine Finset.sum_induction _ (fun u : M.toSubmoduleSystem.subalgebraEnd => S.DerivationIntermediateFieldCondition u.1)
    (fun u v hu hvImpl x hx => S.1.add_mem (hu x hx) (hvImpl x hx)) (fun x _ => S.1.zero_mem) fun k _ => ?_
  split_ifs
  exacts [h k, fun x _ => S.1.zero_mem]
theorem sumEqSingleIteEqLeftEq (F : SubalgebraEndIdemSupportIdentityData_3 M I) (k : I) : F.P {k} = F.pr k := sumEqSingleIfNegEq F k
def inlMemInr (F : SubalgebraEndIdemSupportIdentityData_3 M I) (G : SubalgebraEndIdemSupportIdentityData_3 M J) (h : ∀ k l, Commute (F.pr k) (G.pr l)) :
    SubalgebraEndIdemSupportIdentityData_3 M (I × J) where
  pr q := F.pr q.1 * G.pr q.2
  idem q := by rw [(h q.1 q.2).symm.mul_mul_mul_comm, F.idem, G.idem]
  supportIdentity q q' hq := by
    rw [(h q'.1 q.2).symm.mul_mul_mul_comm]
    by_cases e : q.1 = q'.1
    · rw [G.supportIdentity _ _ fun e' => hq (Prod.ext e e'), mul_zero]
    · rw [F.supportIdentity _ _ e, zero_mul]
  sum := by rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, F.sum, G.sum, one_mul]
theorem sumProdTypeMemOfPredEqMem (F : SubalgebraEndIdemSupportIdentityData_3 M I) (G : SubalgebraEndIdemSupportIdentityData_3 M J) (h) (A : Set I) :
    (F.inlMemInr G h).P {q | q.1 ∈ A} = F.P A := by
  classical
  simp only [SubalgebraEndIdemSupportIdentityData_3.P, SubalgebraEndIdemSupportIdentityData_3.inlMemInr, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · exact (Finset.sum_congr rfl fun l _ => if_pos hk).trans
      (by rw [← Finset.mul_sum, G.sum, mul_one])
  · exact Finset.sum_eq_zero fun l _ => if_neg hk
theorem sumProdTypeRightMemOfPredEqMem (F : SubalgebraEndIdemSupportIdentityData_3 M I) (G : SubalgebraEndIdemSupportIdentityData_3 M J) (h) (B : Set J) :
    (F.inlMemInr G h).P {q | q.2 ∈ B} = G.P B := by
  classical
  simp only [SubalgebraEndIdemSupportIdentityData_3.P, SubalgebraEndIdemSupportIdentityData_3.inlMemInr, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with hl
  · exact (Finset.sum_congr rfl fun k _ => if_pos hl).trans
      (by rw [← Finset.sum_mul, F.sum, one_mul])
  · exact Finset.sum_eq_zero fun k _ => if_neg hl
private theorem submoduleSystemSubMem_3 (F : SubalgebraEndIdemSupportIdentityData_3 M I) (G : SubalgebraEndIdemSupportIdentityData_3 M J) (h) (A : Set I) :
    (F.inlMemInr G h).E {q | q.1 ∈ A} = F.E A :=
  congrArg (SubmoduleSystem.Sub.subInProof_3 · ⊤) (F.sumProdTypeMemOfPredEqMem G h A)
private theorem submoduleSystemSubMem_4 (F : SubalgebraEndIdemSupportIdentityData_3 M I) (G : SubalgebraEndIdemSupportIdentityData_3 M J) (h) (B : Set J) :
    (F.inlMemInr G h).E {q | q.2 ∈ B} = G.E B :=
  congrArg (SubmoduleSystem.Sub.subInProof_3 · ⊤) (F.sumProdTypeRightMemOfPredEqMem G h B)
def idemMulSub (Q : ℕ → M.toSubmoduleSystem.subalgebraEnd) (n : ℕ) (h₀ : Q 0 = 1) (hn : Q n = 0)
    (mul : ∀ i j, Q i * Q j = Q (max i j)) :
    SubalgebraEndIdemSupportIdentityData_3 M (Fin n) where
  pr i := Q i - Q (i + 1)
  idem i := by simp [mul_sub, sub_mul, mul]
  supportIdentity i j h := by
    simp only [mul_sub, sub_mul, mul]
    rcases (Fin.val_ne_of_ne h).lt_or_gt with h | h
    · rw [max_eq_right h.le, max_eq_right h, max_eq_right (by omega), max_eq_right (by omega)]; simp
    · rw [max_eq_left h.le, max_eq_left (by omega), max_eq_left h, max_eq_left (by omega)]; simp
  sum := by
    rw [Fin.sum_univ_eq_sum_range (fun i => Q i - Q (i + 1)), Finset.sum_range_sub', h₀, hn,
      sub_zero]
theorem memOfPredEqLeDefLe (Q : ℕ → M.toSubmoduleSystem.subalgebraEnd) (n : ℕ) (h₀ hn mul) (k : Fin n) :
    (idemMulSub Q n h₀ hn mul).P {i | k ≤ i} = Q k := by
  calc (idemMulSub Q n h₀ hn mul).P {i | k ≤ i}
      = ∑ i : Fin n, (Q (max (k : ℕ) i) - Q (max (k : ℕ) (i + 1))) :=
        Finset.sum_congr rfl fun i _ => by
          split_ifs with hi
          · have hi' : (k : ℕ) ≤ i := hi
            rw [max_eq_right hi', max_eq_right (by omega)]
            rfl
          · have hi' : ¬(k : ℕ) ≤ i := hi
            rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]
    _ = Q k := by
        rw [Fin.sum_univ_eq_sum_range (fun i => Q (max (k : ℕ) i) - Q (max (k : ℕ) (i + 1))),
          Finset.sum_range_sub', max_eq_left (Nat.zero_le _), max_eq_right k.2.le, hn, sub_zero]
end SubalgebraEndIdemSupportIdentityData_3

theorem pderivEqAeval (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : L2Filtration.IsOpposite α α') (t : ℝ) :
    ∃ (q : M.toSubmoduleSystem.subalgebraEnd) (y : M.F), q * q = q ∧ (∀ w, w ∈ analyticAtIdentity (α.step t) ↔ q.1 w = w) ∧
      (∀ w, w ∈ analyticAtIdentity (y.step 0) ↔ q.1 w = 0) ∧ L2Filtration.PairingsCancelOnSteps α α' y ∧
      (∀ u u', L2Filtration.IsOpposite u u' → L2Filtration.PairingsCancelOnSteps u u' α → L2Filtration.PairingsCancelOnSteps u u' α' → L2Filtration.PairingsCancelOnSteps u u' y) ∧
      ∀ x, L2Filtration.PairingsCancelOnSteps α α' x → ∀ b, (x.step b).DerivationIntermediateFieldCondition q.1 := by
  obtain ⟨F, hz, hz', -, hS⟩ := existsIccStep (supportMonomial_3 p h 0 (-t) 1)
  refine ⟨F.P {k | 0 ≤ (k : ℤ)}, (supportMonomial_3 p h 0 (-t) 1).z'.shift (-1),
    by rw [F.mulEqInter_2, Set.inter_self], fun w => ?_, fun w => ?_,
    fun a => (supportMonomial_6 h 0 (-t) 1).2 _,
    fun u u' hu h₁ h₂ a => (supportMonomial_15 h 0 (-t) 1 hu h₁ h₂).2 _,
    fun x hx b => SubalgebraEndIdemSupportIdentityData_3.addSubmonoidClassCoeFinsetSum F (hS _ (supportMonomial_5 h 0 (-t) 1 hx b)) _⟩
  · rw [show α.step t = (supportMonomial_3 p h 0 (-t) 1).z.step ((0 : ℤ) : ℝ) by rw [supportMonomialEqZIdentity]; norm_num [roundedTruncation,
      L2Filtration.stepIdentity, L2Filtration.arithmeticActionLeftMulMatrix, L2Filtration.evalIffEqX], hz]
    exact F.stepIff
  · rw [L2Filtration.natAbsEqStep, show (0 : ℝ) - -1 = -((-1 : ℤ) : ℝ) by norm_num, hz']
    refine (Iff.of_eq (congrArg (w ∈ analyticAtIdentity ·) (congrArg F.E (Set.ext fun k => ?_)))).trans
      (SubalgebraEndIdemSupportIdentityData_3.iffHkWMembership F _ w)
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
    omega
structure EtaleCoordinates (e : BinaryForms.TopIntSmulSubData M) (α α' : M.F) (ϱ : ℕ) (Γ : Set ℝ) (I : Type) [Fintype I]
    extends SubalgebraEndIdemSupportIdentityData_3 M I where
  m : I → ℤ
  a : I → ℝ
  natAbsLeSubgroup : ∀ k, |m k| ≤ e.R
  invMulCancelMulInvCancMem : ∀ k, a k ∈ Set.Icc (-ϱ : ℝ) ϱ
  iteratedPreimageEqStep : ∀ k, toSubalgebraEndIdemSupportIdentityData_3.E {l | m l = m k} = iteratedPreimage e (m k)
  comapBound : ∀ n S, L2Filtration.PairingsCancelAt e.z e.z' S → S.subInProof_3 (toSubalgebraEndIdemSupportIdentityData_3.P {l | m l = n}) ≤ S
  le : ∀ s, toSubalgebraEndIdemSupportIdentityData_3.E {k | s ≤ a k} ≤ (α.truncate ϱ).step s
  good : ∀ t ∈ Γ, toSubalgebraEndIdemSupportIdentityData_3.E {k | t ≤ a k} = (α.truncate ϱ).step t
  intermediateFieldAlgebraicNumbers : ∀ x : M.F, L2Filtration.PairingsCancelOnSteps e.z e.z' x → L2Filtration.PairingsCancelOnSteps α α' x → ∀ t A,
    (x.step t).DerivationIntermediateFieldCondition (toSubalgebraEndIdemSupportIdentityData_3.p A)

theorem existsIccIteratedPreimage (e : BinaryForms.TopIntSmulSubData M) : ∃ F : SubalgebraEndIdemSupportIdentityData_3 M (Finset.Icc (-e.R : ℤ) e.R),
    (∀ k, F.E {k} = iteratedPreimage e k) ∧ ∀ k S, L2Filtration.PairingsCancelAt e.z e.z' S → S.DerivationIntermediateFieldCondition (F.pr k).1 := by
  obtain ⟨F, -, -, h, hS⟩ := existsIccStep e
  exact ⟨F, h, fun k S hk => hS S hk k⟩
theorem existsSubalgebraEndSubmoduleSystem (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : L2Filtration.IsOpposite α α') (ϱ : ℕ) :
    ∃ q : ℝ → M.toSubmoduleSystem.subalgebraEnd, (∀ t, SubmoduleSystem.Sub.subInProof_3 (q t) ⊤ = (α.truncate ϱ).step t) ∧
      (∀ t ≤ (-ϱ : ℝ), q t = 1) ∧
      (∀ s t, q s * q t = q (max s t)) ∧
      (∀ x, L2Filtration.PairingsCancelOnSteps α α' x → ∀ t b, (x.step b).DerivationIntermediateFieldCondition (q t).1) ∧
      ∀ (e : BinaryForms.TopIntSmulSubData M) (u : M.toSubmoduleSystem.subalgebraEnd), L2Filtration.PairingsCancelOnSteps e.z e.z' α → L2Filtration.PairingsCancelOnSteps e.z e.z' α' →
        (∀ S, L2Filtration.PairingsCancelAt e.z e.z' S → S.DerivationIntermediateFieldCondition u.1) → ∀ t, Commute u (q t) := by
  choose Q y hAddBound_19 hP hN hy hyyImpl hQx using fun t => pderivEqAeval p h t
  have mvPolynomialNeAeval : ∀ s t, Commute (Q s) (Q t) := fun s t =>
    commuteInProof_32 (hAddBound_19 t) (hP t) (hN t) (hQx s α h.constSmul t) (hQx s _ (hy t) 0)
  have L : ∀ s t, s ≤ t → Q s * Q t = Q t := fun s t hst => Subtype.ext (LinearMap.ext fun w =>
    (hP s _).1 (hALe (α.anti hst) ((hP t _).2
      (LinearMap.congr_fun (congrArg Subtype.val (hAddBound_19 t)) w))))
  refine ⟨fun t => if t ≤ -(ϱ : ℝ) then 1 else if t ≤ ϱ then Q t else 0, fun t => ?_,
    fun t ht => if_pos ht,
    fun s t => ?_, fun x hx t b => ?_, fun e u h₁ h₂ hu t => ?_⟩ <;> dsimp only
  · rw [L2Filtration.stepIdentity, NNReal.coe_natCast]
    split_ifs
    · exact submoduleSystemEqS (mul_one 1) fun w => ⟨fun _ => rfl, fun _ => wMemSub w⟩
    · exact submoduleSystemEqS (hAddBound_19 t) (hP t)
    · refine submoduleSystemEqS (mul_zero 0) fun w => ?_
      rw [subIff_11]
      exact ⟨fun e => by subst e; exact map_zero _, fun e => e.symm⟩
  · rcases le_total s t with hst | hst
    · rw [max_eq_right hst]
      split_ifs <;> first | exact one_mul _ | exact mul_zero _ | exact L s t hst | skip
      all_goals (exfalso; linarith)
    · rw [max_eq_left hst]
      split_ifs <;> first | exact mul_one _ | exact zero_mul _ | skip
      all_goals first | exact (mvPolynomialNeAeval s t).eq.trans (L t s hst) | skip
      all_goals (exfalso; linarith)
  · split_ifs
    exacts [fun z hz => hz, hQx t x hx b, fun z _ => (x.step b).1.zero_mem]
  · split_ifs
    exacts [Commute.one_right u, commuteInProof_32 (hAddBound_19 t) (hP t) (hN t) (hu _ (h₁ t))
      (hu _ (hyyImpl t e.z e.z' e.topInProof h₁ h₂ 0)), Commute.zero_right u]
theorem iccEqSub {q : ℝ → M.toSubmoduleSystem.subalgebraEnd} {ϱ : ℝ} (hLamBound_3 : 0 ≤ ϱ) (one : ∀ t ≤ -ϱ, q t = 1)
    (mul : ∀ s t, q s * q t = q (max s t)) {Γ : Set ℝ} (hΓ : (Γ ∩ Set.Icc (-ϱ) ϱ).Finite) :
    ∃ (n : ℕ) (G : SubalgebraEndIdemSupportIdentityData_3 M (Fin n)) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (-ϱ) ϱ) ∧
      (∀ s ∈ Γ ∩ Set.Icc (-ϱ) ϱ, ∃ i, t i = s) ∧ (∀ i, G.P {j | t i ≤ t j} = q (t i)) ∧
      ∀ i, ∃ s s', G.pr i = q s - q s' ∨ G.pr i = q s := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℝ, T = insert (-ϱ) hΓ.toFinset := ⟨_, rfl⟩
  have mem : ∀ s, s ∈ T ↔ s = -ϱ ∨ s ∈ Γ ∩ Set.Icc (-ϱ) ϱ := by simp [hT]
  let f := T.orderEmbOfFin rfl
  obtain ⟨i₀, hi₀⟩ := (Finset.range_orderEmbOfFin T rfl).ge ((mem _).2 (.inl rfl))
  let Q : ℕ → M.toSubmoduleSystem.subalgebraEnd := fun k => if hk : k < T.card then q (f ⟨k, hk⟩) else 0
  have toAddSubgroupAddSubgroupOf : ∀ i j, Q i * Q j = Q (max i j) := fun i j => by
    rcases le_total i j with hij | hij
    · rw [max_eq_right hij]
      by_cases hj : j < T.card
      · simp only [Q, dif_pos (lt_of_le_of_lt hij hj), dif_pos hj, mul,
          max_eq_right (f.monotone (Fin.mk_le_mk.2 hij))]
      · simp only [Q, dif_neg hj, mul_zero]
    · rw [max_eq_left hij]
      by_cases hi : i < T.card
      · simp only [Q, dif_pos (lt_of_le_of_lt hij hi), dif_pos hi, mul,
          max_eq_left (f.monotone (Fin.mk_le_mk.2 hij))]
      · simp only [Q, dif_neg hi, zero_mul]
  refine ⟨T.card, SubalgebraEndIdemSupportIdentityData_3.idemMulSub Q T.card ?_ (by simp [Q]) toAddSubgroupAddSubgroupOf, f, fun i => ?_,
    fun s hs => (Finset.range_orderEmbOfFin T rfl).ge ((mem s).2 (.inr hs)), fun i => ?_,
    fun i => ?_⟩
  · simp only [Q, dif_pos i₀.pos]
    exact one _ (by rw [← hi₀]; exact f.monotone (Nat.zero_le _))
  · rcases (mem _).1 (Finset.orderEmbOfFin_mem T rfl i) with h | h
    · rw [h]; exact ⟨le_rfl, by linarith⟩
    · exact h.2
  · rw [show {j | f i ≤ f j} = {j | i ≤ j} from Set.ext fun j => f.le_iff_le, SubalgebraEndIdemSupportIdentityData_3.memOfPredEqLeDefLe]
    simp [Q]
  · by_cases hi : (i : ℕ) + 1 < T.card
    exacts [⟨f i, f ⟨i + 1, hi⟩, .inl (by simp [Q, hi, SubalgebraEndIdemSupportIdentityData_3.idemMulSub])⟩,
      ⟨f i, f i, .inr (by simp [Q, hi, SubalgebraEndIdemSupportIdentityData_3.idemMulSub])⟩]
theorem exists_etaleChart (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : L2Filtration.IsOpposite α α') (ϱ : ℕ) (e : BinaryForms.TopIntSmulSubData M)
    (h₁ : L2Filtration.PairingsCancelOnSteps e.z e.z' α) (h₂ : L2Filtration.PairingsCancelOnSteps e.z e.z' α') {Γ : Set ℝ}
    (hΓ : (Γ ∩ Set.Icc (-ϱ : ℝ) ϱ).Finite) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (EtaleCoordinates e α α' ϱ Γ I) := by
  obtain ⟨F, hF, flatAlgebraMap⟩ := existsIccIteratedPreimage e
  obtain ⟨q, hq, one, mul, adjoinLeSubmodule, comm⟩ := existsSubalgebraEndSubmoduleSystem p h ϱ
  obtain ⟨N, G, t, hEvalIff_3, hEvalIff_2, evalIff_6, hEvalIff⟩ :=
    iccEqSub (ϱ := (ϱ : ℝ)) (Nat.cast_nonneg _) one mul hΓ
  have hc : ∀ k l, Commute (F.pr k) (G.pr l) := fun k l => by
    have hu := comm e _ h₁ h₂ (flatAlgebraMap k)
    obtain ⟨s, s', hl | hl⟩ := hEvalIff l <;> rw [hl]
    exacts [(hu s).sub_right (hu s'), hu s]
  have hG : ∀ x, L2Filtration.PairingsCancelOnSteps α α' x → ∀ s l, (x.step s).DerivationIntermediateFieldCondition (G.pr l).1 := fun x hx s l => by
    obtain ⟨r, r', hl | hl⟩ := hEvalIff l <;> rw [hl]
    exacts [subMemSumEqSingle (adjoinLeSubmodule x hx r s) (adjoinLeSubmodule x hx r' s), adjoinLeSubmodule x hx r s]
  have hle : ∀ s, (F.inlMemInr G hc).E {k | s ≤ t k.2} ≤ (α.truncate ϱ).step s := fun s =>
    (SubalgebraEndIdemSupportIdentityData_3.submoduleSystemSubMem_4 F G hc {i | s ≤ t i}).trans_le (G.ackBound_10 fun i hi =>
      ((SubalgebraEndIdemSupportIdentityData_3.stepIffWIdentityLe (F := G) (B := {j | t i ≤ t j}) fun j hj => by
        rw [Set.mem_singleton_iff.1 hj]; exact le_refl (t i)).trans_eq
        ((congrArg (SubmoduleSystem.Sub.subInProof_3 · ⊤) (evalIff_6 i)).trans (hq _))).trans ((α.truncate ϱ).anti hi))
  refine ⟨Finset.Icc (-e.R : ℤ) e.R × Fin N, inferInstance, ⟨{
    toSubalgebraEndIdemSupportIdentityData_3 := F.inlMemInr G hc
    m := fun k => k.1
    a := fun k => t k.2
    natAbsLeSubgroup := fun k => abs_le.2 (Finset.mem_Icc.1 k.1.2)
    invMulCancelMulInvCancMem := fun k => hEvalIff_3 k.2
    iteratedPreimageEqStep := fun k => (SubalgebraEndIdemSupportIdentityData_3.submoduleSystemSubMem_3 F G hc {x | (x : ℤ) = k.1}).trans
      ((congrArg F.E (Set.ext fun x => Subtype.ext_iff.symm)).trans (hF k.1))
    comapBound := fun n S hS =>
      (congrArg (S.subInProof_3 · ≤ S) (SubalgebraEndIdemSupportIdentityData_3.sumProdTypeMemOfPredEqMem F G hc {x | (x : ℤ) = n})).mpr
      (iffSubEnd.1 (SubalgebraEndIdemSupportIdentityData_3.addSubmonoidClassCoeFinsetSum F (flatAlgebraMap · S hS) _))
    le := hle
    good := fun s hs => (hle s).antisymm (by
      show _ ≤ (F.inlMemInr G hc).E {q | q.2 ∈ {i | s ≤ t i}}
      rw [SubalgebraEndIdemSupportIdentityData_3.submoduleSystemSubMem_4, L2Filtration.stepIdentity, NNReal.coe_natCast]
      split_ifs with h₃ h₄
      · exact (G.topIdentity_20 (A := {i | s ≤ t i}) fun i => h₃.trans (hEvalIff_3 i).1).ge
      · obtain ⟨i, rfl⟩ := hEvalIff_2 s ⟨hs, (not_le.1 h₃).le, h₄⟩
        rw [SubalgebraEndIdemSupportIdentityData_3.E, evalIff_6, hq, L2Filtration.stepIdentity, NNReal.coe_natCast, if_neg h₃, if_pos h₄]
      · exact bot_le)
    intermediateFieldAlgebraicNumbers := fun x hx hx' s A =>
      SubalgebraEndIdemSupportIdentityData_3.addSubmonoidClassCoeFinsetSum _ (fun k => subEnd (flatAlgebraMap k.1 _ (hx s)) (hG x hx' s k.2)) A }⟩⟩
end ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
