module
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.AntitoneLim
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Shift2

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.DepCondition
open SubmoduleSystem SubmoduleSystem.Sub
universe u
variable {R : Type} [CommRing R] {N : LatticeSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (N) in
def algebraMapIdentity (q : ℕ) : N.toSubmoduleSystem.Sub Unit := N.subInProof_45 q Unit

theorem antitoneInProof_5 : Antitone (algebraMapIdentity N) := fun _ _ hpq => antitoneGt (Nat.cast_le.2 hpq)

@[simp] theorem depConditionEq (q : ℕ) : (algebraMapIdentity N q).pow ι = N.subInProof_45 q ι := leAntisymmUnivIdentityEq _

def LimTendstoAtTopAntiData (B : N.toSubmoduleSystem.Sub ι) : Prop := Tendsto (fun q : ℕ => N.rel (N.subInProof_45 q ι) B) atTop (𝓝 0)

theorem tailsTendstoNatCastAtTopAtTop (h : N.lamInProof) {B : N.toSubmoduleSystem.Sub ι} (hB : B ∈ N.L ι) : LimTendstoAtTopAntiData B :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((h.tails B hB).comp tendsto_natCast_atTop_atTop) (fun _ => zero_le) fun _ => le_add_self

theorem LimTendstoAtTopAntiData.comapSubmodule {B : N.toSubmoduleSystem.Sub κ} (hB : LimTendstoAtTopAntiData B) (t : Matrix κ ι R) : LimTendstoAtTopAntiData (B.comap t) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB (fun _ => zero_le) fun q => ?_
  dsimp only
  rw [← N.rel_map, N.toMeasuredSubmoduleSystem.relIdentity]
  exact N.toMeasuredSubmoduleSystem.relBound_3 (shiftIdentitySupEqRightLe t _) B

theorem LimTendstoAtTopAntiData.isOpenMemTarget {B : N.toSubmoduleSystem.Sub ι} (hB : LimTendstoAtTopAntiData B) : N.CondSuccCondition atTop (fun q : ℕ => B ⊔ N.subInProof_45 q ι) fun _ => B :=
  (MeasuredSubmoduleSystem.CondSuccCondition.lamInProof_2 (.of_forall fun _ => le_rfl)).degBoundInProof (show N.CondSuccCondition atTop (fun q : ℕ => N.subInProof_45 q ι) _ from hB)

variable (r : InlCondition N.toMeasuredSubmoduleSystem (algebraMapIdentity N)) {A B : N.toSubmoduleSystem.Sub ι} {C : N.toSubmoduleSystem.Sub κ}

def supIdentity (A : N.toSubmoduleSystem.Sub ι) : r.N.toSubmoduleSystem.Sub ι := r.lim fun _ => A

theorem supIdentityEqBot : supIdentity r (⊥ : N.toSubmoduleSystem.Sub ι) = ⊥ := r.bot ι

theorem supIdentityIdentity_9 (A B : N.toSubmoduleSystem.Sub ι) : supIdentity r (A ⊔ B) = supIdentity r A ⊔ supIdentity r B :=
    r.sup antitone_const antitone_const

theorem supIdentityIdentity_24 (t : Matrix κ ι R) (A : N.toSubmoduleSystem.Sub ι) : supIdentity r (A.map t) = (supIdentity r A).map t :=
    r.map t antitone_const

theorem supIdentityBound (h : A ≤ B) : supIdentity r A ≤ supIdentity r B := r.mono antitone_const antitone_const fun _ => h

private theorem supIdentityEqSup {J : Type} (s : Finset J) (f : J → N.toSubmoduleSystem.Sub ι) :
    supIdentity r (s.sup f) = s.sup fun j => supIdentity r (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, Finset.sup_empty]; exact supIdentityEqBot r
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert, supIdentityIdentity_9, ih]

theorem supIdentityIdentity_6 (U : N.toSubmoduleSystem.Sub Unit) : supIdentity r (U.pow ι) = (supIdentity r U).pow ι := by
  rw [univIdentity_12, univIdentity_12, supIdentityEqSup]
  simp only [supIdentityIdentity_24]

theorem supIdentityIdentity_15 (A : N.toSubmoduleSystem.Sub ι) (C : N.toSubmoduleSystem.Sub κ) : supIdentity r (A.directSum C) =
    (supIdentity r A).directSum (supIdentity r C) := by
  classical
  rw [directSumSubmodulesEqMatrix, directSumSubmodulesEqMatrix, supIdentityIdentity_9, supIdentityIdentity_24, supIdentityIdentity_24]

theorem antitoneAntitoneConstGt (A : N.toSubmoduleSystem.Sub ι) : SubAntiAntitoneTowData (algebraMapIdentity N) fun q => A ⊔ (algebraMapIdentity N q).pow ι :=
  supLeSupSpanBoundGt antitoneInProof_5 antitone_const

theorem supIdentityEqLim (A : N.toSubmoduleSystem.Sub ι) : supIdentity r A = r.lim fun q => A ⊔ (algebraMapIdentity N q).pow ι :=
  (r.limIdentity_3 antitoneInProof_5 antitone_const).symm

theorem relIdentity_55 (A : N.toSubmoduleSystem.Sub ι) (hB : LimTendstoAtTopAntiData B) : r.N.rel (supIdentity r A) (supIdentity r B) = N.rel A B := by
  simp only [supIdentity]
  rw [r.rel antitone_const antitone_const, lengthInProof]
  simp only [iInf_const, depConditionEq]
  set S := ⨆ q : ℕ, N.rel A (B ⊔ N.subInProof_45 q ι)
  refine le_antisymm (iSup_le fun _ => N.toMeasuredSubmoduleSystem.relBound A le_sup_left) ?_
  have lim : Tendsto (fun q : ℕ => S + N.rel (B ⊔ N.subInProof_45 q ι) B) atTop (𝓝 S) := by
    simpa only [add_zero] using (show Tendsto (fun q : ℕ => N.rel (B ⊔ N.subInProof_45 q ι) B) atTop (𝓝 0) from hB.isOpenMemTarget).const_add S
  exact ge_of_tendsto' lim fun q => (N.relBound_2 A (B ⊔ N.subInProof_45 q ι) B).trans
    (add_le_add (le_iSup (fun q : ℕ => N.rel A (B ⊔ N.subInProof_45 q ι)) q) le_rfl)

theorem supIdentityIff_2 (hB : LimTendstoAtTopAntiData B) : supIdentity r A ≤ supIdentity r B ↔ A ≤ B :=
  ⟨fun hle => N.strict (by rw [← relIdentity_55 r A hB]; exact r.N.rel_eq_zero_of_le hle), supIdentityBound r⟩

theorem supIdentityIdentity_28 (hA : LimTendstoAtTopAntiData A) (hB : LimTendstoAtTopAntiData B) : supIdentity r (A ⊓ B) = supIdentity r A ⊓ supIdentity r B := by
  refine le_antisymm (le_inf (supIdentityBound r inf_le_left) (supIdentityBound r inf_le_right)) ?_
  have hT := (antitoneAntitoneConstGt A).degreeOfLeN (antitoneAntitoneConstGt B)
  rw [supIdentityEqLim r A, supIdentityEqLim r B, ← r.inf (antitoneAntitoneConstGt A) (antitoneAntitoneConstGt B)]
  refine r.limBound hT.anti antitone_const fun q => ?_
  simp only [depConditionEq]
  exact (hA.isOpenMemTarget.degreeOfLeN hB.isOpenMemTarget).mono (.of_forall fun _ => le_rfl) (.of_forall fun _ => le_sup_left)

theorem supIdentityIdentity_26 (t : Matrix κ ι R) (hC : LimTendstoAtTopAntiData C) : supIdentity r (C.comap t) = (supIdentity r C).comap t := by
  have hT := (antitoneAntitoneConstGt C).comapSubmodule t
  rw [supIdentityEqLim r C, ← r.comap t (antitoneAntitoneConstGt C)]
  refine le_antisymm (r.mono antitone_const hT.anti fun _ => monotoneSetoid t le_sup_left) ?_
  refine r.limBound hT.anti antitone_const fun q => ?_
  simp only [depConditionEq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC.isOpenMemTarget (fun _ => zero_le) fun q' => ?_
  dsimp only
  refine (N.toMeasuredSubmoduleSystem.relBound _ le_sup_left).trans ?_
  rw [← N.rel_map]
  exact N.toMeasuredSubmoduleSystem.relBound_3 (sup_le (comapSubmoduleLeB t _) le_sup_left) _

variable (h : N.lamInProof)
include h

theorem supIdentityIdentity_21 (t : Matrix κ ι R) (hA : A ∈ N.L ι) (hC : C ∈ N.L κ) :
    supIdentity r (A ⊓ C.comap t) = supIdentity r A ⊓ (supIdentity r C).comap t := by
  rw [supIdentityIdentity_28 r (tailsTendstoNatCastAtTopAtTop h hA) ((tailsTendstoNatCastAtTopAtTop h hC).comapSubmodule t), supIdentityIdentity_26 r t (tailsTendstoNatCastAtTopAtTop h hC)]

omit h in
theorem supClosedSupIdentity : SupClosed (supIdentity r '' (N.L ι : Set (N.toSubmoduleSystem.Sub ι))) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  exact ⟨A ⊔ B, (N.L ι).sup_mem hA hB, supIdentityIdentity_9 r A B⟩

theorem infClosedSupIdentity : InfClosed (supIdentity r '' (N.L ι : Set (N.toSubmoduleSystem.Sub ι))) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  exact ⟨A ⊓ B, (N.L ι).inf_mem hA hB, supIdentityIdentity_28 r (tailsTendstoNatCastAtTopAtTop h hA) (tailsTendstoNatCastAtTopAtTop h hB)⟩

def sublatticeSub_3 (ι : Type) [Fintype ι] : Sublattice (r.N.toSubmoduleSystem.Sub ι) :=
  ⟨supIdentity r '' (N.L ι : Set (N.toSubmoduleSystem.Sub ι)), supClosedSupIdentity r, infClosedSupIdentity r h⟩

theorem supIdentityMembership (hA : A ∈ N.L ι) : supIdentity r A ∈ sublatticeSub_3 r h ι := ⟨A, hA, rfl⟩

theorem surjectiveGtSublatticeSub : Function.Surjective
    fun A : N.L ι => (⟨_, supIdentityMembership r h A.2⟩ : sublatticeSub_3 r h ι) := by
  rintro ⟨_, A, hA, rfl⟩
  exact ⟨⟨A, hA⟩, rfl⟩

def sublatticeSub_6 (ι : Type) [Fintype ι] : N.L ι ≃o sublatticeSub_3 r h ι :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun A : N.L ι => (⟨_, supIdentityMembership r h A.2⟩ : sublatticeSub_3 r h ι))
    fun _ B => supIdentityIff_2 r (tailsTendstoNatCastAtTopAtTop h B.2)) (surjectiveGtSublatticeSub r h)

@[simp] theorem sublatticeSubEqSupIdentity_2 (A : N.L ι) : (sublatticeSub_6 r h ι A).1 = supIdentity r A.1 := rfl

def sublatticeSub_4 (s : ℝ) (ι : Type) [Fintype ι] : sublatticeSub_3 r h ι ≃o sublatticeSub_3 r h ι :=
  ((sublatticeSub_6 r h ι).symm.trans (N.shift s ι)).trans (sublatticeSub_6 r h ι)

theorem sublatticeSubIdentity (s : ℝ) (A : N.L ι) : sublatticeSub_4 r h s ι (sublatticeSub_6 r h ι A) =
    sublatticeSub_6 r h ι (N.shift s ι A) := by
  rw [sublatticeSub_4, OrderIso.trans_apply, OrderIso.trans_apply, OrderIso.symm_apply_apply]

theorem sublatticeSubEqSupIdentity (s : ℝ) {S : sublatticeSub_3 r h ι} (A : N.L ι) (e : S.1 = supIdentity r A.1) :
    (sublatticeSub_4 r h s ι S).1 = supIdentity r (N.shift s ι A).1 := by
  obtain rfl : S = sublatticeSub_6 r h ι A := Subtype.ext e
  rw [sublatticeSubIdentity, sublatticeSubEqSupIdentity_2]

theorem tMemSublatticeSub (S : ℕ → r.N.toSubmoduleSystem.Sub ι) (T : r.N.toSubmoduleSystem.Sub ι) (hS : ∀ n, S n ∈ sublatticeSub_3 r h ι)
    (lim : Tendsto (fun n => r.N.rel (S n) T + r.N.rel T (S n)) atTop (𝓝 0)) : T ∈ sublatticeSub_3 r h ι := by
  have hS' : ∀ n, ∃ A ∈ N.L ι, supIdentity r A = S n := hS
  choose a ha e using hS'
  have hrel : ∀ m n, N.rel (a m) (a n) ≤ r.N.rel (S m) T + r.N.rel T (S n) := fun m n => by
    rw [← relIdentity_55 r (a m) (tailsTendstoNatCastAtTopAtTop h (ha n)), e, e]
    exact r.N.relBound_2 _ _ _
  obtain ⟨b, hb⟩ := existsLimSig (N := N) (fun n => ⟨a n, ha n⟩) fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne')))
    refine ⟨k, fun m hm n hn => ?_⟩
    show N.rel (a m) (a n) + N.rel (a n) (a m) < ε
    calc _ ≤ (r.N.rel (S m) T + r.N.rel T (S n)) + (r.N.rel (S n) T + r.N.rel T (S m)) :=
          add_le_add (hrel m n) (hrel n m)
      _ = (r.N.rel (S m) T + r.N.rel T (S m)) + (r.N.rel (S n) T + r.N.rel T (S n)) := by ring
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (hk m hm) (hk n hn)
      _ = ε := ENNReal.add_halves ε
  have hb' : Tendsto (fun n => r.N.rel (S n) (supIdentity r b.1) + r.N.rel (supIdentity r b.1) (S n)) atTop (𝓝 0) :=
    hb.congr fun n => by rw [← e n, relIdentity_55 r _ (tailsTendstoNatCastAtTopAtTop h b.2),
        relIdentity_55 r _ (tailsTendstoNatCastAtTopAtTop h (ha n))]
  have hsum := lim.add hb'
  rw [add_zero] at hsum
  have z1Impl : r.N.rel T (supIdentity r b.1) = 0 := le_antisymm (ge_of_tendsto' hsum fun n =>
    (r.N.relBound_2 T (S n) _).trans (add_le_add le_add_self le_self_add)) zero_le
  have z2Impl : r.N.rel (supIdentity r b.1) T = 0 := le_antisymm (ge_of_tendsto' hsum fun n =>
    (r.N.relBound_2 _ (S n) T).trans ((add_le_add le_add_self le_self_add).trans_eq (add_comm _ _))) zero_le
  exact ⟨b.1, b.2, le_antisymm (r.N.strict z2Impl) (r.N.strict z1Impl)⟩

def norm : LatticeSystem.{u} R where
  toCompleteMeasuredSubmoduleSystem := r.N
  o := supIdentity r N.o
  L ι _ := sublatticeSub_3 r h ι
  pow_mem ι _ := ⟨_, N.pow_mem ι, supIdentityIdentity_6 r N.o⟩
  fin := by
    rintro ι _ _ ⟨A, hA, rfl⟩
    rw [← supIdentityIdentity_6, relIdentity_55 r _ (tailsTendstoNatCastAtTopAtTop h hA), relIdentity_55 r _ (tailsTendstoNatCastAtTopAtTop h (N.pow_mem ι))]
    exact N.fin A hA
  inf_comap_mem t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.inf_comap_mem t A hA B hB, supIdentityIdentity_21 r h t hA hB⟩
  map_sup_mem t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.map_sup_mem t A hA B hB, by rw [supIdentityIdentity_9, supIdentityIdentity_24]⟩
  map_mem' t s htsImpl := by
    constructor <;> rintro _ ⟨A, hA, rfl⟩
    exacts [⟨_, (N.map_mem' t s htsImpl).1 A hA, supIdentityIdentity_24 r t A⟩,
      ⟨_, (N.map_mem' t s htsImpl).2 A hA, supIdentityIdentity_26 r s (tailsTendstoNatCastAtTopAtTop h hA)⟩]
  directSum_mem := by
    rintro ι κ _ _ _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.directSum_mem A hA B hB, supIdentityIdentity_15 r A B⟩
  closed := tMemSublatticeSub r h
  shift s ι _ := sublatticeSub_4 r h s ι
  shift_add s t ι _ S := by
    obtain ⟨A, rfl⟩ := (sublatticeSub_6 r h ι).surjective S
    rw [sublatticeSubIdentity, sublatticeSubIdentity, sublatticeSubIdentity, N.shift_add]
  rel_shift_shift s ι _ S T := by
    obtain ⟨A, rfl⟩ := (sublatticeSub_6 r h ι).surjective S
    obtain ⟨B, rfl⟩ := (sublatticeSub_6 r h ι).surjective T
    simp only [sublatticeSubIdentity, sublatticeSubEqSupIdentity_2]
    rw [relIdentity_55 r _ (tailsTendstoNatCastAtTopAtTop h B.2), relIdentity_55 r _ (tailsTendstoNatCastAtTopAtTop h (N.shift s ι B).2), N.rel_shift_shift]
  pow_le_shift_and_rel_eq s ι _ hs := by
    rw [sublatticeSubEqSupIdentity r h s ⟨_, N.pow_mem ι⟩ (supIdentityIdentity_6 r N.o).symm, ← supIdentityIdentity_6,
        relIdentity_55 r _ (tailsTendstoNatCastAtTopAtTop h (N.pow_mem ι))]
    exact ⟨supIdentityBound r (N.pow_le_shift_and_rel_eq s ι hs).1, (N.pow_le_shift_and_rel_eq s ι hs).2⟩
  shift_map_sup s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (sublatticeSub_6 r h ι).surjective S
    obtain ⟨B, rfl⟩ := (sublatticeSub_6 r h κ).surjective T
    rw [sublatticeSubEqSupIdentity r h s ⟨_, N.map_sup_mem t A.1 A.2 B.1 B.2⟩
        (by dsimp only; rw [supIdentityIdentity_9, supIdentityIdentity_24]; rfl), N.shift_map_sup,
      supIdentityIdentity_9, supIdentityIdentity_24, sublatticeSubIdentity, sublatticeSubIdentity, sublatticeSubEqSupIdentity_2, sublatticeSubEqSupIdentity_2]
  shift_inf_comap s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (sublatticeSub_6 r h ι).surjective S
    obtain ⟨B, rfl⟩ := (sublatticeSub_6 r h κ).surjective T
    rw [sublatticeSubEqSupIdentity r h s ⟨_, N.inf_comap_mem t A.1 A.2 B.1 B.2⟩ (supIdentityIdentity_21 r h t A.2 B.2).symm,
        N.shift_inf_comap,
      supIdentityIdentity_21 r h t (N.shift s ι A).2 (N.shift s κ B).2, sublatticeSubIdentity, sublatticeSubIdentity, sublatticeSubEqSupIdentity_2, sublatticeSubEqSupIdentity_2]
  shift_map_and_comap s ι κ _ _ _ t t' httImpl S := by
    obtain ⟨A, rfl⟩ := (sublatticeSub_6 r h ι).surjective S
    rw [sublatticeSubEqSupIdentity r h s ⟨_, (N.map_mem' t t' httImpl).1 A.1 A.2⟩ (supIdentityIdentity_24 r t A.1).symm,
      sublatticeSubEqSupIdentity r h s ⟨_, (N.map_mem' t t' httImpl).2 A.1 A.2⟩ (supIdentityIdentity_26 r t' (tailsTendstoNatCastAtTopAtTop h A.2)).symm,
      (N.shift_map_and_comap s t t' httImpl A).1, (N.shift_map_and_comap s t t' httImpl A).2, supIdentityIdentity_24,
      supIdentityIdentity_26 r t' (tailsTendstoNatCastAtTopAtTop h (N.shift s ι A).2), sublatticeSubIdentity, sublatticeSubEqSupIdentity_2]
    exact ⟨rfl, rfl⟩
  shift_directSum s ι κ _ _ S T := by
    obtain ⟨A, rfl⟩ := (sublatticeSub_6 r h ι).surjective S
    obtain ⟨B, rfl⟩ := (sublatticeSub_6 r h κ).surjective T
    rw [sublatticeSubEqSupIdentity r h s ⟨_, N.directSum_mem A.1 A.2 B.1 B.2⟩ (supIdentityIdentity_15 r A.1 B.1).symm,
        N.shift_directSum, supIdentityIdentity_15,
      sublatticeSubIdentity, sublatticeSubIdentity, sublatticeSubEqSupIdentity_2, sublatticeSubEqSupIdentity_2]

def topEqAlg : N.subsemiringDep (norm r h) where
  e ι _ := sublatticeSub_6 r h ι
  rel _ _ _ B := relIdentity_55 r _ (tailsTendstoNatCastAtTopAtTop h B.2)
  o _ _ := Subtype.ext (supIdentityIdentity_6 r N.o)
  shift s _ _ A := (sublatticeSubIdentity r h s A).symm
  map t A _ _ := supIdentityIdentity_24 r t A.1
  comapSubmodule_2 t A B := supIdentityIdentity_21 r h t A.2 B.2
  directSumSubmodules A B := supIdentityIdentity_15 r A.1 B.1

end ArithmeticProofFramework.DepCondition
