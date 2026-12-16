module

public import P.Framework.SubmoduleSystems.MeasuredSystems.DirectedPartialSups
public import P.Framework.SubmoduleSystems.MeasuredSystems.Ultralimit

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework.LatticeInfCommTheory
open RealValuedLattice
universe u

variable {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CompleteRankLattice (L i)]

def CondSuccCondition (a b : ∀ i, L i) : Prop := Tendsto (fun i => rankDistance (a i) (b i)) 𝒰 (𝓝 0)

variable {𝒰 L}

theorem CondSuccCondition.lamInProof_2 {a b : ∀ i, L i} {f : I → ℝ} (hf : Tendsto f 𝒰 (𝓝 0))
    (h : ∀ i, rankDistance (a i) (b i) ≤ f i) :
    CondSuccCondition 𝒰 L a b :=
  squeeze_zero (fun _ => valueNonneg_8 _ _) h hf

theorem CondSuccCondition.tendstoConstNhdsCongr {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) :
    CondSuccCondition 𝒰 L a b :=
  tendsto_const_nhds.congr' (h.mono fun _ hi => by simp only [hi, valueEqZero_30])

theorem CondSuccCondition.symm {a b : ∀ i, L i} (h : CondSuccCondition 𝒰 L a b) : CondSuccCondition 𝒰 L b a :=
  Tendsto.congr (fun _ => supCommInfCommEq _ _) h

theorem CondSuccCondition.trans {a b c : ∀ i, L i} (h : CondSuccCondition 𝒰 L a b) (h' : CondSuccCondition 𝒰 L b c) : CondSuccCondition 𝒰 L a c :=
  CondSuccCondition.lamInProof_2 (by simpa using Tendsto.add h h') fun i => relBound_4 (a i) (b i) (c i)

theorem CondSuccCondition.submoduleEqTop {a a' b b' : ∀ i, L i} (h : CondSuccCondition 𝒰 L a a') (h' : CondSuccCondition 𝒰 L b b') :
    CondSuccCondition 𝒰 L (a ⊔ b) (a' ⊔ b') :=
  CondSuccCondition.lamInProof_2 (by simpa using Tendsto.add h h') fun i =>
    (relBound_4 (a i ⊔ b i) (a' i ⊔ b i) (a' i ⊔ b' i)).trans (add_le_add (relIdentityAddLeAddLe_2 ..)
      (by rw [sup_comm (a' i), sup_comm (a' i)]; exact relIdentityAddLeAddLe_2 ..))

theorem CondSuccCondition.degreeOfLeN {a a' b b' : ∀ i, L i} (h : CondSuccCondition 𝒰 L a a') (h' : CondSuccCondition 𝒰 L b b') :
    CondSuccCondition 𝒰 L (a ⊓ b) (a' ⊓ b') :=
  CondSuccCondition.lamInProof_2 (by simpa using Tendsto.add h h') fun i =>
    (relBound_4 (a i ⊓ b i) (a' i ⊓ b i) (a' i ⊓ b' i)).trans (add_le_add (relIdentityAddLeAddLe ..)
      (by rw [inf_comm (a' i), inf_comm (a' i)]; exact relIdentityAddLeAddLe ..))

variable (𝒰 L)

def setoidInProof_17 : Setoid (∀ i, L i) :=
  ⟨CondSuccCondition 𝒰 L, fun _ => .tendstoConstNhdsCongr (.of_forall fun _ => rfl), .symm, .trans⟩

def QuotientSetoidCarrier : Type u := Quotient (setoidInProof_17 𝒰 L)

variable {L}

def QuotientSetoidCarrier.mk (a : ∀ i, L i) : QuotientSetoidCarrier 𝒰 L := Quotient.mk (setoidInProof_17 𝒰 L) a

variable {𝒰}

theorem QuotientSetoidCarrier.surjectiveInProof_10 : Function.Surjective (QuotientSetoidCarrier.mk 𝒰 (L := L)) := Quotient.mk_surjective

theorem QuotientSetoidCarrier.finsuppEqS {a b : ∀ i, L i} : QuotientSetoidCarrier.mk 𝒰 a = QuotientSetoidCarrier.mk 𝒰 b ↔ CondSuccCondition 𝒰 L a b := Quotient.eq

instance : Max (QuotientSetoidCarrier 𝒰 L) := ⟨Quotient.map₂ (· ⊔ ·) fun _ _ h _ _ h' => CondSuccCondition.submoduleEqTop h h'⟩
instance : Min (QuotientSetoidCarrier 𝒰 L) := ⟨Quotient.map₂ (· ⊓ ·) fun _ _ h _ _ h' => CondSuccCondition.degreeOfLeN h h'⟩

theorem QuotientSetoidCarrier.strictEq (a b : ∀ i, L i) : QuotientSetoidCarrier.mk 𝒰 (a ⊔ b) = QuotientSetoidCarrier.mk 𝒰 a ⊔ QuotientSetoidCarrier.mk 𝒰 b := rfl
theorem QuotientSetoidCarrier.strictEq_2 (a b : ∀ i, L i) : QuotientSetoidCarrier.mk 𝒰 (a ⊓ b) = QuotientSetoidCarrier.mk 𝒰 a ⊓ QuotientSetoidCarrier.mk 𝒰 b := rfl

instance : Lattice (QuotientSetoidCarrier 𝒰 L) :=
  Lattice.mk'
    (QuotientSetoidCarrier.surjectiveInProof_10.forall₂.2 fun a b => congrArg (QuotientSetoidCarrier.mk 𝒰) (sup_comm a b))
    (QuotientSetoidCarrier.surjectiveInProof_10.forall₃.2 fun a b c => congrArg (QuotientSetoidCarrier.mk 𝒰) (sup_assoc a b c))
    (QuotientSetoidCarrier.surjectiveInProof_10.forall₂.2 fun a b => congrArg (QuotientSetoidCarrier.mk 𝒰) (inf_comm a b))
    (QuotientSetoidCarrier.surjectiveInProof_10.forall₃.2 fun a b c => congrArg (QuotientSetoidCarrier.mk 𝒰) (inf_assoc a b c))
    (QuotientSetoidCarrier.surjectiveInProof_10.forall₂.2 fun _ _ => congrArg (QuotientSetoidCarrier.mk 𝒰) sup_inf_self)
    (QuotientSetoidCarrier.surjectiveInProof_10.forall₂.2 fun _ _ => congrArg (QuotientSetoidCarrier.mk 𝒰) inf_sup_self)

variable (𝒰 L) in
def QuotientSetoidCarrier.idealInclusion : LatticeHom (∀ i, L i) (QuotientSetoidCarrier 𝒰 L) := ⟨⟨QuotientSetoidCarrier.mk 𝒰, QuotientSetoidCarrier.strictEq⟩, QuotientSetoidCarrier.strictEq_2⟩

theorem QuotientSetoidCarrier.monotoneInProof_43 : Monotone (QuotientSetoidCarrier.mk 𝒰 (L := L)) := fun _ _ h =>
  sup_eq_right.1 (congrArg (QuotientSetoidCarrier.mk 𝒰) (sup_eq_right.2 h))

theorem QuotientSetoidCarrier.supEqRightMonoLe {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i ≤ b i) :
    QuotientSetoidCarrier.mk 𝒰 a ≤ QuotientSetoidCarrier.mk 𝒰 b :=
  inf_eq_left.1 <| QuotientSetoidCarrier.finsuppEqS.2 (.tendstoConstNhdsCongr (h.mono fun _ => inf_eq_left.2))

instance : BoundedOrder (QuotientSetoidCarrier 𝒰 L) where
  top := QuotientSetoidCarrier.mk 𝒰 ⊤
  le_top := QuotientSetoidCarrier.surjectiveInProof_10.forall.2 fun _ => QuotientSetoidCarrier.monotoneInProof_43 le_top
  bot := QuotientSetoidCarrier.mk 𝒰 ⊥
  bot_le := QuotientSetoidCarrier.surjectiveInProof_10.forall.2 fun _ => QuotientSetoidCarrier.monotoneInProof_43 bot_le

theorem filterLeAdd_3 {a : ℕ → ∀ i, L i} (ha : Monotone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, w n ≤ M) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), a n i ≤ b i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), val (b i) ≤ M + 1 / (k + 1) := by
  obtain ⟨m, hm1, hm2Impl⟩ := existsFilter_3 𝒰 (fun n i => val (a n i) ≤ M + 1 / (n + 1))
    fun n => ((hw n).eventually (gt_mem_nhds (lt_add_of_le_of_pos (hM n)
      Nat.one_div_pos_of_nat))).mono fun _ h => h.le
  refine ⟨fun i => ⨆ j : {n : ℕ // (n : ℕ∞) < m i}, a j i, fun n => ?_, fun k => ?_⟩
  · filter_upwards [hm1 (n + 1)] with i hi using
      le_iSup_of_le ⟨n, (Nat.cast_lt.2 n.lt_succ_self).trans_le hi⟩ le_rfl
  refine (hm1 (k + 1)).mono fun i hi => ?_
  have hk : (k : ℕ∞) < m i := (Nat.cast_lt.2 k.lt_succ_self).trans_le hi
  have : Nonempty {n : ℕ // (n : ℕ∞) < m i} := ⟨⟨k, hk⟩⟩
  refine (CompleteRankLattice.isLUBGt ?_).2 ?_
  · exact Monotone.directed_le fun _ _ h => ha h i
  rintro _ ⟨⟨n, hn⟩, rfl⟩
  rcases le_total k n with h | h
  · exact (hm2Impl i n hn).trans ((add_le_add_iff_left M).2 (Nat.one_div_le_one_div h))
  · exact (strictMonotoneLe (ha h i)).trans (hm2Impl i k hk)

theorem filterBound {a : ℕ → ∀ i, L i} (ha : Antitone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, M ≤ w n) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), b i ≤ a n i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), M - 1 / (k + 1) ≤ val (b i) := by
  obtain ⟨m, hm1, hm2Impl⟩ := existsFilter_3 𝒰 (fun n i => M - 1 / (n + 1) ≤ val (a n i))
    fun n => ((hw n).eventually (lt_mem_nhds ((sub_lt_self M
      Nat.one_div_pos_of_nat).trans_le (hM n)))).mono fun _ h => h.le
  refine ⟨fun i => ⨅ j : {n : ℕ // (n : ℕ∞) < m i}, a j i, fun n => ?_, fun k => ?_⟩
  · filter_upwards [hm1 (n + 1)] with i hi using
      iInf_le_of_le ⟨n, (Nat.cast_lt.2 n.lt_succ_self).trans_le hi⟩ le_rfl
  refine (hm1 (k + 1)).mono fun i hi => ?_
  have hk : (k : ℕ∞) < m i := (Nat.cast_lt.2 k.lt_succ_self).trans_le hi
  have : Nonempty {n : ℕ // (n : ℕ∞) < m i} := ⟨⟨k, hk⟩⟩
  refine (CompleteRankLattice.isGLBGt ?_).2 ?_
  · exact Antitone.directed_ge fun _ _ h => ha h i
  rintro _ ⟨⟨n, hn⟩, rfl⟩
  rcases le_total k n with h | h
  · exact (sub_le_sub_left (Nat.one_div_le_one_div h) M).trans (hm2Impl i n hn)
  · exact (hm2Impl i k hk).trans (strictMonotoneLe (ha h i))

theorem QuotientSetoidCarrier.monotoneIdentity_4 {A : ℕ → QuotientSetoidCarrier 𝒰 L} (hA : Monotone A) :
    ∃ a : ℕ → ∀ i, L i, Monotone a ∧ ∀ n, QuotientSetoidCarrier.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => QuotientSetoidCarrier.surjectiveInProof_10 (A n)
  refine ⟨fun n => Nat.rec (r 0) (fun k x => x ⊔ r (k + 1)) n,
    monotone_nat_of_le_succ fun n => le_sup_left, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih => exact (congrArg₂ (· ⊔ ·) ih (hr _)).trans (sup_eq_right.2 (hA n.le_succ))

theorem QuotientSetoidCarrier.antitoneIdentity {A : ℕ → QuotientSetoidCarrier 𝒰 L} (hA : Antitone A) :
    ∃ a : ℕ → ∀ i, L i, Antitone a ∧ ∀ n, QuotientSetoidCarrier.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => QuotientSetoidCarrier.surjectiveInProof_10 (A n)
  refine ⟨fun n => Nat.rec (r 0) (fun k x => x ⊓ r (k + 1)) n,
    antitone_nat_of_succ_le fun n => inf_le_left, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih => exact (congrArg₂ (· ⊓ ·) ih (hr _)).trans (inf_eq_right.2 (hA n.le_succ))

variable {C : ℝ} (hC : ∀ᶠ i in (𝒰 : Filter I), totalRank (L i) ≤ C)
include hC

theorem tendstoGt_25 (a : ∀ i, L i) :
    Tendsto (fun i => val (a i)) 𝒰 (𝓝 (ultralimit 𝒰 fun i => val (a i))) :=
  tendstoTendstoGt 𝒰 (hC.mono fun _ hi =>
    (abs_of_nonneg (CompleteRankLattice.padicValRatNonneg _)).trans_le ((CompleteRankLattice.leTopOrdNonnegLe _).trans hi))

theorem CondSuccCondition.subEqZeroAbsNonposIffGt {a b : ∀ i, L i} (h : CondSuccCondition 𝒰 L a b) :
    (ultralimit 𝒰 fun i => val (a i)) = ultralimit 𝒰 fun i => val (b i) := by
  refine (ArithmeticProofFramework.subEqZeroAbsNonposIffGt ?_).symm
  simpa using (tendstoGt_25 hC a).sub (squeeze_zero_norm (fun i => subBound _ _) h)

def QuotientSetoidCarrier.val : QuotientSetoidCarrier 𝒰 L → ℝ :=
  Quotient.lift (fun a => ultralimit 𝒰 fun i => ArithmeticProofFramework.val (a i)) fun _ _ h => CondSuccCondition.subEqZeroAbsNonposIffGt hC h

theorem QuotientSetoidCarrier.tendstoGtAtTop_8 (a : ∀ i, L i) :
    Tendsto (fun i => ArithmeticProofFramework.val (a i)) 𝒰 (𝓝 (QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 a))) :=
  tendstoGt_25 hC a

theorem QuotientSetoidCarrier.cNePow (A B : QuotientSetoidCarrier 𝒰 L) :
    QuotientSetoidCarrier.val hC (A ⊔ B) + QuotientSetoidCarrier.val hC (A ⊓ B) = QuotientSetoidCarrier.val hC A + QuotientSetoidCarrier.val hC B := by
  induction A, B using Quotient.inductionOn₂ with | _ a b
  exact tendsto_nhds_unique (((QuotientSetoidCarrier.tendstoGtAtTop_8 hC (a ⊔ b)).add (QuotientSetoidCarrier.tendstoGtAtTop_8 hC (a ⊓ b))).congr
    fun i => RealValuedLattice.val_sup_add_val_inf (a i) (b i)) ((QuotientSetoidCarrier.tendstoGtAtTop_8 hC a).add (QuotientSetoidCarrier.tendstoGtAtTop_8 hC b))

theorem QuotientSetoidCarrier.strict : StrictMono (QuotientSetoidCarrier.val hC) := by
  intro A B hAB
  obtain ⟨a, rfl⟩ := QuotientSetoidCarrier.surjectiveInProof_10 A
  obtain ⟨b, rfl⟩ := QuotientSetoidCarrier.surjectiveInProof_10 B
  have e := (inf_eq_left.2 hAB.le).symm
  rw [e] at hAB ⊢
  have hd := ((QuotientSetoidCarrier.tendstoGtAtTop_8 hC b).sub (QuotientSetoidCarrier.tendstoGtAtTop_8 hC (a ⊓ b))).congr fun i =>
    (subIdentity_3 (inf_le_right : a i ⊓ b i ≤ b i)).symm
  exact (sub_nonneg.1 (ge_of_tendsto' hd fun i => valueNonneg_8 _ _)).lt_of_ne fun h =>
    hAB.ne (QuotientSetoidCarrier.finsuppEqS.2 (by rwa [h, sub_self] at hd))

theorem QuotientSetoidCarrier.up (A : ℕ → QuotientSetoidCarrier 𝒰 L) (hA : Monotone A)
    (hb : BddAbove (Set.range fun n => QuotientSetoidCarrier.val hC (A n))) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => QuotientSetoidCarrier.val hC (A n)) atTop (𝓝 (QuotientSetoidCarrier.val hC B)) := by
  obtain ⟨a, ha, haAImpl⟩ := QuotientSetoidCarrier.monotoneIdentity_4 hA
  obtain ⟨b, hab, hbMImpl⟩ := filterLeAdd_3 (w := fun n => QuotientSetoidCarrier.val hC (A n)) ha
    (fun n => by simpa only [haAImpl n] using QuotientSetoidCarrier.tendstoGtAtTop_8 hC (a n)) (le_ciSup hb)
  have hle : ∀ n, A n ≤ QuotientSetoidCarrier.mk 𝒰 b := fun n => haAImpl n ▸ QuotientSetoidCarrier.supEqRightMonoLe (hab n)
  refine ⟨QuotientSetoidCarrier.mk 𝒰 b, hle, ?_⟩
  rw [le_antisymm (sub_nonpos.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun k =>
      sub_le_iff_le_add'.2 (le_of_tendsto (QuotientSetoidCarrier.tendstoGtAtTop_8 hC b) (hbMImpl k))))
      (ciSup_le fun n => (QuotientSetoidCarrier.strict hC).monotone (hle n))]
  exact tendsto_atTop_ciSup ((QuotientSetoidCarrier.strict hC).monotone.comp hA) hb

theorem QuotientSetoidCarrier.transitionMapImpl (A : ℕ → QuotientSetoidCarrier 𝒰 L) (hA : Antitone A)
    (hb : BddBelow (Set.range fun n => QuotientSetoidCarrier.val hC (A n))) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => QuotientSetoidCarrier.val hC (A n)) atTop (𝓝 (QuotientSetoidCarrier.val hC B)) := by
  obtain ⟨a, ha, haAImpl⟩ := QuotientSetoidCarrier.antitoneIdentity hA
  obtain ⟨b, hab, hbMImpl⟩ := filterBound (w := fun n => QuotientSetoidCarrier.val hC (A n)) ha
    (fun n => by simpa only [haAImpl n] using QuotientSetoidCarrier.tendstoGtAtTop_8 hC (a n)) (ciInf_le hb)
  have hle : ∀ n, QuotientSetoidCarrier.mk 𝒰 b ≤ A n := fun n => haAImpl n ▸ QuotientSetoidCarrier.supEqRightMonoLe (hab n)
  refine ⟨QuotientSetoidCarrier.mk 𝒰 b, hle, ?_⟩
  rw [le_antisymm (le_ciInf fun n => (QuotientSetoidCarrier.strict hC).monotone (hle n))
      (sub_nonpos.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun k =>
        sub_le_comm.1 (ge_of_tendsto (QuotientSetoidCarrier.tendstoGtAtTop_8 hC b) (hbMImpl k))))]
  exact tendsto_atTop_ciInf ((QuotientSetoidCarrier.strict hC).monotone.comp_antitone hA) hb

@[reducible] def QuotientSetoidCarrier.subInProof_125 : RealValuedLattice (QuotientSetoidCarrier 𝒰 L) where
  val := QuotientSetoidCarrier.val hC
  val_sup_add_val_inf := QuotientSetoidCarrier.cNePow hC
  strict := QuotientSetoidCarrier.strict hC
  up := QuotientSetoidCarrier.up hC
  down := QuotientSetoidCarrier.transitionMapImpl hC

theorem QuotientSetoidCarrier.valInProof_2 : QuotientSetoidCarrier.val hC ⊥ = 0 :=
  tendsto_nhds_unique (QuotientSetoidCarrier.tendstoGtAtTop_8 hC ⊥)
    (tendsto_const_nhds.congr fun i => (CompleteRankLattice.val_bot (L := L i)).symm)

@[reducible] def QuotientSetoidCarrier.strictInProof : CompleteRankLattice (QuotientSetoidCarrier 𝒰 L) := @CompleteRankLattice.sSupSInf _ _ _ (QuotientSetoidCarrier.subInProof_125 hC) (QuotientSetoidCarrier.valInProof_2 hC)

end ArithmeticProofFramework.LatticeInfCommTheory
