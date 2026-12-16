module
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.ComapSubmodule2

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.DepCondition
open SubmoduleSystem SubmoduleSystem.Sub
variable {N : LatticeSystem.{0} ℤ} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem relBound_85 {M : MeasuredSubmoduleSystem.{0} ℤ} (X Y Z : M.toSubmoduleSystem.Sub ι) : M.rel X (Y ⊔ Z) ≤ M.rel X Y := by
  simpa [M.rel_eq_zero_of_le (le_sup_left : Y ≤ Y ⊔ Z)] using M.relBound_2 X Y (Y ⊔ Z)

variable (N ι) in
structure AntiAntitoneAntitoneConstData where
  a : ℕ → N.L ι
  anti : Antitone a
  ge : ∀ q : ℕ, shiftInProof N q ι ≤ a q

namespace AntiAntitoneAntitoneConstData
variable (A B : AntiAntitoneAntitoneConstData N ι) (C : AntiAntitoneAntitoneConstData N κ)

theorem antiTransLeGt : SubAntiAntitoneTowData (algebraMapIdentity N) fun q => (A.a q).1 :=
  ⟨fun _ _ h => A.anti h, fun q => (depConditionEq q).le.trans (A.ge q)⟩

def antiSupLeSup (a : ℕ → N.L ι) (h : Antitone a) : AntiAntitoneAntitoneConstData N ι where
  a q := a q ⊔ shiftInProof N q ι
  anti _ _ hq := sup_le_sup (h hq) (antitoneGt (Nat.cast_le.2 hq))
  ge _ := le_sup_right

def numberFieldEqOne : AntiAntitoneAntitoneConstData N ι := ⟨fun q => shiftInProof N q ι, fun _ _ hq => antitoneGt (Nat.cast_le.2 hq), fun _ => le_rfl⟩

def supLeSupRightAnti (D : N.L ι) : AntiAntitoneAntitoneConstData N ι :=
  ⟨fun q => A.a q ⊔ D, fun _ _ hq => sup_le_sup_right (A.anti hq) D, fun q => (A.ge q).trans le_sup_left⟩

def memAnti {s : ℕ → N.toSubmoduleSystem.Sub ι} (hs : SubAntiAntitoneTowData (algebraMapIdentity N) s) (mem : ∀ q, s q ∈ N.L ι) : AntiAntitoneAntitoneConstData N ι :=
  ⟨fun q => ⟨s q, mem q⟩, hs.anti, fun q => Subtype.coe_le_coe.1 ((depConditionEq q).ge.trans (hs.ge q))⟩

theorem supLeSupAntiGt (t : Matrix κ ι ℤ) : SubAntiAntitoneTowData (algebraMapIdentity N) fun q => (A.a q).1.map t ⊔ (C.a q).1 :=
  ⟨fun _ _ h => sup_le_sup (monoIdentity t (A.antiTransLeGt.anti h)) (C.antiTransLeGt.anti h), fun q => le_sup_of_le_right (C.antiTransLeGt.ge q)⟩

def memAntiMatrix (t : Matrix κ ι ℤ) : AntiAntitoneAntitoneConstData N κ :=
  memAnti (A.supLeSupAntiGt C t) fun q => N.map_sup_mem t _ (A.a q).2 _ (C.a q).2

def elimFromRows (t : Matrix κ ι ℤ) : AntiAntitoneAntitoneConstData N ι :=
  memAnti (A.antiTransLeGt.degreeOfLeN (C.antiTransLeGt.comapSubmodule t)) fun q => N.inf_comap_mem t _ (A.a q).2 _ (C.a q).2

variable (r : InlCondition N.toMeasuredSubmoduleSystem (algebraMapIdentity N))

def mvPolynomialIffHyperfilter : r.N.toSubmoduleSystem.Sub ι := r.lim fun q => (A.a q).1

theorem limIdentity_13 (a : ℕ → N.L ι) (h : Antitone a) : (antiSupLeSup a h).mvPolynomialIffHyperfilter r = r.lim fun q => (a q).1 := by
  have e := InlCondition.limIdentity_3 antitoneInProof_5 r (A := fun q => (a q).1) fun _ _ hq => h hq
  simp only [depConditionEq] at e
  exact e

theorem botIdentity_35 : (numberFieldEqOne : AntiAntitoneAntitoneConstData N ι).mvPolynomialIffHyperfilter r = ⊥ := by
  have e := InlCondition.limIdentity_3 antitoneInProof_5 r (A := fun _ => (⊥ : N.toSubmoduleSystem.Sub ι)) antitone_const
  simp only [bot_sup_eq, depConditionEq, r.bot] at e
  exact e

theorem supIdentityIdentity_16 (D : N.L ι) : (A.supLeSupRightAnti D).mvPolynomialIffHyperfilter r = A.mvPolynomialIffHyperfilter r ⊔ supIdentity r D.1 :=
  r.sup A.antiTransLeGt.anti antitone_const

theorem antiSupEq (t : Matrix κ ι ℤ) : (A.memAntiMatrix C t).mvPolynomialIffHyperfilter r = (A.mvPolynomialIffHyperfilter r).map t ⊔ C.mvPolynomialIffHyperfilter r :=
  (r.sup (fun _ _ h => monoIdentity t (A.antiTransLeGt.anti h)) C.antiTransLeGt.anti).trans
    (congrArg (· ⊔ C.mvPolynomialIffHyperfilter r) (r.map t A.antiTransLeGt.anti))

theorem comapSubmoduleIdentity_82 (t : Matrix κ ι ℤ) : (A.elimFromRows C t).mvPolynomialIffHyperfilter r = A.mvPolynomialIffHyperfilter r ⊓ (C.mvPolynomialIffHyperfilter r).comap t :=
  (r.inf A.antiTransLeGt (C.antiTransLeGt.comapSubmodule t)).trans (congrArg (A.mvPolynomialIffHyperfilter r ⊓ ·) (r.comap t C.antiTransLeGt))

theorem antitoneGtShift (s : ℝ) : Antitone fun q => N.shift s ι (A.a q) := (N.shift s ι).monotone.comp_antitone A.anti

def subInProof_167 (s : ℝ) : r.N.toSubmoduleSystem.Sub ι := r.lim fun q => (N.shift s ι (A.a q)).1

variable {A B} in
theorem limBoundAntiLe (s : ℝ) (h : A.mvPolynomialIffHyperfilter r ≤ B.mvPolynomialIffHyperfilter r) : A.subInProof_167 r s ≤ B.subInProof_167 r s := by
  refine r.limBound (A.antitoneGtShift s) (B.antitoneGtShift s) fun q => ?_
  have t := r.tendstoGtRel_5 A.antiTransLeGt.anti B.antiTransLeGt.anti h q
  rw [B.antiTransLeGt.limIdentity_3 q] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => bot_le) fun _ => ?_
  exact (relBound_85 _ _ _).trans (N.rel_shift_shift s ι _ _).le

theorem primeLeIcc (D : N.L ι) : ∃ b ∈ N.L ι, supIdentity r b = A.mvPolynomialIffHyperfilter r ⊔ supIdentity r D.1 := by
  have anti := (A.supLeSupRightAnti D).antiTransLeGt.anti
  obtain ⟨b, hb, le, lim⟩ :=
    valuationSubringEqS (fun n => ((A.supLeSupRightAnti D).a n).2) anti D fun _ => Subtype.coe_le_coe.2 le_sup_right
  refine ⟨b, hb, (le_antisymm (r.mono antitone_const anti le)
    (r.limBound anti antitone_const fun q => ?_)).trans (A.supIdentityIdentity_16 r D)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => bot_le)
    fun _ => relBound_85 _ _ _

theorem relIdentity_79 : r.N.rel (A.mvPolynomialIffHyperfilter r) (B.mvPolynomialIffHyperfilter r) = ⨆ φ : ℕ, r.N.rel (A.mvPolynomialIffHyperfilter r) (B.mvPolynomialIffHyperfilter r ⊔ supIdentity r (N.subInProof_45 φ ι)) := by
  refine le_antisymm ((r.rel A.antiTransLeGt.anti B.antiTransLeGt.anti).trans_le (iSup_le fun q => le_iSup_of_le q ?_))
    (iSup_le fun _ => relBound_85 _ _ _)
  have hB : Antitone fun q' => (B.a q').1 ⊔ N.subInProof_45 q ι := fun _ _ h => sup_le_sup_right (B.antiTransLeGt.anti h) _
  have e : B.mvPolynomialIffHyperfilter r ⊔ supIdentity r (N.subInProof_45 q ι) = r.lim fun q' => (B.a q').1 ⊔ N.subInProof_45 q ι :=
    (r.sup B.antiTransLeGt.anti antitone_const).symm
  rw [e]
  refine le_of_le_of_eq (le_iSup_of_le q (le_of_eq ?_)) (r.rel A.antiTransLeGt.anti hB).symm
  beta_reduce
  rw [depConditionEq, sup_assoc, sup_idem]
end AntiAntitoneAntitoneConstData

variable (r : InlCondition N.toMeasuredSubmoduleSystem (algebraMapIdentity N))

theorem supClosedGt : SupClosed (Set.range fun A : AntiAntitoneAntitoneConstData N ι => A.mvPolynomialIffHyperfilter r) := by
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨AntiAntitoneAntitoneConstData.antiSupLeSup (fun q => A.a q ⊔ B.a q) fun _ _ h => sup_le_sup (A.anti h) (B.anti h),
    (AntiAntitoneAntitoneConstData.limIdentity_13 r _ _).trans (r.sup A.antiTransLeGt.anti B.antiTransLeGt.anti)⟩

theorem infClosedGt : InfClosed (Set.range fun A : AntiAntitoneAntitoneConstData N ι => A.mvPolynomialIffHyperfilter r) := by
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨⟨fun q => A.a q ⊓ B.a q, fun _ _ h => inf_le_inf (A.anti h) (B.anti h), fun q => le_inf (A.ge q) (B.ge q)⟩,
    r.inf A.antiTransLeGt B.antiTransLeGt⟩

def imC (ι : Type) [Fintype ι] : Sublattice (r.N.toSubmoduleSystem.Sub ι) :=
  ⟨Set.range fun A : AntiAntitoneAntitoneConstData N ι => A.mvPolynomialIffHyperfilter r, supClosedGt r, infClosedGt r⟩

private theorem supIdentityMemImC (D : N.L ι) : supIdentity r D.1 ∈ imC r ι :=
  ⟨_, AntiAntitoneAntitoneConstData.limIdentity_13 r (fun _ => D) antitone_const⟩

theorem imCMembership (t : Matrix κ ι ℤ) {S : r.N.toSubmoduleSystem.Sub ι} (hS : S ∈ imC r ι) : S.map t ∈ imC r κ := by
  obtain ⟨A, rfl⟩ := hS
  exact ⟨A.memAntiMatrix AntiAntitoneAntitoneConstData.numberFieldEqOne t, (A.antiSupEq _ r t).trans (by rw [AntiAntitoneAntitoneConstData.botIdentity_35, sup_bot_eq])⟩

open Classical in
def finrankEqSubmodule (t : ℝ) (S : r.N.toSubmoduleSystem.Sub ι) : r.N.toSubmoduleSystem.Sub ι :=
  if h : ∃ A : AntiAntitoneAntitoneConstData N ι, A.mvPolynomialIffHyperfilter r = S then h.choose.subInProof_167 r (-t) else S

theorem diteEqLeftLeAntisymmEq (t : ℝ) (A : AntiAntitoneAntitoneConstData N ι) : finrankEqSubmodule r t (A.mvPolynomialIffHyperfilter r) = A.subInProof_167 r (-t) := by
  have h : ∃ B : AntiAntitoneAntitoneConstData N ι, B.mvPolynomialIffHyperfilter r = A.mvPolynomialIffHyperfilter r := ⟨A, rfl⟩
  simp only [finrankEqSubmodule, h, ↓reduceDIte]
  exact le_antisymm (AntiAntitoneAntitoneConstData.limBoundAntiLe r _ h.choose_spec.le) (AntiAntitoneAntitoneConstData.limBoundAntiLe r _ h.choose_spec.ge)

private theorem limEqBot (c : ℝ) : r.lim (fun q : ℕ => N.subInProof_45 (q - c) ι) = ⊥ := by
  refine le_bot_iff.1 ((r.limBound_2 (fun _ _ h => antitoneGt (sub_le_sub_right (Nat.cast_le.2 h) c))
    antitone_const fun q => ⟨q + ⌈c⌉₊, ?_⟩).trans_eq (r.bot ι))
  rw [bot_sup_eq, depConditionEq]
  exact antitoneGt (show (q : ℝ) ≤ ((q + ⌈c⌉₊ : ℕ) : ℝ) - c by push_cast; linarith [Nat.le_ceil c])

theorem supIdentityIdentity_19 (t : ℝ) (A : N.L ι) : finrankEqSubmodule r t (supIdentity r A.1) = supIdentity r (N.shift (-t) ι A).1 := by
  have e : supIdentity r A.1 = (AntiAntitoneAntitoneConstData.antiSupLeSup (fun _ => A) antitone_const).mvPolynomialIffHyperfilter r := (AntiAntitoneAntitoneConstData.limIdentity_13 r _ _).symm
  rw [e, diteEqLeftLeAntisymmEq]
  refine (congrArg r.lim (funext fun q => shiftIdentity_10 (-t) q A)).trans
    ((r.sup antitone_const fun _ _ h => antitoneGt (sub_le_sub_right (Nat.cast_le.2 h) _)).trans ?_)
  rw [limEqBot, sup_bot_eq]
  rfl

theorem appIdentity_8 (φ : ℝ) : finrankEqSubmodule r φ ((supIdentity r N.o).pow ι) = supIdentity r (N.subInProof_45 φ ι) := by
  rw [← supIdentityIdentity_6]
  exact supIdentityIdentity_19 r φ ⟨_, N.pow_mem ι⟩

theorem supIdentityIdentity (t φ : ℝ) (A : AntiAntitoneAntitoneConstData N ι) :
    finrankEqSubmodule r t (A.mvPolynomialIffHyperfilter r) ⊔ supIdentity r (N.subInProof_45 φ ι) = finrankEqSubmodule r t (A.mvPolynomialIffHyperfilter r ⊔ supIdentity r (N.subInProof_45 (φ - t) ι)) := by
  have e := A.supIdentityIdentity_16 r (shiftInProof N (φ - t) ι)
  rw [shiftIdentity_11] at e
  rw [← e, diteEqLeftLeAntisymmEq, diteEqLeftLeAntisymmEq]
  refine (r.sup (A.antitoneGtShift (-t)) antitone_const).symm.trans (congrArg r.lim (funext fun q => ?_))
  refine Eq.trans ?_ (shiftIdentity_10 (-t) (φ - t) (A.a q)).symm
  rw [sub_neg_eq_add, sub_add_cancel]

variable (h : N.lamInProof)
include h

theorem valuedLeMultiplicative (S : ℕ → r.N.toSubmoduleSystem.Sub ι) (hS : ∀ n, S n ∈ sublatticeSub_3 r h ι)
    (step : ∀ n, S n = S (n + 1) ⊔ supIdentity r (N.subInProof_45 n ι)) : ∃ T ∈ imC r ι, ∀ n : ℕ, T ⊔ supIdentity r (N.subInProof_45 n ι) = S n := by
  choose D hD e using hS
  have key : ∀ n, D n = D (n + 1) ⊔ N.subInProof_45 n ι := fun n => by
    have m := (N.L ι).sup_mem (hD (n + 1)) (shiftMem (n : ℝ))
    have e' : supIdentity r (D n) = supIdentity r (D (n + 1) ⊔ N.subInProof_45 n ι) := by rw [supIdentityIdentity_9, e, e]; exact step n
    exact le_antisymm ((supIdentityIff_2 r (tailsTendstoNatCastAtTopAtTop h m)).1 e'.le) ((supIdentityIff_2 r (tailsTendstoNatCastAtTopAtTop h (hD n))).1 e'.ge)
  have ge : ∀ n : ℕ, N.subInProof_45 n ι ≤ D n := fun n => by rw [key n]; exact le_sup_right
  have anti : Antitone D := antitone_nat_of_succ_le fun n => by rw [key n]; exact le_sup_left
  refine ⟨(AntiAntitoneAntitoneConstData.memAnti (s := D) ⟨anti, fun q => (depConditionEq q).trans_le (ge q)⟩ hD).mvPolynomialIffHyperfilter r, ⟨_, rfl⟩, fun n => ?_⟩
  have tail : ∀ q, n ≤ q → D q ⊔ N.subInProof_45 n ι = D n := fun q hq => by
    induction q, hq using Nat.le_induction with
    | base => exact sup_eq_left.2 (ge n)
    | succ q hq ih =>
      rw [← ih, key q, sup_assoc, sup_eq_right.2 (antitoneGt (Nat.cast_le.2 hq) : N.subInProof_45 q ι ≤ N.subInProof_45 n ι)]
  rw [← e n]
  exact (r.sup anti antitone_const).symm.trans
    (r.limIdentity_9 (fun _ _ hab => sup_le_sup_right (anti hab) _) antitone_const n tail)

def nontrivialTensorProduct : ClosedSubmoduleSystem where
  toLatticeSystem := norm r h
  C ι _ := imC r ι
  L_le_C ι _ := by
    rintro _ ⟨D, hD, rfl⟩
    exact supIdentityMemImC r ⟨D, hD⟩
  bot_mem' ι _ := ⟨AntiAntitoneAntitoneConstData.numberFieldEqOne, AntiAntitoneAntitoneConstData.botIdentity_35 r⟩
  map_mem_C t _ := imCMembership r t
  inf_comap_mem_C t := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    exact ⟨A.elimFromRows B t, A.comapSubmoduleIdentity_82 B r t⟩
  directSum_mem_C S hS T hT := by
    classical
    rw [directSumSubmodulesEqMatrix]
    exact (imC r _).sup_mem (imCMembership r _ hS) (imCMembership r _ hT)
  scale t _ _ := finrankEqSubmodule r t
  scale_mem_C t ι _ := by
    rintro _ ⟨A, rfl⟩
    show finrankEqSubmodule r t (A.mvPolynomialIffHyperfilter r) ∈ imC r ι
    rw [diteEqLeftLeAntisymmEq]
    exact ⟨_, AntiAntitoneAntitoneConstData.limIdentity_13 r _ (A.antitoneGtShift (-t))⟩
  scale_eq_shift_neg t ι _ S := by
    obtain ⟨D, rfl⟩ := (sublatticeSub_6 r h ι).surjective S
    show finrankEqSubmodule r t (sublatticeSub_6 r h ι D).1 = (sublatticeSub_4 r h (-t) ι (sublatticeSub_6 r h ι D)).1
    rw [sublatticeSubIdentity, sublatticeSubEqSupIdentity_2, sublatticeSubEqSupIdentity_2]
    exact supIdentityIdentity_19 r t D
  scale_le t ht ι _ := by
    rintro _ ⟨A, rfl⟩
    show finrankEqSubmodule r t (A.mvPolynomialIffHyperfilter r) ≤ A.mvPolynomialIffHyperfilter r
    rw [diteEqLeftLeAntisymmEq]
    exact r.mono (A.antitoneGtShift _) A.antiTransLeGt.anti fun q =>
      (h.chain t ht ι _).trans_eq (by rw [← N.shift_add, add_neg_cancel, shiftEqA])
  scale_sup_scale t φ ι _ := by
    rintro _ ⟨A, rfl⟩
    dsimp only [norm]
    rw [appIdentity_8, appIdentity_8]
    exact supIdentityIdentity r t φ A
  sup_scale_mem_L φ ι _ := by
    rintro _ ⟨A, rfl⟩
    obtain ⟨b, hb, e⟩ := A.primeLeIcc r (shiftInProof N φ ι)
    exact ⟨b, hb, e.trans (congrArg _ (appIdentity_8 r φ).symm)⟩
  rel_eq_iSup_rel_sup_scale := by
    rintro ι _ _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    show r.N.rel (A.mvPolynomialIffHyperfilter r) (B.mvPolynomialIffHyperfilter r) = ⨆ φ : ℕ, r.N.rel (A.mvPolynomialIffHyperfilter r ⊔ B.mvPolynomialIffHyperfilter r ⊔ finrankEqSubmodule r φ ((supIdentity r N.o).pow ι))
      (B.mvPolynomialIffHyperfilter r ⊔ finrankEqSubmodule r φ ((supIdentity r N.o).pow ι))
    refine (A.relIdentity_79 B r).trans (iSup_congr fun φ => ?_)
    rw [appIdentity_8, sup_assoc, MeasuredSubmoduleSystem.relIdentity]
  limit S hS step := by
    dsimp only [norm] at hS step ⊢
    simp only [appIdentity_8] at step ⊢
    exact valuedLeMultiplicative r h S hS step
  tails := by
    rintro ι _ _ ⟨D, hD, rfl⟩
    dsimp only [norm]
    refine Tendsto.congr (fun φ => ?_) (h.tails D hD)
    rw [appIdentity_8, appIdentity_8, relIdentity_55 r _ (tailsTendstoNatCastAtTopAtTop h (shiftMem _)), relIdentity_55 r _ (tailsTendstoNatCastAtTopAtTop h hD)]

end ArithmeticProofFramework.DepCondition
