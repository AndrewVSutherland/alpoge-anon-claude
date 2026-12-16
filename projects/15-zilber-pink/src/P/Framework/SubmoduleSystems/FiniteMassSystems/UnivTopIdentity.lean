module

public import P.Framework.SubmoduleSystems.FiniteMassSystems.LipschitzWith

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

private theorem infAssocInfEqLeftEq {α : Type*} [Lattice α] [IsModularLattice α] {S T a b : α} (hba : b ≤ a)
    (ha : a ≤ T ∨ T ≤ a) (hb : b ≤ T ∨ T ≤ b) : S ⊓ T ⊓ a ⊔ b = (S ⊓ a ⊔ b) ⊓ (T ⊓ a ⊔ b) := by
  rcases ha with ha | ha
  · simp [inf_assoc, ha, hba]
  rcases hb with hb | hb
  · rw [inf_eq_left.2 ha, inf_eq_left.2 (inf_le_right.trans ha), sup_eq_left.2 hb, sup_comm (S ⊓ a),
      sup_inf_assoc_of_le _ hb, inf_assoc, inf_eq_right.2 ha, sup_comm]
  · simp [(inf_le_left.trans inf_le_right).trans hb, inf_le_left.trans hb]

namespace SubmoduleSystem.Sub
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι J : Type} [Fintype ι] [Fintype J]

theorem uIdentity_22 (U : M.Sub Unit) : U.pow Unit = U := by
  ext x
  exact ⟨fun h => Sub.aevalMemSubmodule_3.1 h (), fun h => Sub.aevalMemSubmodule_3.2 fun _ => h⟩

def detEqFromCols (T : J → M.Sub ι) : M.Sub (ι × Unit × J) :=
  (Sub.pi T).comap (selImpl R fun p : ι × J => (p.1, (), p.2))

private theorem subIdentity_151 (T : J → M.Sub ι) :
    detEqFromCols T = (Sub.pi T).map (selImpl R fun q : ι × Unit × J => (q.1, q.2.2)) := by
  classical
  exact (Sub.comapSubmoduleIdentity (by rw [selIdentity]; exact oneIdentity_6) (by rw [selIdentity]; exact oneIdentity_6)
    _).symm

theorem iffIffSubSub {T : J → M.Sub ι} {x} : x ∈ (detEqFromCols T).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (T j).1 := by
  rw [detEqFromCols, Sub.comapSubmoduleIff_2, Sub.submoduleSystemIff]
  rfl

theorem subGt_2 (S T : J → M.Sub ι) : detEqFromCols S ⊓ detEqFromCols T = detEqFromCols fun j => S j ⊓ T j := by
  ext x
  simp only [Sub.subMatrixEq, Submodule.mem_inf, iffIffSubSub, forall_and]

theorem monotoneSubLe {S T : J → M.Sub ι} (h : ∀ j, S j ≤ T j) : detEqFromCols S ≤ detEqFromCols T :=
  Sub.iffIffConst.2 fun _ hx => iffIffSubSub.2 fun j => Sub.iffIffConst.1 (h j) (iffIffSubSub.1 hx j)

theorem leAntisymmSupLeGt (S T : J → M.Sub ι) : detEqFromCols S ⊔ detEqFromCols T = detEqFromCols fun j => S j ⊔ T j := by
  rw [subIdentity_151, subIdentity_151, subIdentity_151, ← Sub.subDirectSumSubmodules, Sub.subIdentity_10]

theorem subIdentity_29 (U : J → M.Sub Unit) : (Sub.pi U).mvPolynomialIffEval ι = detEqFromCols fun j => (U j).pow ι := by
  ext x
  simp only [Sub.subIff_7, Sub.submoduleSystemIff, iffIffSubSub, Sub.aevalMemSubmodule_3]
  exact forall_comm

theorem _root_.ArithmeticProofFramework.SubmoduleSystem.Hom.appIdentity_21 {N : SubmoduleSystem.{u} R} (φ : M.Hom N) (T : J → M.Sub ι) :
    φ.app _ (detEqFromCols T) = detEqFromCols fun j => φ.app ι (T j) := by
  rw [subIdentity_151, subIdentity_151, φ.app_map, φ.appEqSub]
end SubmoduleSystem.Sub

namespace CompleteMeasuredSubmoduleSystem
variable {R : Type} [CommRing R] {M : CompleteMeasuredSubmoduleSystem.{u} R} {κ : Type} [Fintype κ] {A B : M.toSubmoduleSystem.Sub κ}
  {hBA : B ≤ A}
  {h : M.rel A B ≠ ∞} {ι : Type} [Fintype ι]
theorem liftIff_3 (U : (M.sNeMass A B hBA h).Sub Unit) (x : ι × κ → M.W) :
    x ∈ (lift (U.pow ι : (M.sNeMass A B hBA h).Sub ι)).1 ↔
      ∀ i, (fun p : Unit × κ => x (i, p.2)) ∈ (lift U).1 :=
  ⟨fun ⟨hx, hU⟩ i => ⟨fun _ => hx i, SubmoduleSystem.Sub.aevalMemSubmodule_3.1 hU i⟩,
    fun H => ⟨fun i => (H i).1 (), SubmoduleSystem.Sub.aevalMemSubmodule_3.2 fun i => (H i).2⟩⟩
end CompleteMeasuredSubmoduleSystem

namespace FiniteMassSubmoduleSystem.SubAntiAntitoneCastSuccLeSuccData
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} (C : M.SubAntiAntitoneCastSuccLeSuccData) {ι : Type} [Fintype ι]
open SubmoduleSystem.Sub RadialMetricAction

def aevalEqZero_3 (S : C.grImpl.Sub ι) : M.Sub (ι × Unit × Fin C.n) := CompleteMeasuredSubmoduleSystem.lift S
theorem valuationLeOne_8 {S T : C.grImpl.Sub ι} : C.aevalEqZero_3 S ≤ C.aevalEqZero_3 T ↔ S ≤ T := CompleteMeasuredSubmoduleSystem.liftIff
theorem injectiveSub : Function.Injective (C.aevalEqZero_3 (ι := ι)) := CompleteMeasuredSubmoduleSystem.injectiveGtCommute
theorem aboveIdentity_2 (S T : C.grImpl.Sub ι) : C.aevalEqZero_3 (S ⊓ T) = C.aevalEqZero_3 S ⊓ C.aevalEqZero_3 T := CompleteMeasuredSubmoduleSystem.infinitePlaceEqFinrank S T
theorem aboveIdentity (S T : C.grImpl.Sub ι) : C.aevalEqZero_3 (S ⊔ T) = C.aevalEqZero_3 S ⊔ C.aevalEqZero_3 T := CompleteMeasuredSubmoduleSystem.liftIdentity_3 S T

theorem castSuccIdentity_5 (S : M.Sub ι) :
    C.aevalEqZero_3 (C.subInProof_32 ι S) = detEqFromCols fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι := by
  ext x
  exact (C.liftIffSubmoduleSystem S x).trans iffIffSubSub.symm

theorem succLeCastSucc_2 (j : Fin C.n) : (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι :=
  spanBound_2 (C.coeffLeCard j)

theorem injectiveSubAboveIdentityEq_2 {S T : M.Sub ι} (h : ∀ j, (C.c j).pow ι ≤ T ∨ T ≤ (C.c j).pow ι) :
    C.subInProof_32 ι (S ⊓ T) = C.subInProof_32 ι S ⊓ C.subInProof_32 ι T := by
  apply C.injectiveSub
  rw [aboveIdentity_2, castSuccIdentity_5, castSuccIdentity_5, castSuccIdentity_5, subGt_2]
  congr 1
  funext j
  exact infAssocInfEqLeftEq (C.succLeCastSucc_2 j) (h j.castSucc) (h j.succ)

theorem measureIdentity_43 (x : M.F) {y : M.F}
    (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    L2Filtration.jointRankMeasure (C.stepCondition_4 x) (C.stepCondition_4 y) = L2Filtration.jointRankMeasure x y := by
  refine (L2Filtration.measureIdentity _ _ fun a b => ?_).symm
  rw [L2Filtration.jointRankMeasure_Ici_prod_Ici]
  show val (C.subInProof_32 Unit (x.step a) ⊓ C.subInProof_32 Unit (y.step b)) = _
  rw [← C.injectiveSubAboveIdentityEq_2 fun j => by rw [uIdentity_22]; exact h j b]
  exact (C.submoduleSystemIff_2 Unit).choose_spec.1 _

theorem matrixIdentity_335 (x : M.F) {y : M.F}
    (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    conePairing (C.stepCondition_4 x) (C.stepCondition_4 y) = conePairing x y := by
  rw [L2Filtration.lowIdentity, L2Filtration.lowIdentity, C.measureIdentity_43 x h]

open Classical in
def subInProof_92 (p : Fin C.n → Prop) (j : Fin C.n) : M.Sub Unit :=
  if p j then C.c j.castSucc else C.c j.succ

theorem succBound (p) (j : Fin C.n) : C.c j.succ ≤ C.subInProof_92 p j := by
  unfold subInProof_92; split_ifs <;> simp [C.coeffLeCard j]
theorem castSuccBound_2 (p) (j : Fin C.n) : C.subInProof_92 p j ≤ C.c j.castSucc := by
  unfold subInProof_92; split_ifs <;> simp [C.coeffLeCard j]
theorem castSuccIdentity_7 {p} {j : Fin C.n} (h : p j) : C.subInProof_92 p j = C.c j.castSucc := by
  simp [subInProof_92, h]
theorem succIdentity_16 {p} {j : Fin C.n} (h : ¬p j) : C.subInProof_92 p j = C.c j.succ := by
  simp [subInProof_92, h]

def zMemRange (ι : Type) [Fintype ι] (p : Fin C.n → Prop) : C.grImpl.Sub ι :=
  CompleteMeasuredSubmoduleSystem.finrankBound C.submoduleSystemBound (relDistinct _ _) (detEqFromCols fun j => (C.subInProof_92 p j).pow ι)

private theorem unfoldExactsEq_3 {p q : Fin C.n → Prop} (h : ∀ j, p j ↔ q j) :
    C.zMemRange ι p = C.zMemRange ι q := by
  obtain rfl : p = q := funext fun j => propext (h j)
  rfl

theorem subEqCastSucc : C.aevalEqZero_3 (⊤ : C.grImpl.Sub ι) = detEqFromCols fun j => (C.c j.castSucc).pow ι :=
  CompleteMeasuredSubmoduleSystem.liftEqCastSucc.trans (subIdentity_29 _)
theorem aboveEqLow : C.aevalEqZero_3 (⊥ : C.grImpl.Sub ι) = detEqFromCols fun j => (C.c j.succ).pow ι :=
  CompleteMeasuredSubmoduleSystem.liftEqSucc.trans (subIdentity_29 _)

theorem liftIdentitySubIdentityGt (p : Fin C.n → Prop) :
    C.aevalEqZero_3 (C.zMemRange ι p) = detEqFromCols fun j => (C.subInProof_92 p j).pow ι := by
  rw [aevalEqZero_3, zMemRange, CompleteMeasuredSubmoduleSystem.liftIdentity_4, subIdentity_29, subIdentity_29, subGt_2, leAntisymmSupLeGt]
  congr 1
  funext j
  rw [inf_eq_left.2 (spanBound_2 (C.castSuccBound_2 p j)), sup_eq_left.2 (spanBound_2 (C.succBound p j))]

theorem injectiveSubSubmoduleSystemEq (p : Fin C.n → Prop) : (C.zMemRange Unit p).pow ι = C.zMemRange ι p := by
  apply C.injectiveSub
  ext x
  rw [C.liftIdentitySubIdentityGt, iffIffSubSub]
  refine (CompleteMeasuredSubmoduleSystem.liftIff_3 (C.zMemRange Unit p) x).trans ?_
  simp only [show CompleteMeasuredSubmoduleSystem.lift (C.zMemRange Unit p) = _ from C.liftIdentitySubIdentityGt p, iffIffSubSub, uIdentity_22, aevalMemSubmodule_3]
  exact forall_comm

theorem leAntisymmSupLeEq_2 (p q : Fin C.n → Prop) :
    C.zMemRange ι p ⊔ C.zMemRange ι q = C.zMemRange ι fun j => p j ∨ q j := by
  apply C.injectiveSub
  rw [aboveIdentity, liftIdentitySubIdentityGt, liftIdentitySubIdentityGt, liftIdentitySubIdentityGt, leAntisymmSupLeGt]
  congr 1
  funext j
  rw [← leAntisymmSupLeEq]
  congr 1
  by_cases hp : p j <;> by_cases hq : q j <;>
    simp [subInProof_92, hp, hq, C.coeffLeCard j]

theorem injectiveSubAboveIdentityGt (p q : Fin C.n → Prop) :
    C.zMemRange ι p ⊓ C.zMemRange ι q = C.zMemRange ι fun j => p j ∧ q j := by
  apply C.injectiveSub
  rw [aboveIdentity_2, liftIdentitySubIdentityGt, liftIdentitySubIdentityGt, liftIdentitySubIdentityGt, subGt_2]
  congr 1
  funext j
  rw [← subSubmoduleEq]
  congr 1
  by_cases hp : p j <;> by_cases hq : q j <;>
    simp [subInProof_92, hp, hq, C.coeffLeCard j]

theorem topIdentity_52 {p : Fin C.n → Prop} (h : ∀ j, p j) : C.zMemRange ι p = ⊤ := by
  apply C.injectiveSub
  rw [liftIdentitySubIdentityGt, subEqCastSucc]
  simp [subInProof_92, h]
theorem botIdentity_39 {p : Fin C.n → Prop} (h : ∀ j, ¬p j) : C.zMemRange ι p = ⊥ := by
  apply C.injectiveSub
  rw [liftIdentitySubIdentityGt, aboveEqLow]
  simp [subInProof_92, h]

theorem inductionOnEmptyMem_3 (s : Finset (Fin C.n)) (p : Fin C.n → Prop) :
    ⨆ j ∈ s, ⨆ _ : p j, C.zMemRange ι (· = j) = C.zMemRange ι fun j => j ∈ s ∧ p j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [C.botIdentity_39 fun j h => by simp at h]
    simp
  | @insert a s ha ih =>
    rw [Finset.iSup_insert, ih]
    by_cases hp : p a <;>
      simp only [hp, iSup_pos, iSup_neg, not_false_eq_true, leAntisymmSupLeEq_2, bot_sup_eq] <;>
      exact C.unfoldExactsEq_3 fun j => by aesop

theorem leAntisymmSupLeEq_5 (S : M.Sub ι) {p q : Fin C.n → Prop} (h : ∀ j, p j ∨ q j) :
    C.subInProof_32 ι S = C.subInProof_32 ι S ⊓ C.zMemRange ι p ⊔ C.subInProof_32 ι S ⊓ C.zMemRange ι q := by
  apply C.injectiveSub
  rw [aboveIdentity, aboveIdentity_2, aboveIdentity_2, castSuccIdentity_5, liftIdentitySubIdentityGt, liftIdentitySubIdentityGt, subGt_2, subGt_2,
    leAntisymmSupLeGt]
  congr 1
  funext j
  rcases h j with h | h <;> simp [C.castSuccIdentity_7 h, C.succLeCastSucc_2 j]

def univTopIdentity (v : Fin C.n → ℝ) : C.grImpl.F := L2Filtration.algebraicIndependentAlgebraic Finset.univ (fun j => C.zMemRange Unit (· = j)) v (by
  simpa using (C.inductionOnEmptyMem_3 (ι := Unit) Finset.univ fun _ => True).trans
    (C.topIdentity_52 fun j => ⟨Finset.mem_univ j, trivial⟩))

theorem stepIdentity_81 (v : Fin C.n → ℝ) (a : ℝ) :
    (C.univTopIdentity v).step a = C.zMemRange Unit fun j => a ≤ v j := by
  rw [univTopIdentity, L2Filtration.stepIdentity_50, inductionOnEmptyMem_3]
  exact C.unfoldExactsEq_3 fun j => by simp

theorem stepIdentity_62 (v : Fin C.n → ℝ) (a : ℝ) :
    (subInProof_49 ι (C.univTopIdentity v)).step a = C.zMemRange ι fun j => a ≤ v j := by
  rw [stepIdentity_9, stepIdentity_81, injectiveSubSubmoduleSystemEq]

theorem isComplGt {v : Fin C.n → ℝ} {a : ℝ} (ha : a ∉ Set.range v) :
    IsCompl (C.zMemRange ι fun j => a ≤ v j) (C.zMemRange ι fun j => -a ≤ -v j) := by
  have e : ∀ j, -a ≤ -v j ↔ ¬a ≤ v j := fun j => by
    rw [neg_le_neg_iff, not_le]
    exact ⟨fun h => lt_of_le_of_ne h fun e => ha ⟨j, e⟩, le_of_lt⟩
  refine IsCompl.of_eq ?_ ?_
  · rw [injectiveSubAboveIdentityGt]
    exact C.botIdentity_39 fun j h => (e j).1 h.2 h.1
  · rw [leAntisymmSupLeEq_2]
    exact C.topIdentity_52 fun j => (em _).imp id fun h => (e j).2 h

theorem matrixFiniteRangeGt (v : Fin C.n → ℝ) : L2Filtration.IsOpposite (C.univTopIdentity v) (C.univTopIdentity fun j => -v j) :=
  L2Filtration.matrixInProof_166 ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [stepIdentity_81, stepIdentity_81]
    exact C.isComplGt ha

theorem matrixFiniteRangeGt_2 (v : Fin C.n → ℝ) :
    L2Filtration.IsOpposite (subInProof_49 ι (C.univTopIdentity v)) (subInProof_49 ι (C.univTopIdentity fun j => -v j)) :=
  L2Filtration.matrixInProof_166 ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [stepIdentity_62, stepIdentity_62]
    exact C.isComplGt ha

theorem stepIdentityLeTotalGt_2 (v : Fin C.n → ℝ) (S : M.Sub ι) :
    L2Filtration.PairingsCancelAt (subInProof_49 ι (C.univTopIdentity v)) (subInProof_49 ι (C.univTopIdentity fun j => -v j)) (C.subInProof_32 ι S) := by
  rw [L2Filtration.IsOpposite.sEqStep_2 (C.matrixFiniteRangeGt_2 v)]
  intro a _
  rw [stepIdentity_62, stepIdentity_62]
  exact C.leAntisymmSupLeEq_5 S fun j => (le_total a (v j)).imp id neg_le_neg

theorem stepIdentityLeTotalGt (v : Fin C.n → ℝ) (S : M.Sub Unit) :
    L2Filtration.PairingsCancelAt (C.univTopIdentity v) (C.univTopIdentity fun j => -v j) (C.subInProof_32 Unit S) := by
  rw [L2Filtration.IsOpposite.sEqStep_2 (C.matrixFiniteRangeGt v)]
  intro a _
  rw [stepIdentity_81, stepIdentity_81]
  exact C.leAntisymmSupLeEq_5 S fun j => (le_total a (v j)).imp id neg_le_neg

theorem stepConditionIdentity_4 {V : M.F} {v : Fin C.n → ℝ} (h₁ : ∀ j, C.c j.castSucc ≤ V.step (v j))
    (h₂ : ∀ j a, v j < a → V.step a ≤ C.c j.succ) : C.stepCondition_4 V = C.univTopIdentity v := by
  refine L2Filtration.ext (funext fun a => ?_)
  rw [stepIdentity_81]
  show C.subInProof_32 Unit (V.step a) = _
  apply C.injectiveSub
  rw [castSuccIdentity_5, liftIdentitySubIdentityGt]
  congr 1
  funext j
  simp only [uIdentity_22]
  by_cases hj : a ≤ v j
  · simp [subInProof_92, hj, (h₁ j).trans (V.anti hj), C.coeffLeCard j]
  · simpa [subInProof_92, hj] using inf_le_left.trans (h₂ j a (not_le.1 hj))

theorem injectiveSubAppEq {G : Type} [Group G] {a : ClosedAppSubAppData G M} {b : ClosedAppSubAppData G C.grImpl}
    (ha : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j)
    (hb : ∀ g ι [Fintype ι] S, CompleteMeasuredSubmoduleSystem.lift ((b.hom g).app ι S) = (a.hom g).app _ (CompleteMeasuredSubmoduleSystem.lift S)) (g : G)
    (v : Fin C.n → ℝ) : b.linearMapIff g (C.univTopIdentity v) = C.univTopIdentity v := by
  refine L2Filtration.ext (funext fun c => ?_)
  rw [ClosedAppSubAppData.stepEqApp, stepIdentity_81]
  apply C.injectiveSub
  rw [liftIdentitySubIdentityGt, aevalEqZero_3, hb, show CompleteMeasuredSubmoduleSystem.lift (C.zMemRange Unit _) = _ from C.liftIdentitySubIdentityGt _, SubmoduleSystem.Hom.appIdentity_21]
  congr 1
  funext j
  rw [SubmoduleSystem.Hom.appIdentity_11]
  congr 1
  unfold subInProof_92
  split_ifs <;> exact ha g _
end FiniteMassSubmoduleSystem.SubAntiAntitoneCastSuccLeSuccData

end ArithmeticProofFramework
