module

public import P.Framework.PointHyperplaneModels.CellDecompositions.SupportMonomial

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
open BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {A B : M.Sub Unit}

structure InsertUnionCondition (A : M.Sub Unit) (c c' : BinaryForms.TopIntSmulSubData M) : Prop where
  comapBound : L2Filtration.PairingsCancelAt c.z c.z' A
  wideInProof : L2Filtration.PairingsCancelAt c'.z c'.z' A
  z : ∀ t, c.z.step t ⊓ A = c'.z.step t ⊓ A
  z' : ∀ t, c.z'.step t ⊓ A = c'.z'.step t ⊓ A

namespace InsertUnionCondition
variable {c c' : BinaryForms.TopIntSmulSubData M} (h : InsertUnionCondition A c c')
include h
theorem symm : InsertUnionCondition A c' c := ⟨h.wideInProof, h.comapBound, (h.z · |>.symm), (h.z' · |>.symm)⟩

theorem smul {n : ℕ} (hn : n ≠ 0) : InsertUnionCondition A (c.smul n) (c'.smul n) := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine ⟨h.comapBound.smul _, h.wideInProof.smul _, fun t => ?_, fun t => ?_⟩ <;>
    simp only [BinaryForms.TopIntSmulSubData.smul, L2Filtration.stepBoundInProof hn', h.z, h.z']

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {𝔟 : SaturatedFamily M} (hConstBound : 𝔟 ≤ .const A)
include hg hConstBound
private theorem transEqConstIdentityEq {R j : ℕ} (hj : j < 2 * R + 1) :
    𝔟.oneLeValuation g c.z R j ⊓ A = 𝔟.oneLeValuation g c'.z R j ⊓ A := by
  have matrixInProof_954 : 𝔟.supportMemIdeal g (2 * R + 1) ≤ piSubspace fun _ => A :=
    (SaturatedFamily.iSupMonoSubmoduleSystemLe_2 hConstBound g _).trans (SaturatedFamily.constIdentity A hg _).le
  have lead : ∀ Z : Fin (2 * R + 1) → M.Sub Unit,
      (𝔟.supportMemIdeal g (2 * R + 1) ⊓ piSubspace Z).map (coordImpl K (2 * R + 1) j) ≤ A := fun Z => by
    refine SubmoduleSystem.Sub.comapSubmoduleIff.2 (inf_le_left.trans (matrixInProof_954.trans ((iInf_le _ ⟨j, hj⟩).trans_eq ?_)))
    congr 1; funext _ i; simp only [coordImpl]; split_ifs <;> simp_all [Fin.ext_iff]
  unfold SaturatedFamily.oneLeValuation; rw [sup_inf_assoc_of_le _ (lead _), sup_inf_assoc_of_le _ (lead _), h.z]
  congr 2; rw [← inf_eq_left.2 matrixInProof_954, inf_assoc, inf_assoc, submoduleSystemSubGt, submoduleSystemSubGt]
  simp only [inf_comm A, h.z]

private theorem transEqConstIdentityLe (hR : c.R = c'.R) : 𝔟.subInProof_12 g c ≤ 𝔟.subInProof_12 g c' := by
  refine iSup_le fun ⟨j, hj⟩ => le_trans ?_ (le_iSup _ ⟨j, hR ▸ hj⟩)
  have part := (le_iSup _ ⟨j, hj⟩).trans ((SaturatedFamily.iSupMonoInfLeInfRightLe c hConstBound).trans_eq
    ((SaturatedFamily.constIdentity_5 hg c A).trans (c.sIdentity_8 h.comapBound)))
  dsimp only at part ⊢
  rw [← inf_eq_left.2 part, inf_inf_distrib_right, hR, h.transEqConstIdentityEq hg hConstBound (hR ▸ hj), h.z']
  exact inf_le_inf inf_le_left inf_le_left

theorem wideSupportMonomialEq : 𝔟.subInProof_12 g c = 𝔟.subInProof_12 g c' := by
  let c₁ : BinaryForms.TopIntSmulSubData M := ⟨c.z, c.z', max c.R c'.R, c.topInProof, c.int.mono (le_max_left _ _)⟩
  let c₂ : BinaryForms.TopIntSmulSubData M := ⟨c'.z, c'.z', max c.R c'.R, c'.topInProof, c'.int.mono (le_max_right _ _)⟩
  have h₁ : InsertUnionCondition A c₁ c₂ := ⟨h.comapBound, h.wideInProof, h.z, h.z'⟩
  rw [← SaturatedFamily.submonoidEndIsomorphicEq hg 𝔟 c hg (one_smul K _).symm c₁ 0 (by simp [c₁]) (by simp [c₁]),
    ← SaturatedFamily.submonoidEndIsomorphicEq hg 𝔟 c' hg (one_smul K _).symm c₂ 0 (by simp [c₂]) (by simp [c₂])]
  exact le_antisymm (h₁.transEqConstIdentityLe hg hConstBound rfl) (h₁.symm.transEqConstIdentityLe hg hConstBound rfl)

end InsertUnionCondition

private theorem matrixNeZero_3 (s : OnePoint K) : (toZeroMatrix s).det ≠ 0 := by simp [matrixEqOne_2]

variable [Infinite K] {Λ : Frobenius K} (j : ℕ) (s : OnePoint K)

private theorem submonoidEndBound_19 (x : submonoidEnd_2 Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ i 𝔟 h, RealValuedLattice.rankDistance x (submonoidEnd_2.gen Λ (j + i) 𝔟 h) ≤ ε := by
  obtain ⟨f, 𝔟, hConstBound, isOpenMemTarget⟩ := x.2 ε hε
  have up : ∀ n, ∃ 𝔞 ha, submonoidEnd_2.gen Λ (f + n) 𝔞 ha = submonoidEnd_2.gen Λ f 𝔟 hConstBound := fun n =>
    n.rec ⟨𝔟, hConstBound, rfl⟩ fun n ⟨𝔞, ha, e⟩ => ⟨_, _, (submonoidEnd_2.subfieldEqAlgebraMap (f + n) ha).trans e⟩
  obtain ⟨𝔞, ha, e⟩ := up j
  exact ⟨f, 𝔞, ha, by rw [add_comm j f, e]; exact (submonoidEnd_2.iffSubBoundMonotone _ _ _).2 isOpenMemTarget⟩

private theorem genIdentity_6 (A : M.Sub Unit) (f : ℕ) : submonoidEnd_2.coeffEqSupport Λ A = submonoidEnd_2.gen Λ f (.const A)
    (SaturatedFamily.constEqZero A).1 := submonoidEnd_2.ext fun _ => (SaturatedFamily.constEqS A _).symm

private theorem submonoidEndEqA {c : BinaryForms.TopIntSmulSubData M} (h : L2Filtration.PairingsCancelAt c.z c.z' A) :
    submonoidEnd_2.submonoidEndSub j s c (submonoidEnd_2.coeffEqSupport Λ A) = A := by
  rw [genIdentity_6 A j]
  exact (submonoidEnd_2.genEqSmul j s c 0 _ _).trans
    ((SaturatedFamily.constIdentity_5 (matrixNeZero_3 _) _ A).trans ((c.smul _).sIdentity_8 (h.smul _)))

theorem InsertUnionCondition.submonoidEndSub {c c' : BinaryForms.TopIntSmulSubData M} (h : InsertUnionCondition A c c') {y : submonoidEnd_2 Λ M} (hy : y ≤ submonoidEnd_2.coeffEqSupport Λ A) :
    submonoidEnd_2.submonoidEndSub j s c y = submonoidEnd_2.submonoidEndSub j s c' y := by
  refine RealValuedLattice.aEqB_5 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (RealValuedLattice.valueNonneg_8 ..))
  obtain ⟨i, 𝔟, hConstBound, isOpenMemTarget⟩ := submonoidEndBound_19 j y (half_pos hε)
  obtain ⟨G, logSc⟩ : ∃ G, G = submonoidEnd_2.gen Λ (j + i) _ (hConstBound.degreeOfLeN (SaturatedFamily.constEqZero A).1) := ⟨_, rfl⟩
  have hG : RealValuedLattice.rankDistance y G ≤ ε / 2 := by
    rw [logSc, submonoidEnd_2.genIdentity_2 _ hConstBound (SaturatedFamily.constEqZero A).1, ← genIdentity_6, ← inf_eq_left.2 hy]
    exact (RealValuedLattice.relIdentityAddLeAddLe _ _ _).trans isOpenMemTarget
  have d₁ := RealValuedLattice.subBound_4 (submonoidEnd_2.submonoidEndSub j s c).mono (submonoidEnd_2.onePointSubmonoidEndEq j s c) y G
  rw [show submonoidEnd_2.submonoidEndSub j s c G = submonoidEnd_2.submonoidEndSub j s c' G by
    rw [logSc, submonoidEnd_2.genEqSmul, submonoidEnd_2.genEqSmul]
    exact (h.smul (pow_ne_zero _ Λ.q_pos.ne')).wideSupportMonomialEq (matrixNeZero_3 _)
      (SaturatedFamily.iffIffConst.2 fun _ => inf_le_right)] at d₁
  linarith [RealValuedLattice.relBound_4 (submonoidEnd_2.submonoidEndSub j s c y) (submonoidEnd_2.submonoidEndSub j s c' G) (submonoidEnd_2.submonoidEndSub j s c' y),
    RealValuedLattice.supCommInfCommEq y G, RealValuedLattice.subBound_4 (submonoidEnd_2.submonoidEndSub j s c').mono (submonoidEnd_2.onePointSubmonoidEndEq j s c') G y]

theorem submonoidEndIdentity_17 {c : BinaryForms.TopIntSmulSubData M} (hAB : A ⊓ B = ⊥) (hA : L2Filtration.PairingsCancelAt c.z c.z' A)
    (hB : L2Filtration.PairingsCancelAt c.z c.z' B) {x : submonoidEnd_2 Λ M} (hx : ∀ t, x.1 t = (x.1 t ⊓ A) ⊔ (x.1 t ⊓ B)) :
    submonoidEnd_2.submonoidEndSub j s c x ⊓ A = submonoidEnd_2.submonoidEndSub j s c (x ⊓ submonoidEnd_2.coeffEqSupport Λ A) := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  set F := submonoidEnd_2.submonoidEndSub (Λ := Λ) j s c
  have nBound_7 : F (x ⊓ submonoidEnd_2.coeffEqSupport Λ A) ≤ A := (F.mono inf_le_right).trans (submonoidEndEqA j s hA).le
  have hSubmonoidEndEqMono : F (x ⊓ submonoidEnd_2.coeffEqSupport Λ B) ≤ B := (F.mono inf_le_right).trans (submonoidEndEqA j s hB).le
  have split : ∀ {P Q : M.Sub Unit}, P ≤ A → Q ≤ B → val (P ⊔ Q) = val P + val Q :=
    fun {P Q} hP hQ => by
      have := RealValuedLattice.val_sup_add_val_inf P Q
      rwa [le_bot_iff.1 ((inf_le_inf hP hQ).trans hAB.le), CompleteRankLattice.val_bot, add_zero] at this
  have hvalImpl : val x = val (x ⊓ submonoidEnd_2.coeffEqSupport Λ A) + val (x ⊓ submonoidEnd_2.coeffEqSupport Λ B) := by
    refine tendsto_nhds_unique tendsto_const_nhds
      (((submonoidEnd_2.tendstoGt_2 x _).add (submonoidEnd_2.tendstoGt_2 x _)).congr fun t => ?_)
    show val (x.1 t ⊓ A) + val (x.1 t ⊓ B) = val x
    rw [← split inf_le_right inf_le_right, ← hx, submonoidEnd_2.aevalEqEval_2]
  have hsup : F (x ⊓ submonoidEnd_2.coeffEqSupport Λ A) ⊔ F (x ⊓ submonoidEnd_2.coeffEqSupport Λ B) = F x := by
    refine RealValuedLattice.aEqB_3 (sup_le (F.mono inf_le_left) (F.mono inf_le_left)) ?_
    rw [split nBound_7 hSubmonoidEndEqMono, submonoidEnd_2.onePointSubmonoidEndEq, submonoidEnd_2.onePointSubmonoidEndEq, submonoidEnd_2.onePointSubmonoidEndEq, hvalImpl]
  rw [← hsup, sup_inf_assoc_of_le _ nBound_7,
    le_bot_iff.1 ((inf_le_inf_right A hSubmonoidEndEqMono).trans (inf_comm B A ▸ hAB).le), sup_bot_eq]

theorem stepIdentity_43 {e c c' : BinaryForms.TopIntSmulSubData M} (ξ : submonoidEnd Λ M) (hξ : ∀ t, L2Filtration.PairingsCancelOnSteps e.z e.z' (ξ.ringHomBound t))
    (hc : L2Filtration.PairingsCancelOnSteps e.z e.z' c.z ∧ L2Filtration.PairingsCancelOnSteps e.z e.z' c.z')
    (hc' : L2Filtration.PairingsCancelOnSteps e.z e.z' c'.z ∧ L2Filtration.PairingsCancelOnSteps e.z e.z' c'.z')
    {m : ℤ} (h : ∀ t, c.z.step t ⊓ iteratedPreimage e m = c'.z.step t ⊓ iteratedPreimage e m ∧
      c.z'.step t ⊓ iteratedPreimage e m = c'.z'.step t ⊓ iteratedPreimage e m) (t : ℝ) :
    (ξ.subInProof_12 j s c).step t ⊓ iteratedPreimage e m = (ξ.subInProof_12 j s c').step t ⊓ iteratedPreimage e m := by
  have equivPerm := c.topInProof.matrixNonposMatrixIdentity_2 e.topInProof hc.1 hc.2
  have hTopIdentity_5 := c'.topInProof.matrixNonposMatrixIdentity_2 e.topInProof hc'.1 hc'.2
  have hx : ∀ u, (ξ.step t).1 u = ((ξ.step t).1 u ⊓ iteratedPreimage e m) ⊔ ((ξ.step t).1 u ⊓ sumMemSubmodule_2 e m) :=
    fun u => sEqIteratedPreimage (hξ u t) m
  have elimMono : InsertUnionCondition (iteratedPreimage e m) c c' := ⟨iteratedPreimage_3 c.topInProof equivPerm.1 equivPerm.2 m,
    iteratedPreimage_3 c'.topInProof hTopIdentity_5.1 hTopIdentity_5.2 m, fun u => (h u).1, fun u => (h u).2⟩
  show submonoidEnd_2.submonoidEndSub j s c (ξ.step t) ⊓ _ = submonoidEnd_2.submonoidEndSub j s c' (ξ.step t) ⊓ _
  rw [submonoidEndIdentity_17 j s (iteratedPreimageEqBot_2 e m) elimMono.comapBound (iteratedPreimageHz c.topInProof equivPerm.1 equivPerm.2 m) hx,
    submonoidEndIdentity_17 j s (iteratedPreimageEqBot_2 e m) elimMono.wideInProof (iteratedPreimageHz c'.topInProof hTopIdentity_5.1 hTopIdentity_5.2 m) hx]
  exact elimMono.submonoidEndSub j s inf_le_right

theorem topHcEq {e c c' : BinaryForms.TopIntSmulSubData M} {cs : ℤ → BinaryForms.TopIntSmulSubData M} {k : ℤ → ℤ}
    (hc : SupportMonomialComapBoundStepStep e c cs) (hc' : SupportMonomialComapBoundStepStep e c' fun m => supportMonomial_11 (cs m) (k m)) (ξ : submonoidEnd Λ M)
    (hξ : ∀ t, L2Filtration.PairingsCancelOnSteps e.z e.z' (ξ.ringHomBound t)) (hk : ∀ m, L2Filtration.PairingsCancelOnSteps e.z e.z' (cs m).z ∧
      L2Filtration.PairingsCancelOnSteps e.z e.z' (cs m).z') : ξ.subInProof_12 j s c' = ξ.subInProof_12 j s c := by
  refine L2Filtration.ext (funext fun t => sEqT
    (submonoidEnd.submonoidEndHz ξ j s c' e.topInProof hξ hc'.comapBound.1 hc'.comapBound.2 t)
    (submonoidEnd.submonoidEndHz ξ j s c e.topInProof hξ hc.comapBound.1 hc.comapBound.2 t) fun m _ => ?_)
  rw [stepIdentity_43 j s ξ hξ hc'.comapBound (supportMonomial_12 hc.comapBound (k m)) (fun u =>
      ⟨(hc'.eq m u).1.trans (hc.eq m _).1.symm, (hc'.eq m u).2.trans (hc.eq m _).2.symm⟩) t,
    submonoidEnd.submonoidEndIsomorphicEq ξ j s c (supportMonomial_11 c (k m)) (k m) rfl rfl]

end ArithmeticProofFramework.ResidueGeometry
