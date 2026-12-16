module
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.NonemptyOfIsPushforward2
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.NumberFieldIsGaloisCondition
public import P.Framework.GaussianModels.StepRankIntegrals.CardIdentity2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

theorem cardNeZero_13 (b : Module.Basis D ℚ L) : (Fintype.card D : ℝ) ≠ 0 := by
  haveI := b.index_nonempty
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem submoduleSystemGt_5 (b : Module.Basis D ℚ L) {A : ArithmeticGaussianGeometry} {κ : Type} [Fintype κ] [DecidableEq κ]
    (U : A.M.Sub κ) : DerivationIntermediateFieldCondition b A (SubmoduleSystem.Sub.pi fun _ : D => U) := by
  intro a
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.mp hy
  rw [SubmoduleSystem.Sub.submoduleSystemIff] at hx ⊢
  intro c
  have key : (fun k => arithmeticAction A.M.W (idealMemAdjoin b (a • (1 : Matrix κ κ L))) x (k, c)) =
      ∑ c' : D, b.repr (a * b c') c • fun k => x (k, c') := by
    funext k
    simp [arithmeticActionEqSum, Fintype.sum_prod_type, idealMemAdjoin, Matrix.one_apply, Finset.sum_apply, apply_ite, ite_apply,
      ite_smul, Finset.sum_ite_eq]
  rw [key]
  exact Submodule.sum_mem _ fun c' _ => Submodule.smul_mem _ _ (hx c')

namespace AlgebraicClosureCondition

variable {b : Module.Basis D ℚ L} {A : ArithmeticGaussianGeometry} (H : AlgebraicClosureCondition L b A)

theorem iffOrderHomClassMono_2 {κ : Type} [Fintype κ] {X Y : H.M.Sub κ} : H.e κ X ≤ H.e κ Y ↔ X ≤ Y := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono (H.e κ) h⟩
  have : H.e κ (X ⊓ Y) = H.e κ X := by rw [map_inf, inf_eq_left.mpr h]
  exact inf_eq_left.mp (H.e_inj κ this)

def subInProof_162 (κ : Type) [Fintype κ] (U : A.M.Sub κ) : H.M.Sub κ :=
  letI := Classical.decEq κ
  (H.hSIdentity _ (submoduleSystemGt_5 b U)).choose

theorem submoduleSystemIdentity_51 {κ : Type} [Fintype κ] (U : A.M.Sub κ) : H.e κ (H.subInProof_162 κ U) = SubmoduleSystem.Sub.pi fun _ : D => U :=
  letI := Classical.decEq κ
  (H.hSIdentity _ (submoduleSystemGt_5 b U)).choose_spec

theorem eInjMapInfEq {κ : Type} [Fintype κ] (U V : A.M.Sub κ) :
    H.subInProof_162 κ (U ⊓ V) = H.subInProof_162 κ U ⊓ H.subInProof_162 κ V :=
  H.e_inj κ (by
    rw [map_inf, H.submoduleSystemIdentity_51, H.submoduleSystemIdentity_51, H.submoduleSystemIdentity_51]
    exact SubmoduleSystem.Sub.subIdentity_8 (fun _ => U) (fun _ => V))

theorem sumConstCardUnivEq {κ : Type} [Fintype κ] (U : A.M.Sub κ) : FiniteMassSubmoduleSystem.rank (H.subInProof_162 κ U) = FiniteMassSubmoduleSystem.rank U := by
  have h := H.hCardIdentity (H.subInProof_162 κ U)
  rw [H.submoduleSystemIdentity_51, FiniteMassSubmoduleSystem.submoduleSystemEqSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_left_cancel₀ (cardNeZero_13 b) h).symm

def subInProof_168 (κ : Type) [Fintype κ] : A.M.Sub κ →o H.M.Sub κ :=
  ⟨H.subInProof_162 κ, fun U V h => H.iffOrderHomClassMono_2.mp (by
    rw [H.submoduleSystemIdentity_51, H.submoduleSystemIdentity_51]
    exact SubmoduleSystem.Sub.subBound_5 fun _ => h)⟩

theorem actApp_5 (g : renamingGroup MixedAlphabetIndex) {κ : Type} [Fintype κ] [DecidableEq κ] (X : H.M.Sub κ) :
    DerivationIntermediateFieldCondition b A ((A.act.hom g).app (κ × D) (H.e κ X)) := fun a => by
  rw [← (A.act.hom g).app_map]
  exact (A.act.hom g).mono (H.matrixBound_17 X a)

def subInProof_148 (g : renamingGroup MixedAlphabetIndex) (κ : Type) [Fintype κ] (X : H.M.Sub κ) : H.M.Sub κ :=
  letI := Classical.decEq κ
  (H.hSIdentity _ (H.actApp_5 g X)).choose

theorem actIdentity_13 (g : renamingGroup MixedAlphabetIndex) (κ : Type) [Fintype κ] (X : H.M.Sub κ) :
    H.e κ (H.subInProof_148 g κ X) = (A.act.hom g).app (κ × D) (H.e κ X) :=
  letI := Classical.decEq κ
  (H.hSIdentity _ (H.actApp_5 g X)).choose_spec

def appToFun_3 (g : renamingGroup MixedAlphabetIndex) : H.M.toSubmoduleSystem.Hom H.M.toSubmoduleSystem where
  app κ _ :=
    { toFun := H.subInProof_148 g κ
      map_sup' := fun X Y => H.e_inj κ (by simp only [map_sup, actIdentity_13])
      map_inf' := fun X Y => H.e_inj κ (by simp only [map_inf, actIdentity_13])
      map_top' := H.e_inj κ (by simp only [map_top, actIdentity_13])
      map_bot' := H.e_inj κ (by simp only [map_bot, actIdentity_13]) }
  app_map t X := H.e_inj _ (by
    show H.e _ (H.subInProof_148 g _ (X.map t)) = H.e _ ((H.subInProof_148 g _ X).map t)
    rw [actIdentity_13, H.e_map, H.e_map, actIdentity_13, (A.act.hom g).app_map])
  app_comap t X := H.e_inj _ (by
    show H.e _ (H.subInProof_148 g _ (X.comap t)) = H.e _ ((H.subInProof_148 g _ X).comap t)
    rw [actIdentity_13, H.matrixSub, H.matrixSub, actIdentity_13, (A.act.hom g).app_comap])

def subgroupEquiv_17 : FiniteMassSubmoduleSystem.ClosedAppSubAppData (renamingGroup MixedAlphabetIndex) H.M where
  hom := H.appToFun_3
  one ι _ X := H.e_inj ι (by
    show H.e ι (H.subInProof_148 1 ι X) = H.e ι X
    rw [actIdentity_13, A.act.one])
  mul g h ι _ X := H.e_inj ι (by
    show H.e ι (H.subInProof_148 (g * h) ι X) = H.e ι (H.subInProof_148 g ι (H.subInProof_148 h ι X))
    rw [actIdentity_13, actIdentity_13, actIdentity_13, A.act.mul])
  logLeNatAbs g ι _ X := by
    show FiniteMassSubmoduleSystem.rank (H.subInProof_148 g ι X) = FiniteMassSubmoduleSystem.rank X
    have h := H.hCardIdentity (H.subInProof_148 g ι X)
    rw [actIdentity_13, A.rank_act, H.hCardIdentity] at h
    exact (mul_left_cancel₀ (cardNeZero_13 b) h).symm

theorem supUnivEqISupMapFinsetSupEq {κ J : Type} [Fintype κ] [Fintype J] (X : J → H.M.Sub κ) :
    H.e κ (⨆ j, X j) = ⨆ j, H.e κ (X j) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup, map_finset_sup]
  rfl

theorem submoduleSystemIdentity_42 {ρ : Type} [Fintype ρ] (w : ρ → L) (U : A.M.Sub Unit) :
    H.e ρ (SubmoduleSystem.Sub.columnImage w (H.subInProof_162 Unit U)) =
      ⨆ c : D, SubmoduleSystem.Sub.columnImage (fun k : ρ × D => idealMemAdjoin b (Matrix.of fun r (_ : Unit) => w r) k ((), c)) U := by
  show H.e ρ ((H.subInProof_162 Unit U).map _) = _
  rw [H.e_map, H.submoduleSystemIdentity_51]
  exact (FiniteMassSubmoduleSystem.submoduleSystemIdentity_2 (fun k c => idealMemAdjoin b (Matrix.of fun r (_ : Unit) => w r) k ((), c)) fun _ => U).symm

theorem submoduleSystemIdentity_40 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ L) (U : κ → A.M.Sub Unit) :
    H.e ρ (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i) (H.subInProof_162 Unit (U i))) =
      ⨆ p : κ × D, SubmoduleSystem.Sub.columnImage (fun k => idealMemAdjoin b v k p) (U p.1) := by
  rw [H.supUnivEqISupMapFinsetSupEq, iSup_prod]
  refine iSup_congr fun i => ?_
  rw [H.submoduleSystemIdentity_42]
  rfl

theorem cardEqSubmoduleSystem {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ L) (U : κ → A.M.Sub Unit) :
    (Fintype.card D : ℝ) * FiniteMassSubmoduleSystem.rank (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i) (H.subInProof_162 Unit (U i))) =
      FiniteMassSubmoduleSystem.rank (⨆ p : κ × D, SubmoduleSystem.Sub.columnImage (fun k => idealMemAdjoin b v k p) (U p.1)) := by
  rw [← H.hCardIdentity, H.submoduleSystemIdentity_40]

theorem subgroupEquiv_19 : A.toGaussianGeometry.SubSubgroupEquivTopPairData H.M (H.subInProof_168 Unit) H.subgroupEquiv_17 where
  logLeNatAbs U := H.sumConstCardUnivEq U
  top := H.e_inj Unit (by
    show H.e Unit (H.subInProof_162 Unit ⊤) = H.e Unit ⊤
    rw [H.submoduleSystemIdentity_51, map_top, SubmoduleSystem.Sub.subEqTop_7])
  act g U := H.e_inj Unit (by
    show H.e Unit (H.subInProof_148 g Unit (H.subInProof_162 Unit U)) = H.e Unit (H.subInProof_162 Unit ((A.act.hom g).app Unit U))
    rw [actIdentity_13, H.submoduleSystemIdentity_51, H.submoduleSystemIdentity_51, SubmoduleSystem.Hom.appEqSub])
  pair x x' _ _ a a' := by
    show val (H.subInProof_162 Unit _ ⊓ H.subInProof_162 Unit _) = val (_ ⊓ _)
    rw [← H.eInjMapInfEq, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq, H.sumConstCardUnivEq]
  power := by
    intro m c ρ κ _ _ v x a hx
    apply mul_left_cancel₀ (cardNeZero_13 b)
    exact (H.cardEqSubmoduleSystem v fun i => (A.F (c.pow (x i))).step (a i)).trans
      ((A.power c (idealMemAdjoin b v) (fun p => x p.1) (fun p => a p.1) fun p j => hx p.1 j).trans
        (H.cardEqSubmoduleSystem v fun i => (A.F (PartitionPath.listSum (List.ofFn (x i)))).step (a i)).symm)

end AlgebraicClosureCondition

theorem NumberFieldBasisFinrankActData.nonempty_of_isPushforward (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : ArithmeticGaussianGeometry) : Nonempty (NumberFieldBasisFinrankActData L b A) := by
  obtain ⟨H⟩ := AlgebraicClosureCondition.nonempty_of_isPushforward L b A
  exact ⟨{
    W := H.subgroupEquiv_19.cardIdentity
    e := H.e
    e_inj := H.e_inj
    hCardIdentity := H.hCardIdentity
    e_map := H.e_map
    matrixSub := H.matrixSub
    matrixBound_17 := H.matrixBound_17
    hSIdentity := H.hSIdentity
    eqvInProof_3 := fun g κ _ X => H.actIdentity_13 g κ X
    ext := H.subInProof_168
    zEqW := fun U => H.submoduleSystemIdentity_51 U
    hStepIdentity := fun x a _ => L2Filtration.stepIdentity_2 _ H.subgroupEquiv_19.logLeNatAbs H.subgroupEquiv_19.top _ _ }⟩

end ZeroFreeHalfPlane.Field
