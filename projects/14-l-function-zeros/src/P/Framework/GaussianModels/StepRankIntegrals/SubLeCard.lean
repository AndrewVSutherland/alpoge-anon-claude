module
public import P.Framework.GaussianModels.StepRankIntegrals.BotLtStep

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.VolumeRealIooOfLeIInfTheory
open RadialMetricAction FromColsISupSumTheory SubmoduleSystem.Sub FiniteMassSubmoduleSystem
universe u

variable {K : Type} [Field K] {M M' : FiniteMassSubmoduleSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ}

theorem scalarColumnImageBound_10 (w : ρ → K) (Z U : M.Sub Unit) : columnImage w (Z ⊓ U) ≤ Z.pow ρ ⊓ columnImage w U := by
  have hZImpl : columnImage w Z ≤ Z.pow ρ := by
    have := SubmoduleSystem.Sub.arithmeticActionSumMemLe (M := M.toSubmoduleSystem) (Matrix.of fun i (_ : Unit) => w i) Z
    rwa [SubmoduleSystem.Sub.nIdentity] at this
  exact le_inf ((scalarColumnImageInclusion w inf_le_left).trans hZImpl) (scalarColumnImageInclusion w inf_le_right)

theorem cardIdentity_29 (z : M.F) : (subInProof_49 ρ z).firstMoment = Fintype.card ρ * z.firstMoment := by
  rw [L2Filtration.stepIdentity_7, L2Filtration.stepIdentity_7, ← integral_const_mul]
  congr 1 with a
  simp only [stepIdentity_9, subCardEq, subEqCard_2, FiniteMassSubmoduleSystem.subEqCard_3, Fintype.card_unit, Nat.cast_one]
  split_ifs <;> ring

theorem stepBoundInProof_21 [DecidableEq ρ] (hvImpl : GaussianRealCondition v) (z : M.F) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (subInProof_98 hvImpl (fun i => z ⊞₂ y i) β).step b ≤ (subInProof_49 ρ z ⊞₂ subInProof_98 hvImpl y β).step b := by
  rw [stepIdentity_14]
  refine sBound_10 fun i => ?_
  rw [L2Filtration.stepEqIcc, L2Filtration.stepEqIcc]
  refine le_iInf₂ fun b' hb' => ?_
  have hc : b' - β i ∈ Set.Iio (b - β i) := sub_lt_sub_right hb' _
  refine (scalarColumnImageInclusion _ (iInf₂_le _ hc)).trans ?_
  show SubmoduleSystem.Sub.map _ (⨆ a, _) ≤ _
  rw [FiniteMassSubmoduleSystem.submoduleSystemEqSub]
  refine iSup_le fun a => le_iSup_of_le a ((scalarColumnImageBound_10 _ _ _).trans (inf_le_inf le_rfl ?_))
  rw [stepIdentity_14]
  convert scalarColumnImageBound_5 v (fun k => (y k).step (b' - a - β k)) i using 3
  ring

private theorem iteratedPreimageCastSuccLe {ι : Type} [Fintype ι] (C : M.SubAntiAntitoneCastSuccLeSuccData) {S : M.Sub ι}
    (h : ∀ j, (C.c j).pow ι ≤ S ∨ S ≤ (C.c j).pow ι) (T : M.Sub ι) :
    C.subInProof_32 ι (S ⊔ T) ≤ C.subInProof_32 ι S ⊔ C.subInProof_32 ι T := by
  have iteratedPreimage : ∀ j : Fin C.n, (S ⊔ T) ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι ≤
      (S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι) ⊔ (T ⊓ (C.c j.castSucc).pow ι ⊔ (C.c
          j.succ).pow ι) := by
    intro j
    refine sup_le ?_ (le_sup_right.trans le_sup_left)
    rcases h j.castSucc with hj | hj
    · exact le_sup_of_le_left (le_sup_of_le_left (inf_le_right.trans (le_inf hj le_rfl)))
    · rw [sup_inf_assoc_of_le T hj]
      exact sup_le_sup (le_sup_of_le_left (le_inf le_rfl hj)) le_sup_left
  refine CompleteMeasuredSubmoduleSystem.liftIff.1 ?_
  refine le_of_le_of_eq ?_ (CompleteMeasuredSubmoduleSystem.liftIdentity_3 _ _).symm
  refine SubmoduleSystem.Sub.iffIffConst.2 fun x hx => ?_
  have := fun j => Submodule.mem_sup.1 (SubmoduleSystem.Sub.iffIffConst.1 (iteratedPreimage j) ((C.liftIffSubmoduleSystem _ x).1 hx j))
  choose a ha b hb hab using this
  refine Submodule.mem_sup.2 ⟨fun p => a p.2.2 p.1, (C.liftIffSubmoduleSystem S _).2 ha,
    fun p => b p.2.2 p.1, (C.liftIffSubmoduleSystem T _).2 hb, funext fun p => ?_⟩
  obtain ⟨i, u, j⟩ := p
  cases u
  exact congrFun (hab j) i

omit [Fintype κ] in
theorem mapLeMonoLe (d : LaxHom M M') (U : κ → M.Sub Unit) :
    columnSpan v (fun i => d.app Unit (U i)) ≤ d.app ρ (columnSpan v U) :=
  sBound_10 fun i => (d.map_le _ (U i)).trans ((d.app ρ).mono (scalarColumnImageBound_5 v U i))

omit [Fintype κ] in
theorem transEqLe_2 (d : LaxHom M M') (U : κ → M.Sub Unit) :
    rank (columnSpan v fun i => d.app Unit (U i)) ≤ rank (columnSpan v U) :=
  (powLePowLeftSuccLeSuccLe (mapLeMonoLe d U)).trans_eq (d.rank_app ρ _)

theorem subIdentityMonoLe_2 {ι : Type} [Fintype ι] (C : M.SubAntiAntitoneCastSuccLeSuccData) {t : Matrix ρ ι K}
    (gEqInl : ∀ N : FiniteMassSubmoduleSystem.{u} K, (⊤ : N.Sub ι).map t = ⊤) {S : M.Sub ι}
    (h : ∀ j, (C.c j).pow ι ≤ S ∨ S ≤ (C.c j).pow ι) : C.subInProof_32 ρ (S.map t) ≤ (C.subInProof_32 ι S).map t := by
  have hSubInProof_5 : ∀ {μ : Type} [Fintype μ] (A : M.Sub μ), rank (C.subInProof_32 μ
      A) = rank A := fun A => C.valueNonnegPolynomialLe.rank_app _ A
  have finitePlaceMaximalIdealInjEq : ∀ {N : FiniteMassSubmoduleSystem.{u} K} {A B : N.Sub ρ}, A ≤ B → rank B ≤ rank A → A = B :=
    fun l e => eq_of_le_of_not_lt l fun hlt => (strictMono_rank hlt).not_ge e
  have ker : ∀ N : FiniteMassSubmoduleSystem.{u} K,
      rank ((⊥ : N.Sub ρ).comap t) = Fintype.card ι * N.mass - Fintype.card ρ * N.mass := by
    intro N
    have := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker t (⊤ : N.Sub ι)
    rw [gEqInl N, top_inf_eq, rank_top_eq_card_mul_mass, rank_top_eq_card_mul_mass] at this
    linarith
  have hbot : C.subInProof_32 ρ ⊥ = ⊥ := (finitePlaceMaximalIdealInjEq bot_le (by rw [hSubInProof_5, FiniteMassSubmoduleSystem.rank_bot, FiniteMassSubmoduleSystem.rank_bot])).symm
  have hENNRealGt : C.grImpl.mass = M.mass := by rw [FiniteMassSubmoduleSystem.mass, ← C.valueNonnegPolynomialLe.app_top Unit]; exact hSubInProof_5 _
  have hY := SubmoduleSystem.Sub.algebraMapEqI t S
  have hComapSubmoduleEqSubmoduleSystem : ((S.map t).comap t).map t = S.map t := by rw [SubmoduleSystem.Sub.comapSubmoduleEqSub, gEqInl M, top_inf_eq]
  have hResIdentity_3 := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker t ((S.map t).comap t)
  rw [hComapSubmoduleEqSubmoduleSystem, inf_eq_right.2 (le_sup_right.trans hY.ge)] at hResIdentity_3
  have hMulMemDep := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker t (C.subInProof_32 ι ((S.map t).comap t))
  have hi : rank (C.subInProof_32 ι ((S.map t).comap t) ⊓ SubmoduleSystem.Sub.comap t ⊥) ≤ rank ((⊥ : C.grImpl.Sub ρ).comap t) :=
    powLePowLeftSuccLeSuccLe inf_le_right
  rw [ker, hENNRealGt, ← ker M] at hi
  have hle : (C.subInProof_32 ι ((S.map t).comap t)).map t ≤ C.subInProof_32 ρ (S.map t) :=
    (C.liftIffLiftIdentityLe t _).trans_eq (by rw [hComapSubmoduleEqSubmoduleSystem])
  rw [← finitePlaceMaximalIdealInjEq hle (by rw [hSubInProof_5] at hMulMemDep ⊢; linarith), hY]
  have hK : C.subInProof_32 ι ((⊥ : M.Sub ρ).comap t) ≤ (⊥ : C.grImpl.Sub ρ).comap t := by
    simpa [hbot] using C.comapSubmoduleBound_4 t (⊥ : M.Sub ρ)
  refine (SubmoduleSystem.Sub.monoIdentity t (iteratedPreimageCastSuccLe C h _)).trans ?_
  rw [SubmoduleSystem.Sub.subDirectSumSubmodules]
  exact sup_le le_rfl ((SubmoduleSystem.Sub.monoIdentity t hK).trans ((SubmoduleSystem.Sub.comapSubmoduleLeB t ⊥).trans bot_le))

theorem leAntisymmImageGt [DecidableEq ρ] (hvImpl : GaussianRealCondition v) (C : M.SubAntiAntitoneCastSuccLeSuccData) {U : κ → M.Sub Unit}
    (h : ∀ j, (∀ i, C.c j ≤ U i) ∨ ∀ i, U i ≤ C.c j) :
    rank (columnSpan v fun i => C.subInProof_32 Unit (U i)) = rank (columnSpan v U) := by
  refine le_antisymm (transEqLe_2 C.valueNonnegPolynomialLe U) ?_
  have hspanImpl : ∀ {N : FiniteMassSubmoduleSystem.{u} K} (W : κ → N.Sub Unit),
      columnSpan v W = (SubmoduleSystem.Sub.pi W).map (Matrix.of fun k (p : Unit × κ) => (v k p.2 : K)) :=
    fun W => submoduleSystemIdentity_2 (Matrix.of fun k i => (v k i : K)) W
  have gEqInl : ∀ N : FiniteMassSubmoduleSystem.{u} K,
      (⊤ : N.Sub (Unit × κ)).map (Matrix.of fun k (p : Unit × κ) => (v k p.2 :
          K)) = ⊤ := fun N => by
    convert topIdentityImp (M := N) hvImpl using 1
    rw [hspanImpl]
    exact congrArg _ SubmoduleSystem.Sub.subEqTop_7.symm
  have hcomp : ∀ j, (C.c j).pow (Unit × κ) ≤ SubmoduleSystem.Sub.pi U ∨ SubmoduleSystem.Sub.pi U ≤ (C.c j).pow (Unit ×
      κ) := fun j =>
    (h j).imp (fun hj x hx => SubmoduleSystem.Sub.submoduleSystemIff.2 fun i => hj i (SubmoduleSystem.Sub.aevalMemSubmodule_3.1 hx ((), i)))
      (fun hj x hx => SubmoduleSystem.Sub.aevalMemSubmodule_3.2 fun p => hj p.2 (SubmoduleSystem.Sub.submoduleSystemIff.1 hx p.2))
  have hpi : C.subInProof_32 (Unit × κ) (SubmoduleSystem.Sub.pi U) ≤ SubmoduleSystem.Sub.pi fun i => C.subInProof_32 Unit (U i) := by
    rw [SubmoduleSystem.Sub.subEqUniv (fun i => C.subInProof_32 Unit (U i))]
    refine Finset.le_inf fun i _ => ((C.subInProof_32 _).mono ?_).trans (C.comapSubmoduleBound_4 _ _)
    exact (SubmoduleSystem.Sub.subEqUniv U).le.trans (Finset.inf_le (Finset.mem_univ i))
  rw [hspanImpl, hspanImpl]
  exact (C.valueNonnegPolynomialLe.rank_app ρ _).symm.le.trans
    ((powLePowLeftSuccLeSuccLe (subIdentityMonoLe_2 C gEqInl hcomp)).trans (powLePowLeftSuccLeSuccLe (SubmoduleSystem.Sub.monoIdentity _ hpi)))

theorem subLeCard_2 [DecidableEq ρ] (hvImpl : GaussianRealCondition v) (C : M.SubAntiAntitoneCastSuccLeSuccData) {U : κ → M.Sub Unit}
    {A B : M.Sub Unit} (hB : ∀ i, B ≤ U i) (hA : ∀ i, U i ≤ A) (h : ∀ j, C.c j ≤ B ∨ B ≤ C.c j) :
    rank (columnSpan v U) - rank (columnSpan v fun i => C.subInProof_32 Unit (U i)) ≤ Fintype.card κ * (rank A - rank B) := by
  have hconst := leAntisymmImageGt (v := v) hvImpl C (U := fun _ : κ => B)
    fun j => (h j).imp (fun l _ => l) (fun l _ => l)
  have hsum := Finset.sum_le_card_nsmul Finset.univ (fun i => rank (U i) - rank B) _
    fun i _ => sub_le_sub_right (powLePowLeftSuccLeSuccLe (hA i)) _
  rw [Finset.card_univ, nsmul_eq_mul] at hsum
  linarith [subLeSum_2 v U (fun _ => B) hB,
    powLePowLeftSuccLeSuccLe (monotoneInProof_11 v fun i => (C.subInProof_32 Unit).mono (hB i))]

end ArithmeticProofFramework.VolumeRealIooOfLeIInfTheory
