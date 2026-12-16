module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings
public import P.Framework.SubmoduleSystems.FiniteMassSystems.Lift

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ZeroFreeHalfPlane.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O}

structure PairConditionAboveSubOrderIsoData (B : PairCondition 𝔽 O M P 𝔓) where
  N : FiniteMassSubmoduleSystem.{0} O
  above : ∀ {κ : Type} [Fintype κ], N.Sub κ ↪o B.T.Sub κ
  range : ∀ {κ : Type} [Fintype κ] (S : B.T.Sub κ),
    (∃ X, above X = S) ↔ S ∈ B.T.C κ ∧ ToOrderEmbeddingOfMapLEIffTheory.low B.T κ ≤ S ∧ S ≤ B.T.o.pow κ
  logLeNatAbs : ∀ {κ : Type} [Fintype κ] (X : N.Sub κ), FiniteMassSubmoduleSystem.rank X = B.T.localRank (above X)
  map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (X : N.Sub κ),
    above (X.map t) = B.optionEquivLeftEqAeval_3 t (above X) ⊔ ToOrderEmbeddingOfMapLEIffTheory.low B.T κ'
  comap : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (X : N.Sub κ'),
    above (X.comap t) = B.isRelPrimeBind t (above X) ⊓ B.T.o.pow κ

namespace OfMapLEIffOrderEmbeddingTheory

variable (B : PairCondition 𝔽 O M P 𝔓) {ι ι' : Type} [Fintype ι] [Fintype ι']

theorem selIdentity_9 {κ ι : Type} (f : κ → ι) : selImpl O f = toidealMvPowerSeries (selImpl ℤ f) := by
  ext k i
  simp [selImpl, toidealMvPowerSeries, Matrix.map_apply, apply_ite]

theorem isoIdentity (U : B.isoInProof.toSubmoduleSystem.Sub Unit) : B.iso ι (U.pow ι) = (B.iso Unit U).pow ι := by
  rw [SubmoduleSystem.Sub.powEqENNReal, SubmoduleSystem.Sub.powEqENNReal, map_finset_inf]
  refine Finset.inf_congr rfl fun i _ => ?_
  rw [Function.comp_apply, selIdentity_9, B.matrixSub_5]

@[reducible] def strictIso : CompleteMeasuredSubmoduleSystem.{0} O where
  toMeasuredSubmoduleSystem := B.isoInProof
  strict := by
    intro κ _ A A' h
    rw [← B.hRelIdentity_4] at h
    exact (B.iso κ).le_iff_le.1 (B.T.strict h)
  complete :=
    { up := by
        intro κ _ A hA hfin
        obtain ⟨C, h0, h1⟩ := B.T.complete.up (fun n => B.iso κ (A n))
          (fun m n hmn => (B.iso κ).monotone (hA hmn)) (by simpa only [B.hRelIdentity_4] using hfin)
        refine ⟨(B.iso κ).symm C, fun n => ?_, ?_⟩
        · rw [← B.hRelIdentity_4, OrderIso.apply_symm_apply]
          exact h0 n
        · simpa only [← B.hRelIdentity_4, OrderIso.apply_symm_apply] using h1
      down := by
        intro κ _ A hA hfin
        obtain ⟨C, h0, h1⟩ := B.T.complete.down (fun n => B.iso κ (A n))
          (fun m n hmn => (B.iso κ).monotone (hA hmn)) (by simpa only [B.hRelIdentity_4] using hfin)
        refine ⟨(B.iso κ).symm C, fun n => ?_, ?_⟩
        · rw [← B.hRelIdentity_4, OrderIso.apply_symm_apply]
          exact h0 n
        · simpa only [← B.hRelIdentity_4, OrderIso.apply_symm_apply] using h1 }

abbrev subInProof_48 : B.isoInProof.toSubmoduleSystem.Sub Unit := (B.iso Unit).symm B.T.o

abbrev subInProof_39 : B.isoInProof.toSubmoduleSystem.Sub Unit := (B.iso Unit).symm (B.T.scale 1 B.T.o)

theorem isoMonotoneLe : subInProof_39 B ≤ subInProof_48 B := (B.iso Unit).symm.monotone ToOrderEmbeddingOfMapLEIffTheory.powBoundZeroLeOneLe

theorem strictIsoDistinct : (strictIso B).rel (subInProof_48 B) (subInProof_39 B) ≠ ∞ := by
  show B.isoInProof.rel _ _ ≠ ∞
  rw [← B.hRelIdentity_4, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
  exact ToOrderEmbeddingOfMapLEIffTheory.relDistinct_3

abbrev strictIso_2 : FiniteMassSubmoduleSystem.{0} O := (strictIso B).sNeMass (subInProof_48 B) (subInProof_39 B) (isoMonotoneLe B) (strictIsoDistinct B)

def valuationIdentity_6 : (strictIso_2 B).Sub ι ↪o B.T.Sub ι :=
  OrderEmbedding.ofMapLEIff (fun X => B.iso ι ((MapRelIffMapInfTheory.up ι).symm (CompleteMeasuredSubmoduleSystem.lift X)))
    fun _ _ => (B.iso ι).le_iff_le.trans ((MapRelIffMapInfTheory.up ι).symm.le_iff_le.trans CompleteMeasuredSubmoduleSystem.liftIff)

theorem valuationIdentityEqIso (X : (strictIso_2 B).Sub ι) :
    valuationIdentity_6 B X = B.iso ι ((MapRelIffMapInfTheory.up ι).symm (CompleteMeasuredSubmoduleSystem.lift X)) := rfl

theorem valuationIdentityEqLow : valuationIdentity_6 B (⊥ : (strictIso_2 B).Sub ι) = ToOrderEmbeddingOfMapLEIffTheory.low B.T ι := by
  rw [valuationIdentityEqIso, CompleteMeasuredSubmoduleSystem.liftEqSucc, ← MapRelIffMapInfTheory.powLeAdd_3, OrderIso.symm_apply_apply, isoIdentity,
    OrderIso.apply_symm_apply]
  exact ToOrderEmbeddingOfMapLEIffTheory.lowIdentity_13.symm

theorem valuationIdentityIdentity_40 : valuationIdentity_6 B (⊤ : (strictIso_2 B).Sub ι) = B.T.o.pow ι := by
  rw [valuationIdentityEqIso, CompleteMeasuredSubmoduleSystem.liftEqCastSucc, ← MapRelIffMapInfTheory.powLeAdd_3, OrderIso.symm_apply_apply, isoIdentity,
    OrderIso.apply_symm_apply]

theorem valuationIdentityIdentity_35 (X Y : (strictIso_2 B).Sub ι) : valuationIdentity_6 B (X ⊓ Y) = valuationIdentity_6 B X ⊓ valuationIdentity_6 B Y := by
  rw [valuationIdentityEqIso, valuationIdentityEqIso, valuationIdentityEqIso, CompleteMeasuredSubmoduleSystem.infinitePlaceEqFinrank, OrderIso.map_inf, OrderIso.map_inf]

theorem valuationIdentityIdentity_38 (X Y : (strictIso_2 B).Sub ι) : valuationIdentity_6 B (X ⊔ Y) = valuationIdentity_6 B X ⊔ valuationIdentity_6 B Y := by
  rw [valuationIdentityEqIso, valuationIdentityEqIso, valuationIdentityEqIso, CompleteMeasuredSubmoduleSystem.liftIdentity_3, OrderIso.map_sup, OrderIso.map_sup]

theorem valuationIdentityIdentity_33 (t : Matrix ι' ι O) (X : (strictIso_2 B).Sub ι) :
    valuationIdentity_6 B (X.map t) = B.optionEquivLeftEqAeval_3 t (valuationIdentity_6 B X) ⊔ ToOrderEmbeddingOfMapLEIffTheory.low B.T ι' := by
  obtain ⟨Y, hY⟩ := (MapRelIffMapInfTheory.up ι).surjective (CompleteMeasuredSubmoduleSystem.lift X)
  rw [valuationIdentityEqIso, valuationIdentityEqIso, CompleteMeasuredSubmoduleSystem.liftIdentity, ← hY, ← MapRelIffMapInfTheory.mapMatrixIdentity_4, ← MapRelIffMapInfTheory.powLeAdd_3,
    ← OrderIso.map_sup, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply, OrderIso.map_sup, isoIdentity,
    OrderIso.apply_symm_apply, ← ToOrderEmbeddingOfMapLEIffTheory.lowIdentity_13]
  simp only [PairCondition.optionEquivLeftEqAeval_3, OrderIso.symm_apply_apply]

theorem valuationIdentityIdentity_42 (t : Matrix ι' ι O) (X : (strictIso_2 B).Sub ι') :
    valuationIdentity_6 B (X.comap t) = B.isRelPrimeBind t (valuationIdentity_6 B X) ⊓ B.T.o.pow ι := by
  obtain ⟨Y, hY⟩ := (MapRelIffMapInfTheory.up ι').surjective (CompleteMeasuredSubmoduleSystem.lift X)
  rw [valuationIdentityEqIso, valuationIdentityEqIso, CompleteMeasuredSubmoduleSystem.liftIdentity_6, ← hY, ← MapRelIffMapInfTheory.comapSubmoduleIdentity_17, ← MapRelIffMapInfTheory.powLeAdd_3,
    ← OrderIso.map_inf, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply, OrderIso.map_inf, isoIdentity,
    OrderIso.apply_symm_apply]
  simp only [PairCondition.isRelPrimeBind, OrderIso.symm_apply_apply]

theorem relEqSubmoduleMembership (X Y : (strictIso_2 B).Sub ι) : B.T.rel (valuationIdentity_6 B X) (valuationIdentity_6 B Y) = (strictIso_2 B).rel X Y := by
  rw [valuationIdentityEqIso, valuationIdentityEqIso, B.hRelIdentity_4, CompleteMeasuredSubmoduleSystem.relIdentity_23, ← MapRelIffMapInfTheory.relIdentity_16 B.isoInProof, OrderIso.apply_symm_apply,
    OrderIso.apply_symm_apply]

theorem spaceNeZero {S : B.T.Sub ι} (hlowImpl : ToOrderEmbeddingOfMapLEIffTheory.low B.T ι ≤ S) (ho : S ≤ B.T.o.pow ι) :
    ∃ X : (strictIso_2 B).Sub ι, valuationIdentity_6 B X = S := by
  have h1 : (subInProof_39 B).pow ι ≤ (B.iso ι).symm S := by
    rw [← (B.iso ι).le_iff_le, isoIdentity, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply,
      ← ToOrderEmbeddingOfMapLEIffTheory.lowIdentity_13]
    exact hlowImpl
  have h2 : (B.iso ι).symm S ≤ (subInProof_48 B).pow ι := by
    rw [← (B.iso ι).le_iff_le, isoIdentity, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
    exact ho
  refine ⟨CompleteMeasuredSubmoduleSystem.finrankBound (isoMonotoneLe B) (strictIsoDistinct B) (MapRelIffMapInfTheory.up ι ((B.iso ι).symm S)), ?_⟩
  rw [valuationIdentityEqIso, CompleteMeasuredSubmoduleSystem.liftIdentity_4, ← MapRelIffMapInfTheory.powLeAdd_3, ← MapRelIffMapInfTheory.powLeAdd_3,
    inf_eq_left.2 ((MapRelIffMapInfTheory.up ι).monotone h2), sup_eq_left.2 ((MapRelIffMapInfTheory.up ι).monotone h1),
    OrderIso.symm_apply_apply, OrderIso.apply_symm_apply]

theorem orderIsoMem : B.T.o.pow ι ∈ B.T.C ι := B.T.L_le_C ι (B.T.pow_mem ι)

def idealInclusion (ι : Type) [Fintype ι] : Set ((strictIso_2 B).Sub ι) := {X | valuationIdentity_6 B X ∈ B.T.C ι}

theorem submoduleMembershipValuation : SubmoduleSystem.SubBotInfAppData (M := (strictIso_2 B).toSubmoduleSystem) (idealInclusion B) where
  bot := by
    intro κ _
    show valuationIdentity_6 B (⊥ : (strictIso_2 B).Sub κ) ∈ B.T.C κ
    rw [valuationIdentityEqLow]
    exact ToOrderEmbeddingOfMapLEIffTheory.lowMembership
  inf := by
    intro κ _ X Y hX hY
    show valuationIdentity_6 B (X ⊓ Y) ∈ B.T.C κ
    rw [valuationIdentityIdentity_35]
    exact (B.T.C κ).inf_mem hX hY
  sup := by
    intro κ _ X Y hX hY
    show valuationIdentity_6 B (X ⊔ Y) ∈ B.T.C κ
    rw [valuationIdentityIdentity_38]
    exact (B.T.C κ).sup_mem hX hY
  map := by
    intro κ κ' _ _ t X hX
    show valuationIdentity_6 B (X.map t) ∈ B.T.C κ'
    rw [valuationIdentityIdentity_33]
    exact (B.T.C κ').sup_mem (B.matrixInProof_159 t _ hX) ToOrderEmbeddingOfMapLEIffTheory.lowMembership
  comap := by
    intro κ κ' _ _ t X hX
    show valuationIdentity_6 B (X.comap t) ∈ B.T.C κ
    rw [valuationIdentityIdentity_42, inf_comm]
    exact B.matrixInProof_308 t _ (orderIsoMem B) _ hX

theorem strictIsoSub (ι : Type) [Fintype ι] : RealValuedLattice.isAlgClosedIsLocalRing (L := (strictIso_2 B).Sub ι) (idealInclusion B ι) ⊆ idealInclusion B ι := by
  intro X hX
  have hε : ∀ n : ℕ, ∃ Y ∈ idealInclusion B ι, RealValuedLattice.rankDistance X Y < 1 / ((n : ℝ) + 1) := fun n =>
    hX _ Nat.one_div_pos_of_nat
  choose Y hY hd using hε
  have hL : ∀ n, valuationIdentity_6 B (Y n) ∈ B.T.L ι := by
    intro n
    have h1 : ToOrderEmbeddingOfMapLEIffTheory.low B.T ι ≤ valuationIdentity_6 B (Y n) :=
      (valuationIdentityEqLow B).symm.trans_le ((valuationIdentity_6 B).monotone bot_le)
    have h2 := B.T.sup_scale_mem_L 1 (valuationIdentity_6 B (Y n)) (hY n)
    rwa [sup_eq_left.2 h1] at h2
  refine B.T.L_le_C ι (B.T.closed (fun n => valuationIdentity_6 B (Y n)) (valuationIdentity_6 B X) hL ?_)
  simp only [relEqSubmoduleMembership]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) ?_ (fun _ => zero_le) (fun n => ?_)
  · simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  · rw [FiniteMassSubmoduleSystem.relEqENNReal_2, FiniteMassSubmoduleSystem.relEqENNReal_2,
      ← ENNReal.ofReal_add (RealValuedLattice.relNonneg _ _) (RealValuedLattice.relNonneg _ _), ← RealValuedLattice.relIdentity_2, RealValuedLattice.supCommInfCommEq]
    exact ENNReal.ofReal_le_ofReal (hd n).le

def relGtSubRel : FiniteMassSubmoduleSystem.{0} O :=
  FiniteMassSubmoduleSystem.subringLinearMap (MeasuredSubmoduleSystem.subringLinearMap _ _ (FiniteMassSubmoduleSystem.relGt (submoduleMembershipValuation B))) (FiniteMassSubmoduleSystem.subRel (submoduleMembershipValuation B) (strictIsoSub B))

def subInProof_179 {κ : Type} [Fintype κ] : (relGtSubRel B).Sub κ ↪o B.T.Sub κ :=
  OrderEmbedding.ofMapLEIff (fun X => valuationIdentity_6 B ((submoduleMembershipValuation B).mvPolynomialIdentity_12.app κ X)) fun _ _ =>
    (valuationIdentity_6 B).le_iff_le.trans Iff.rfl

theorem valuationIdentityIdentity_88 {κ : Type} [Fintype κ] (X : (relGtSubRel B).Sub κ) :
    subInProof_179 B X = valuationIdentity_6 B ((submoduleMembershipValuation B).mvPolynomialIdentity_12.app κ X) := rfl

end OfMapLEIffOrderEmbeddingTheory

open OfMapLEIffOrderEmbeddingTheory in
theorem aboveRange (B : PairCondition 𝔽 O M P 𝔓) : Nonempty (PairConditionAboveSubOrderIsoData B) := by
  refine ⟨{ N := relGtSubRel B, above := subInProof_179 B, range := ?_, logLeNatAbs := ?_, map := ?_, comap := ?_ }⟩
  · intro κ _ S
    constructor
    · rintro ⟨X, rfl⟩
      have hX : (submoduleMembershipValuation B).mvPolynomialIdentity_12.app κ X ∈ idealInclusion B κ := by
        rw [← (submoduleMembershipValuation B).rangeIdentity_16]
        exact ⟨X, rfl⟩
      refine ⟨hX, ?_, ?_⟩
      · exact (valuationIdentityEqLow B).symm.trans_le ((valuationIdentity_6 B).monotone bot_le)
      · exact ((valuationIdentity_6 B).monotone le_top).trans_eq (valuationIdentityIdentity_40 B)
    · rintro ⟨hS, hlowImpl, ho⟩
      obtain ⟨X', hX'⟩ := spaceNeZero B hlowImpl ho
      have hmem : X' ∈ idealInclusion B κ := by
        show valuationIdentity_6 B X' ∈ B.T.C κ
        rw [hX']
        exact hS
      rw [← (submoduleMembershipValuation B).rangeIdentity_16] at hmem
      obtain ⟨X, rfl⟩ := hmem
      exact ⟨X, hX'⟩
  · intro κ _ X
    show ((strictIso_2 B).rel ((submoduleMembershipValuation B).mvPolynomialIdentity_12.app κ X) ⊥).toReal =
      B.T.localRank (valuationIdentity_6 B ((submoduleMembershipValuation B).mvPolynomialIdentity_12.app κ X))
    rw [← relEqSubmoduleMembership, valuationIdentityEqLow]
    rfl
  · intro κ κ' _ _ t X
    rw [valuationIdentityIdentity_88, valuationIdentityIdentity_88, ← valuationIdentityIdentity_33]
    rfl
  · intro κ κ' _ _ t X
    rw [valuationIdentityIdentity_88, valuationIdentityIdentity_88, ← valuationIdentityIdentity_42]
    rfl

theorem PairConditionAboveSubOrderIsoData.eNNRealLeMetric {B : PairCondition 𝔽 O M P 𝔓} (l : PairConditionAboveSubOrderIsoData B) : l.N.mass = 1 := by
  have htop : l.above (⊤ : l.N.Sub Unit) = B.T.o.pow Unit := by
    refine le_antisymm ((l.range _).1 ⟨⊤, rfl⟩).2.2 ?_
    obtain ⟨X, hX⟩ := (l.range (B.T.o.pow Unit)).2
      ⟨OfMapLEIffOrderEmbeddingTheory.orderIsoMem B, ToOrderEmbeddingOfMapLEIffTheory.lowBound, le_rfl⟩
    rw [← hX]
    exact l.above.monotone le_top
  rw [FiniteMassSubmoduleSystem.mass, l.logLeNatAbs, htop, (ClosedSubmoduleSystem.cardIdentity_5 (T := B.T) (ι := Unit)).2]
  simp

end ArtinLSeries.PlaceApproximation
