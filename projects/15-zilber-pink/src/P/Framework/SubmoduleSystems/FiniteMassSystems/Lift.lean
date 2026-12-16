module
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas3
public import P.Framework.SubmoduleSystems.FiniteMassSystems.SubOrderIso
public import P.Framework.SubmoduleSystems.FiniteMassSystems.AppBot
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open SubmoduleSystem SubmoduleSystem.Sub

namespace ToOrderEmbeddingOfMapLEIffTheory
variable {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev low (T : ClosedSubmoduleSystem) (ι : Type) [Fintype ι] : T.Sub ι := T.scale 1 (T.o.pow ι)

theorem lowMembership : low T ι ∈ T.C ι := T.scale_mem_C 1 _ ClosedSubmoduleSystem.hSSIdentityMem
theorem lowBound : low T ι ≤ T.o.pow ι := T.scale_le 1 zero_le_one _ ClosedSubmoduleSystem.hSSIdentityMem
theorem submoduleSystemSubMem : T.o ∈ T.C Unit := ClosedSubmoduleSystem.nIdentity T.o ▸ ClosedSubmoduleSystem.hSSIdentityMem
theorem lowIdentity_13 : low T ι = (T.scale 1 T.o).pow ι := ClosedSubmoduleSystem.univIdentitySupIdentityEq 1 submoduleSystemSubMem
theorem lowBound_5 (t : Matrix κ ι ℤ) : (low T ι).map t ≤ low T κ := by
  rw [lowIdentity_13, lowIdentity_13]
  exact arithmeticActionSumMemLe t _
theorem lowIdentity_3 : low T (ι ⊕ κ) = (low T ι).directSum (low T κ) := by
  rw [lowIdentity_13, lowIdentity_13, lowIdentity_13, directSumSubmodulesIdentity_2]
theorem relDistinct_7 {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.rel S (low T ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (ClosedSubmoduleSystem.hSTendstoMem 1 (T.pow_mem ι))).2 (T.relBound_3 ho _)
theorem monoIdentityLe (t : Matrix κ ι ℤ) {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : S.map t ≤ T.o.pow κ :=
  (monoIdentity t ho).trans (arithmeticActionSumMemLe t _)
theorem directSumSubmodulesBound_2 {S : T.Sub ι} {B : T.Sub κ} (ho : S ≤ T.o.pow ι) (ho' : B ≤ T.o.pow κ) :
    S.directSum B ≤ T.o.pow (ι ⊕ κ) :=
  (directSumSubmodulesBound ho ho').trans_eq (directSumSubmodulesIdentity_2 _).symm
theorem hSMem {S : T.Sub ι} (hS : S ∈ T.C ι) : T.subInProof 1 S ∈ T.C ι := (T.C ι).sup_mem hS lowMembership
theorem matrixGt_10 {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.subInProof 1 S ≤ T.o.pow ι := sup_le ho lowBound
theorem sIdentity_30 {S : T.Sub ι} (h : low T ι ≤ S) : T.subInProof 1 S = S := sup_eq_left.2 h

omit [Fintype ι] [Fintype κ] in
private theorem tIdentity_6 (t : Matrix κ ι ℤ) : intMatrixCast ℤ t = t := Matrix.ext fun _ _ => by simp [intMatrixCast]

omit [Fintype ι] [Fintype κ] in
private theorem matrixIdentity_1055 {R : Type} [CommRing R] (t : Matrix κ ι ℤ) :
    (intMatrixCast ℤ t).map (algebraMap ℤ R) = intMatrixCast R t := Matrix.ext fun _ _ => by simp [intMatrixCast]

structure Lift (T : ClosedSubmoduleSystem) (R : Type) [CommRing R] where
  M : FiniteMassSubmoduleSystem.{0} R
  above : ∀ {ι : Type} [Fintype ι], M.Sub ι ↪o T.Sub ι
  range : ∀ {ι} [Fintype ι] (S : T.Sub ι), (∃ X, above X = S) ↔ S ∈ T.C ι ∧ low T ι ≤ S ∧ S ≤ T.o.pow ι
  logLeNatAbs : ∀ {ι} [Fintype ι] (X : M.Sub ι), FiniteMassSubmoduleSystem.rank X = T.localRank (above X)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub ι),
    above (X.map (intMatrixCast R t)) = (above X).map t ⊔ low T κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub κ),
    above (X.comap (intMatrixCast R t)) = (above X).comap t ⊓ T.o.pow ι

namespace Lift
variable {R : Type} [CommRing R] (l : Lift T R)

theorem zModIff (X : l.M.Sub ι) : l.above X ∈ T.C ι := ((l.range _).1 ⟨X, rfl⟩).1
theorem lowBound (X : l.M.Sub ι) : low T ι ≤ l.above X := ((l.range _).1 ⟨X, rfl⟩).2.1
theorem aboveBound (X : l.M.Sub ι) : l.above X ≤ T.o.pow ι := ((l.range _).1 ⟨X, rfl⟩).2.2
theorem subEqCastSucc : l.above (⊤ : l.M.Sub ι) = T.o.pow ι := by
  obtain ⟨X, e⟩ := (l.range (T.o.pow ι)).2 ⟨ClosedSubmoduleSystem.hSSIdentityMem, ToOrderEmbeddingOfMapLEIffTheory.lowBound, le_rfl⟩
  refine (l.aboveBound ⊤).antisymm ?_
  rw [← e]
  exact l.above.monotone le_top
theorem aboveEqLow : l.above (⊥ : l.M.Sub ι) = low T ι := by
  obtain ⟨X, e⟩ := (l.range (low T ι)).2 ⟨lowMembership, le_rfl, ToOrderEmbeddingOfMapLEIffTheory.lowBound⟩
  refine le_antisymm ?_ (l.lowBound ⊥)
  rw [← e]
  exact l.above.monotone bot_le
theorem aboveIdentity (X Y : l.M.Sub ι) : l.above (X ⊔ Y) = l.above X ⊔ l.above Y := by
  obtain ⟨Z, e⟩ := (l.range _).2 ⟨(T.C ι).sup_mem (l.zModIff X) (l.zModIff Y), le_sup_of_le_left (l.lowBound X),
    sup_le (l.aboveBound X) (l.aboveBound Y)⟩
  refine le_antisymm ?_ (sup_le (l.above.monotone le_sup_left) (l.above.monotone le_sup_right))
  rw [← e]
  exact l.above.monotone (sup_le (l.above.le_iff_le.1 (e ▸ le_sup_left)) (l.above.le_iff_le.1 (e ▸ le_sup_right)))
theorem aboveIdentity_2 (X Y : l.M.Sub ι) : l.above (X ⊓ Y) = l.above X ⊓ l.above Y := by
  obtain ⟨Z, e⟩ := (l.range _).2 ⟨(T.C ι).inf_mem (l.zModIff X) (l.zModIff Y), le_inf (l.lowBound X) (l.lowBound Y),
    inf_le_of_left_le (l.aboveBound X)⟩
  refine le_antisymm (le_inf (l.above.monotone inf_le_left) (l.above.monotone inf_le_right)) ?_
  rw [← e]
  exact l.above.monotone (le_inf (l.above.le_iff_le.1 (e ▸ inf_le_left)) (l.above.le_iff_le.1 (e ▸ inf_le_right)))
theorem aboveIdentity_3 (X : l.M.Sub ι) (Y : l.M.Sub κ) :
    l.above (X.directSum Y : l.M.Sub (ι ⊕ κ)) = (l.above X).directSum (l.above Y) := by
  have hs : ∀ {α β : Type} (f : α → β), intMatrixCast R (selImpl ℤ f) = selImpl R f := fun f =>
    Matrix.ext fun _ _ => by simp only [intMatrixCast, selImpl, Matrix.map_apply]; split_ifs <;> simp
  rw [directSumSubmodulesEqComap, ← hs, ← hs, l.aboveIdentity_2, l.comap, l.comap, inf_inf_inf_comm, inf_idem, directSumSubmodulesEqComap,
    inf_eq_left.2 (directSumSubmodulesEqComap (l.above X) (l.above Y) ▸ directSumSubmodulesBound_2 (l.aboveBound X) (l.aboveBound Y))]
theorem eNNRealLeMetric : l.M.mass = 1 := by
  rw [FiniteMassSubmoduleSystem.mass, l.logLeNatAbs, l.subEqCastSucc, ClosedSubmoduleSystem.cardIdentity_5.2]
  simp

def isTranscendenceBasisInProof (l : Lift T ℤ) {N : FiniteMassSubmoduleSystem.{0} R} (B : FiniteMassSubmoduleSystem.AppSubMatrixDistribSMulData l.M N) : Lift T R where
  M := N
  above := (B.app _).symm.toOrderEmbedding.trans l.above
  range S := ⟨fun ⟨X, e⟩ => (l.range S).1 ⟨_, e⟩, fun h => let ⟨X, e⟩ := (l.range S).2 h
    ⟨B.app _ X, by simpa using e⟩⟩
  logLeNatAbs X := by
    have e := B.hSubGt _ ((B.app _).symm X)
    rw [OrderIso.apply_symm_apply] at e
    exact e.trans (l.logLeNatAbs _)
  map t X := by
    have e := B.kroneckerMapApplyOneApplyEq (intMatrixCast ℤ t) ((B.app _).symm X)
    rw [OrderIso.apply_symm_apply, matrixIdentity_1055] at e
    simp only [RelEmbedding.coe_trans, Function.comp_apply, OrderIso.coe_toOrderEmbedding, ← e,
      OrderIso.symm_apply_apply, l.map]
  comap t X := by
    have e := B.hAppIdentity (intMatrixCast ℤ t) ((B.app _).symm X)
    rw [OrderIso.apply_symm_apply, matrixIdentity_1055] at e
    simp only [RelEmbedding.coe_trans, Function.comp_apply, OrderIso.coe_toOrderEmbedding, ← e,
      OrderIso.symm_apply_apply, l.comap]
end Lift

theorem powBoundZeroLeOneLe : T.scale 1 T.o ≤ T.o := T.scale_le 1 zero_le_one _ submoduleSystemSubMem
theorem relDistinct_3 : T.rel T.o (T.scale 1 T.o) ≠ ∞ := by
  have h := relDistinct_7 (T := T) (S := T.o.pow Unit) le_rfl
  rwa [lowIdentity_13, ClosedSubmoduleSystem.nIdentity, ClosedSubmoduleSystem.nIdentity] at h

abbrev submoduleMembership_2 (T : ClosedSubmoduleSystem) : FiniteMassSubmoduleSystem.{0} ℤ := T.toCompleteMeasuredSubmoduleSystem.sNeMass T.o (T.scale 1 T.o) powBoundZeroLeOneLe relDistinct_3

def valuationIdentity_6 : (submoduleMembership_2 T).Sub ι ↪o T.Sub ι :=
  OrderEmbedding.ofMapLEIff (fun X => (MapRelIffMapInfTheory.up ι).symm (CompleteMeasuredSubmoduleSystem.lift X)) fun _ _ =>
    (MapRelIffMapInfTheory.up ι).symm.le_iff_le.trans CompleteMeasuredSubmoduleSystem.liftIff

theorem valuationIdentityEqLift (X : (submoduleMembership_2 T).Sub ι) : MapRelIffMapInfTheory.up ι (valuationIdentity_6 X) = CompleteMeasuredSubmoduleSystem.lift X :=
  (MapRelIffMapInfTheory.up ι).apply_symm_apply _
theorem valuationIdentityIdentity_35 (X Y : (submoduleMembership_2 T).Sub ι) : valuationIdentity_6 (X ⊓ Y) = valuationIdentity_6 X ⊓ valuationIdentity_6 Y :=
  (MapRelIffMapInfTheory.up ι).injective (by rw [OrderIso.map_inf, valuationIdentityEqLift, valuationIdentityEqLift, valuationIdentityEqLift, CompleteMeasuredSubmoduleSystem.infinitePlaceEqFinrank])
theorem valuationIdentityIdentity_38 (X Y : (submoduleMembership_2 T).Sub ι) : valuationIdentity_6 (X ⊔ Y) = valuationIdentity_6 X ⊔ valuationIdentity_6 Y :=
  (MapRelIffMapInfTheory.up ι).injective (by rw [OrderIso.map_sup, valuationIdentityEqLift, valuationIdentityEqLift, valuationIdentityEqLift, CompleteMeasuredSubmoduleSystem.liftIdentity_3])
theorem valuationIdentityEqLow : valuationIdentity_6 (⊥ : (submoduleMembership_2 T).Sub ι) = low T ι :=
  (MapRelIffMapInfTheory.up ι).injective (by rw [valuationIdentityEqLift, CompleteMeasuredSubmoduleSystem.liftEqSucc, lowIdentity_13, MapRelIffMapInfTheory.powLeAdd_3])
theorem valuationIdentityIdentity_40 : valuationIdentity_6 (⊤ : (submoduleMembership_2 T).Sub ι) = T.o.pow ι :=
  (MapRelIffMapInfTheory.up ι).injective (by rw [valuationIdentityEqLift, CompleteMeasuredSubmoduleSystem.liftEqCastSucc, MapRelIffMapInfTheory.powLeAdd_3])
theorem valuationIdentityIdentity_33 (t : Matrix κ ι ℤ) (X : (submoduleMembership_2 T).Sub ι) :
    valuationIdentity_6 (X.map t : (submoduleMembership_2 T).Sub κ) = (valuationIdentity_6 X).map t ⊔ low T κ :=
  (MapRelIffMapInfTheory.up κ).injective (by
    rw [valuationIdentityEqLift, CompleteMeasuredSubmoduleSystem.liftIdentity, OrderIso.map_sup, MapRelIffMapInfTheory.mapMatrixIdentity_4, valuationIdentityEqLift, lowIdentity_13, MapRelIffMapInfTheory.powLeAdd_3])
theorem valuationIdentityIdentity_42 (t : Matrix κ ι ℤ) (X : (submoduleMembership_2 T).Sub κ) :
    valuationIdentity_6 (X.comap t : (submoduleMembership_2 T).Sub ι) = (valuationIdentity_6 X).comap t ⊓ T.o.pow ι :=
  (MapRelIffMapInfTheory.up ι).injective (by
    rw [valuationIdentityEqLift, CompleteMeasuredSubmoduleSystem.liftIdentity_6, OrderIso.map_inf, MapRelIffMapInfTheory.comapSubmoduleIdentity_17, valuationIdentityEqLift, MapRelIffMapInfTheory.powLeAdd_3])
theorem relEqSubmoduleMembership (X Y : (submoduleMembership_2 T).Sub ι) : T.rel (valuationIdentity_6 X) (valuationIdentity_6 Y) = (submoduleMembership_2 T).rel X Y := by
  rw [← MapRelIffMapInfTheory.relIdentity_16 T.toMeasuredSubmoduleSystem (valuationIdentity_6 X) (valuationIdentity_6 Y), valuationIdentityEqLift, valuationIdentityEqLift]
  rfl
theorem spaceNeZero {S : T.Sub ι} (h : low T ι ≤ S) (ho : S ≤ T.o.pow ι) : ∃ X : (submoduleMembership_2 T).Sub ι, valuationIdentity_6 X = S := by
  refine ⟨CompleteMeasuredSubmoduleSystem.finrankBound (M := T.toCompleteMeasuredSubmoduleSystem) powBoundZeroLeOneLe relDistinct_3 (MapRelIffMapInfTheory.up ι S), (MapRelIffMapInfTheory.up ι).injective ?_⟩
  rw [valuationIdentityEqLift, CompleteMeasuredSubmoduleSystem.liftIdentity_4, inf_eq_left.2, sup_eq_left.2]
  · rw [← MapRelIffMapInfTheory.powLeAdd_3, ← lowIdentity_13]
    exact (MapRelIffMapInfTheory.up ι).monotone h
  · rw [← MapRelIffMapInfTheory.powLeAdd_3]
    exact (MapRelIffMapInfTheory.up ι).monotone ho

theorem submoduleMembershipValuation : SubBotInfAppData (M := (submoduleMembership_2 T).toSubmoduleSystem) fun ι _ => {X | valuationIdentity_6 X ∈ T.C ι} where
  bot _ _ := by rw [Set.mem_ofPred_eq, valuationIdentityEqLow]; exact lowMembership
  inf hA hB := by rw [Set.mem_ofPred_eq, valuationIdentityIdentity_35]; exact (T.C _).inf_mem hA hB
  sup hA hB := by rw [Set.mem_ofPred_eq, valuationIdentityIdentity_38]; exact (T.C _).sup_mem hA hB
  map t _ hA := by rw [Set.mem_ofPred_eq, valuationIdentityIdentity_33]; exact (T.C _).sup_mem (T.map_mem_C t _ hA) lowMembership
  comap t _ hB := by
    rw [Set.mem_ofPred_eq, valuationIdentityIdentity_42, inf_comm]
    exact T.inf_comap_mem_C t _ ClosedSubmoduleSystem.hSSIdentityMem _ hB

theorem submoduleMembershipSub (ι : Type) [Fintype ι] :
    RealValuedLattice.isAlgClosedIsLocalRing (L := (submoduleMembership_2 T).Sub ι) {X | valuationIdentity_6 X ∈ T.C ι} ⊆ {X | valuationIdentity_6 X ∈ T.C ι} := by
  intro X hX
  choose Y hY hd using fun n : ℕ => hX (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine T.L_le_C ι (T.closed (fun n => valuationIdentity_6 (Y n)) _ (fun n => ?_) ?_)
  · have hw := T.sup_scale_mem_L 1 _ (hY n)
    rwa [sup_eq_left.2 (valuationIdentityEqLow.symm.trans_le (valuationIdentity_6.monotone bot_le))] at hw
  · have e : ∀ n, ENNReal.ofReal (RealValuedLattice.rankDistance X (Y n)) =
        T.rel (valuationIdentity_6 (Y n)) (valuationIdentity_6 X) + T.rel (valuationIdentity_6 X) (valuationIdentity_6 (Y n)) := fun n => by
      rw [relEqSubmoduleMembership, relEqSubmoduleMembership, FiniteMassSubmoduleSystem.relEqENNReal_2, FiniteMassSubmoduleSystem.relEqENNReal_2,
        ← ENNReal.ofReal_add (RealValuedLattice.relNonneg _ _) (RealValuedLattice.relNonneg _ _), RealValuedLattice.relIdentity_2, add_comm]
    have lim := ENNReal.tendsto_ofReal (squeeze_zero (fun n => RealValuedLattice.valueNonneg_8 X (Y n))
      (fun n => (hd n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [ENNReal.ofReal_zero] at lim
    exact lim.congr e

theorem exists_liftImpl (T : ClosedSubmoduleSystem) : Nonempty (Lift T ℤ) := by
  let h := submoduleMembershipValuation (T := T)
  refine ⟨{ M := FiniteMassSubmoduleSystem.subringLinearMap _ (FiniteMassSubmoduleSystem.subRel h submoduleMembershipSub)
            above := OrderEmbedding.ofMapLEIff (fun X => valuationIdentity_6 (h.mvPolynomialIdentity_12.app _ X)) fun _ _ =>
              valuationIdentity_6.le_iff_le.trans ⟨fun l _ hx => l hx, fun l _ hx => l hx⟩
            range := fun S => ⟨?_, ?_⟩
            logLeNatAbs := fun X => ?_
            map := fun t X => ?_
            comap := fun t X => ?_ }⟩
  · rintro ⟨X, rfl⟩
    refine ⟨h.rangeIdentity_16.le ⟨X, rfl⟩, ?_, ?_⟩
    · rw [← valuationIdentityEqLow]
      exact valuationIdentity_6.monotone bot_le
    · rw [← valuationIdentityIdentity_40]
      exact valuationIdentity_6.monotone le_top
  · rintro ⟨hS, hl, ho⟩
    obtain ⟨Y, rfl⟩ := spaceNeZero hl ho
    obtain ⟨X, e⟩ := h.rangeIdentity_16.ge (show Y ∈ {X | valuationIdentity_6 X ∈ T.C _} from hS)
    exact ⟨X, congrArg valuationIdentity_6 e⟩
  · have e := relEqSubmoduleMembership (h.mvPolynomialIdentity_12.app _ X) ⊥
    rw [valuationIdentityEqLow] at e
    show ((submoduleMembership_2 T).rel (h.mvPolynomialIdentity_12.app _ X) (h.mvPolynomialIdentity_12.app _ ⊥)).toReal = (T.rel (valuationIdentity_6 (h.mvPolynomialIdentity_12.app _ X)) (low T _)).toReal
    rw [e, h.mvPolynomialIdentity_12.appEqBot]
  · show valuationIdentity_6 (h.mvPolynomialIdentity_12.app _ (X.map (intMatrixCast ℤ t))) = (valuationIdentity_6 (h.mvPolynomialIdentity_12.app _ X)).map t ⊔ low T _
    rw [h.mvPolynomialIdentity_12.app_map, tIdentity_6, valuationIdentityIdentity_33]
  · show valuationIdentity_6 (h.mvPolynomialIdentity_12.app _ (X.comap (intMatrixCast ℤ t))) = (valuationIdentity_6 (h.mvPolynomialIdentity_12.app _ X)).comap t ⊓ T.o.pow _
    rw [h.mvPolynomialIdentity_12.app_comap, tIdentity_6, valuationIdentityIdentity_42]

theorem Lift.aboveEqMatrix (l : Lift T ℤ) (q : ℤ) : l.above (Sub.map (Matrix.of fun _ _ : Unit => q) ⊤) =
    (T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ)) ⊔ low T Unit := by
  have e : (Matrix.of fun _ _ : Unit => q) = intMatrixCast ℤ (q • (1 : Matrix Unit Unit ℤ)) :=
    Matrix.ext fun i j => by
    cases i
    cases j
    simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Int.cast_id,
      Matrix.of_apply]
  rw [e, l.map, l.subEqCastSucc]

theorem liftInProof_11 (h : T.SubmoduleSystemSubCondition_2) : Nonempty (Lift T ℚ) := by
  obtain ⟨l⟩ := exists_liftImpl T
  obtain ⟨N, ⟨B⟩⟩ := FiniteMassSubmoduleSystem.existsNonZeroDivisorsNeZero l.M fun n hn => by
    have gEqInl : (⊤ : l.M.Sub Unit).map (Matrix.of fun _ _ : Unit => n) = ⊤ := l.above.injective (by
      rw [l.aboveEqMatrix, h _ (ClosedSubmoduleSystem.hSSIdentityMem (ι := Unit)) n hn, sup_eq_left.2 ToOrderEmbeddingOfMapLEIffTheory.lowBound, l.subEqCastSucc])
    have split := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (Matrix.of fun _ _ : Unit => n) (⊤ : l.M.Sub Unit)
    rw [gEqInl, top_inf_eq] at split
    exact (FiniteMassSubmoduleSystem.aEqB_4 bot_le (by rw [FiniteMassSubmoduleSystem.rank_bot]; linarith)).symm
  exact ⟨l.isTranscendenceBasisInProof B⟩

theorem liftZMod (P : ℕ) [hP : Fact P.Prime] (h : T.SubmoduleSystemSubCondition P) : Nonempty (Lift T (ZMod P)) := by
  obtain ⟨l⟩ := exists_liftImpl T
  have hP0 : (P : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hP.out.ne_zero
  obtain ⟨N, ⟨B⟩⟩ := FiniteMassSubmoduleSystem.existsZMod_2 l.M P (l.above.injective (by
    rw [l.aboveEqMatrix, h _ (ClosedSubmoduleSystem.hSSIdentityMem (ι := Unit)) _ hP0, padicValInt.self hP.out.one_lt, Nat.cast_one,
      l.aboveEqLow]
    exact sup_idem _))
  exact ⟨l.isTranscendenceBasisInProof B⟩
end ToOrderEmbeddingOfMapLEIffTheory

end ArithmeticProofFramework
