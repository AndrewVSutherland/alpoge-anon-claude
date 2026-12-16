module

public import P.GaloisReductionEstimates.LocalResidueTowers.ExistsIsDenseExt
public import P.GaloisReductionEstimates.LocalResidueTowers.FinrankBoundGt3
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ArtinLSeries.LocalResolutionData.IsGaloisBigOperatorsTheory_2.ModOneModMulRightDivSelfTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

theorem aEqB_98 {P : ℕ} (hP : 0 < P) : ∀ (n a b : ℕ), a < P ^ n → b < P ^ n →
    (∀ i < n, a / P ^ i % P = b / P ^ i % P) → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | n + 1, a, b, ha, hb, h => by
    have h0 := h 0 (Nat.succ_pos n)
    simp only [pow_zero, Nat.div_one] at h0
    have hq : a / P = b / P := by
      refine aEqB_98 hP n (a / P) (b / P) ?_ ?_ fun i hi => ?_
      · rw [Nat.div_lt_iff_lt_mul hP]; rwa [pow_succ] at ha
      · rw [Nat.div_lt_iff_lt_mul hP]; rwa [pow_succ] at hb
      · have := h (i + 1) (by omega)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    rw [← Nat.div_add_mod a P, ← Nat.div_add_mod b P, hq, h0]

theorem powIdentity_1220 {P n i : ℕ} (a : ℕ) (hi : i < n) : a % P ^ n / P ^ i % P = a / P ^ i % P := by
  have e : P ^ n = P ^ i * P ^ (n - i) := by rw [← pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self P (by omega : n - i ≠ 0))]

variable {D : Type} [Fintype D] [DecidableEq D]

def zMod_30 (P r : ℕ) (x : expIdentity D (P ^ r)) : Fin r → expIdentity D P := fun i c => (((x c).val / P ^ (i : ℕ) : ℕ) : ZMod P)

theorem bijectiveZMod_6 (P r : ℕ) [NeZero P] : Function.Bijective (zMod_30 (D := D) P r) := by
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have : NeZero (P ^ r) := ⟨(pow_pos hP r).ne'⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => funext fun c => ZMod.val_injective _ ?_, ?_⟩
  · refine aEqB_98 hP r _ _ (ZMod.val_lt _) (ZMod.val_lt _) fun i hi => ?_
    have := congrFun (congrFun h ⟨i, hi⟩) c
    simp only [zMod_30] at this
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 this
  · simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, mul_comm]

theorem powIff_52 {P : ℕ} (hP : 0 < P) (k a b : ℕ) :
    a % P ^ k = b % P ^ k ↔ ∀ i < k, a / P ^ i % P = b / P ^ i % P := by
  constructor
  · intro h i hi
    rw [← powIdentity_1220 (P := P) a hi, ← powIdentity_1220 (P := P) b hi, h]
  · intro h
    refine aEqB_98 hP k _ _ (Nat.mod_lt _ (pow_pos hP k)) (Nat.mod_lt _ (pow_pos hP k)) fun i hi => ?_
    rw [powIdentity_1220 a hi, powIdentity_1220 b hi]
    exact h i hi

end ArtinLSeries.LocalResolutionData.IsGaloisBigOperatorsTheory_2.ModOneModMulRightDivSelfTheory

namespace ArtinLSeries.LocalResolutionData.IsGaloisBigOperatorsTheory_2.ModOneModMulRightDivSelfTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : LocalResolutionData L}

def ringHomEqSupport (F : E.LocalLogConditionRLeTopLeData) (i : Fin F.S.r) : MixedSampleSpace → expIdentity E.w.D F.S.P :=
  fun ω => zMod_30 F.S.P F.S.r (F.X.finrankBound F.S.r ω) i

theorem finrankBoundIffCenterInvariant (F : E.LocalLogConditionRLeTopLeData) (k : ℕ) (ω ω' : MixedSampleSpace) :
    F.X.finrankBound k ω = F.X.finrankBound k ω' ↔ ∀ c, (F.X.submoduleExpIdentity_2 ω c).val % F.S.P ^ k = (F.X.submoduleExpIdentity_2 ω' c).val % F.S.P ^ k := by
  simp only [LocalImpl.ZeroEmodSubEmodTheory.RedData.finrankBound, LocalImpl.ZeroEmodSubEmodTheory.expIdentity_12, funext_iff]
  exact forall_congr' fun c => ZMod.natCast_eq_natCast_iff' _ _ _

theorem powIff_44 (F : E.LocalLogConditionRLeTopLeData) (i : Fin F.S.r) (ω ω' : MixedSampleSpace) :
    ringHomEqSupport F i ω = ringHomEqSupport F i ω' ↔ ∀ c, (F.X.submoduleExpIdentity_2 ω c).val / F.S.P ^ (i : ℕ) % F.S.P =
      (F.X.submoduleExpIdentity_2 ω' c).val / F.S.P ^ (i : ℕ) % F.S.P := by
  simp only [ringHomEqSupport, zMod_30, LocalImpl.ZeroEmodSubEmodTheory.RedData.finrankBound, LocalImpl.ZeroEmodSubEmodTheory.expIdentity_12, funext_iff, ZMod.val_natCast]
  refine forall_congr' fun c => ?_
  rw [ZMod.natCast_eq_natCast_iff', powIdentity_1220 _ i.isLt, powIdentity_1220 _ i.isLt]

theorem finrankBoundMembership (F : E.LocalLogConditionRLeTopLeData) :
    ∃ 𝒦 : Set E.w.W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ (∀ j < F.S.r, entropyFiltration E.w.W (F.X.finrankBound (j + 1)) ∈ 𝒦) ∧
      entropyFiltration E.w.W F.X.V ∈ 𝒦 ∧ entropyFiltration E.w.W F.X.A ∈ 𝒦 := by
  classical
  have hP : 0 < F.S.P := Nat.pos_of_ne_zero (NeZero.ne _)
  let e := (Equiv.ofBijective _ (bijectiveZMod_6 (D := E.w.D) F.S.P F.S.r)).prodCongr
    (Equiv.refl (expIdentity E.w.D F.S.cardOnePoint × ((j : Fin F.S.r) → expIdentity E.w.D (F.S.N (j + 1)))))
  have hcongInProof_3 : IsUniformLocal (fun ω => ((fun i => ringHomEqSupport F i ω), F.X.V ω, F.X.A ω)) :=
    ExportDependsOnTheory.submoduleIndep (LocalImpl.ZeroEmodSubEmodTheory.MeasureSubgroupEquivCondition.finrankBoundGt_3 F.X) e
  let Γ : Option (Option (Fin F.S.r)) → Type := fun o => match o with
    | none => expIdentity E.w.D F.S.cardOnePoint
    | some none => ((j : Fin F.S.r) → expIdentity E.w.D (F.S.N (j + 1)))
    | some (some _) => expIdentity E.w.D F.S.P
  have : ∀ o, Fintype (Γ o) := fun o => match o with
    | none => inferInstanceAs (Fintype (expIdentity E.w.D F.S.cardOnePoint))
    | some none => inferInstanceAs (Fintype ((j : Fin F.S.r) → expIdentity E.w.D (F.S.N (j + 1))))
    | some (some _) => inferInstanceAs (Fintype (expIdentity E.w.D F.S.P))
  let X : ∀ o, MixedSampleSpace → Γ o := fun o => match o with
    | none => F.X.V
    | some none => F.X.A
    | some (some i) => ringHomEqSupport F i
  let e2 : ((Fin F.S.r → expIdentity E.w.D F.S.P) × expIdentity E.w.D F.S.cardOnePoint × ((j : Fin F.S.r) → expIdentity E.w.D (F.S.N (j + 1)))) ≃
      ∀ o, Γ o :=
    { toFun := fun t o => match o with
        | none => t.2.1
        | some none => t.2.2
        | some (some i) => t.1 i
      invFun := fun g => (fun i => g (some (some i)), g none, g (some none))
      left_inv := fun t => rfl
      right_inv := fun g => by funext o; rcases o with _ | _ | i <;> rfl }
  have hX : IsUniformLocal (fun ω o => X o ω) := by
    have h2 := ExportDependsOnTheory.submoduleIndep hcongInProof_3 e2
    convert h2 using 1
    funext ω o
    rcases o with _ | _ | i <;> rfl
  obtain ⟨𝒦, h, hmem⟩ := NatCastEqNatCastIffHITheory.existsIsDenseExt (E := E) hX
  have hV : entropyFiltration E.w.W F.X.V ∈ 𝒦 := hmem none
  have hA : entropyFiltration E.w.W F.X.A ∈ 𝒦 := hmem (some none)
  have hD : ∀ i, entropyFiltration E.w.W (ringHomEqSupport F i) ∈ 𝒦 := fun i => hmem (some (some i))
  have hE : IsUniformLocal (fun ω a => ringHomEqSupport F a ω) :=
    ((indepIff (E := fun ω a => ringHomEqSupport F a ω) (E' := fun ω => (F.X.V ω, F.X.A ω))).1 hcongInProof_3).1
  have key : ∀ j, j ≤ F.S.r → entropyFiltration E.w.W (F.X.finrankBound j) ∈ 𝒦 := by
    intro j
    induction j with
    | zero =>
      intro _
      have e0 : entropyFiltration E.w.W (F.X.finrankBound 0) = entropyFiltration E.w.W (fun _ : MixedSampleSpace => ()) :=
        leAntisymmSetoidBoundEq (fun ω ω' _ => (finrankBoundIffCenterInvariant F 0 ω ω').2 fun c => by simp [pow_zero, Nat.mod_one])
          (fun _ _ _ => rfl)
      rw [e0, valueEqZero_20]
      exact h.zero
    | succ j ih =>
      intro hj
      have hJNeR : j < F.S.r := hj
      let jjImpl : Fin F.S.r := ⟨j, hJNeR⟩
      have hI : ArithmeticProofFramework.ResidueGeometry.Indep (F.X.finrankBound j) (ringHomEqSupport F jjImpl) := by
        refine indepGt_3 hE (fun a : Fin F.S.r => (a : ℕ) < j) (fun ω ω' hω => ?_)
          (fun ω ω' hω => hω jjImpl (lt_irrefl j))
        refine (finrankBoundIffCenterInvariant F j ω ω').2 fun c => (powIff_52 hP j _ _).2 fun i hi => ?_
        exact (powIff_44 F ⟨i, by omega⟩ ω ω').1 (hω ⟨i, by omega⟩ hi) c
      have ePImpl : entropyFiltration E.w.W (F.X.finrankBound (j + 1)) = entropyFiltration E.w.W (pairVariables (F.X.finrankBound j) (ringHomEqSupport F jjImpl)) := by
        refine leAntisymmSetoidBoundEq (fun ω ω' hω => ?_) (fun ω ω' hω => ?_)
        · have hScIdentity_4 : (F.X.finrankBound j ω, ringHomEqSupport F jjImpl ω) = (F.X.finrankBound j ω', ringHomEqSupport F jjImpl ω') := hω
          obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hScIdentity_4
          refine (finrankBoundIffCenterInvariant F (j + 1) ω ω').2 fun c => (powIff_52 hP (j + 1) _ _).2 fun i hi => ?_
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact (powIff_52 hP j _ _).1 ((finrankBoundIffCenterInvariant F j ω ω').1 h1 c) i hi
          · exact (powIff_44 F jjImpl ω ω').1 h2 c
        · have hm := (finrankBoundIffCenterInvariant F (j + 1) ω ω').1 hω
          show (F.X.finrankBound j ω, ringHomEqSupport F jjImpl ω) = (F.X.finrankBound j ω', ringHomEqSupport F jjImpl ω')
          refine Prod.ext ((finrankBoundIffCenterInvariant F j ω ω').2 fun c => ?_) ((powIff_44 F jjImpl ω ω').2 fun c => ?_)
          · exact (powIff_52 hP j _ _).2 fun i hi => (powIff_52 hP (j + 1) _ _).1 (hm c) i (by omega)
          · exact (powIff_52 hP (j + 1) _ _).1 (hm c) j (by omega)
      rw [ePImpl, (entropyFiltration_pair_and_orthogonal_of_indep hI).1]
      exact h.box _ (ih (by omega)) _ (hD jjImpl)
  exact ⟨𝒦, h, fun j hj => key (j + 1) hj, hV, hA⟩

end ArtinLSeries.LocalResolutionData.IsGaloisBigOperatorsTheory_2.ModOneModMulRightDivSelfTheory

end
