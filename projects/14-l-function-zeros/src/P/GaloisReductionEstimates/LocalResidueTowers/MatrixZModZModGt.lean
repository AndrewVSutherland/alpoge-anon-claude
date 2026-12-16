module

public import P.GaloisReductionEstimates.LocalResidueTowers.RedDataGt
import P.Framework.PrimePowerFiltrations.EquivariantRules.GeneralPosition
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory.Frame

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory

variable {S : LogCondition_3} {D : Type} [Fintype D] [DecidableEq D] (L : RedData S D)

theorem surjectiveHZ_2 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (hZImpl : IsUniformLocal Z)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') (hc : Fintype.card Γ = Fintype.card Δ) : IsUniformLocal Z' := by
  choose g hg using hZImpl.surjective
  have hZ' : Z' = (fun x => Z' (g x)) ∘ Z := funext fun ω => ((h _ _).1 (hg (Z ω))).symm
  have hinj : Function.Injective fun x => Z' (g x) := fun x y hxy =>
    calc x = Z (g x) := (hg x).symm
      _ = Z (g y) := (h _ _).2 hxy
      _ = y := hg y
  rw [hZ']
  exact LevelLift.equivOfBijective hZImpl ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hc⟩)

theorem addIdentity_448 {i : ℕ} (hi : i < S.r) (ω : MixedSampleSpace) (c : D) : L.posOfNeZero (i + 1) ω c = ((L.A ω ⟨i, hi⟩ c).val : ℤ) := by
  unfold RedData.posOfNeZero
  rw [dif_neg (by omega), dif_pos (by omega)]
  rfl

theorem redDataEq_3 {ω ω' : MixedSampleSpace} (hV : L.V ω = L.V ω') (hA : L.A ω = L.A ω') (j : ℕ) : L.posOfNeZero j ω = L.posOfNeZero j ω' := by
  funext c
  simp only [RedData.posOfNeZero, hV, hA]

theorem succEq_3 {ω ω' : MixedSampleSpace} (hPrimrecSuccEqZero_3 : L.submoduleExpIdentity_2 ω = L.submoduleExpIdentity_2 ω') (hV : L.V ω = L.V ω') (hA : L.A ω = L.A ω') (j : ℕ) :
    L.T j ω = L.T j ω' := by
  induction j with
  | zero => funext c; simp only [RedData.T, hPrimrecSuccEqZero_3]
  | succ j ih => funext c; simp only [RedData.T, ih, redDataEq_3 L hV hA j]

theorem zModIdentity_322 {i : ℕ} {ω ω' : MixedSampleSpace} (hX : L.X i ω = L.X i ω') (hT : L.T i ω = L.T i ω') (c : D) :
    ((L.posOfNeZero i ω c : ℤ) : ZMod (S.N i)) = ((L.posOfNeZero i ω' c : ℤ) : ZMod (S.N i)) := by
  have h := congrFun hX c
  simp only [RedData.X, hT] at h
  push_cast at h
  exact add_right_cancel h

theorem addIdentityEq_4 {i : ℕ} (hi : i < S.r) {ω ω' : MixedSampleSpace}
    (h : ∀ c, ((L.posOfNeZero (i + 1) ω c : ℤ) : ZMod (S.N (i + 1))) = ((L.posOfNeZero (i + 1) ω' c : ℤ) : ZMod (S.N (i + 1)))) :
    L.A ω ⟨i, hi⟩ = L.A ω' ⟨i, hi⟩ := by
  funext c
  have e := h c
  rw [addIdentity_448 L hi, addIdentity_448 L hi] at e
  simpa using e

theorem zModIdentity_253 (ω : MixedSampleSpace) (c : D) :
    L.X 0 ω c = ((S.Ω * (L.V ω c).val + (L.submoduleExpIdentity_2 ω c).val : ℕ) : ZMod (S.N 0)) := by
  simp [RedData.X, RedData.posOfNeZero, RedData.T, mulEqSubmonoid]

theorem addStrictBound_29 (ω : MixedSampleSpace) (c : D) : S.Ω * (L.V ω c).val + (L.submoduleExpIdentity_2 ω c).val < S.N 0 := by
  rw [SubSumMatrixCases.mulIdentity_95]
  have h1 : (L.V ω c).val + 1 ≤ S.cardOnePoint := ZMod.val_lt (L.V ω c)
  have h2 := ZMod.val_lt (L.submoduleExpIdentity_2 ω c)
  have h3 := Nat.mul_le_mul_left S.Ω h1
  rw [mul_add, mul_one] at h3
  linarith

theorem posOfNeZeroNeZeroEq_4 {ω ω' : MixedSampleSpace} (h0 : L.X 0 ω = L.X 0 ω') : L.submoduleExpIdentity_2 ω = L.submoduleExpIdentity_2 ω' ∧ L.V ω = L.V ω' := by
  have mvPowerSeriesPderiv : 0 < S.Ω := Nat.pos_of_ne_zero (NeZero.ne _)
  have key : ∀ c, S.Ω * (L.V ω c).val + (L.submoduleExpIdentity_2 ω c).val = S.Ω * (L.V ω' c).val + (L.submoduleExpIdentity_2 ω' c).val := by
    intro c
    have h := congrFun h0 c
    rw [zModIdentity_253, zModIdentity_253] at h
    have e := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (addStrictBound_29 L ω c),
      Nat.mod_eq_of_lt (addStrictBound_29 L ω' c)] at e
  have hVc : ∀ c, (L.V ω c).val = (L.V ω' c).val := fun c => by
    have e := congrArg (· / S.Ω) (key c)
    rwa [Nat.mul_add_div mvPowerSeriesPderiv, Nat.mul_add_div mvPowerSeriesPderiv, Nat.div_eq_of_lt (ZMod.val_lt _),
      Nat.div_eq_of_lt (ZMod.val_lt _), add_zero, add_zero] at e
  refine ⟨funext fun c => ZMod.val_injective _ ?_, funext fun c => ZMod.val_injective _ (hVc c)⟩
  have e := key c
  rw [hVc c] at e
  exact Nat.add_left_cancel e

theorem zeroLeSuccEq {ω ω' : MixedSampleSpace} (hX : ∀ i, i ≤ S.r → L.X i ω = L.X i ω') :
    L.submoduleExpIdentity_2 ω = L.submoduleExpIdentity_2 ω' ∧ L.V ω = L.V ω' ∧ L.A ω = L.A ω' := by
  obtain ⟨hPrimrecSuccEqZero_3, hV⟩ := posOfNeZeroNeZeroEq_4 L (hX 0 (Nat.zero_le _))
  have hMulNonneg_2 : ∀ i, i ≤ S.r → L.posOfNeZero i ω = L.posOfNeZero i ω' ∧ L.T i ω = L.T i ω' := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨funext fun c => by simp [RedData.posOfNeZero, hV], funext fun c => by simp [RedData.T, hPrimrecSuccEqZero_3]⟩
    | succ i ih =>
      intro hi
      obtain ⟨ha, ht⟩ := ih (by omega)
      have ht' : L.T (i + 1) ω = L.T (i + 1) ω' := funext fun c => by simp only [RedData.T, ha, ht]
      refine ⟨funext fun c => ?_, ht'⟩
      have coeffInProof_62 := addIdentityEq_4 L (by omega : i < S.r) (zModIdentity_322 L (hX (i + 1) hi) ht')
      rw [addIdentity_448 L (by omega), addIdentity_448 L (by omega), coeffInProof_62]
  refine ⟨hPrimrecSuccEqZero_3, hV, funext fun k => ?_⟩
  obtain ⟨i, hi⟩ := k
  exact addIdentityEq_4 L hi (zModIdentity_322 L (hX (i + 1) (by omega)) (hMulNonneg_2 (i + 1) (by omega)).2)

theorem matrixZModZModGt (j : ℕ) (hj : j ≤ S.r) :
    IsUniformLocal fun ω => ((fun i : Fin j => L.X' i ω), (fun i : Fin (S.r + 1 - j) => L.X (j + i) ω), L.U ω) := by
  have hc : Fintype.card (expIdentity D S.Ω × expIdentity D S.cardOnePoint × ((k : Fin S.r) → expIdentity D (S.N (k + 1))) ×
      (Fin S.r → expIdentity D S.ForAllDataFrameCondition)) = Fintype.card (((i : Fin j) → expIdentity D (S.N i)) ×
      ((i : Fin (S.r + 1 - j)) → expIdentity D (S.N (j + i))) × (Fin S.r → expIdentity D S.ForAllDataFrameCondition)) := by
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fun, ZMod.card, Finset.prod_const,
      Finset.card_univ]
    have e1 : ∏ i : Fin j, S.N i ^ Fintype.card D = ∏ i ∈ Finset.range j, S.N i ^ Fintype.card D :=
      Fin.prod_univ_eq_prod_range (fun i => S.N i ^ Fintype.card D) j
    have e2 : ∏ i : Fin (S.r + 1 - j), S.N (j + i) ^ Fintype.card D =
        ∏ i ∈ Finset.range (S.r + 1 - j), S.N (j + i) ^ Fintype.card D :=
      Fin.prod_univ_eq_prod_range (fun i => S.N (j + i) ^ Fintype.card D) (S.r + 1 - j)
    have e3Impl : ∏ i : Fin S.r, S.N (i + 1) ^ Fintype.card D =
        ∏ i ∈ Finset.range S.r, S.N (i + 1) ^ Fintype.card D :=
      Fin.prod_univ_eq_prod_range (fun i => S.N (i + 1) ^ Fintype.card D) S.r
    have e4 := Finset.prod_range_add (fun i => S.N i ^ Fintype.card D) j (S.r + 1 - j)
    have e5 := Finset.prod_range_succ' (fun i => S.N i ^ Fintype.card D) S.r
    rw [Nat.add_sub_cancel' (by omega : j ≤ S.r + 1)] at e4
    rw [e1, e2, e3Impl, ← mul_assoc (∏ i ∈ Finset.range j, S.N i ^ Fintype.card D), ← e4, e5, SubSumMatrixCases.mulIdentity_95,
      mul_pow]
    ring
  refine surjectiveHZ_2 L.valuationIdentity_2 (fun ω ω' => ?_) hc
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨hPrimrecSuccEqZero_3, hV, hA, hU⟩
    have hX : ∀ k, L.X k ω = L.X k ω' := fun k => funext fun c => by
      simp only [RedData.X, redDataEq_3 L hV hA, succEq_3 L hPrimrecSuccEqZero_3 hV hA]
    refine ⟨funext fun i => funext fun c => ?_, funext fun i => hX _, hU⟩
    simp only [RedData.X', hX]
  · rintro ⟨h1, h2, hU⟩
    have hAddBound_17 : ∀ i, j ≤ i → i ≤ S.r → L.X i ω = L.X i ω' := by
      intro i hji hir
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji
      exact congrFun h2 ⟨d, by omega⟩
    have hlowImpl : ∀ k, k ≤ j → L.X (j - k) ω = L.X (j - k) ω' := by
      intro k
      induction k with
      | zero => intro _; simpa using hAddBound_17 j le_rfl hj
      | succ k ih =>
        intro hk
        have h' := ih (by omega)
        have hxp : L.X' (j - (k + 1)) ω = L.X' (j - (k + 1)) ω' := congrFun h1 ⟨j - (k + 1), by omega⟩
        rw [show j - k = j - (k + 1) + 1 by omega] at h'
        funext c
        have e := congrFun hxp c
        simp only [RedData.X', h'] at e
        exact add_right_cancel e
    have hX : ∀ i, i ≤ S.r → L.X i ω = L.X i ω' := by
      intro i hi
      by_cases hji : j ≤ i
      · exact hAddBound_17 i hji hi
      · have e := hlowImpl (j - i) (by omega)
        rwa [show j - (j - i) = i by omega] at e
    obtain ⟨hPrimrecSuccEqZero_3, hV, hA⟩ := zeroLeSuccEq L hX
    exact ⟨hPrimrecSuccEqZero_3, hV, hA, hU⟩

end ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory.Frame
