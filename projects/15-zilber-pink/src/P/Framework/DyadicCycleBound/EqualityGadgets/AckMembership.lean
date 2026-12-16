module
public import P.Framework.DyadicCycleBound.EqualityGadgets.ElimCondCondition

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace mvPowerSeries_6

@[reducible] def ackMembership {a : ℕ} (i : ℕ) (φ : (Fin a → F) → SignType × ℤ) : Val :=
  { a := a, matrixInProof_55 := Unit, var := fun _ => i, φ := fun _ => φ }

private lemma sumLePow_9 {ι : Type} [Fintype ι] {D a b : ℕ} {f : ι → submoduleInProof_3} (ha : card ι ≤ 2 ^ a)
    (hb : ∀ i, idealEqLog D (f i) ≤ 2 ^ b) : idealEqLog D (∑ i, f i) ≤ 2 ^ (a + b) :=
  calc idealEqLog D (∑ i, f i) ≤ ∑ i, idealEqLog D (f i) := sumBound_2 _ _
    _ ≤ ∑ _i : ι, (2 : ℝ) ^ b := Finset.sum_le_sum fun i _ => hb i
    _ = card ι * (2 : ℝ) ^ b := by simp
    _ ≤ 2 ^ a * 2 ^ b := by gcongr; exact_mod_cast ha
    _ = 2 ^ (a + b) := (pow_add _ _ _).symm

private lemma prodLeCard_11 {ι : Type} [Fintype ι] {D b : ℕ} {f : ι → submoduleInProof_3} (hb : ∀ i, idealEqLog D (f i) ≤ 2 ^ b) :
    idealEqLog D (∏ i, f i) ≤ 2 ^ (card ι * b) :=
  calc idealEqLog D (∏ i, f i) ≤ ∏ i, idealEqLog D (f i) := prodBound _ _
    _ ≤ ∏ _i : ι, (2 : ℝ) ^ b := by gcongr with i; exacts [fun i _ => valueNonneg _ _, hb i]
    _ = 2 ^ (card ι * b) := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]

lemma submoduleLePow_15 {x w D s : ℕ} {A : Fin (x + 1) → Fin 4 → (Fin w ⊕ addSubgroupInProof x w ⊕ Bool × addSubgroupInProof (x + 1) w → F) → submoduleInProof_3}
    (G : Bool → (Fin 4 × addSubgroupInProof x w → F) → submoduleInProof_3) (h : ∀ c v y, idealEqLog D (A c v y) ≤ 2 ^ (2 * s)) (X) :
    idealEqLog D (submoduleInProof_252 A G X none) ≤ 2 ^ (x + w + 4 * ((x + 1) * w) + 8 * s) := by
  have key : idealEqLog D (submoduleInProof_252 A G X none) ≤ 2 ^ (x + (w + (4 * ((x + 1) * w) + 4 * (2 * s)))) := by
    show idealEqLog D (∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → addSubgroupInProof (x + 1) w → F, ∏ v, A c v _) ≤ _
    refine sumLePow_9 (by simpa using Nat.lt_two_pow_self (n := x)) fun c => ?_
    refine sumLePow_9 ?_ fun θ => ?_
    · simp
    refine sumLePow_9 ?_ fun u => ?_
    · simp [← pow_mul, mul_comm]
    exact prodLeCard_11 (ι := Fin 4) fun v => h c v _
  refine key.trans_eq ?_
  congr 1; ring

theorem subalgebraEmbedding [V : Val] {E intermediateFieldInProof_6 Y Bl subalgebraInProof_5 : Type} [Fintype E] [Fintype Bl] [Fintype intermediateFieldInProof_6] [Fintype subalgebraInProof_5]
    {S : MaskedFourVertexModel (subalgebraInProof_5 → F) E intermediateFieldInProof_6 Y} {x w N i D a σ Z s s' : ℕ} {p : AddMonoidAlgebraData} {φ : (Fin a → F) → SignType × ℤ}
    (hφ : V.SrcCompatAevalIffTgtData i φ) (hD : ∀ y, |(φ y).2| ≤ D) (hS : ∀ V i, V.SrcCompatAevalIffTgtData i φ → S.IntermediateFieldValMaskMaskData V i)
    (Q : addMonoidAlgebra → intermediateFieldInProof_6 → ℕ → Prop) (e : Bl × Y → addSubgroupInProof x w) (hw : 0 < w) (hq : card Bl * card subalgebraInProof_5 + N ≤ w)
    (hm : ∀ cd : Bl → subalgebraInProof_5 → F, wt (S.maskSubmodule cd (some false)) + wt (S.maskSubmodule cd (some true)) ≤ x * w)
    (hN : ∀ cd : Bl → subalgebraInProof_5 → F, S.IsAlgebraicSubringCondition (Q none) cd → wt (S.maskSubmodule cd none) ≤ N)
    (h1 : card Bl + 1 ≤ Z) (h2 : w ≤ Z) (h3 : card (Bl × E) + (x + 1) * w ≤ Z) (h4 : card (Bl × E) + N ≤ Z)
    (hσ : Z ≤ 2 ^ σ) (hs : 10 ^ 6 * (card intermediateFieldInProof_6 + 1) * Z * (σ + 2) ^ 3 ≤ s) (hs' : s ≤ s')
    (hp : x + w + 4 * ((x + 1) * w) + 8 * s ≤ p.m)
    (triImpl : ∀ X : Fin 4 × addSubgroupInProof x w → F, (∀ t, idealEqLog D (S.matrixNeNatAbs i (Q t) fun b v r => X (v, e (b, r))) ≤ 2 ^ p.m) →
      ConstVarSaturationData D i p ((∀ j, X (0, j) = X (2, j)) ∧ ∀ j, X (1, j) = X (3, j))
        fun t => S.matrixNeNatAbs i (Q t) fun b v r => X (v, e (b, r))) : arithmeticAbelianHeights_3 D i p x w s' := by
  obtain ⟨q⟩ := Function.Embedding.nonempty_of_card_le (α := Bl × subalgebraInProof_5 ⊕ Fin N) (β := Fin w)
    (by simpa [Fintype.card_sum, Fintype.card_prod] using hq)
  have hle : (ackMembership i φ).Le V := fun _ => hφ
  have hok : (ackMembership i φ).SubringLamCondition D i (i + 1) := fun _ => ⟨le_rfl, Nat.lt_succ_self i, hD⟩
  have hR : S.IntermediateFieldValMaskMaskData (ackMembership i φ) i := hS _ _ ⟨(), Function.Embedding.refl _, rfl, fun _ => rfl⟩
  have pAImpl : ∀ c v, submoduleInProof_14 (V := ackMembership i φ) s (S.ring i (Q none) q e c v) := fun c v =>
    submoduleInProof_27 (V₀ := ackMembership i φ) (MaskedFourVertexModel.submoduleCard_12 (V := ackMembership i φ) hR hw h1 h2 h3 h4 hσ c v) hs
  have morMvPolynomialGt : ∀ b, submoduleInProof_14 (V := ackMembership i φ) s fun X : Fin 4 × addSubgroupInProof x w → F =>
      S.matrixNeNatAbs i (Q (some b)) fun fromBlocksIdentity v r => X (v, e (fromBlocksIdentity, r)) := by
    intro b
    have h := MaskedFourVertexModel.submoduleGt_23 (V := ackMembership i φ) (ι := Unit ⊕ (Fin 4 × addSubgroupInProof x w)) hR (Q (some b))
      (y := fun X fromBlocksIdentity v r => X (.inr (v, e (fromBlocksIdentity, r)))) fun fromBlocksIdentity v r => Comp.CompCondition.existsArithmeticAbelianHeights _
    refine submoduleInProof_27 (V₀ := ackMembership i φ) (@submoduleGtElim_2 (ackMembership i φ) _ _ _ _ h fun _ => 0) ?_
    simp only [Fintype.card_prod] at h3 ⊢
    have hP : 1 ≤ (σ + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have a1 : 10 ^ 6 * (card intermediateFieldInProof_6 + 1) * Z * 1 ≤ 10 ^ 6 * (card intermediateFieldInProof_6 + 1) * Z * (σ + 2) ^ 3 := Nat.mul_le_mul_left _ hP
    have a2 : (card intermediateFieldInProof_6 + 2) * (card Bl + 1) ≤ (card intermediateFieldInProof_6 + 2) * Z := Nat.mul_le_mul_left _ h1
    have a3 : card Bl * card subalgebraInProof_5 ≤ Z := le_trans (le_trans (Nat.le_add_right _ _) hq) h2
    nlinarith
  refine ⟨fun c v => S.ring i (Q none) q e c v, fun b X => S.matrixNeNatAbs i (Q (some b)) fun fromBlocksIdentity v r => X (v, e (fromBlocksIdentity, r)),
    fun c v => submoduleInProof_27 (submoduleInProof_14.lift' hle (pAImpl c v)) hs', fun b => submoduleInProof_27 (submoduleInProof_14.lift' hle (morMvPolynomialGt b)) hs',
    fun c v y => ⟨submoduleInProof_14.epImpl (V := ackMembership i φ) (pAImpl c v) hok y,
      (submoduleInProof_14.filterLeB (V := ackMembership i φ) (pAImpl c v) hok y).trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩,
    fun b y => (submoduleInProof_14.filterLeB (V := ackMembership i φ) (morMvPolynomialGt b) hok y).trans (pow_le_pow_right₀ (by norm_num) (by omega)),
    fun c c' v v' y y' h h' hy => MaskedFourVertexModel.cIdentity_7 h h' hy, fun c v y h b j hj => MaskedFourVertexModel.inrEqZero_2 hm h b j hj, fun X => ?_⟩
  have hX : submoduleInProof_252 (fun c v => S.ring i (Q none) q e c v)
      (fun b X => S.matrixNeNatAbs i (Q (some b)) fun fromBlocksIdentity v r => X (v, e (fromBlocksIdentity, r))) X =
      fun t => S.matrixNeNatAbs i (Q t) fun b v r => X (v, e (b, r)) := by
    funext t
    cases t with
    | none => exact MaskedFourVertexModel.elimIdentity_36 hw hm hN X
    | some b => rfl
  rw [hX]
  refine triImpl X fun t => ?_
  cases t with
  | none =>
    have h := submoduleLePow_15 (D := D) (fun b X => S.matrixNeNatAbs i (Q (some b)) fun fromBlocksIdentity v r => X (v, e (fromBlocksIdentity, r)))
      (fun c v y => submoduleInProof_14.filterLeB (V := ackMembership i φ) (pAImpl c v) hok y) X
    rw [congrFun hX none] at h
    exact h.trans (pow_le_pow_right₀ (by norm_num) hp)
  | some b => exact (submoduleInProof_14.filterLeB (V := ackMembership i φ) (morMvPolynomialGt b) hok X).trans (pow_le_pow_right₀ (by norm_num) (by omega))

lemma sqrtBound (x w : ℕ) : ∃ σ, 8 * (x + 1) * w ≤ 2 ^ σ ∧ (σ + 2) ^ 3 ≤ (x + 6) ^ 3 * logLeNatAbs w := by
  refine ⟨3 + x + (Nat.log 2 w + 1), ?_, ?_⟩
  · have h1 : x + 1 ≤ 2 ^ x := Nat.lt_two_pow_self
    have h2 : w ≤ 2 ^ (Nat.log 2 w + 1) := (Nat.lt_pow_succ_log_self (by norm_num) w).le
    rw [pow_add, pow_add, show (2 : ℕ) ^ 3 = 8 by norm_num]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 h1) h2
  · have : 3 + x + (Nat.log 2 w + 1) + 2 ≤ (x + 6) * (Nat.log 2 w + 1) := by nlinarith
    calc (3 + x + (Nat.log 2 w + 1) + 2) ^ 3 ≤ ((x + 6) * (Nat.log 2 w + 1)) ^ 3 := by gcongr
      _ = (x + 6) ^ 3 * logLeNatAbs w := by rw [mul_pow]; rfl

lemma logBound {x x' b n m w : ℕ} (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n) (hm : w = n * m) (hw : 48 * n ≤ w)
    (hx : x' ≤ x) : 0 < w ∧ 64 * (x' * m) ≤ w ∧ ∃ κ, x' * m * (b + 2) + 8 * (n * κ) ≤ w ∧ w ≤ 16 * (n * κ) := by
  have hn' : 66 * (x + 1) ≤ n := by nlinarith
  have hnp : 0 < n := by omega
  have hxb : 3 * (x' * (b + 2)) ≤ n := by nlinarith
  have p1 : 3 * (x' * m * (b + 2)) ≤ w := by
    rw [hm]; nlinarith [Nat.mul_le_mul_right m hxb]
  have p2 : 64 * (x' * m) ≤ w := by
    rw [hm]; nlinarith [Nat.mul_le_mul_right m (show 64 * x' ≤ n by omega)]
  have k1Impl := Nat.div_mul_le_self w (12 * n)
  have k2Impl := Nat.lt_div_mul_add (a := w) (show 0 < 12 * n by omega)
  refine ⟨by omega, p2, w / (12 * n), by nlinarith, by nlinarith⟩

lemma addBound_315 {x C C' β N L V w : ℕ} (hC : 1 ≤ C) (hC' : 32 * (x + 1) * (C + β) ≤ C') (h1 : 64 * N ≤ w)
    (h2 : w ≤ 16 * L) (h3 : V ≤ (C + β) * x * w) : C * w / 32 + 2 * N ≤ C * L ∧ C' * w / 32 + V ≤ C' * L := by
  have d1 := Nat.div_mul_le_self (C * w) 32
  have d2 := Nat.div_mul_le_self (C' * w) 32
  have e1 : w ≤ C * w := Nat.le_mul_of_pos_left w hC
  have e2 : (C + β) * x * 32 ≤ C' := by nlinarith
  constructor <;> nlinarith

lemma addBound_385 {x x' w l K : ℕ} (hx : x' ≤ x) (hw : 0 < w) (hl : 0 < l) :
    x' + w + 4 * ((x' + 1) * w) + 8 * (K * w * l) ≤ (8 * K + 6 * (x + 1)) * w * l := by
  have h1 : w ≤ w * l := Nat.le_mul_of_pos_right w hl
  have h2 : x' * w ≤ x * (w * l) := Nat.mul_le_mul hx h1
  nlinarith

theorem specHC {x C C' β n b J K : ℕ} {B : FamElimInrDepNilData (Fin 4 → Fin (2 ^ n)) J (β * n)}
    (hG : ∀ j, ∃ p ≤ n, SignTypeCondition (weierstrassCurveSubmodule := fun _ => Fin (2 ^ n)) resultantIffRoots ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec ((C + β) * n) (C' * n) (C * n) fun y => y 0 = y 2 ∧ y 1 = y 3) (hC : 1 ≤ C)
    (hC' : 32 * (x + 1) * (C + β) ≤ C') (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n)
    (hJImpl : card (BsImpl J (β * n)) ≤ 2 ^ (b + 2)) (hK : K = 48 * 10 ^ 6 * (x + 1) * (x + 6) ^ 3) :
    ∃ φ, ValCondition_2 x (8 * K + 6 * (x + 1)) C C' β n φ := by
  have hPowEqLeSelfPow_6 : 6 * b ≤ n := le_trans (Nat.mul_le_mul_right b (by omega)) hn
  obtain ⟨S, hfl, htermImpl, hHtermHnone, hnone, hτ⟩ := existsDenCof (R := (C + C' + β) * n) hG hB
    (Nat.mul_le_mul_right n (by omega)) (by rw [← add_mul]; exact Nat.mul_le_mul_right n (by omega))
  have : Nonempty (BsImpl J (β * n)) := ⟨.inr none⟩
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le (α := BsImpl J (β * n)) (β := Fin (b + 2) → F)
    (by simpa using hJImpl)
  have hde : ∀ st, Function.invFun enc (enc st) = st := Function.leftInverse_invFun enc.injective
  obtain ⟨φ, hRangeMembership, hAbcAndLogarithmicRadicalBound⟩ := (S.encodeBound_2 enc (Function.invFun enc)).finrankEqValuationIdentity (a := 8 * n) (R := (C + C' + β) * n)
    (by simp; omega) (by simp; omega) fun v c y d => by
      simp only [MaskedFourVertexModel.encodeBound_2]; split_ifs
      · exact hτ _ _ _ _
      · simp; positivity
  refine ⟨φ, hRangeMembership, fun V D i w x' hφ hD hLe_49 zMod_269 hx' => ?_⟩
  obtain ⟨m, rfl⟩ := hLe_49
  obtain ⟨hw0, hMDivisibility, κ, hOneStrictBound_3, hCardBound_13⟩ := logBound hb hn rfl zMod_269 hx'
  obtain ⟨σ, hσ1, hσ2⟩ := sqrtBound x (n * m)
  have e : Fin (x' * m) × Fin n ≃ addSubgroupInProof x' (n * m) := Fintype.equivOfCardEq (by simp; ring)
  have hn0Impl : 0 < n := by omega
  have hxm : (C + β) * n * (x' * m) ≤ (C + β) * x * (n * m) := by
    rw [show (C + β) * n * (x' * m) = (C + β) * x' * (n * m) by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx')
  have hMeanIdentity_3 : x' * m * n ≤ x * (n * m) := by
    rw [show x' * m * n = x' * (n * m) by ring]; exact Nat.mul_le_mul_right _ hx'
  have hxz := Nat.zero_le (x * (n * m))
  have hMulEqLeTrans_7 : 8 * (n * κ) ≤ n * m := le_trans (Nat.le_add_left _ _) hOneStrictBound_3
  refine subalgebraEmbedding (Bl := Fin (x' * m)) (subalgebraInProof_5 := Fin (b + 2)) (N := 8 * (n * κ)) (σ := σ)
    (Z := 8 * (x + 1) * (n * m)) (s := K * (n * m) * logLeNatAbs (n * m)) hφ ?hD hAbcAndLogarithmicRadicalBound (ElimCondCondition κ) e hw0 ?hq ?hm ?hN ?h1 ?h2 ?h3 ?h4
    ?hσ ?hs ?hs' ?hp ?triImpl
  case hD => exact fun y => (hRangeMembership y).trans (by exact_mod_cast hD)
  case hq => simpa using hOneStrictBound_3
  case h1 => simp; linarith [Nat.le_mul_of_pos_right (x' * m) hn0Impl]
  case h2 => exact Nat.le_mul_of_pos_left (n * m) (by positivity)
  case h3 => simp; linarith
  case h4 => simp; linarith
  case hσ => exact hσ1
  case hs =>
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    rw [hK]
    calc _ ≤ 10 ^ 6 * (3 + 2 + 1) * (8 * (x + 1) * (n * m)) * ((x + 6) ^ 3 * logLeNatAbs (n * m)) := Nat.mul_le_mul_left _ hσ2
      _ = _ := by ring
  case hs' => exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  case hp => exact addBound_385 hx' hw0 (by unfold logLeNatAbs; positivity)
  case hm =>
    intro cd
    rw [MaskedFourVertexModel.maskSubmoduleEqMask, MaskedFourVertexModel.maskSubmoduleEqMask, ← Finset.sum_add_distrib]
    calc _ ≤ ∑ _b : Fin (x' * m), n := Finset.sum_le_sum fun b _ => hHtermHnone _
      _ = x' * (n * m) := by simp; ring
  case hN =>
    intro cd halImpl
    have hA : CharZeroCondition_4 κ none fun b => Function.invFun enc (cd b) :=
      (elimInrIff_2 κ none _).1 fun k => by simpa [MaskedFourVertexModel.IsAlgebraicSubringCondition, MaskedFourVertexModel.encodeBound_2, hfl] using halImpl k
    rw [MaskedFourVertexModel.maskSubmoduleEqMask]
    calc _ ≤ ∑ b, if (Function.invFun enc (cd b)).isRight then 4 * n else 0 := Finset.sum_le_sum fun b _ => hnone _
      _ = 4 * n * #{b | (Function.invFun enc (cd b)).isRight} := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 4 * n * (2 * κ) := Nat.mul_le_mul_left _ (isRightLeMul hA)
      _ = 8 * (n * κ) := by ring
  case triImpl =>
    intro X hX
    have hW : ∀ t, (S.encodeBound_2 enc (Function.invFun enc)).matrixNeNatAbs i (ElimCondCondition κ t) (fun b v r => X (v, e (b, r))) =
        B.matrixNeNatAbs ((C + β) * n) (C' * n) i κ (fun y => y 0 = y 2 ∧ y 1 = y 3)
          (fun b v => existsNumberFieldFinrank n fun r => X (v, e (b, r))) t := by
      intro t
      rw [S.encodeBoundIdentity hde]
      unfold MaskedFourVertexModel.matrixNeNatAbs FamElimInrDepNilData.matrixNeNatAbs
      refine Finset.sum_congr rfl fun st _ => ?_
      have halImpl : S.IsAlgebraicSubringCondition (ElimCondCondition κ t) st ↔ CharZeroCondition_4 κ t st := by
        rw [← elimInrIff_2]; simp only [MaskedFourVertexModel.IsAlgebraicSubringCondition, hfl]
      simp only [halImpl]
      congr 1
      exact Finset.prod_congr rfl fun b _ => htermImpl _ _ _
    simp only [hW] at hX ⊢
    have hSumMemPowerset := addBound_315 (N := x' * m) (L := n * κ) hC hC' hMDivisibility hCardBound_13 hxm
    have h := termSumInProof (D := D) (i := i) (κ := κ) (p := valInProof_7 (8 * K + 6 * (x + 1)) x C C' β (n * m)) hB
      (by simp only [valInProof_7, Fintype.card_fin]; rw [show C * n * κ = C * (n * κ) by ring]; exact hSumMemPowerset.1)
      (by simpa [valInProof_7] using hxm)
      (by simp only [valInProof_7, Fintype.card_fin]; rw [show C' * n * κ = C' * (n * κ) by ring]; exact hSumMemPowerset.2)
      (fun b v => existsNumberFieldFinrank n fun r => X (v, e (b, r))) hX
    convert h using 1
    simp only [(existsNumberFieldFinrank n).apply_eq_iff_eq, funext_iff]
    constructor
    · rintro ⟨hAddSubgroupBound, h13⟩ b
      exact ⟨fun r => hAddSubgroupBound _, fun r => h13 _⟩
    · intro h
      exact ⟨e.surjective.forall.2 fun colIdentity => (h colIdentity.1).1 colIdentity.2, e.surjective.forall.2 fun colIdentity => (h colIdentity.1).2 colIdentity.2⟩

end mvPowerSeries_6
end
end ArithmeticProofFramework.DyadicCycleBound
