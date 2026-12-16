module
public import P.BombieriLangHeights.IdealSheafHeights.ArithmeticCondition
public import P.BombieriLangHeights.DivisorialModels.AlgOfSizeMatrixDet
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.IdealSheafHeights.LiftLiftConditionCondition_10
open AbcStatement NumberField Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl Arithmetic.V.SchemeSetting
open Arithmetic.CompleteVarieties Arithmetic.CompleteVarieties.LangCondition_3

private theorem algOfSize_4 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, hvImpl⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hvImpl⟩

private theorem powLePowRightTwoPos_3 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : AlgebraicIndependentAlgOfSize g P T) : AlgebraicIndependentAlgOfSize g' P T := by
  obtain ⟨hM, hind, hx, hB⟩ := hP
  exact ⟨hM.trans h, hind, fun c => algOfSize_4 h (hx c),
    fun j => ⟨(hB j).1.trans h, (hB j).2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩⟩

private theorem pointEq {K F : Type} [Field K] [Field F] (z : PointImpl K F) {a : K} (ha : a ∈ z.A) :
    z.val a = z.φ ⟨a, ha⟩ := by
  simp [PointImpl.val, ha]

private theorem mulIdentity_267 {K F : Type} [Field K] [Field F] (z : PointImpl K F) {a c : K} (ha : a ∈ z.A)
    (hc : c ∈ z.A) : z.val (a * c) = z.val a * z.val c := by
  rw [pointEq z ha, pointEq z hc, pointEq z (z.A.mul_mem ha hc)]
  exact map_mul z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem powIdentity_90 {K F : Type} [Field K] [Field F] (z : PointImpl K F) {a : K} (ha : a ∈ z.A) (e : ℕ) :
    z.val (a ^ e) = z.val a ^ e := by
  rw [pointEq z ha, pointEq z (z.A.pow_mem ha e)]
  exact map_pow z.φ ⟨a, ha⟩ e

private theorem normIdentity_32 (hPL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (w : Place F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  have hl := (hPL F).1 w
  induction e with
  | zero =>
    have h1 := (hl 1 1).1
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hl 1 1).2.2.2.1).1 h)
    rw [mul_one] at h1
    rw [pow_zero, pow_zero]
    exact (mul_right_eq_self₀.mp h1.symm).resolve_right h0
  | succ k ih => rw [pow_succ, (hl _ _).1, ih, pow_succ]

private theorem boundBound_5 (hPL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (w : Place F) {a c : ℕ}
    (h : a ≤ c) : w.bound (factorial a) ≤ w.bound (factorial c) := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : factorial c = factorial a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (hPL F).2.1 w
  rw [he, (hl (factorial a) ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (hl (factorial a) 1).1) (hl ⟨m, hm0⟩ 1).1

theorem algOfSizeMatrixDet_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : AlgebraicIndependentAlgOfSize g P T) (hT : HeightBounds.ArithmeticEffectiveFormCondition P T) {c : P.K} {e : ℕ} (he : e ≤ g)
    (hc : AlgOfSize g (P.x ∘ T) c) {u : Fin P.n → P.K} (hu : ∀ l, AlgOfSize (G g) (P.x ∘ T) (u l)) :
    AlgOfSize (G^[4] g) (P.x ∘ T) (P.matrixDet u) ∧
      AlgOfSize (G^[6] g) (P.x ∘ T) (c * P.matrixDet u ^ e) := by
  classical
  let E : FieldCharZeroCharZeroQuotData := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have hg1 : g ≤ G g := hG.bLePow 1 g
  have hx0 : AlgOfSize g (P.x ∘ T) (P.x 0) := hP.2.2.1 0
  have hJImpl : AlgOfSize (G^[4] g) (P.x ∘ T) (P.matrixDet u) :=
    (algOfSizeMatrixDet hG hL (powLePowRightTwoPos_3 hg1 hP) hT (algOfSize_4 hg1 hx0) hu).1
  refine ⟨hJImpl, ?_⟩
  have h0 : AlgOfSize (G^[4] g) (P.x ∘ T) (0 : P.K) := by
    rw [Function.iterate_succ_apply']
    have h := (hL.1 E (G^[3] g) _ _ (algOfSize_4 (hG.bLePow 3 g) hx0)
      (algOfSize_4 (hG.bLePow 3 g) hx0)).2.2.2.2.2 0 (by simp)
    rw [Int.cast_zero] at h
    exact h
  have hpowImpl : AlgOfSize (G^[5] g) (P.x ∘ T) (P.matrixDet u ^ e) := by
    have hdetImpl := (hL.2.1 E (G^[4] g) (Fin e)).2 (Matrix.diagonal fun _ : Fin e => P.matrixDet u)
      (by rw [Fintype.card_fin]; exact he.trans (hG.bLePow 4 g)) fun i j => by
        rw [Matrix.diagonal_apply]
        split_ifs
        · exact hJImpl
        · exact h0
    rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hdetImpl
    rw [Function.iterate_succ_apply']
    exact hdetImpl
  rw [Function.iterate_succ_apply']
  exact (hL.1 E (G^[5] g) _ _ (algOfSize_4 (hG.bLePow 5 g) hc) hpowImpl).2.1

end Arithmetic.CompleteVarieties.IdealSheafHeights.LiftLiftConditionCondition_10

namespace Arithmetic.CompleteVarieties.IdealSheafHeights
open AbcStatement NumberField Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl Arithmetic.V.SchemeSetting
open Arithmetic.CompleteVarieties Arithmetic.CompleteVarieties.LangCondition_3 LiftLiftConditionCondition_10

theorem hPdimTIndep : LiftLiftConditionCondition_10 := by
  classical
  intro hPL G G' liftInProof_39 hL hC hPdimT hDF g P T s n e t b hP hT hs hn he ht hb hb0Impl hdivImpl F _ _ z w hz hw
  have hG := liftInProof_39.1
  let E : FieldCharZeroCharZeroQuotData := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have hnPImpl := gBound_2 hP
  have hg1 : g ≤ G g := hG.bLePow 1 g
  obtain ⟨hSfLeMul, hSc⟩ := hC E (G g) (show Fintype.card (Fin P.n) ≤ G g by simpa using hnPImpl.trans hg1)
  let S : Set P.K := {f | AlgOfSize (G g) (P.x ∘ T) f}
  have : Fintype S := hSfLeMul.fintype
  have hcardS : Fintype.card S ≤ G^[2] g := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hSc
  let ι := {u : Fin P.n → S // P.matrixDet (fun l => (u l : P.K)) ≠ 0} × Fin n
  let evalEqZero_3 : ι → P.K := fun j => b j.2 * P.matrixDet (fun l => (j.1.1 l : P.K)) ^ e
  let g₁ := G^[6] g
  have hLeTransIdentity_15 : g ≤ g₁ := hG.bLePow 6 g
  have hPowEqIterateSuccApply : G g₁ ≤ G' g := liftInProof_39.le (i := 7) (Function.iterate_succ_apply' G 6 g).ge (by norm_num)
  have hsize : ∀ (u : Fin P.n → S) (i : Fin n), AlgOfSize (G^[4] g) (P.x ∘ T) (P.matrixDet fun l => (u l : P.K)) ∧
      AlgOfSize g₁ (P.x ∘ T) (b i * P.matrixDet (fun l => (u l : P.K)) ^ e) :=
    fun u i => algOfSizeMatrixDet_3 hG hL hP hT he (hb i) fun l => (u l).2
  have hcard : Fintype.card ι ≤ g₁ := by
    rw [Fintype.card_prod, Fintype.card_fin]
    refine hG.up (i := 4) ?_ (by norm_num)
    refine hG.mulLeMax (i := 3) ((Fintype.card_subtype_le _).trans ?_) (hn.trans (hG.bLePow 3 g))
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hG.derivIdealSheafIterate_pow_le (i := 2) hcardS (hnPImpl.trans (hG.bLePow 2 g))
  have hFtImpl : E.FamImpl g₁ t :=
    ⟨show Fintype.card (Fin P.n) ≤ g₁ by simpa using hnPImpl.trans hLeTransIdentity_15, by simpa using hs.trans hLeTransIdentity_15,
      fun l => algOfSize_4 hLeTransIdentity_15 (ht l)⟩
  have hFc : E.FamImpl g₁ evalEqZero_3 :=
    ⟨show Fintype.card (Fin P.n) ≤ g₁ by simpa using hnPImpl.trans hLeTransIdentity_15, hcard, fun j => (hsize j.1.1 j.2).2⟩
  have hvalImpl : ∀ O : ValuationSubring E.K, ArithmeticCondition_2 O t → ∃ j, 1 ≤ O.valuation (evalEqZero_3 j) := by
    intro O hO
    obtain ⟨u, i, hu, hJ0Impl, h1⟩ := hDF g P T s n e t b hP hT he ht hb hb0Impl hdivImpl O hO
    exact ⟨(⟨fun l => ⟨u l, hu l⟩, hJ0Impl⟩, i), h1⟩
  have hgen : AlgOfSizeCondition (G g₁) E.y z := fun f hf => hz f (algOfSize_4 hPowEqIterateSuccApply hf)
  obtain ⟨⟨⟨u, hJ0Impl⟩, i⟩, hj⟩ := hPdimT E g₁ (Fin s) ι t evalEqZero_3 hFtImpl hFc hvalImpl F z w hgen
    fun l => (hw l).trans (boundBound_5 hPL w hLeTransIdentity_15)
  have hGG' : G g ≤ G' g := liftInProof_39.le (i := 1) (by rw [Function.iterate_one]) (by norm_num)
  refine ⟨fun l => (u l : P.K), i, fun l => algOfSize_4 hGG' (u l).2, hJ0Impl, ?_⟩
  have hMem_21 : b i ∈ z.A := hz _ (algOfSize_4 (hg1.trans hGG') (hb i))
  have hJA : P.matrixDet (fun l => (u l : P.K)) ∈ z.A :=
    hz _ (algOfSize_4 (liftInProof_39.le (i := 4) le_rfl (by norm_num)) (hsize u i).1)
  have hl := (hPL F).1 w
  change 1 ≤ w.bound (factorial (G g₁)) * w.norm (z.val (b i * P.matrixDet (fun l => (u l : P.K)) ^ e)) at hj
  rw [mulIdentity_267 z hMem_21 (z.A.pow_mem hJA e), (hl _ _).1, powIdentity_90 z hJA, normIdentity_32 hPL] at hj
  have hX : 0 ≤ w.norm (z.val (b i)) * w.norm (z.val (P.matrixDet fun l => (u l : P.K))) ^ e :=
    mul_nonneg (hl _ 1).2.2.1 (pow_nonneg (hl _ 1).2.2.1 e)
  exact hj.trans (mul_le_mul_of_nonneg_right (boundBound_5 hPL w hPowEqIterateSuccApply) hX)

end Arithmetic.CompleteVarieties.IdealSheafHeights
