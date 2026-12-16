module
public import P.BombieriLangHeights.DivisorialModels.AlgOfSizeMatrixDet
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties
open AbcStatement NumberField Height Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl Arithmetic.V.SchemeSetting
open LangCondition_3

private theorem algOfSize_4 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, hvImpl⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hvImpl⟩

private theorem pointEq {K F : Type} [Field K] [Field F] (z : PointImpl K F) {a : K} (ha : a ∈ z.A) :
    z.val a = z.φ ⟨a, ha⟩ := by
  simp [PointImpl.val, ha]

private theorem mulIdentity_267 {K F : Type} [Field K] [Field F] (z : PointImpl K F) {a c : K} (ha : a ∈ z.A)
    (hc : c ∈ z.A) : z.val (a * c) = z.val a * z.val c := by
  rw [pointEq z ha, pointEq z hc, pointEq z (z.A.mul_mem ha hc)]
  exact map_mul z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem valueEqZero_2 {K F : Type} [Field K] [Field F] (z : PointImpl K F) : z.val 0 = 0 := by
  rw [pointEq z z.A.zero_mem]
  exact map_zero z.φ

private theorem boundBound_5 (hPL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (w : Place F) {a c : ℕ}
    (h : a ≤ c) : w.bound (factorial a) ≤ w.bound (factorial c) := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : factorial c = factorial a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (hPL F).2.1 w
  rw [he, (hl (factorial a) ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (hl (factorial a) 1).1) (hl ⟨m, hm0⟩ 1).1

theorem langCondition_20 : LangCondition_3 := by
  intro hPL G G' liftInProof_39 hL hC hPdimT g P T s t b hP hT hs ht hb hF F _ _ z w hz hw
  have hG := liftInProof_39.1
  let E : FieldCharZeroCharZeroQuotData := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have hn := gBound_2 hP
  obtain ⟨hSfLeMul, hSc⟩ := hC E g (show Fintype.card (Fin P.n) ≤ g by simpa using hn)
  let S : Set P.K := {f | AlgOfSize g (P.x ∘ T) f}
  have : Fintype S := hSfLeMul.fintype
  have hcardS : Fintype.card S ≤ G g := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hSc
  let g₁ := G^[4] g
  have hLeTransIdentity_15 : g ≤ g₁ := hG.bLePow 4 g
  have hPowEqIterateSuccApply : G g₁ ≤ G' g := liftInProof_39.le (i := 5) (Function.iterate_succ_apply' G 4 g).ge (by norm_num)
  have hsize : ∀ u : Fin P.n → S, AlgOfSize (G^[3] g) (P.x ∘ T) (P.matrixDet fun i => (u i : P.K)) ∧
      AlgOfSize (G^[4] g) (P.x ∘ T) (b * P.matrixDet fun i => (u i : P.K)) :=
    fun u => algOfSizeMatrixDet hG hL hP hT hb fun i => (u i).2
  have hcard : Fintype.card (Fin P.n → S) ≤ g₁ := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hG.up (hG.derivIdealSheafIterate_pow_le (i := 1) (by simpa using hcardS) (hn.trans (hG.bLePow 1 g))) (by norm_num)
  have hFtImpl : E.FamImpl g₁ t :=
    ⟨show Fintype.card (Fin P.n) ≤ g₁ by simpa using hn.trans hLeTransIdentity_15, by simpa using hs.trans hLeTransIdentity_15,
      fun l => algOfSize_4 hLeTransIdentity_15 (ht l)⟩
  have hFc : E.FamImpl g₁ fun u : Fin P.n → S => b * P.matrixDet fun i => (u i : P.K) :=
    ⟨show Fintype.card (Fin P.n) ≤ g₁ by simpa using hn.trans hLeTransIdentity_15, hcard, fun u => (hsize u).2⟩
  have hvalImpl : ∀ O : ValuationSubring E.K, ArithmeticCondition_2 O t →
      ∃ u : Fin P.n → S, 1 ≤ O.valuation (b * P.matrixDet fun i => (u i : P.K)) := by
    intro O hO
    obtain ⟨u, hu, h1⟩ := hF O hO
    exact ⟨fun i => ⟨u i, hu i⟩, h1⟩
  have hgen : AlgOfSizeCondition (G g₁) E.y z := fun f hf => hz f (algOfSize_4 hPowEqIterateSuccApply hf)
  obtain ⟨j, hj⟩ := hPdimT E g₁ (Fin s) (Fin P.n → S) t _ hFtImpl hFc hvalImpl F z w hgen
    fun l => (hw l).trans (boundBound_5 hPL w hLeTransIdentity_15)
  set u : Fin P.n → P.K := fun i => (j i : P.K)
  have hMem_21 : b ∈ z.A := hz b (algOfSize_4 (liftInProof_39.le (i := 0) le_rfl (by norm_num)) hb)
  have hJA : P.matrixDet u ∈ z.A := hz _ (algOfSize_4 (liftInProof_39.le (i := 3) le_rfl (by norm_num)) (hsize j).1)
  have hl1Impl := (hPL F).1 w
  have hl2Impl := (hPL F).2.1 w
  have hj' : 1 ≤ w.bound (factorial (G g₁)) * (w.norm (z.val b) * w.norm (z.val (P.matrixDet u))) := by
    rw [← (hl1Impl _ _).1, ← mulIdentity_267 z hMem_21 hJA]
    exact hj
  have hB1 : 1 ≤ w.bound (factorial (G g₁)) := (hl2Impl _ 1).1
  have hnb := (hl1Impl (z.val b) 1).2.2.1
  have realInProof_56 := (hl1Impl (z.val (P.matrixDet u)) 1).2.2.1
  have hpos : 0 < w.norm (z.val b) * w.norm (z.val (P.matrixDet u)) := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  have hb0Impl : 0 < w.norm (z.val b) := lt_of_le_of_ne hnb fun h => by rw [← h, zero_mul] at hpos; exact lt_irrefl _ hpos
  have hJ0Impl : 0 < w.norm (z.val (P.matrixDet u)) :=
    lt_of_le_of_ne realInProof_56 fun h => by rw [← h, mul_zero] at hpos; exact lt_irrefl _ hpos
  refine ⟨u, fun i => (j i).2, fun h0 => ?_, ?_⟩
  · rw [h0, valueEqZero_2, ((hl1Impl 0 1).2.2.2.1).2 rfl] at hJ0Impl
    exact lt_irrefl _ hJ0Impl
  · have differentiableOnEqExp : 0 ≤ Real.log (w.bound (factorial (G g₁))) + Real.log (w.norm (z.val b)) +
        Real.log (w.norm (z.val (P.matrixDet u))) := by
      rw [← Real.log_mul (by positivity) hb0Impl.ne', ← Real.log_mul (by positivity) hJ0Impl.ne']
      exact Real.log_nonneg (by rw [mul_assoc]; exact hj')
    have htargetInProof := Real.log_le_log (by positivity) (boundBound_5 hPL w hPowEqIterateSuccApply)
    linarith

end Arithmetic.CompleteVarieties
