import P.CurvesOverFunctionFields.FieldOfModuli.TrdegFrame
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli.FinsumMemInterSupportEqMemIcoTheory

open Arithmetic.FunctionFieldCurves

section Local

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IrreducibleSubmoduleCondition K L]

theorem zNeZero_7 (P : PlaceImpl K L) {z : L} (hz : P.valuationIdentity z = 1) : z ≠ 0 := by
  intro h
  rw [h, PlaceImpl.valuationEqWithZero] at hz
  exact absurd hz (by norm_num)

theorem valueEqZero_2 (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl K L) : P.val (0 : L) = 0 := by
  simpa using P.algebraMapEqC hL.unfoldVAdd hL.addValuationWithTop hL.ratFunc hL.ratFunc_2 (0 : K)

theorem valueEqZero_380 (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl K L) (z : L) (n : ℕ) : P.polynomialMvPolynomial_17 z 0 n = 0 := by
  induction n with
  | zero => simp [PlaceImpl.polynomialMvPolynomial_17]
  | succ n ih => simp [PlaceImpl.polynomialMvPolynomial_17, ih, valueEqZero_2 hL P]

theorem valueEqZero_111 (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl K L) (z : L) (i : ℤ) : P.aevalEqZero_4 z i 0 = 0 := by
  unfold PlaceImpl.aevalEqZero_4
  split_ifs
  · rfl
  · rw [valueEqZero_380 hL P, valueEqZero_2 hL P]

theorem valuationIdentityInl (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl K L) {z : L} (hz : P.valuationIdentity z = 1) (f : L) (n : ℕ) :
    P.oneLeFinrank 0 (P.polynomialMvPolynomial_17 z f n) := by
  have hz0Impl := zNeZero_7 P hz
  induction n with
  | zero =>
    change P.oneLeFinrank 0 (f * z ^ (-(P.valuationIdentity f)))
    by_cases hf : f = 0
    · exact Or.inl (by simp [hf])
    · right
      rw [hL.unfoldVAdd K L P _ _ hf (zpow_ne_zero _ hz0Impl), P.valuationIdentityIdentity hL.unfoldVAdd hz0Impl, hz]
      omega
  | succ n ih =>
    change P.oneLeFinrank 0 ((P.polynomialMvPolynomial_17 z f n - algebraMap K L (P.val (P.polynomialMvPolynomial_17 z f n))) / z)
    by_cases h0 : P.polynomialMvPolynomial_17 z f n - algebraMap K L (P.val (P.polynomialMvPolynomial_17 z f n)) = 0
    · exact Or.inl (by rw [h0, zero_div])
    · have h1 := (P.algebraMapInProof_8 hL.ratFunc_2 ih).resolve_left h0
      right
      rw [P.valuationIdentityIdentity_2 hL.unfoldVAdd h0 hz0Impl, hz]
      omega

theorem fEqIco (P : PlaceImpl K L) {z : L} (hz : P.valuationIdentity z = 1) (f : L)
    (n : ℕ) : f = (∑ l ∈ Finset.Ico (P.valuationIdentity f) (P.valuationIdentity f + n),
      algebraMap K L (P.aevalEqZero_4 z l f) * z ^ l) + z ^ (P.valuationIdentity f + n) * P.polynomialMvPolynomial_17 z f n := by
  have hz0Impl := zNeZero_7 P hz
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Finset.Ico_self, Finset.sum_empty, zero_add, PlaceImpl.polynomialMvPolynomial_17]
    rw [mul_left_comm, ← zpow_add₀ hz0Impl, add_neg_cancel, zpow_zero, mul_one]
  | succ n ih =>
    have hI : Finset.Ico (P.valuationIdentity f) (P.valuationIdentity f + ((n + 1 : ℕ) : ℤ)) =
        insert (P.valuationIdentity f + n) (Finset.Ico (P.valuationIdentity f) (P.valuationIdentity f + n)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      push_cast
      omega
    have hc : P.aevalEqZero_4 z (P.valuationIdentity f + n) f = P.val (P.polynomialMvPolynomial_17 z f n) := by
      unfold PlaceImpl.aevalEqZero_4
      split_ifs with h
      · omega
      · rw [add_sub_cancel_left, Int.toNat_natCast]
    have hr : P.polynomialMvPolynomial_17 z f (n + 1) * z = P.polynomialMvPolynomial_17 z f n - algebraMap K L (P.val (P.polynomialMvPolynomial_17 z f n)) :=
      div_mul_cancel₀ _ hz0Impl
    have key : z ^ (P.valuationIdentity f + n) * P.polynomialMvPolynomial_17 z f n = algebraMap K L (P.val (P.polynomialMvPolynomial_17 z f n)) *
        z ^ (P.valuationIdentity f + n) + z ^ (P.valuationIdentity f + ((n + 1 : ℕ) : ℤ)) * P.polynomialMvPolynomial_17 z f (n + 1) := by
      push_cast
      rw [← add_assoc, zpow_add_one₀ hz0Impl]
      linear_combination (-(z ^ (P.valuationIdentity f + n))) * hr
    rw [hI, Finset.sum_insert (by simp), hc]
    calc f = _ := ih
      _ = _ := by rw [key]; ring

theorem comapBound (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl K L) (b : Derivation ℤ K K) (a : Derivation ℤ L L)
    (hab : RedAlgebraMapMapAlgebraMapOnFunData b a) {z w : L} (hz : P.valuationIdentity z = 1) (hw : P.valuationIdentity w = 1) (ha : P.oneLeFinrank 0 (a z)) :
    P.oneLeFinrank 0 (a w) := by
  have h1 := (hL.ratFunc_11 K L P z a b hz hab).1.mpr ((hL.placeCondition_2 K L P _).mpr ha)
  have hw' : w ∈ P.R := (hL.placeCondition_2 K L P w).mpr (Or.inr (by rw [hw]; norm_num))
  exact (hL.placeCondition_2 K L P _).mp (h1 w hw')

theorem finsuppAddApply (hL : CardInjectiveSupportMonomialPrimes) (X : Frame K L) {q : L} (hq : q ∈ X.R 2 0) (P : PlaceImpl K L)
    {z : L} (hz : P.valuationIdentity z = 1) : P.oneLeFinrank (2 * P.valuationIdentity (X.D z)) q := by
  have hq' : q ∈ pImpl K ((2 : ℤ) • X.K + 0) := hq
  have h := (hL.placeCondition K L _ q).mp hq' P
  have hK := hL.ratFunc_9 K L X P z hz
  convert h using 1
  simp [hK]

theorem finrankBoundEqZero (hL : CardInjectiveSupportMonomialPrimes) (X : Frame K L) (a : Derivation ℤ L L) {q : L}
    (hq : q ∈ X.R 2 0) (P : PlaceImpl K L) {z : L} (hz : P.valuationIdentity z = 1) (ha : P.oneLeFinrank 0 (a z)) :
    X.finrankBound P (q * a z / X.D z) = 0 := by
  have hD := X.valueNeZero_19 hL.ratFunc hL.frameCondition hL.derivationCondition P hz
  have hK := hL.ratFunc_9 K L X P z hz
  apply hL.ratFunc_16 K L X P
  rw [hK, neg_neg, div_eq_mul_inv]
  have hi : P.oneLeFinrank (-P.valuationIdentity (X.D z)) (X.D z)⁻¹ := Or.inr (le_of_eq (P.orderIdentity hL.unfoldVAdd hD).symm)
  have h1 := P.algebraMapInProof_3 hL.unfoldVAdd (P.algebraMapInProof_3 hL.unfoldVAdd (finsuppAddApply hL X hq P hz) ha) hi
  exact P.leTransInProof (by omega) h1

theorem finrankBoundIdentity_33 (hL : CardInjectiveSupportMonomialPrimes) (X : Frame K L) (b : Derivation ℤ K K) (a : Derivation ℤ L L)
    (hab : RedAlgebraMapMapAlgebraMapOnFunData b a) {q : L} (hq : q ∈ X.R 2 0) (P : PlaceImpl K L) {z w : L} (hz : P.valuationIdentity z = 1)
    (hw : P.valuationIdentity w = 1) : X.finrankBound P (q * a z / X.D z) = X.finrankBound P (q * a w / X.D w) := by
  have hDz := X.valueNeZero_19 hL.ratFunc hL.frameCondition hL.derivationCondition P hz
  have hDw := X.valueNeZero_19 hL.ratFunc hL.frameCondition hL.derivationCondition P hw
  let δ : Derivation ℤ L L := a - (a w / X.D w) • X.D.restrictScalars ℤ
  have hδ : ∀ y, δ y = a y - a w / X.D w * X.D y := fun y => rfl
  have hMapAlgebraMapIdentity : RedAlgebraMapMapAlgebraMapOnFunData b δ := fun y => by rw [hδ, hab y, X.D.map_algebraMap, mul_zero, sub_zero]
  have hInlIdentity_4 : P.oneLeFinrank 0 (δ w) := Or.inl (by rw [hδ, div_mul_cancel₀ _ hDw, sub_self])
  have h0 := finrankBoundEqZero hL X δ hq P hz (comapBound hL P b δ hMapAlgebraMapIdentity hw hz hInlIdentity_4)
  have he : q * a z / X.D z = q * a w / X.D w + q * δ z / X.D z := by
    rw [hδ]
    field_simp
    ring
  rw [he, (hL.ratFunc_13 K L X P _ _ 0).1, h0, add_zero]

theorem valuationIdentityDistinct_4 (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl K L) (b : Derivation ℤ K K) (a : Derivation ℤ L L)
    (hab : RedAlgebraMapMapAlgebraMapOnFunData b a) {z : L} (hz : P.valuationIdentity z = 1) {e : ℤ} (hz0Impl : a z ≠ 0) (he : P.valuationIdentity (a z) = -e)
    (he1 : 1 ≤ e) {f : L} (hf : f ≠ 0) (hn : P.valuationIdentity f ≠ 0) :
    a f ≠ 0 ∧ P.valuationIdentity (a f) = P.valuationIdentity f - 1 - e := by
  have hch : CharZero K := IrreducibleSubmoduleCondition.charZeroInProof (F := L)
  have hD := (hL.ratFunc_11 K L P z a b hz hab).2 f
  have hfc : ∀ i < P.valuationIdentity f, P.aevalEqZero_4 z i f = 0 := fun i hi => by
    simp [PlaceImpl.aevalEqZero_4, hi]
  have hlowImpl : ∀ i < P.valuationIdentity f - 1 - e, P.aevalEqZero_4 z i (a f) = 0 := by
    intro i hi
    rw [hD, hfc i (by omega), map_zero, zero_add, he, Finset.Icc_eq_empty (by omega),
      Finset.sum_empty]
  have htop : P.aevalEqZero_4 z (P.valuationIdentity f - 1 - e) (a f) ≠ 0 := by
    rw [hD, hfc _ (by omega), map_zero, zero_add, he,
      show P.valuationIdentity f - 1 - e + 1 - P.valuationIdentity f = -e by ring, Finset.Icc_self, Finset.sum_singleton,
      show P.valuationIdentity f - 1 - e - -e + 1 = P.valuationIdentity f by ring]
    have h1 := (hL.ratFunc_17 K L P z (a z) hz hz0Impl).2
    have h2 := (hL.ratFunc_17 K L P z f hz hf).2
    rw [he] at h1
    exact mul_ne_zero (mul_ne_zero h1 (Int.cast_ne_zero.mpr hn)) h2
  have haf : a f ≠ 0 := fun h => htop (by rw [h, valueEqZero_111 hL])
  refine ⟨haf, ?_⟩
  have h3 := hL.ratFunc_17 K L P z (a f) hz haf
  rcases lt_trichotomy (P.valuationIdentity (a f)) (P.valuationIdentity f - 1 - e) with h | h | h
  · exact absurd (hlowImpl _ h) h3.2
  · exact h
  · exact absurd (h3.1 _ h) htop

theorem inlValuationIdentity (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl K L) (b : Derivation ℤ K K) (a : Derivation ℤ L L)
    (hab : RedAlgebraMapMapAlgebraMapOnFunData b a) (A : Subring L) (hA : ∀ f ∈ A, a f ∈ A) (hR : ∀ f ∈ A, P.oneLeFinrank 0 f)
    (hfr : ∀ y : L, ∃ u ∈ A, ∃ s ∈ A, y = u / s) {z : L} (hz : P.valuationIdentity z = 1) : P.oneLeFinrank 0 (a z) := by
  by_contra H
  have hz0Impl : a z ≠ 0 := fun h => H (Or.inl h)
  have hneg : P.valuationIdentity (a z) < 0 := by
    by_contra h'
    exact H (Or.inr (by omega))
  set e := -P.valuationIdentity (a z) with measurableEquivPiFinSuccAbove
  have he : P.valuationIdentity (a z) = -e := by omega
  have he1 : 1 ≤ e := by omega
  have hordImpl : ∀ f ∈ A, f ≠ 0 → 0 ≤ P.valuationIdentity f := fun f hf h0 => (hR f hf).resolve_left h0
  have hdivImpl : ∀ N : ℕ, ∀ f ∈ A, f ≠ 0 → P.valuationIdentity f = N → (e + 1) ∣ P.valuationIdentity f := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro f hf h0 hN
      by_cases inlInr : N = 0
      · rw [hN, inlInr]
        exact dvd_zero _
      have ⟨haf, hPrimrecSuccEqZero_4⟩ := valuationIdentityDistinct_4 hL P b a hab hz hz0Impl he he1 h0 (by omega)
      have hpos := hordImpl _ (hA f hf) haf
      have h1 := ih (P.valuationIdentity (a f)).toNat (by omega) _ (hA f hf) haf (by omega)
      have h2 : P.valuationIdentity f = P.valuationIdentity (a f) + (e + 1) := by omega
      rw [h2]
      exact dvd_add h1 (dvd_refl _)
  obtain ⟨u, hu, s, hs, hLocal⟩ := hfr z
  have hz' := zNeZero_7 P hz
  have hs0 : s ≠ 0 := fun h => hz' (by rw [hLocal, h, div_zero])
  have hu0 : u ≠ 0 := fun h => hz' (by rw [hLocal, h, zero_div])
  have h1 := hdivImpl _ u hu hu0 (Int.toNat_of_nonneg (hordImpl u hu hu0)).symm
  have h2 := hdivImpl _ s hs hs0 (Int.toNat_of_nonneg (hordImpl s hs hs0)).symm
  have h3 : P.valuationIdentity z = P.valuationIdentity u - P.valuationIdentity s := by rw [hLocal, P.valuationIdentityIdentity_2 hL.unfoldVAdd hu0 hs0]
  have h4 : (e + 1) ∣ P.valuationIdentity z := by
    rw [h3]
    exact dvd_sub h1 h2
  rw [hz] at h4
  have := Int.le_of_dvd one_pos h4
  omega

end Local

end Arithmetic.FunctionFieldCurves.FieldOfModuli.FinsumMemInterSupportEqMemIcoTheory
