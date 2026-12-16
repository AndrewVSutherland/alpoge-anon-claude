import P.PointedCurveHeights.PointedCurveCells.CellsTrunc
import P.PointedCurveHeights.PointedCurveCells.PowStrictBound
import P.PointedCurveHeights.PointedCurveCells.CoeffConditionLeRfl
import P.PointedCurveHeights.PointedCurveNormalForms.Preimage

noncomputable section

open MvPolynomial Arithmetic.V.EffectiveForm
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.PointedCurveCells.NthLtOfLtCountMapMulLeMulTheory
open NormalForms
open HahnSeries (single)

variable {g : ℕ}

section Norms

variable {A : Type} [CommRing A]

private theorem powIdentity_633 (k m : ℕ) : ex^[k] (ex^[m] g) = ex^[k + m] g :=
  (Function.iterate_add_apply ex k m g).symm

private theorem genusBound_3 {k k' : ℕ} (h : k ≤ k') : ex^[k] g ≤ ex^[k'] g :=
  StrictMonoNatOfLtSuccIterateZeroTheory.monotoneGtPow_4 g h

private theorem yLeGenus {k : ℕ} (hk : 2 ≤ k) : 4 * g + 2 ≤ ex^[k] g ∧ (4 * g + 2) ^ 2 ≤ ex^[k] g ∧
    6 ≤ ex^[k] g := by
  have h8Impl := StrictMonoNatOfLtSuccIterateZeroTheory.powBoundInProof_331 g hk
  have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h2 : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 ≤ (4 * g + 2) ^ 2 := by nlinarith
  omega

private theorem mulBoundInProof_456 {c x : ℕ} (hc : c ≤ x + 2) : c * x ≤ ex x := by
  unfold ex
  calc c * x ≤ (x + 2) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hc (by omega)
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem kBound_15 (ν : RingSeminorm A) (hν : ν 1 ≤ 1) (k : ℕ) : ν (k : A) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    calc ν ((k : A) + 1) ≤ ν (k : A) + ν 1 := map_add_le_add ν _ _
      _ ≤ k + 1 := by linarith

private theorem nthLtMul_3 {C : MvPolynomialPolynomialConstBallData A g} (hC : C.IsAdmissibleImpl) {a : ℕ} (ha : a < g) :
    Nat.nth (· ∉ C.cardLeDistBound) a < 2 * g := by
  apply Nat.nth_lt_of_lt_count
  rw [Nat.count_eq_card_filter_range]
  have hsub : C.cardLeDistBound ⊆ Finset.range (2 * g) := fun i hi => Finset.mem_range.2 (hC.range i hi).2
  have hf : (Finset.range (2 * g)).filter (· ∉ C.cardLeDistBound) = Finset.range (2 * g) \ C.cardLeDistBound := by
    ext i; simp
  rw [hf, Finset.card_sdiff_of_subset hsub, Finset.card_range, hC.card]
  omega

private theorem bGtHmonoLe (searchInProof_2 : SmoothHypersurfacesEffectiveForm) (cellsInProof_10 : RingSeminormCoeffConditionCondition) (ν : RingSeminorm A) (hν : ν 1 ≤ 1)
    (hg : 0 < g) {C : MvPolynomialPolynomialConstBallData A g} {t : A} (ht : (small g : A) * t = 1) (hLe_124 : ν t ≤ 2)
    (b : Fin (2 * g) → A) (hb : ∀ h, ν (b h) ≤ 2) (hf : ∀ j, Bd ν (ex^[20 * (g + j + 1)] g) (C.f j))
    {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : CoeffCondition_4 1 Φ) (hSingleIdentity : Φ (C.instMulIdentityCard b) = single (-(2 * g : ℕ) : ℤ) 1) :
    ∀ j ≤ 4 * g + 1, Bd ν (ex^[100 * g + 47] g) (Φ (C.f j)) := by
  have bGt := searchInProof_2 A ν hν
  obtain ⟨s, hs⟩ : ∃ s, s = ex^[100 * g + 40] g := ⟨_, rfl⟩
  have hSumUnivSixIdentity : 6 ≤ s := hs ▸ (yLeGenus (by omega)).2.2
  have hAddIdentity_292 : 4 * g + 2 ≤ s := hs ▸ (yLeGenus (by omega)).1
  have hmono : ∀ y : A⸨X⸩, ∀ k k' : ℕ, Bd ν k y → k ≤ k' → Bd ν k' y := fun y k k' h hk =>
    (bGt.2.1 k y h).1 k' hk
  have hf' : ∀ j ≤ 4 * g + 1, Bd ν s (C.f j) := fun j hj =>
    hmono _ _ _ (hf j) (by rw [hs]; exact genusBound_3 (k := 20 * (g + j + 1)) (k' := 100 * g + 40) (by omega))
  have two_le : ∀ k : ℕ, 1 ≤ k → (2 : ℝ) ≤ 2 ^ k := fun k hk => by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  have htermImpl : ∀ h ∈ (Finset.univ : Finset (Fin (2 * g))), Bd ν (2 * s) (b h • C.f h) := fun h _ =>
    (bGt.2.1 s _ (hf' h (by omega))).2.2.2.1 _ ((hb h).trans (two_le s (by omega)))
  have hsum := bGt.2.2.1 (Fin (2 * g)) Finset.univ (fun h => b h • C.f h) (2 * s)
    (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (show 2 * g ≤ s by omega).trans ((Nat.lt_two_pow_self).le.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega))))
    htermImpl
  have hfnImpl : Bd ν (ex^[100 * g + 41] g) (C.instMulIdentityCard b) := by
    have h2 := bGt.2.2.1 (Fin 2) Finset.univ ![C.f (2 * g), ∑ h, b h • C.f h] (2 * (2 * s))
      (by simp; exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
      (fun i _ => by
        fin_cases i
        · exact hmono _ _ _ (hf' (2 * g) (by omega)) (by omega)
        · exact hsum)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    refine hmono _ _ _ h2 ?_
    rw [Function.iterate_succ_apply', ← hs]
    calc 2 * (2 * (2 * s)) = 8 * s := by ring
      _ ≤ ex s := mulBoundInProof_456 (by omega)
  have hdvd : 2 * g ∣ small g := by
    have hsmImpl : small g = ((4 * g + 2) ^ 4).factorial := rfl
    rw [hsmImpl]
    exact Nat.dvd_factorial (by omega) ((show 2 * g ≤ 4 * g + 2 by omega).trans (Nat.le_self_pow (by norm_num) _))
  obtain ⟨k, hk⟩ : ∃ k, k = small g / (2 * g) := ⟨_, rfl⟩
  have zeroLeCardDistinct : ((2 * g : ℕ) : A) * ((k : A) * t) = 1 := by
    rw [← mul_assoc, ← Nat.cast_mul, hk, Nat.mul_div_cancel' hdvd, ht]
  have hs2Impl := yLeGenus (g := g) (k := 100 * g + 41) (by omega)
  have hMulLeOne_8 : ν ((k : A) * t) ≤ 2 ^ ex^[100 * g + 41] g := by
    have finsuppSingle_53 := StrictMonoNatOfLtSuccIterateZeroTheory.smallLePow_2 g (k := 2) le_rfl
    have hkle : k ≤ small g := hk ▸ Nat.div_le_self _ _
    calc ν ((k : A) * t) ≤ ν (k : A) * ν t := map_mul_le_mul ν _ _
      _ ≤ (k : ℝ) * 2 := mul_le_mul (kBound_15 ν hν k) hLe_124 (apply_nonneg ν t) (by positivity)
      _ ≤ (2 ^ ex^[2] g : ℕ) := by
        have : k * 2 ≤ 2 ^ ex^[2] g := by omega
        exact_mod_cast this
      _ ≤ 2 ^ ex^[100 * g + 41] g := by
        push_cast
        exact pow_le_pow_right₀ (by norm_num) (genusBound_3 (by omega))
  intro j hj
  have hslImpl : s ≤ ex^[100 * g + 41] g := by
    rw [hs]; exact genusBound_3 (k := 100 * g + 40) (k' := 100 * g + 41) (by omega)
  have hz : Bd ν (ex^[100 * g + 41] g) (C.f j) := hmono _ _ _ (hf' j hj) hslImpl
  have := cellsInProof_10 A ν (2 * g) (ex^[100 * g + 41] g) ((k : A) * t) (C.instMulIdentityCard b) (C.f j) Φ (by omega) (by omega)
    zeroLeCardDistinct hν hMulLeOne_8 hΦ hSingleIdentity hfnImpl hz
  rwa [powIdentity_633, show 6 + (100 * g + 41) = 100 * g + 47 by ring] at this

theorem coeffBound_14 (searchInProof_2 : SmoothHypersurfacesEffectiveForm) (cellsInProof_10 : RingSeminormCoeffConditionCondition)
    (cellsInProof_8 : RingSeminormIsAdmissibleCondition) (ν : RingSeminorm A) (hν : ν 1 ≤ 1) (hg : 0 < g) {C C' : MvPolynomialPolynomialConstBallData A g}
    (hC : C.IsAdmissibleImpl) (hC' : C'.IsAdmissibleImpl) {t : A} (ht : (small g : A) * t = 1) (hLe_124 : ν t ≤ 2)
    (b : Fin (2 * g) → A) (hb : ∀ h, ν (b h) ≤ 2) (hf : ∀ j, Bd ν (ex^[20 * (g + j + 1)] g) (C.f j))
    {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : CoeffCondition_4 1 Φ) (hSingleIdentity : Φ (C.instMulIdentityCard b) = single (-(2 * g : ℕ) : ℤ) 1)
    (hiso : C.subsemiringDep C' 1 Φ) {w : A} (hw : C.matrixNth Φ C'.cardLeDistBound * w = 1) (hLe_151 : ν w ≤ 2) :
    ν C'.arithmeticEqMvPolynomial ≤ 2 ^ ex^[109 * g + 68] g ∧
      ∀ j ≤ 4 * g + 1, ∀ n ≤ ((4 * g + 2) ^ 2 : ℤ), ν ((C'.f j).coeff n) ≤ 2 ^ ex^[109 * g + 68] g := by
  have bGt := searchInProof_2 A ν hν
  have hCoeffIdentity_2 := bGtHmonoLe searchInProof_2 cellsInProof_10 ν hν hg ht hLe_124 b hb hf hΦ hSingleIdentity
  have hs := yLeGenus (g := g) (k := 100 * g + 47) (by omega)
  have hPowIdentity_801 : ν w ≤ 2 ^ ex^[100 * g + 47] g :=
    hLe_151.trans (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ ex^[100 * g + 47] g))
  obtain ⟨hHahnSeries_6, hjacImpl⟩ := cellsInProof_8 A ν g (ex^[100 * g + 47] g) w C C' Φ hν (by omega) hC hC' hiso hw hPowIdentity_801 hCoeffIdentity_2
  rw [powIdentity_633] at hHahnSeries_6 hjacImpl
  refine ⟨hjacImpl.trans (pow_le_pow_right₀ (by norm_num) (genusBound_3 (by omega))), fun j hj n hn => ?_⟩
  have hlev := yLeGenus (g := g) (k := 9 * (g + 1) + (100 * g + 47)) (by omega)
  have hn' : n ≤ ((ex^[9 * (g + 1) + (100 * g + 47)] g : ℕ) : ℤ) :=
    hn.trans (by exact_mod_cast hlev.2.1)
  have := (bGt.2.1 _ _ (hHahnSeries_6 j hj)).2.2.2.2.2 n hn'
  refine this.trans (pow_le_pow_right₀ (by norm_num) ?_)
  rw [← Function.iterate_succ_apply' ex]
  exact genusBound_3 (by omega)

theorem powBoundInProof_805 (searchInProof_2 : SmoothHypersurfacesEffectiveForm) (cellsInProof_10 : RingSeminormCoeffConditionCondition)
    (ν : RingSeminorm A) (hν : ν 1 ≤ 1) (hg : 0 < g) {C : MvPolynomialPolynomialConstBallData A g}
    (hC : C.IsAdmissibleImpl) {t : A} (ht : (small g : A) * t = 1) (hLe_124 : ν t ≤ 2)
    (b : Fin (2 * g) → A) (hb : ∀ h, ν (b h) ≤ 2) (hf : ∀ j, Bd ν (ex^[20 * (g + j + 1)] g) (C.f j))
    {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : CoeffCondition_4 1 Φ) (hSingleIdentity : Φ (C.instMulIdentityCard b) = single (-(2 * g : ℕ) : ℤ) 1)
    (S : Finset ℕ) : ν (C.matrixNth Φ S) ≤ 2 ^ ex^[109 * g + 68] g := by
  have bGt := searchInProof_2 A ν hν
  have hCoeffIdentity_2 := bGtHmonoLe searchInProof_2 cellsInProof_10 ν hν hg ht hLe_124 b hb hf hΦ hSingleIdentity
  have hs := yLeGenus (g := g) (k := 100 * g + 48) (by omega)
  have hentry : ∀ a c : Fin g, ν ((Φ (C.f (Nat.nth (· ∉ C.cardLeDistBound) a))).coeff (-(Nat.nth (· ∉ S) c : ℤ))) ≤
      2 ^ ex^[100 * g + 48] g := by
    intro a c
    have hlt := nthLtMul_3 hC a.2
    have := (bGt.2.1 (ex^[100 * g + 47] g) _ (hCoeffIdentity_2 (Nat.nth (· ∉ C.cardLeDistBound) a) (by omega))).2.2.2.2.2 (-(Nat.nth (· ∉ S) c : ℤ))
      (by omega)
    rwa [← Function.iterate_succ_apply' ex] at this
  have hdetImpl := (bGt.2.2.2.2 (Fin g) _ (ex^[100 * g + 48] g) (by rw [Fintype.card_fin]; omega) hentry).1
  unfold MvPolynomialPolynomialConstBallData.matrixNth
  refine hdetImpl.trans (pow_le_pow_right₀ (by norm_num) ?_)
  rw [← Function.iterate_succ_apply' ex]
  exact genusBound_3 (by omega)

end Norms

end Arithmetic.MilnorWood.GenusImpl.PointedCurveCells.NthLtOfLtCountMapMulLeMulTheory
