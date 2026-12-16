import P.PointedCurveHeights.PointedCurveCells.CellsTrunc
import P.PointedCurveHeights.PointedCurveNormalForms.Preimage
import P.PointedCurveHeights.PointedCurveNormalForms.AdjoinIdentity
import P.PointedCurveHeights.PointedCurveCells.CoeffConditionLeRfl
import P.PointedCurveHeights.PointedCurveCells.PowBound3
import P.PointedCurveHeights.PointedCurveCells.PowBound2

noncomputable section

open MvPolynomial Arithmetic.V.EffectiveForm
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.PointedCurveCells

open CoprimeMulRightAddRightCoprimeOneTheory LeInductionIterateTheory LogCondition_10

variable {g : ℕ}

private theorem mvPolynomialIdentity_7 {A B σ : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (x : σ → A)
    (Q : MvPolynomial σ ℤ) : ρ (aeval x Q) = aeval (ρ ∘ x) Q :=
  MvPolynomial.comp_aeval_apply x ρ.toIntAlgHom Q

private theorem arithmeticGenusEq_4 {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (C : MvPolynomialPolynomialConstBallData A g) {N : ℕ}
    (co : Fin N → ℕ × ℤ) : (C.map ρ).imLmEqReLm co = ρ ∘ C.imLmEqReLm co := rfl

private theorem nBound_18 {A : Type} [CommRing A] (ν : RingSeminorm A) (hν : ν 1 ≤ 1) (m : ℕ) :
    ν (m : A) ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    exact (map_add_le_add ν _ _).trans (by linarith)

private theorem boundedDegree {σ : Type} {k k' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded k P) (hk : k ≤ k') :
    Bounded k' P :=
  ⟨h.1.trans hk, h.2.trans (Nat.pow_le_pow_right (by norm_num) hk)⟩

private theorem boundedDegreeMvPolynomial_3 {σ : Type} (k : ℕ) : Bounded k (0 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simp

private theorem homogeneousEqP {A : Type} [CommRing A] (C : MvPolynomialPolynomialConstBallData A g) : C.map (RingHom.id A) = C := by
  cases C
  simp only [MvPolynomialPolynomialConstBallData.map, MvPolynomialPolynomialConstBallData.mk.injEq, true_and]
  funext j
  ext n
  rfl

private theorem mulDvdSmall (hg : 0 < g) : 2 * g ∣ small g :=
  Nat.dvd_factorial (by omega) (by nlinarith [Nat.le_self_pow (show 4 ≠ 0 by norm_num) (4 * g + 2)])

private theorem powBoundInProof_1267 (hg : 0 < g) : (4 * g + 2) ^ 4 + 1 ≤ 10000 * g ^ 4 := by
  have : 4 * g + 2 ≤ 6 * g := by omega
  have h := Nat.pow_le_pow_left this 4
  rw [mul_pow] at h
  norm_num at h
  have := Nat.one_le_pow 4 g hg
  omega

private theorem factorialBoundPolynomialIdentityLe (hg : 0 < g) : 20 * (g + (12 * (4 * g ^ 2 - 1) + 1) + 1) + 42 ≤ 10000 * g ^ 4 := by
  have h1 : g ≤ g ^ 2 := Nat.le_self_pow (by norm_num) g
  have h2 : g ^ 2 ≤ g ^ 4 := Nat.pow_le_pow_right hg (by norm_num)
  have h3 := Nat.one_le_pow 4 g hg
  omega

private theorem powBoundInProof_1649 (hg : 0 < g) : 2 ≤ 10000 * g ^ 4 := by
  have := Nat.one_le_pow 4 g hg
  omega

private theorem cardLePow_29 (hg : 0 < g) :
    ((4 * g + 2) ^ 4 + 1) ^ (4 * g + 2) * ((4 * g + 2) ^ 4 + 1) ^ (4 * g + 3) ≤ powLeAck_2 g := by
  have h3 := powBoundInProof_702 hg
  have hK : (4 * g + 2) ^ 4 + 1 ≤ ex^[3] g := by
    refine le_trans ?_ h3
    exact powBoundInProof_1267 hg
  have hE : 8 * g + 5 ≤ ex^[3] g := le_trans (by nlinarith [Nat.one_le_pow 4 g hg, Nat.le_self_pow (show 4 ≠ 0 by norm_num) g]) h3
  rw [← pow_add, show 4 * g + 2 + (4 * g + 3) = 8 * g + 5 by ring]
  refine (powBoundInProof_623 hK hE).trans (powBoundInProof_616 hg ?_)
  nlinarith [Nat.one_le_pow 4 g hg]

theorem atTopHrange : ArithmeticGenusCondition_27 := by
  intro atTopHrange_2 cellsInProof_7 searchInProof_2 atTopInProof_3 cellsInProof_9 cellsInProof_11 g N S co hg hS labelingInjective hrange
  obtain ⟨R, _, t, C, ht, hcoverAdm, hCS, hsurj, huniv, hbdImpl⟩ := cellsInProof_9 g N S co hg hS hrange
  set K := (4 * g + 2) ^ 4 with hLogIdentity_4
  set M := 12 * (4 * g ^ 2 - 1) + 1 with hMdefImpl
  set n₀ := 20 * (g + M + 1) with hn₀
  have hu : IsUnit (small g : R) := ⟨⟨_, t, ht, by rw [mul_comm]; exact ht⟩, rfl⟩
  set t₂ : R := ((small g / (2 * g) : ℕ) : R) * t with smallInProof_11
  have ht₂ : ((2 * g : ℕ) : R) * t₂ = 1 := by
    rw [smallInProof_11, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' (mulDvdSmall hg), ht]
  let ι := (Fin (4 * g + 2) → Fin (K + 1)) × (Fin (4 * g + 3) → Fin (K + 1))
  let bbImpl : ι → Fin (4 * g + 2) → ℕ := fun i h => (i.1 h : ℕ)
  let hAddEqMatrixIdentity : ι → Fin (4 * g + 3) → ℕ := fun i h => (i.2 h : ℕ)
  have hd : ∀ i, ∃ d, C.MvPolynomialAevalCondition_29 t₂ (bbImpl i) (hAddEqMatrixIdentity i) d := fun i => existsAtTopCoprime atTopInProof_3 hcoverAdm hg hu ht₂ _ _
  choose d hNatDegreeBound_3 using hd
  obtain ⟨ν, onePoint_30, hHliftNorm, hrep⟩ := cellsInProof_7.1 R (Option (Fin N)) (fun o => o.elim t (C.imLmEqReLm co)) hsurj
  have aevalEqEvalEval := powBoundInProof_702 hg
  have hSmall_2 : 3 ≤ n₀ := by omega
  have hn : 10000 * g ^ 4 ≤ ex^[n₀] g := aevalEqEvalEval.trans (powBoundInProof_6 hSmall_2 g)
  have hf : ∀ j ≤ M, Bd ν (ex^[n₀] g) (C.f j) := by
    intro j hj
    have h := hbdImpl R (RingHom.id R) ν onePoint_30 (hHliftNorm none) (fun p => hHliftNorm (some p)) j
    rw [homogeneousEqP] at h
    exact ((searchInProof_2 R ν onePoint_30).2.1 _ _ h).1 _ (powBoundInProof_6 (by omega) g)
  have finsuppSingle_53 : small g ≤ ex^[5] g := smallLePow g
  have h2 : 2 ≤ ex^[5] g := (powBoundInProof_1649 hg).trans (aevalEqEvalEval.trans (powBoundInProof_6 (by norm_num) g))
  have hPowBound_97 : ν t₂ ≤ 2 ^ ex^[n₀] g := by
    have h1 : ν t₂ ≤ (small g / (2 * g) : ℕ) * 2 :=
      (map_mul_le_mul ν _ _).trans (mul_le_mul (nBound_18 ν onePoint_30 _) (hHliftNorm none) (apply_nonneg _ _)
        (Nat.cast_nonneg _))
    have h3 : (small g / (2 * g)) * 2 ≤ ex^[n₀] g :=
      ((Nat.mul_le_mul_right 2 (Nat.div_le_self _ _)).trans
        (by rw [mul_comm]; exact mulLePow_36 h2 finsuppSingle_53)).trans (powBoundInProof_6 (by omega) g)
    refine h1.trans ?_
    exact_mod_cast (h3.trans (Nat.lt_two_pow_self).le)
  have hK : K ≤ ex^[n₀] g := (Nat.le_succ _).trans ((powBoundInProof_1267 hg).trans hn)
  have hSqrtIdentity_5 : ∀ i, ν (d i) ≤ 2 ^ ex^[n₀ + 40] g := fun i =>
    powBoundInProof_841 atTopInProof_3 searchInProof_2 hg (hNatDegreeBound_3 i) (FinsumInductionImageSubsetRangeTheory.coeffCondition_3 hcoverAdm le_rfl)
      (FinsumInductionImageSubsetRangeTheory.coeffCondition_3 hcoverAdm (by omega)) (coeffCondition_8 hcoverAdm (by omega) _) (coeffCondition_8 hcoverAdm (by omega) _)
      (fun F₁ hF₁ => coeffConditionAeval atTopInProof_3 hcoverAdm hg ht₂ F₁ hF₁)
      (fun F₂ hF₂ y hy => coeffConditionGtPderiv atTopInProof_3 hcoverAdm hg hu _ _ F₂ hF₂ hy)
      ν onePoint_30 n₀ hn hf hPowBound_97 (fun h => (Nat.le_of_lt_succ (i.1 h).2).trans hK)
      (fun h => (Nat.le_of_lt_succ (i.2 h).2).trans hK)
  set s := ex^[n₀ + 40] g with hs
  have hP : ∀ i, ∃ P, Bounded (s + 1) P ∧ aeval (fun o : Option (Fin N) => o.elim t (C.imLmEqReLm co)) P = d i :=
    fun i => hrep (d i) s (hSqrtIdentity_5 i)
  choose P hPb hNatDegreeLeN using hP
  have hP₀ : ∀ i, ∃ P₀ : MvPolynomial (Fin N) ℤ, Bounded ((s + 1) * (small g + 1)) P₀ ∧
      ∀ (A : Type) [CommRing A] (x : Fin N → A) (u : A), (small g : ℕ) * u = 1 →
        aeval x P₀ = (small g : A) ^ (s + 1) * aeval (fun o : Option (Fin N) => o.elim u x) (P i) :=
    fun i => cellsInProof_7.2 (Fin N) (small g) (s + 1) (P i) (hPb i)
  choose P₀ smallInProof_7 hEvalIdentity_21 using hP₀
  have hsize : (s + 1) * (small g + 1) ≤ powLeAck_2 g := by
    have hs2Impl : 2 ≤ s := h2.trans (powBoundInProof_6 (by omega) g)
    have hss : small g ≤ s := finsuppSingle_53.trans (powBoundInProof_6 (by omega) g)
    have hA : 2 * s ≤ ex^[n₀ + 41] g := mulLePow_36 hs2Impl le_rfl
    have hB : (2 * s) * (2 * s) ≤ ex^[n₀ + 42] g := mulLePow_36 hA hA
    have hC : (s + 1) * (small g + 1) ≤ (2 * s) * (2 * s) := Nat.mul_le_mul (by omega) (by omega)
    exact hC.trans (hB.trans (powBoundInProof_616 hg (factorialBoundPolynomialIdentityLe hg)))
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hcard : Fintype.card ι ≤ powLeAck_2 g := by
    simp only [ι, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact cardLePow_29 hg
  refine ⟨fun l => if h : (l : ℕ) < Fintype.card ι then P₀ (e.symm ⟨l, h⟩) else 0, fun l => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact boundedDegree (smallInProof_7 _) hsize
    · exact boundedDegreeMvPolynomial_3 _
  intro R' _ D hu' hDv hDn hDS L _ _ ρ
  set D' := D.map ρ with hD'
  have hValueEqZero_35 : D'.IsAdmissibleImpl := BaseChange.isAdmissibleInProof_2 ρ hDv
  have hBaseChangeIdentity_4 : D'.SubMatrixLowRelEqCases := BaseChange.singleIdentityMapOne ρ hDn
  have hIsUnitEqCastNeZero : (small g : L) ≠ 0 := by
    have := hu'.map ρ
    rw [map_natCast] at this
    exact this.ne_zero
  obtain ⟨ρ', hLamBound_4⟩ := huniv L D' hIsUnitEqCastNeZero hValueEqZero_35 hBaseChangeIdentity_4 (by rw [hD', ← hDS]; rfl)
  have hSmallEqMapNatCast : (small g : L) * ρ' t = 1 := by rw [← map_natCast ρ', ← map_mul, ht, map_one]
  have hvalImpl : ∀ i, ρ (aeval (D.imLmEqReLm co) (P₀ i)) = (small g : L) ^ (s + 1) * ρ' (d i) := by
    intro i
    rw [mvPolynomialIdentity_7, ← arithmeticGenusEq_4, ← hD', ← hLamBound_4, arithmeticGenusEq_4, ← mvPolynomialIdentity_7, hEvalIdentity_21 i R (C.imLmEqReLm co) t ht,
      map_mul, map_pow, map_natCast, hNatDegreeLeN]
  have hiff : ∀ i, ρ (aeval (D.imLmEqReLm co) (P₀ i)) ≠ 0 ↔ ρ' (d i) ≠ 0 := by
    intro i
    rw [hvalImpl]
    exact ⟨fun h h' => h (by rw [h', mul_zero]), fun h => mul_ne_zero (pow_ne_zero _ hIsUnitEqCastNeZero) h⟩
  have hMulEqMapNatCast : ((2 * g : ℕ) : L) * ρ' t₂ = 1 := by rw [← map_natCast ρ', ← map_mul, ht₂, map_one]
  rw [cellsInProof_11 L g D' (ρ' t₂) hg hIsUnitEqCastNeZero hMulEqMapNatCast hValueEqZero_35]
  have hIsUnitEqIsUnitIffNeZero_6 : IsUnit (small g : L) := isUnit_iff_ne_zero.2 hIsUnitEqCastNeZero
  constructor
  · rintro ⟨l, hl⟩
    dsimp only at hl
    split_ifs at hl with h
    · set i := e.symm ⟨l, h⟩
      refine ⟨bbImpl i, hAddEqMatrixIdentity i, ρ' (d i), fun h' => (Nat.le_of_lt_succ (i.1 h').2),
        fun h' => (Nat.le_of_lt_succ (i.2 h').2), ?_, (hiff i).1 hl⟩
      rw [← hLamBound_4]
      exact coeffConditionLeRfl atTopInProof_3 hcoverAdm hg hu ht₂ (hNatDegreeBound_3 i) ρ'
    · exact absurd (by simp) hl
  · rintro ⟨b, b', d', hb, hb', hd', hHdIdentity⟩
    let i : ι := (fun h => ⟨b h, Nat.lt_succ_of_le (hb h)⟩, fun h => ⟨b' h, Nat.lt_succ_of_le (hb' h)⟩)
    have hbiImpl : bbImpl i = b := rfl
    have hCastLEEqLeIffValLeVal : hAddEqMatrixIdentity i = b' := rfl
    have hmapImpl : D'.MvPolynomialAevalCondition_29 (ρ' t₂) b b' (ρ' (d i)) := by
      rw [← hLamBound_4, ← hbiImpl, ← hCastLEEqLeIffValLeVal]
      exact coeffConditionLeRfl atTopInProof_3 hcoverAdm hg hu ht₂ (hNatDegreeBound_3 i) ρ'
    have heq := dIdentity_10 atTopInProof_3 hValueEqZero_35 hg hIsUnitEqIsUnitIffNeZero_6 hMulEqMapNatCast hd' hmapImpl
    refine ⟨⟨e i, (e i).2.trans_le hcard⟩, ?_⟩
    dsimp only
    simp only [(e i).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    rw [hiff i, ← heq]
    exact hHdIdentity

end Arithmetic.MilnorWood.GenusImpl.PointedCurveCells
