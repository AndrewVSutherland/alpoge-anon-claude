module

public import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.UltrafilterFlat
import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.FlatIdentity

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open NegMulLogDivAtTopTheory
variable {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ}

private theorem aEqZero_38 {ρ κ : Type} [Fintype ρ] [IsEmpty ρ] [Fintype κ] {l : Filter (ℕ × ℕ)}
    [l.NeBot] {φ : ℕ × ℕ → GNonnegMonoGNonnegData (MoveCarrier E)} {s : FilteredColumnSystem BinaryIndex ρ κ} {a : ℝ}
    (h : Tendsto (fun p => cardSSup (φ p) s I p.2 p.1) l (𝓝 a)) : a = 0 :=
  tendsto_nhds_unique h (by simp only [cardSSupEqZero]; exact tendsto_const_nhds)

private theorem leRflIsEmptyElim {ρ κ : Type} [Fintype ρ] [IsEmpty ρ] [Fintype κ] {s : FilteredColumnSystem BinaryIndex ρ κ}
    {J : ColumnFunctional BinaryIndex} (hJImpl : ∀ β, J (s.withShifts β) = J s) : IsRowAllocation s.v 0 0 ∧ IsShiftSubgradient J s 0 :=
  ⟨⟨fun _ _ => le_rfl, fun _ _ _ => rfl, isEmptyElim, fun _ => by simp⟩, fun β => by simp [hJImpl]⟩

private theorem FlatVleftIntegralUltrafilterData.eNNRealBound_5 (Φ : FlatVleftIntegralUltrafilterData F I E) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.IsAdmissible (LocalImpl I E)) :
    ∃ sh w, IsRowAllocation s.v sh w ∧ IsShiftSubgradient Φ.q s sh := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ⟨0, 0, leRflIsEmptyElim fun β =>
      (aEqZero_38 (Φ.tendstoGtUltrafilter (isAdmissibleInProof_8 hs β))).trans (aEqZero_38 (Φ.tendstoGtUltrafilter hs)).symm⟩
  have h : ∀ᶠ p in filterInProof_2, ∃ x : ℕ × _ × _,
      PosTopCardEventuallyCurryIffData (Φ.Φ p) s I p.2 p.1 x.1 x.2.1 ∧ MatrixSuppRowEventuallyCurryIffData s.v x.2.1 x.2.2 :=
    (filterInProof_16 (I := I)).mono fun p hp => by
      obtain ⟨n, τ, h1, -⟩ := logBound_82 (Φ.Φ p) hs hp.2 (L := p.1) (by linarith [hp.1]) 0
      obtain ⟨π, h2⟩ := existsNeIffZeroApply h1.ne
      exact ⟨(n, τ, π), h1, h2⟩
  obtain ⟨f, hf⟩ := h.choice
  obtain ⟨w, hw, hsh, -⟩ := primesLePadicValInt (π := fun p => (f p).2.2) F hs Φ.Φ
    Φ.le Φ.q (fun β => Φ.tendstoGtUltrafilter (isAdmissibleInProof_8 hs β))
    (hf.filter_mono filterBound_3)
  exact ⟨_, w, hw, hsh⟩

private theorem isAdmissibleInProof_3 {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ']
    {Q : PartitionPath BinaryIndex → Prop} {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} (hs : s.IsAdmissible Q)
    (hs' : s'.IsAdmissible Q) : (s.directSum s').IsAdmissible Q := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · cases i <;> simp [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, hs.1 _, hs'.1 _]
  · rcases j with j | j
    · obtain ⟨i, hi⟩ := hs.2 j
      exact ⟨.inl i, fun j' => by cases j' <;> simp [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, hi]⟩
    · obtain ⟨i, hi⟩ := hs'.2 j
      exact ⟨.inr i, fun j' => by cases j' <;> simp [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, hi]⟩

private theorem inlEqCard {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
    {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} {sh w} (h : IsRowAllocation (s.directSum s').v sh w) :
    ∑ i, sh (.inl i) = Fintype.card ρ := by
  have h1 : ∀ j i, w (.inr j) (.inl i) = 0 := fun j i => h.supp _ _ (by simp [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular])
  have h2 : ∀ j i, w (.inl j) (.inr i) = 0 := fun j i => h.supp _ _ (by simp [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular])
  simp_rw [← h.col, Fintype.sum_sum_type, h1, sum_const_zero, add_zero]
  rw [sum_comm]
  have h3 := fun j => h.row (.inl j)
  simp only [Fintype.sum_sum_type, h2, sum_const_zero, add_zero] at h3
  simp [h3]

private theorem FlatVleftIntegralUltrafilterData.cardLeAdd_10 (Φ : FlatVleftIntegralUltrafilterData F I E) {ρ κ ρ' κ' : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : FilteredColumnSystem BinaryIndex ρ κ}
    {s' : FilteredColumnSystem BinaryIndex ρ' κ'} (c : ℝ) (hs : s.IsAdmissible (LocalImpl I E)) (hs' : s'.IsAdmissible (LocalImpl I E)) :
    Φ.q (s.directSum s') + Fintype.card ρ * c ≤ Φ.q ((s.withShifts fun i => s.β i + c).directSum s') := by
  obtain ⟨sh, w, hw, hsh⟩ := Φ.eNNRealBound_5 (isAdmissibleInProof_3 hs hs')
  have h : ∑ i, sh i * (Sum.elim (fun i => s.β i + c) s'.β i - (s.directSum s').β i) =
      Fintype.card ρ * c := by
    rw [Fintype.sum_sum_type, ← inlEqCard hw, sum_mul]
    simp [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular]
  rw [← h]
  exact hsh _

theorem FlatVleftIntegralUltrafilterData.hsLeAntisymm (Φ : FlatVleftIntegralUltrafilterData F I E) : IsAdmissibleLocalCondition_7 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ ⟨v, x, β⟩ s' c hs hs'
  have h := Φ.cardLeAdd_10 (s := ⟨v, x, fun i => β i + c⟩) (-c) hs hs'
  have := Φ.cardLeAdd_10 c hs hs'
  simp only [FilteredColumnSystem.withShifts, add_neg_cancel_right] at h this ⊢
  linarith

theorem FlatVleftIntegralUltrafilterData.diagonalLePow (Φ : FlatVleftIntegralUltrafilterData F I E) (Z : FlatMassMoveMoveData F) : IsAdmissibleLocalCondition_6 I E Φ.q (integratedColumnRank Z.F) := by
  intro ρ κ _ _ _ s hs
  exact le_of_tendsto_of_tendsto (Φ.tendstoGtUltrafilter hs) ((Z.link s I E hs).mono_left filterBound_3)
    (((filterInProof_16 (I := I)).filter_mono filterBound_3).mono fun p hp =>
      isEmptyOrNonemptyMulLeMulOfNonnegLe hs hp.2 _ (Φ.le p))

variable (C : LiouvilleFlatCertificate) {ℓ : ℕ} (hℓ : ℓ.Prime)

def flatVleft (E : Finset ℝ) (p : ℕ × ℕ) : GNonnegMonoGNonnegData (MoveCarrier E) :=
  if h : 0 < Flat.Vleft (inlInr_8 E p.2 p.1) then C.vleftIdentityLeRfl hℓ _ h
  else polynomialGNonneg C.F.toTensorValuation (inlInr_8 E p.2 p.1)

theorem flatVleftEqFlat (p : ℕ × ℕ) : (flatVleft C hℓ E p).G = Flat.Vleft (inlInr_8 E p.2 p.1) := by
  unfold flatVleft
  split_ifs
  · rfl
  · exact C.F.vleftIdentity _

theorem flatVleftEqInlInr (p : ℕ × ℕ) (S : Finset (MoveCarrier E)) :
    (flatVleft C hℓ E p).g S = C.F.g fun v : S => inlInr_8 E p.2 p.1 v := by
  unfold flatVleft
  split_ifs <;> rfl

theorem flatVleftLePolynomial (p : ℕ × ℕ) {X : MoveCarrier E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (hT : Integral T) (h0 : T ≠ 0) :
    (flatVleft C hℓ E p).val T ≤ C.F.val (labelledTensor T (inlInr_8 E p.2 p.1)) := by
  unfold flatVleft
  split_ifs with h
  · exact polynomialBound_17 hℓ (C.F.vleftIdentity _).le h (powDvdIdeal C hℓ _ le_rfl h) hT h0
  · exact le_rfl

private theorem flatPos (F : Flat) (j : ℕ) {L : ℝ} (hL : 0 < L) :
    0 < Flat.Vleft (inlInr_8 E j L) := by
  rw [← F.vleftIdentity]
  refine lt_of_lt_of_le ?_
    (F.isEmptyOrNonemptyZeroDivLe (y := ![0, !₂[0, L]]) ?_)
  · change 0 < F.toTensorValuation.d _ _
    rw [F.d_eq_dist]
    simp [inlInr_8, EuclideanSpace.dist_eq, abs_of_pos hL, hL]
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [⟨.inl false, by simp [inlInr_8]⟩, ⟨.inl true, by simp [inlInr_8]⟩]

theorem flatVleftIdentity (p : ℕ × ℕ) (hp : 0 < p.1) {X : MoveCarrier E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0) :
    (flatVleft C hℓ E p).val ((ℓ : ℚ) • T) = (flatVleft C hℓ E p).val T - 1 := by
  have h := flatPos (E := E) C.F p.2 (Nat.cast_pos.2 hp)
  rw [flatVleft, dif_pos h]
  exact subIdentity_60 hℓ (C.F.vleftIdentity _).le h (powDvdIdeal C hℓ _ le_rfl h) h0

private theorem polynomialGNonnegLeCard (Z : FlatMassMoveMoveData C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] [Nonempty ρ] {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.IsAdmissible (LocalImpl I E)) {P : Finset ℕ}
    (hP : ∀ ℓ ∈ P, ℓ.Prime) (ψ : ℕ → ℕ × ℕ → GNonnegMonoGNonnegData (MoveCarrier E))
    (hψ : ∀ ℓ (h : ℓ ∈ P), ψ ℓ = flatVleft C (hP ℓ h) E) :
    ∃ K : ℝ, ∀ᶠ p in filterInProof_2, ∃ x : ℕ × _ × _,
      (PosTopCardEventuallyCurryIffData (polynomialGNonneg C.F.toTensorValuation (inlInr_8 E p.2 p.1)) s I p.2 p.1 x.1 x.2.1 ∧
        MatrixSuppRowEventuallyCurryIffData s.v x.2.1 x.2.2) ∧
      ∑ ℓ ∈ P, Real.log ℓ * (cardSSup (polynomialGNonneg C.F.toTensorValuation (inlInr_8 E p.2 p.1)) s I p.2 p.1 -
          cardSSup (ψ ℓ p) s I p.2 p.1) ≤
        Fintype.card ρ * (logWeightPlusEntropy s.v (algebraMapIdentity_17 x.2.2 x.1) - negMulLogInProof (algebraMapIdentity_17 x.2.2 x.1)) + K / p.1 := by
  obtain ⟨K, hK⟩ := flatIdentity_5 C hs (1 - integratedColumnRank Z.F s)
  refine ⟨Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ), ?_⟩
  filter_upwards [filterInProof_16 (I := I),
    (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _))] with p hp hlt
  obtain ⟨n, τ, π, h1, h2, h3⟩ := hK p.2 p.1 hp.2 hp.1 ((neg_sub _ _).le.trans hlt.le)
  refine ⟨(n, τ, π), ⟨h1, h2⟩, h3 P (fun ℓ => ψ ℓ p) hP fun ℓ hℓ T => ?_⟩
  show (ψ ℓ p).val T = _
  rw [hψ ℓ hℓ, flatVleft, dif_pos (flatPos C.F _ (L := p.1) (by linarith [hp.1]))]
  rfl

theorem filterLeK (Z : FlatMassMoveMoveData C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (s : FilteredColumnSystem BinaryIndex ρ κ) (hs : s.IsAdmissible (LocalImpl I E)) :
    ∃ K : ℝ, ∀ᶠ p in filterInProof_2, |cardSSup (flatVleft C hℓ E p) s I p.2 p.1| ≤ K := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ⟨0, Eventually.of_forall fun p => by simp [cardSSupEqZero]⟩
  obtain ⟨K, hK⟩ := polynomialGNonnegLeCard C Z hs (P := {ℓ}) (fun _ h => mem_singleton.1 h ▸ hℓ)
    (fun _ => flatVleft C hℓ E) fun _ h => by obtain rfl := mem_singleton.1 h; rfl
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ π (a : ℝ), MatrixSuppTotalNegMulLogData s.v π →
      Real.log ℓ * a ≤ Fintype.card ρ * (logWeightPlusEntropy s.v π - negMulLogInProof π) + 1 → a ≤ M :=
    ⟨_, fun π a hπ h => (le_div_iff₀' (Real.log_pos (by exact_mod_cast hℓ.one_lt))).2
      (h.trans (add_le_add_left (mul_le_mul_of_nonneg_left hπ.uniformBoundsLeCard (Nat.cast_nonneg _)) 1))⟩
  refine ⟨|integratedColumnRank Z.F s| + 1 + |M|, ?_⟩
  filter_upwards [hK, filterInProof_16 (I := I),
    (Tendsto.div_atTop (a := K) tendsto_const_nhds tendstoGtFilter).eventually (gt_mem_nhds one_pos),
    (Z.link s I E hs).eventually (Ioo_mem_nhds (sub_one_lt _) (lt_add_one _))]
    with p ⟨x, ⟨h1, h2⟩, h3⟩ hp hK1 ⟨hd, hu⟩
  simp only [sum_singleton] at h3
  have h4 := hM _ _ (h2.unfoldSupp h1.pos h1.ne) (h3.trans (by linarith))
  have := isEmptyOrNonemptyMulLeMulOfNonnegLe (φ := flatVleft C hℓ E p) (ψ := polynomialGNonneg C.F.toTensorValuation (inlInr_8 E p.2 p.1))
    hs hp.2 p.1 (flatVleftLePolynomial C hℓ p)
  exact abs_le.2 ⟨by linarith [le_abs_self M, neg_abs_le (integratedColumnRank Z.F s)],
    by linarith [le_abs_self (integratedColumnRank Z.F s), abs_nonneg M]⟩

def flatVleftSingleIdentity (Z : FlatMassMoveMoveData C.F) (I : Finset BinaryIndex) (E : Finset ℝ) : FlatVleftIntegralUltrafilterData C.F I E where
  Φ := flatVleft C hℓ E
  singleIdentity_14 p _ := flatVleftEqFlat C hℓ p
  aevalIdentityIdentity_6 := flatVleftEqInlInr C hℓ
  le := flatVleftLePolynomial C hℓ
  bdd := filterLeK C hℓ Z

open Classical in
def matrixInProof_360 (Z : FlatMassMoveMoveData C.F) (I : Finset BinaryIndex) (E : Finset ℝ) (ℓ : ℕ) : ColumnFunctional BinaryIndex :=
  if h : ℓ.Prime then (flatVleftSingleIdentity C h Z I E).q else fun _ => 0

theorem matrixIdentity_345 (Z : FlatMassMoveMoveData C.F) :
    @matrixInProof_360 C Z I E ℓ = @FlatVleftIntegralUltrafilterData.q _ _ _ (flatVleftSingleIdentity C hℓ Z I E) := by
  delta matrixInProof_360
  simp [hℓ]

theorem matrixInProof_345 (Z : FlatMassMoveMoveData C.F) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) :
    IsAdmissibleLocalCondition_2 I E (integratedColumnRank Z.F) P (matrixInProof_360 C Z I E) := by
  intro ρ κ _ _ _ s hs ε hε
  beta_reduce
  let ψ := fun ℓ => if h : Nat.Prime ℓ then flatVleft C h E else flatVleft C Nat.prime_two E
  have hq : ∀ ℓ ∈ P, Tendsto (fun p => cardSSup (ψ ℓ p) s I p.2 p.1) ultrafilterInProof
      (𝓝 (matrixInProof_360 C Z I E ℓ s)) := fun ℓ h => by
    rw [matrixIdentity_345 C (hP ℓ h)]
    simpa [ψ, dif_pos (hP ℓ h), flatVleftSingleIdentity] using (flatVleftSingleIdentity C (hP ℓ h) Z I E).tendstoGtUltrafilter hs
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 := aEqZero_38 (Z.link s I E hs)
    obtain ⟨h1, h2⟩ := leRflIsEmptyElim (s := s) (J := integratedColumnRank Z.F) fun β =>
      (aEqZero_38 (Z.link _ I E (isAdmissibleInProof_8 hs β))).trans h0.symm
    refine ⟨0, 0, h2, h1, ?_⟩
    refine (sum_eq_zero fun ℓ h => ?_).trans_le (by simp [logWeightPlusEntropy, hε.le])
    simp [aEqZero_38 (hq ℓ h), h0]
  obtain ⟨K, hK⟩ := polynomialGNonnegLeCard C Z hs hP ψ fun ℓ h => dif_pos (hP ℓ h)
  obtain ⟨f, hf⟩ := hK.choice
  obtain ⟨w, hw, hsh, hc⟩ := primesLePadicValInt (π := fun p => (f p).2.2) C.F hs
    (fun p => polynomialGNonneg C.F.toTensorValuation (inlInr_8 E p.2 p.1)) (fun _ _ _ _ _ _ => le_rfl) (integratedColumnRank Z.F)
    (fun β => (Z.link _ I E (isAdmissibleInProof_8 hs β)).mono_left filterBound_3)
    ((hf.filter_mono filterBound_3).mono fun _ h => h.1)
  refine ⟨_, w, hsh, hw, ?_⟩
  have := le_of_tendsto_of_tendsto (tendsto_finsetSum P fun ℓ h =>
    (((Z.link s I E hs).mono_left filterBound_3).sub (hq ℓ h)).const_mul (Real.log ℓ))
    (hc.add (tendstoGt_12 K)) ((hf.filter_mono filterBound_3).mono fun _ h => h.2)
  linarith

end ArithmeticProofFramework.FlatRealization
