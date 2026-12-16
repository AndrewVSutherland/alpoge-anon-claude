module

public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.InlInr
public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.VleftIdentityLeRfl
import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.MulLeLog
import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.HiSumFilterNeZero

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open TypeCardLeCardOfSurjOnTheory
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
  {I : Finset BinaryIndex} {E : Finset ℝ}

set_option linter.unusedSectionVars false

omit [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] in
theorem inlIdentity_17 (s : FilteredColumnSystem BinaryIndex ρ κ) (j : ℕ) : inlInProof_12 s I E j = fun v a => inlInProof_20 s I E j v a.1 := by
  funext v a
  rcases v with (_ | _) | _ <;> rcases a with ⟨_ | _, _⟩ <;> rfl

theorem valueNeZero_125 [Nonempty ρ] {s : FilteredColumnSystem BinaryIndex ρ κ} {Q : PartitionPath BinaryIndex → Prop} (hs : s.IsAdmissible Q) {j : ℕ}
    (hj : #I ≤ j) :
    tendstoGtElimDistinct s I E j ≠ 0 := by
  intro h0
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  obtain ⟨ω⟩ := UniformDyadicSample.nonempty_of_isPushforward hj
  have := congrFun h0 (inlLab s I E j r i ω)
  rw [inlLabIdentity, hi r] at this
  simp at this

theorem integralInProof_8 (s : FilteredColumnSystem BinaryIndex ρ κ) (j : ℕ) : Integral (tendstoGtElimDistinct s I E j) :=
  iocEqExp

theorem inlInrIdentity_3 {s : FilteredColumnSystem BinaryIndex ρ κ} {j n : ℕ} {τ} (h : moveCarrier s I E j n τ ≠ 0) :
    ∑ i, inlInr_17 τ i = n ∧ ∑ r, inlInr_15 τ r = n := by
  obtain ⟨r, i, -, ho⟩ := existsCMFieldProperties h
  exact ⟨by rw [← ho.scalarColumnImage, sumEqN], by rw [← ho.row, sumEqN]⟩

private def dimCondition (E : Finset ℝ) : ℝ := ∑ e ∈ E, |e|

private theorem valueNonneg_288 (E : Finset ℝ) : 0 ≤ dimCondition E :=
  sum_nonneg fun e _ => abs_nonneg e

private theorem eBound_2 {e : ℝ} (he : e ∈ E) : e ≤ dimCondition E :=
  (le_abs_self e).trans (single_le_sum (f := fun e => |e|) (fun e _ => abs_nonneg e) he)

theorem flatBound (hE : ∀ e ∈ E, 0 < e) : ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), 0 ≤ L →
    L ≤ Flat.Vleft (inlInr_8 E j L) ∧ Flat.Vleft (inlInr_8 E j L) ≤ L + K * derivMemW j := by
  refine ⟨Real.pi * dimCondition E, fun j L hL => ?_⟩
  have hw : 0 ≤ derivMemW j := Real.sqrt_nonneg _
  have hδ := mul_nonneg (valueNonneg_288 E) hw
  have hOT : dist (0 : EuclideanPlane) !₂[0, L] = L := by
    simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_sq hL]
  have hp := vleftEqDist (0 : EuclideanPlane) !₂[0, L]
  rw [vleftEqRange, hOT] at hp
  rw [vleftEqRange]
  refine ⟨hOT.symm.le.trans (distBound_47 (Set.finite_range _).isBounded ⟨.inl false, rfl⟩
    ⟨.inl true, rfl⟩), ?_⟩
  have := addBound_43 (K := Set.range (inlInr_8 E j L))
    (Set.finite_range ![0, !₂[0, L]]).isBounded hδ ?_
  · linarith
  rintro _ ⟨(_ | _) | e, rfl⟩
  · exact ⟨_, ⟨0, rfl⟩, by simpa [inlInr_8] using hδ⟩
  · exact ⟨_, ⟨1, rfl⟩, by simpa [inlInr_8] using hδ⟩
  · refine ⟨_, ⟨0, rfl⟩, ?_⟩
    simpa [inlInr_8, EuclideanSpace.norm_eq, Fin.sum_univ_two, 
      Real.sqrt_sq (mul_nonneg (hE e e.2).le hw)] using
      mul_le_mul_of_nonneg_right (eBound_2 e.2) hw

section normLeEval
variable {s : FilteredColumnSystem BinaryIndex ρ κ} {j n : ℕ} {τ : MoveCarrier E → κ ⊕ ρ → ℕ}

private theorem subgroupEquivGt_2 (hs : s.IsAdmissible (LocalImpl I E)) (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) :
    EquivPermRangeChainData (moveCarrier s I E j n τ) (fun e : E => e * derivMemW j) (dimCondition E * derivMemW j)
      (subgroupEquiv_14 (moveCarrier s I E j n τ)) (subgroupEquivEquiv _) := by
  obtain ⟨-, i, -, -⟩ := existsCMFieldProperties h
  exact subgroupEquivGt (fun c => (hs.1 c).2.1.mono) (valueNonneg_288 E)
    (fun e he => ⟨((hs.1 (i ⟨0, hn⟩)).2.2.1 e he).le, eBound_2 he⟩) h

private theorem logBound_413 (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) :
    logInProof_26 (moveCarrier s I E j n τ) (.inl false) ≤
    logInProof_26 (moveCarrier s I E j n τ) (.inl true) + n * Real.log (Fintype.card κ) := by
  linarith [logBound_179 hn h, mulLeLog_5 h]

private def logCard_14 (ρ κ : Type) [Fintype ρ] [Fintype κ] (I : Finset BinaryIndex) (E : Finset ℝ) : ℝ :=
  dimCondition E ^ 2 * (2 * (Real.log (Fintype.card (MatrixAckData I)) + Real.log (Fintype.card ρ) +
    Real.log (Fintype.card κ)))

private theorem logLeLogCard (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) (b : Bool) :
    logInProof_26 (moveCarrier s I E j n τ) (.inl b) * (dimCondition E * derivMemW j) ^ 2 ≤ logCard_14 ρ κ I E * n := by
  have h1 := Real.log_natCast_nonneg (Fintype.card ρ)
  have h2 := Real.log_natCast_nonneg (Fintype.card κ)
  have hn' : (0 : ℝ) ≤ n := n.cast_nonneg
  have hL : logInProof_26 (moveCarrier s I E j n τ) (.inl b) ≤
      n * (submoduleRatFunc I j + (Real.log (Fintype.card ρ) + Real.log (Fintype.card κ))) := by
    cases b
    · linarith [logBound_179 hn h, mul_nonneg hn' h1]
    · linarith [logBound_189 hn h, mul_nonneg hn' h2]
  have hc : 0 ≤ (n : ℝ) * dimCondition E ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_left (powLeLog_6 I j) hc
  have h4 := mul_le_mul_of_nonneg_left (powBoundInProof_307 j) (mul_nonneg hc (add_nonneg h1 h2))
  have h5 := mul_le_mul_of_nonneg_right hL (sq_nonneg (dimCondition E * derivMemW j))
  unfold logCard_14
  linarith

private theorem ioiLogLeInlInr (hs : s.IsAdmissible (LocalImpl I E)) (hn : 0 < n)
    (h : moveCarrier s I E j n τ ≠ 0) :
    ioiLog (moveCarrier s I E j n τ) (fun e : E => e * derivMemW j) ≤
      ∑ c, inlInr_17 τ c * ioiLogUniv (s.x c) I j + dimCondition E * Real.log (Fintype.card κ) * n :=
  mulLeLog_4 (fun c => (hs.1 c).2.1) (valueNonneg_288 E) (fun _ he => eBound_2 he) hn h

private theorem logDistinct_3 (hs : s.IsAdmissible (LocalImpl I E)) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (j n : ℕ) (L D f : ℝ) τ, 2 ≤ L → 0 < n →
    0 ≤ D → moveCarrier s I E j n τ ≠ 0 →
    n * L * (submoduleRatFunc I j + Real.log (Fintype.card ρ)) + ∑ i, inlInr_17 τ i * ioiLogUniv (s.x i) I j - D ≤ f →
    SecNilIsNilpotentSecData (moveCarrier s I E j n τ) (inlInr_8 E j L) (f - 1)
      (logInProof_26 (moveCarrier s I E j n τ) (.inl true) - K * (D + n) / L) := by
  have hc := Real.log_natCast_nonneg (Fintype.card κ)
  have hM := valueNonneg_288 E
  have hQ : 0 ≤ logCard_14 ρ κ I E := by unfold logCard_14; positivity
  have hMc := mul_nonneg hM hc
  refine ⟨4 * (1 + dimCondition E * Real.log (Fintype.card κ) + Real.log (Fintype.card κ) +
    logCard_14 ρ κ I E), by linarith, fun j n L D f τ hL hn hD h hf => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have intermediateFieldAdjoin_53 := (subgroupEquivGt_2 hs hn h).maximalIdealIdentity (D := D + dimCondition E * Real.log (Fintype.card κ) * n + 1)
    (δ := n * Real.log (Fintype.card κ)) (Q := logCard_14 ρ κ I E * n) hL
    (by nlinarith [mul_nonneg hMc (Nat.cast_nonneg (α := ℝ) n)]) (by positivity) (logBound_413 hn h)
    (logLeLogCard hn h)
  rw [← inlInrIdentity_4 E j L] at intermediateFieldAdjoin_53
  have h2 := mul_le_mul_of_nonneg_left (logBound_189 hn h) (by linarith : (0 : ℝ) ≤ L)
  have h3 := ioiLogLeInlInr hs hn h
  intro G hG A _ _ _ k
  refine le_trans ?_ (intermediateFieldAdjoin_53 G (by linarith) A k)
  gcongr _ + (_ - ?_ / _) * _
  all_goals nlinarith [vleftNonneg k, mul_nonneg hMc hD, mul_nonneg hc hD, mul_nonneg hQ hD]

end normLeEval

theorem polynomialDistinct {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.IsAdmissible (LocalImpl I E)) :
    ∃ K : ℝ, ∀ (G : Flat) (j n : ℕ) (L : ℝ) τ,
    #I ≤ j → 1 ≤ L → 0 < n → moveCarrier s I E j n τ ≠ 0 →
    G.val (labelledTensor (moveCarrier s I E j n τ) (inlInr_8 E j L)) ≤
      n * L * (submoduleRatFunc I j + ∑ r, Real.negMulLog (inlInr_15 τ r / n)) +
        ∑ i, inlInr_17 τ i * ioiLogUniv (s.x i) I j + K * n := by
  refine ⟨Real.log (Fintype.card κ) + dimCondition E * Real.log (Fintype.card κ) +
    logCard_14 ρ κ I E / 4,
    fun G j n L τ _ hL hn h => ?_⟩
  have h1 := (subgroupEquivGt_2 hs hn h).polynomialLeInl G hL
  rw [← inlInrIdentity_4 E j L] at h1
  have h2 := mul_le_mul_of_nonneg_left (logLeNegMulLog hn h) (by linarith : (0 : ℝ) ≤ L)
  linarith [logBound_413 hn h, ioiLogLeInlInr hs hn h, logLeLogCard hn h false]

open Classical in
private theorem logLeAdd_23 (C : LiouvilleFlatCertificate) {E : Type} [Fintype E] [DecidableEq E]
    {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    {y : Bool ⊕ E → EuclideanPlane} {j h : ℝ} (hj : 0 ≤ j) (hy : 0 < Flat.Vleft y)
    (intermediateFieldAdjoin_53 : SecNilIsNilpotentSecData T y (C.F.val (labelledTensor T y) - 1) (logInProof_26 T (.inl true) - j))
    (hh : ∀ a (W : Finset (∀ v, X v)), (∀ x ∈ W, x (.inl true) = a) →
      ∑ x ∈ W, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (labelledTensor T y) - sInfPolynomial C.F.toTensorValuation ℓ (Flat.Vleft y) T y) ≤ h + j :=
  logLeAdd_5 C hT h0 y (.inl true) {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a}
    (fun x hx => mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩) one_pos hj le_rfl hy intermediateFieldAdjoin_53
    (fun a => hh a _ fun _ hx => (mem_filter.1 hx).2) S hS

theorem inlInrIdentity_2 (C : LiouvilleFlatCertificate) {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.IsAdmissible (LocalImpl I E)) :
    ∃ K : ℝ, ∀ (j n : ℕ) (L D : ℝ) τ, #I ≤ j → 2 ≤ L → 0 < n → 0 ≤ D → moveCarrier s I E j n τ ≠ 0 →
      n * L * (submoduleRatFunc I j + Real.log (Fintype.card ρ)) + ∑ i, inlInr_17 τ i * ioiLogUniv (s.x i) I j - D ≤
        C.F.val (labelledTensor (moveCarrier s I E j n τ) (inlInr_8 E j L)) →
      ∃ π : ρ → κ → ℕ, (∀ r i, s.v r i = 0 → π r i = 0) ∧ (∀ r, ∑ i, π r i = inlInr_15 τ r) ∧
        (∀ i, ∑ r, π r i = inlInr_17 τ i) ∧ ∀ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) →
        ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (labelledTensor (moveCarrier s I E j n τ) (inlInr_8 E j L)) -
          sInfPolynomial C.F.toTensorValuation ℓ (Flat.Vleft (inlInr_8 E j L)) (moveCarrier s I E j n τ) (inlInr_8 E j L)) ≤
        n * (∑ r, ∑ i, (π r i / n * Real.log |(s.v r i : ℝ)| + Real.negMulLog (π r i / n)) -
          ∑ r, Real.negMulLog (inlInr_15 τ r / n)) + K * Real.log (n + 1) + K * (D + n) / L := by
  obtain ⟨K, hK0, hK⟩ := logDistinct_3 hs
  refine ⟨K + Fintype.card ρ * Fintype.card κ, fun j n L D τ _ hL hn hD h hf => ?_⟩
  obtain ⟨r₀, i₀, ho, hb⟩ := inlLeExp_2 hn h
  have mulLeAdd (r : ρ) : ∑ i, valuationLtOne_7 r₀ i₀ r i = inlInr_15 τ r :=
    (sumIdentity_81 r₀ i₀ r).trans (congrFun ho.row r)
  refine ⟨valuationLtOne_7 r₀ i₀, fun r i hvImpl => bDistinct.2 fun k hk hik => ho.ne k (hk ▸ hik ▸ hvImpl),
    mulLeAdd, fun i => (sumIdentity_82 r₀ i₀ i).trans (congrFun ho.scalarColumnImage i), fun S hS => ?_⟩
  obtain ⟨_, hV⟩ := flatBound fun e he => (hs.1 (i₀ ⟨0, hn⟩)).2.2.1 e he
  have hL0Impl : (0 : ℝ) < L := by linarith
  have hDn := add_nonneg hD n.cast_nonneg
  have h1 := logLeAdd_23 C integralInProof_14 h (div_nonneg (mul_nonneg hK0 hDn) hL0Impl.le)
    (by linarith [(hV j L hL0Impl.le).1]) (hK j n L D _ τ hL hn hD h hf) hb S hS
  simp only [logNegMulLog_2, hiInProof, mulLeAdd] at h1
  simp only [add_mul, add_div]
  linarith [mul_nonneg hK0 (Real.log_nonneg (by simp : (1 : ℝ) ≤ n + 1)),
    div_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ Fintype.card ρ * Fintype.card κ) hDn) hL0Impl.le]

end ArithmeticProofFramework.FlatRealization
