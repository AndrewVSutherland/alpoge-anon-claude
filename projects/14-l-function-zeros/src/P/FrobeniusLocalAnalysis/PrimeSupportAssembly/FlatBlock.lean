module

public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.IccLog
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.CardZModCondition
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.ConeLeLog
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.IndexDistinct

@[expose] public section

noncomputable section

open scoped BigOperators NNReal

namespace ArtinLSeries

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def logInProof_63 (a₀ : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ≥0 := fun d μ =>
  if 0 < μ ∧ (d : ℝ) < f (Real.log (a₀ / μ)) then 1 else 0

def logInProof_24 (a₀ : ℝ) (f : (L ≃ₐ[ℚ] L) → ℝ → ℝ) : MeasurableBddAboveCarrier L := fun τ => logInProof_63 a₀ (f τ)

namespace LocalResolutionData

variable (E : LocalResolutionData L)

def flat (a₀ : ℝ) (f : (L ≃ₐ[ℚ] L) → ℝ → ℝ) : MvPolynomialSubringCondition L := fun τ j =>
  ⌊sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.framePre_2 j)⌋₊


section Block

variable {E} {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}

structure LocalResolutionDataNatSumLeFlatData (E : LocalResolutionData L) (a₀ : ℝ) (S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ) (n J : ℕ) : Prop where
  hValuePos_22 : 0 < a₀
  nonneg : ∀ k τ u, 0 ≤ S k τ u
  nat : ∀ k τ u, ∃ m : ℕ, S k τ u = m
  sum_le : ∀ τ u, ∑ k, S k τ u ≤ n
  disjointSpan : ∀ k k' τ u, k ≠ k' → S k τ u = 0 ∨ S k' τ u = 0
  subInProof : ∀ k, ∃ u₀ : ℝ, ∀ τ u, S k τ u ≠ 0 → u₀ ≤ u ∧ u ≤ u₀ + Real.log 2
  supp : ∀ k τ u, S k τ u ≠ 0 → E.g.β < a₀ * Real.exp (-u) ∧ a₀ * Real.exp (-u) ≤ E.expInProof_12 (E.intermediateFieldAlgebraicClosure - E.m₁)
  singleIdentity_5 : ∀ τ, ∃ s : Finset ℝ, s.card ≤ J ∧
    ∀ k u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → S k τ u = S k τ u'

theorem flatLeLog_2 {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (hf : ∀ τ u, 0 ≤ f τ u) (τ : L ≃ₐ[ℚ] L) {j : ℕ}
    {μ : ℝ} (hμ : μ ∈ E.framePre_2 j) : (E.flat a₀ f τ j : ℝ) ≤ f τ (Real.log (a₀ / μ)) :=
  IoiMeasurableSetIoiTheory.logBound_242 hf τ hμ

theorem flatEqLog {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (hnatImpl : ∀ τ u, ∃ m : ℕ, f τ u = m) {τ : L ≃ₐ[ℚ] L}
    {j : ℕ} {μ : ℝ} (hμ : μ ∈ E.framePre_2 j)
    (hc : ∀ μ' ∈ E.framePre_2 j, f τ (Real.log (a₀ / μ')) = f τ (Real.log (a₀ / μ))) :
    (E.flat a₀ f τ j : ℝ) = f τ (Real.log (a₀ / μ)) :=
  IoiMeasurableSetIoiTheory.logIdentity_51 hnatImpl hμ hc

theorem finsuppIdentity_11 (h : LocalResolutionDataNatSumLeFlatData E a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : E.flat a₀ (S k) τ j ≤ n := by
  have h1 := flatLeLog_2 (a₀ := a₀) (h.nonneg k) τ (IoiMeasurableSetIoiTheory.expMembership_6 E j)
  have h2 : S k τ (Real.log (a₀ / (E.expInProof_12 j * Real.exp E.localResolutionData_2))) ≤ n :=
    le_trans (Finset.single_le_sum (f := fun k => S k τ (Real.log (a₀ / (E.expInProof_12 j * Real.exp E.localResolutionData_2))))
      (fun k _ => h.nonneg k τ _) (Finset.mem_univ k)) (h.sum_le τ _)
  exact_mod_cast h1.trans h2

theorem logNeZero (h : LocalResolutionDataNatSumLeFlatData E a₀ S n J) {k : κ} {σ : L ≃ₐ[ℚ] L} {i : ℕ}
    (hNeInProof : E.flat a₀ (S k) σ i ≠ 0) :
    S k σ (Real.log a₀ - Real.log E.g.β - i * E.N₁ * E.g.η - E.localResolutionData_2) ≠ 0 := by
  have h1 := flatLeLog_2 (a₀ := a₀) (h.nonneg k) σ (IoiMeasurableSetIoiTheory.expMembership_6 E i)
  rw [IoiMeasurableSetIoiTheory.logIdentity_66 E h.hValuePos_22] at h1
  have h2 : (1 : ℝ) ≤ E.flat a₀ (S k) σ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hNeInProof
  intro h0
  rw [h0] at h1
  linarith

theorem hxMBound (h : LocalResolutionDataNatSumLeFlatData E a₀ S n J) (k : κ) {σ σ' : L ≃ₐ[ℚ] L} {i i' : ℕ}
    (hx : E.flat a₀ (S k) σ i ≠ 0) (hx' : E.flat a₀ (S k) σ' i' ≠ 0) (hii : i' + E.m₁ ≤ i) : False := by
  obtain ⟨u₀, minimalPeriodInProof⟩ := h.subInProof k
  have A := minimalPeriodInProof σ _ (logNeZero h hx)
  have B := minimalPeriodInProof σ' _ (logNeZero h hx')
  have ncardInProof_6 : (5 : ℝ) ≤ E.P := by exact_mod_cast E.mBound
  have hP : Real.log 2 < Real.log E.P := Real.log_lt_log (by norm_num) (by linarith)
  have realInProof_63 : ((E.N₁ : ℝ) * E.m₁ * E.g.η) = Real.log E.P := E.cellInProof
  have hii' : ((i' : ℝ) + E.m₁) ≤ i := by exact_mod_cast hii
  have hN : (0 : ℝ) ≤ E.N₁ * E.g.η := mul_nonneg (Nat.cast_nonneg _) E.g.hValuePos_2.le
  have : ((i' : ℝ) + E.m₁) * (E.N₁ * E.g.η) ≤ i * (E.N₁ * E.g.η) := mul_le_mul_of_nonneg_right hii' hN
  nlinarith

theorem xIdentity_76 (h : LocalResolutionDataNatSumLeFlatData E a₀ S n J) (k : κ) {x x' : (L ≃ₐ[ℚ] L) × ℕ} (hx : E.flat a₀ (S k) x.1 x.2 ≠ 0)
    (hx' : E.flat a₀ (S k) x'.1 x'.2 ≠ 0) (ht : E.logInProof_8 x = E.logInProof_8 x') : x = x' := by
  obtain ⟨τ, j⟩ := x
  obtain ⟨τ', j'⟩ := x'
  simp only [logInProof_8, Prod.mk.injEq] at ht
  obtain ⟨h1, h2⟩ := ht
  generalize hq : (E.intermediateFieldAlgebraicClosure - 1 - j) / E.m₁ = q at h1 h2
  generalize hq' : (E.intermediateFieldAlgebraicClosure - 1 - j') / E.m₁ = q' at h1 h2
  rcases lt_trichotomy q q' with hlt | heq | hgt
  · exfalso
    have := Nat.mul_le_mul_right E.m₁ (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this
    exact hxMBound h k hx hx' (by omega)
  · subst heq
    have hj : j = j' := by omega
    subst hj
    rw [mul_left_cancel h1]
  · exfalso
    have := Nat.mul_le_mul_right E.m₁ (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_mul] at this
    exact hxMBound h k hx' hx (by omega)

open Classical in
theorem univLeM_3 (h : LocalResolutionDataNatSumLeFlatData E a₀ S n J) {M : ℝ}
    (hM : ∀ τ u, ∑ i ∈ Finset.range (E.intermediateFieldAlgebraicClosure + 1), ∑ k, S k (E.frameInProof ^ i * τ) (u + i * Real.log E.P) ≤ M)
    (t : (L ≃ₐ[ℚ] L) × ℕ) :
    ∑ k, ∑ x ∈ (Finset.univ ×ˢ Finset.range E.intermediateFieldAlgebraicClosure).filter (fun x => E.logInProof_8 x = t),
      (E.flat a₀ (S k) x.1 x.2 : ℝ) ≤ M := by
  set F := (Finset.univ ×ˢ Finset.range E.intermediateFieldAlgebraicClosure).filter (fun x => E.logInProof_8 x = t) with hF
  set u := Real.log a₀ - Real.log E.g.β - t.2 * E.N₁ * E.g.η - E.localResolutionData_2 with hu
  let q : (L ≃ₐ[ℚ] L) × ℕ → ℕ := fun x => (E.intermediateFieldAlgebraicClosure - 1 - x.2) / E.m₁
  have key : ∀ x ∈ F, x.1 = E.frameInProof ^ q x * t.1 ∧ x.2 + q x * E.m₁ = t.2 := by
    intro x hx
    have ht := (Finset.mem_filter.1 hx).2
    simp only [logInProof_8, Prod.ext_iff] at ht
    refine ⟨?_, ht.2⟩
    rw [← ht.1, ← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
  have realInProof_63 : Real.log E.P = (E.N₁ : ℝ) * E.m₁ * E.g.η := E.cellInProof.symm
  have hb : ∀ k, ∀ x ∈ F, (E.flat a₀ (S k) x.1 x.2 : ℝ) ≤
      S k (E.frameInProof ^ q x * t.1) (u + q x * Real.log E.P) := by
    intro k x hx
    obtain ⟨h1, h2⟩ := key x hx
    have hm := flatLeLog_2 (a₀ := a₀) (h.nonneg k) x.1 (IoiMeasurableSetIoiTheory.expMembership_6 E x.2)
    rw [IoiMeasurableSetIoiTheory.logIdentity_66 E h.hValuePos_22] at hm
    convert hm using 2
    · exact h1.symm
    · rw [hu, realInProof_63, ← h2]; push_cast; ring
  have inj : ∀ x ∈ F, ∀ y ∈ F, q x = q y → x = y := by
    intro x hx y hy hxy
    obtain ⟨hx1, hx2⟩ := key x hx
    obtain ⟨hy1, hy2⟩ := key y hy
    refine Prod.ext ?_ ?_
    · rw [hx1, hy1, hxy]
    · rw [hxy] at hx2; omega
  have sub : F.image q ⊆ Finset.range (E.intermediateFieldAlgebraicClosure + 1) := by
    intro i hi
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _) |>.trans
      (Nat.sub_le _ _)))
  calc ∑ k, ∑ x ∈ F, (E.flat a₀ (S k) x.1 x.2 : ℝ)
      ≤ ∑ k, ∑ x ∈ F, S k (E.frameInProof ^ q x * t.1) (u + q x * Real.log E.P) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun x hx => hb k x hx
    _ = ∑ x ∈ F, ∑ k, S k (E.frameInProof ^ q x * t.1) (u + q x * Real.log E.P) := Finset.sum_comm
    _ = ∑ i ∈ F.image q, ∑ k, S k (E.frameInProof ^ i * t.1) (u + i * Real.log E.P) :=
        (Finset.sum_image (f := fun i : ℕ => ∑ k, S k (E.frameInProof ^ i * t.1) (u + i * Real.log E.P)) inj).symm
    _ ≤ ∑ i ∈ Finset.range (E.intermediateFieldAlgebraicClosure + 1), ∑ k, S k (E.frameInProof ^ i * t.1) (u + i * Real.log E.P) :=
        Finset.sum_le_sum_of_subset_of_nonneg sub fun i _ _ => Finset.sum_nonneg fun k _ => h.nonneg _ _ _
    _ ≤ M := hM t.1 u

theorem logLeCard_6 (h : LocalResolutionDataNatSumLeFlatData E a₀ S n J) (m : ℕ) :
    ∑ k, rangeIoi_12 m (logInProof_24 a₀ (S k)) (E.idealInclusion (E.flat a₀ (S k))) ≤
      Fintype.card (L ≃ₐ[ℚ] L) * n * (E.intermediateFieldAlgebraicClosure * E.g.η + J * (E.localResolutionData_2 + 2 * E.g.η)) :=
  IoiMeasurableSetIoiTheory.coneLeLog E h.hValuePos_22 h.nonneg h.nat h.sum_le h.supp h.singleIdentity_5 m

theorem frameLeFlat (h : LocalResolutionDataNatSumLeFlatData E a₀ S n J) (Z U : ℝ) :
    a₀ * iccLog_3 E.P E.frameInProof Z U (∑ k, S k) -
        8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * E.expInProof_12 (E.intermediateFieldAlgebraicClosure - E.m₁) / E.P *
          ((J + 1) * E.localResolutionData_2 + 1 / ((E.N₁ : ℝ) - 1)) ≤
      E.CardZModCondition (fun τ j => ∑ k, E.flat a₀ (S k) τ j) := by
  classical
  choose s hs hsbImpl using h.singleIdentity_5
  have hfunImpl : (∑ k, S k) = fun τ u => ∑ k, S k τ u := by
    funext τ u
    simp only [Finset.sum_apply]
  rw [hfunImpl]
  refine IoiMeasurableSetIoiTheory.indexDistinct_2 E h.hValuePos_22 (s := s) (fun σ u => Finset.sum_nonneg fun k _ => h.nonneg k σ u)
    (fun σ u => h.sum_le σ u) ?_ hs ?_ ?_ Z U
  · intro σ u hNeInProof
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNeInProof
    exact h.supp k σ u hk
  · intro σ u u' hvImpl
    exact Finset.sum_congr rfl fun k _ => hsbImpl σ k u u' hvImpl
  · intro σ j _ hvImpl μ hμ
    have hconst : ∀ k, ∀ μ' ∈ E.framePre_2 j, S k σ (Real.log (a₀ / μ')) = S k σ (Real.log (a₀ / μ)) :=
      fun k => IoiMeasurableSetIoiTheory.logIdentity_45 E h.hValuePos_22 (hsbImpl σ k) hvImpl hμ
    show ∑ k, S k σ (Real.log (a₀ / μ)) = ((∑ k, E.flat a₀ (S k) σ j : ℕ) : ℝ)
    push_cast
    exact Finset.sum_congr rfl fun k _ => (flatEqLog (h.nat k) hμ (hconst k)).symm

end Block

end LocalResolutionData

end ArtinLSeries
