import P.TranscendenceValuations.UncountableBaseFields.UncountableOver
import P.TranscendenceValuations.UncountableBaseFields.FinSuccEquivOver
import P.TranscendenceValuations.UncountableBaseFields.Hyp
set_option autoImplicit false

noncomputable section
namespace UniformPoints.ComputableAdjoinTheory.W
open MvPolynomial IntermediateField Set Module UniformPoints.W
open UniformBounds (TwoFamGenSymData ratFuncSubmodule ht valuePos_14 logHeightBound_2 valuationDistinct oneBound_2)
open ValuationHeightToolkit (Over)
open Fintype (card)
open scoped Classical
theorem topEqLam {a R W B : ℕ → ℕ} (ha : ∀ s, a s ≤ E (100 ^ 1) s) (hR : ∀ s, R s ≤ E (100 ^ 1) s) (hW : ∀ s, W s ≤ E (100 ^ 1) s) (hB : ∀ s, B s ≤ E (100 ^ 5) s) (s : ℕ) :
    ∃ c₁ s₁ s₂ s₃ s₄, (s + 2 + a s) * (a s + 1) = c₁ ∧ s * c₁ + s = s₁ ∧ s + 2 + a s + R s₁ = s₂ ∧ s * (c₁ * (W s₂ + 1)) + s = s₃ ∧ W s₂ + s₃ + R s₃ + 1 = s₄ ∧ B s₄ ≤ E (100 ^ 6) s := by
  refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have b1Impl : Bd 7 100 s (a s) := Bd.mono (ha s)
  have n1 : Bd 7 102 s (s + 2 + a s) := .add (.succImpl .subInProof_2) b1Impl.mono
  have c1 : Bd 7 103 s ((s + 2 + a s) * (a s + 1)) := .mul n1 (.succImpl b1Impl.mono)
  generalize (s + 2 + a s) * (a s + 1) = c₁ at c1 ⊢
  have s1 : Bd 7 105 s (s * c₁ + s) := .add (.mul .subInProof_2 c1) .subInProof_2
  have r1 : Bd 7 205 s (R (s * c₁ + s)) := Bd.mono (Bd.eNNRealIdentity (hR _) s1)
  have s2 : Bd 7 206 s (s + 2 + a s + R (s * c₁ + s)) := .add n1.mono r1
  generalize s + 2 + a s + R (s * c₁ + s) = s₂ at s2 ⊢
  have w : Bd 7 306 s (W s₂) := Bd.mono (Bd.eNNRealIdentity (hW _) s2)
  have s3Impl : Bd 7 310 s (s * (c₁ * (W s₂ + 1)) + s) := .add (.mul .subInProof_2 (.mul c1.mono (.succImpl w))) .subInProof_2
  generalize s * (c₁ * (W s₂ + 1)) + s = s₃ at s3Impl ⊢
  have addBound : Bd 7 410 s (R s₃) := Bd.mono (Bd.eNNRealIdentity (hR _) s3Impl)
  have s4Impl : Bd 7 413 s (W s₂ + s₃ + R s₃ + 1) := .succImpl (.add (.add w.mono s3Impl.mono) addBound.mono)
  exact Bd.mono (Bd.eNNRealIdentity (hB _) s4Impl)
section
variable {k K ι κ σ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K}
theorem existsAnalyticAtMulPos {s s' l c : ℕ} {z : ι → K} {x : κ → K} {u : K} (h : VoImpl D s l z u) (d : TrdegOverCondition k z c x) (c0 : 0 < c) (e : s * c ≤ s') : ∃ u', VoImpl D s' (l * c) x u' := by
  obtain ⟨analyticAtInProof, u0, isUnitDet_2, v⟩ := h
  obtain ⟨φ, toOverBaseChange, hφ⟩ := d
  refine ⟨φ * u ^ c, Nat.mul_pos analyticAtInProof c0, mul_ne_zero toOverBaseChange (pow_ne_zero _ u0), PowLePowRightPowLePowLeftTheory.valuationLtOne isUnitDet_2 φ c fun O o => ?_, fun j j0Impl => ?_⟩
  · rw [inv_pow, mul_inv_le_iff₀ (pow_pos (valuePos_14 z O) c), mul_comm, le_mul_inv_iff₀ (valuePos_14 x O)]
    exact hφ O o
  · rw [mul_assoc]
    refine (v _ (Nat.mul_pos c0 j0Impl)).trans (Nat.pow_le_pow_left ?_ _)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ e
theorem uniformPointsSucc {n s : ℕ} {z : Fin (n + 1) → K} (evalEqOne : n ≤ s) (tb : IsTranscendenceBasis k (z ∘ Fin.succ)) (top : adjoin k (range z) = ⊤) {P : MvPolynomial (Fin (n + 1)) k} (P0 : P ≠ 0)
    (Ps : P.totalDegree ≤ s) (MatrixRootCondition : aeval z P = 0) : UniformPoints.W.AdjoinRangeCondition k s (z ∘ Fin.succ) (z 0) ∅ := by
  have t : adjoin k (insert (z 0) (range (z ∘ Fin.succ))) = ⊤ := (congrArg (adjoin k) (Fin.range_fin_succ z).symm).trans top
  obtain ⟨f, φ, toOverBaseChange, h⟩ := hyp tb.1 t P0 Ps MatrixRootCondition
  refine ⟨evalEqOne, tb, t, f, Nat.zero_le _, Finset.notMem_empty _, fun τ m => ⟨φ, toOverBaseChange, fun O o => ?_⟩⟩
  obtain rfl : τ = z 0 := (Finset.mem_insert.1 m).resolve_right (Finset.notMem_empty _)
  obtain ⟨a, b⟩ := h O _ fun q e => PowLePowRightPowLePowLeftTheory.valuationLePow_4 o (z ∘ Fin.succ) e
  obtain ⟨β, rfl | ⟨i, rfl⟩, -, e⟩ := valuationDistinct ![z 0] O
  · rwa [← e, map_one, mul_one]
  · rwa [← e, Matrix.cons_val_fin_one]
theorem mvPolynomialEqRange (uniformPoints_23 : RangeInsertCondition) [CharZero k] {n B : ℕ} (z : Fin (n + 1) → K) (Ξ : Finset K) (h : ∀ ξ ∈ Ξ, TrdegOverCondition k (z ∘ Fin.succ) B ![ξ]) : ∃ (ι : Type) (_ : Fintype ι) (ξ : ι → K),
    card ι = n + 2 + Ξ.card ∧ 1 ∈ range ξ ∧ range z ⊆ range ξ ∧ (Ξ : Set K) ⊆ range ξ ∧ TrdegOverCondition k z (card ι * (B + 1)) ξ := by
  refine ⟨Option (Fin (n + 1)) ⊕ Ξ, inferInstance, Sum.elim (·.elim 1 z) Subtype.val, by simp, ⟨.inl none, rfl⟩, range_subset_iff.2 fun i => ⟨.inl (some i), rfl⟩,
    fun a m => ⟨.inr ⟨a, m⟩, rfl⟩, ((uniformPoints_23 k K _ _ z _ (B + 1) 0).2.2.1 fun i => ?_).1⟩
  have o : ∀ a ∈ insert 1 (range z), TrdegOverCondition k z (B + 1) ![a] := fun a m =>
    ((uniformPoints_23 k K _ _ z ![a] 1 (B + 1)).2.1 ((uniformPoints_23 k K _ _ z ![a] 0 0).1 (range_subset_iff.2 fun i => by rwa [Matrix.cons_val_fin_one]))).1 (Nat.le_add_left 1 B)
  rcases i with (_ | i) | ⟨a, m⟩
  · exact o _ (.inl rfl)
  · exact o _ (.inr ⟨i, rfl⟩)
  · exact ((uniformPoints_23 k K _ _ z ![a] (1 * B) (B + 1)).2.1 (((uniformPoints_23 k K _ _ z (z ∘ Fin.succ) 1 B).2.1 ((uniformPoints_23 k K _ _ z _ 0 0).1
      ((range_comp_subset_range _ z).trans (subset_insert _ _)))).2.2 _ _ (h a m))).1 (by omega)
end
theorem uniformPointsCardCondition (uniformPoints_23 : UniformPoints.W.RangeInsertCondition) (varAtlas : UniformPoints.W.SubmoduleCondition_20) (uniformPoints_69 : UniformPoints.W.SubmoduleCardCondition_14) (uniformPoints_70 : UniformPoints.W.SubmoduleCardCondition_11) (core : UniformPoints.W.SubringPullCondition) : UniformPoints.W.CardConditionCondition_5 := by
  obtain ⟨a, boundedDegreePolynomial, ha⟩ := varAtlas
  obtain ⟨R, hAckBound, hR⟩ := uniformPoints_69
  obtain ⟨W, rootsInProof_2, hW⟩ := uniformPoints_70
  obtain ⟨B, addBound_13, hB⟩ := core
  refine ⟨_, fun _ => le_rfl, ?_⟩
  rintro s K _ _ - n evalEqOne z D l u n0 isHomogeneousIdentity top ⟨P, P0, Ps, MatrixRootCondition⟩ v normedFieldEqNorm
  obtain ⟨c₁, s₁, s₂, s₃, s₄, e1, e2, e3Impl, e4, e5, fin⟩ := topEqLam boundedDegreePolynomial hAckBound rootsInProof_2 addBound_13 s
  obtain ⟨Ξ, hProdIdentityIdentity, hInsertUniv, comapIffValuation⟩ := ha s n ℂ K _ _ _ (uniformPointsSucc evalEqOne isHomogeneousIdentity.tb top P0 Ps MatrixRootCondition)
  obtain ⟨ι, _, ξ, hContDiffEqContDiffFst, oneMemPow, hUniformPoints, hUniformPoints_2, d1⟩ := mvPolynomialEqRange uniformPoints_23 z Ξ hInsertUniv
  have c0 : 0 < c₁ := e1 ▸ Nat.mul_pos (by omega) (Nat.succ_pos _)
  have cn : card (Fin n) ≤ s := (Fintype.card_fin n).trans_le evalEqOne
  replace d1 : TrdegOverCondition ℂ z c₁ ξ := ((uniformPoints_23 ℂ K _ _ z ξ _ c₁).2.1 d1).1 (e1 ▸ Nat.mul_le_mul_right _ (by omega))
  have evalEqSuccAbove : ∀ {T : Set K}, range z ⊆ T → adjoin ℂ T = ⊤ := fun h => top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ h))
  obtain ⟨u₁, v₁⟩ := existsAnalyticAtMulPos v d1 c0 (Nat.le.intro e2)
  obtain ⟨M, submoduleSystemCoprime, x, memFieldRange_4, d2, tm⟩ := hW s₂ ℂ K isHomogeneousIdentity.fg _ _ D isHomogeneousIdentity ι ξ (evalEqSuccAbove hUniformPoints) (by omega) oneMemPow
    (PowLePowRightPowLePowLeftTheory.rel (hR s₁ ℂ K isHomogeneousIdentity.fg _ _ D isHomogeneousIdentity ι ξ (evalEqSuccAbove hUniformPoints) (by omega) _ _ v₁) (by omega) subset_rfl le_rfl) fun O o => by
      obtain ⟨A, β, h, p, q, r⟩ := comapIffValuation O o
      rw [Finset.coe_empty] at r
      exact ⟨A, β, h, p.trans hUniformPoints_2, q, r⟩
  have d3 : TrdegOverCondition ℂ z (c₁ * (W s₂ + 1)) x := ((uniformPoints_23 ℂ K _ _ z ξ c₁ _).2.1 d1).2.2 _ x (((uniformPoints_23 ℂ K _ _ ξ x _ _).2.1 d2).1 (Nat.le_succ _))
  have c3Impl : 0 < c₁ * (W s₂ + 1) := Nat.mul_pos c0 (Nat.succ_pos _)
  generalize c₁ * (W s₂ + 1) = c₃ at d3 c3Impl e4
  obtain ⟨u₃, v₃⟩ := existsAnalyticAtMulPos v d3 c3Impl (Nat.le.intro e4)
  obtain ⟨u₄, hExistsCongr⟩ := existsAnalyticAtMulPos (s' := s₄) v d3 c3Impl (by omega)
  refine (Nat.le_mul_of_pos_right l c3Impl).trans (le_trans (hB s₄ ℂ K isHomogeneousIdentity.fg _ _ D isHomogeneousIdentity inferInstance rowCoordinates ⟨⟨0, n0⟩⟩ M (by omega) x _ u₄ (memFieldRange_4 oneMemPow) (evalEqSuccAbove (hUniformPoints.trans memFieldRange_4)) tm
    (PowLePowRightPowLePowLeftTheory.rel (hR s₃ ℂ K isHomogeneousIdentity.fg _ _ D isHomogeneousIdentity _ x (evalEqSuccAbove (hUniformPoints.trans memFieldRange_4)) (by omega) _ _ v₃) (by omega) subset_rfl le_rfl) hExistsCongr fun m m0 => ?_) fin)
  obtain ⟨g, g0Impl, hg⟩ := normedFieldEqNorm trivial m m0
  exact ⟨g, g0Impl, fun O o => (hg O o).mono ((pow_le_pow_left' (logHeightBound_2 (hUniformPoints.trans memFieldRange_4)) _).trans (pow_le_pow_right' (oneBound_2 x O) (by omega)))⟩
end UniformPoints.ComputableAdjoinTheory.W
