import P.TranscendenceValuations.UncountableBaseFields.UncountableOver

set_option autoImplicit false
noncomputable section
namespace UniformPoints.OneLePowIsEmptyIffIsAlgebraicTheory.W
open Set UniformPoints.W

section base
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem xMemO_14 (O : ValuationSubring K) (o : ValuationHeightToolkit.Over k O) {x : K} (h : IsIntegral k x) : x ∈ O := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O)
    (h.map_of_comp_eq ((algebraMap k K).codRestrict O o) (RingHom.id K) rfl)
  exact y.2

theorem valuationEqOne_142 [Algebra.IsAlgebraic k K] (O : ValuationSubring K) (o : ValuationHeightToolkit.Over k O) {x : K} (z : x ≠ 0) :
    O.valuation x = 1 :=
  (O.valuation_eq_one_iff ⟨x, xMemO_14 O o (Algebra.IsAlgebraic.isAlgebraic x).isIntegral⟩).1
    (.of_mul_eq_one ⟨_, xMemO_14 O o (Algebra.IsAlgebraic.isAlgebraic x⁻¹).isIntegral⟩ (Subtype.ext (mul_inv_cancel₀ z)))

theorem isAlgebraicInProof_139 {z : Fin 0 → K} (tb : IsTranscendenceBasis k z) : Algebra.IsAlgebraic k K := by
  first
  | exact tb.isEmpty_iff_isAlgebraic.1 inferInstance
  | exact tb.powLePowRight_4.2 inferInstance
  | exact ⟨fun x => by
      by_contra hx
      have i : AlgebraicIndependent k ((↑) : ({x} : Set K) → K) := algebraicIndependent_unique_type_iff.2 (by simpa using hx)
      have := tb.2 {x} i (by simp)
      simp at this⟩

theorem oneLeUniformBounds {ι : Type} [Fintype ι] (z : ι → K) (O : ValuationSubring K) : 1 ≤ UniformBounds.ht z O := by
  unfold UniformBounds.ht
  exact le_max_left _ _

theorem unfoldPowLePowRight {ι κ : Type} [Fintype ι] [Fintype κ] {z : ι → K} {x : κ → K} {c c' : ℕ} (h : TrdegOverCondition k z c x) (e : c ≤ c') :
    TrdegOverCondition k z c' x := by
  unfold TrdegOverCondition at h ⊢
  obtain ⟨φ, toOverBaseChange, hφ⟩ := h
  exact ⟨φ, toOverBaseChange, fun O o => (hφ O o).trans (by
    first
    | exact pow_le_pow_right' (oneLeUniformBounds z O) e
    | exact pow_le_pow_right_of_le_one' (oneLeUniformBounds z O) e
    | exact (pow_le_pow_iff_right_of_lt_one₀ (oneLeUniformBounds z O) e))⟩
end base

theorem unfoldUniformBounds_2 {n s B B' : ℕ} (h : IsAlgebraicSubringCondition n s B) (e : B ≤ B') : IsAlgebraicSubringCondition n s B' := by
  unfold IsAlgebraicSubringCondition UniformBounds.CharZeroCondition_5 at h ⊢
  intro k K _ _ _ _ z θ T d
  obtain ⟨Ξ, c, m, v⟩ := h k K z θ T d
  exact ⟨Ξ, c.trans e, fun ξ hξ => unfoldPowLePowRight (m ξ hξ) e, v⟩

theorem unfoldUniformBounds {n s B : ℕ} (e : s < n) : IsAlgebraicSubringCondition n s B := by
  unfold IsAlgebraicSubringCondition UniformBounds.CharZeroCondition_5
  intro k K _ _ _ _ z θ T d
  obtain ⟨hn, -⟩ := d
  omega

theorem unfoldUniformBounds_3 {s B : ℕ} (b : 1 ≤ B) : IsAlgebraicSubringCondition 0 s B := by
  unfold IsAlgebraicSubringCondition UniformBounds.CharZeroCondition_5
  intro k K _ _ _ _ z θ T d
  obtain ⟨-, tb, top, -, -, powerSeries, -⟩ := d
  haveI := isAlgebraicInProof_139 tb
  refine ⟨{1}, by rw [Finset.card_singleton]; exact b, fun ξ hξ => ?_, ?_⟩
  · rw [Finset.mem_singleton] at hξ
    subst hξ
    unfold TrdegOverCondition
    refine ⟨1, one_ne_zero, fun O o => ?_⟩
    have h1 : UniformBounds.ht ![(1 : K)] O ≤ 1 := by
      unfold UniformBounds.ht ValuationHeightToolkit.valueGroupInProof
      exact max_le le_rfl (Finset.sup_le fun i _ => by fin_cases i; simp)
    rw [map_one, one_mul]
    refine h1.trans ?_
    first
    | exact one_le_pow_of_one_le' (oneLeUniformBounds z O) B
    | exact one_le_pow' (oneLeUniformBounds z O)
    | exact (pow_zero (UniformBounds.ht z O)).symm.trans_le (pow_le_pow_right' (oneLeUniformBounds z O) (Nat.zero_le B))
  · intro O o
    have fg : (⊤ : IntermediateField k K).FG := by
      unfold IntermediateField.FG
      refine ⟨{θ}, ?_⟩
      rw [Finset.coe_singleton, ← top]
      simp
    refine ⟨{1}, 1, z, subset_rfl, fun b hb => by rw [Finset.mem_singleton.1 hb]; exact O.one_mem, ?_⟩
    refine ⟨⟨Finset.mem_singleton_self 1, one_ne_zero, fun i => i.elim0⟩, fun O' o' _ _ τ hτ => ?_,
      ⟨fun i => i.elim0, ⟨fg, tb, fun a => a.elim0⟩, fun i => i.elim0⟩⟩
    rcases hτ with hτ | ⟨i, -⟩
    · exact valuationEqOne_142 O' o' fun h0 => powerSeries (by subst h0; exact Finset.mem_coe.1 hτ)
    · exact i.elim0

theorem ackBoundSucc (uniformPoints_24 : SubmoduleCondition_28) : ∀ n s, IsAlgebraicSubringCondition n s (ackIterateSuccApply 6 (5 * n + 1) s) := by
  intro n
  induction n with
  | zero => intro s; exact unfoldUniformBounds_3 (Bd.ackBound (k := 6) (j := 0) (x := s) (a := 1))
  | succ n ih =>
    intro s
    refine unfoldUniformBounds_2 (uniformPoints_24 n s _ (ih _)) ?_
    have hf : Bd 6 3 s ((s + 2) ^ (s + 2) ^ 9) := .pow (.succImpl .subInProof_2) (.pow (.succImpl .subInProof_2) .ackBound)
    have hE : Bd 6 (5 * n + 1 + 3) s (ackIterateSuccApply 6 (5 * n + 1) ((s + 2) ^ (s + 2) ^ 9)) := Bd.eNNRealIdentity le_rfl hf
    have hs := Bd.add hE (hf.mono (by omega))
    exact (pow_two _).trans_le ((Bd.mul hs hs).mono (by omega))

end UniformPoints.OneLePowIsEmptyIffIsAlgebraicTheory.W
