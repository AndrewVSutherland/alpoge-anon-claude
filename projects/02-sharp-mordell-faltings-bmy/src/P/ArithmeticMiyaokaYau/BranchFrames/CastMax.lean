import P.ArithmeticMiyaokaYau.BranchFrames.Tangent2
import P.ArithmeticMiyaokaYau.BranchFrames.Box

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val NumberField
open scoped Classical NNReal

theorem valueNonnegFinrank_2 (hp : PluricanonicalDegree.NumberFieldPlaceCondition) {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] {g n₀ n₁ N₀ m s r : ℕ}
    {X : Frame AlgebraicClosureCarrier K} {b : Fin s → AlgebraicClosureCarrier} {e : ∀ w, Fin (dim g w) → K} {u : Fin r → Fin s → AlgebraicClosureCarrier}
    {ε ε' A A' : ℝ} (h : NumberFieldGenusCondition_3 g n₀ n₁ N₀ m X b e u ε A) (hε : ε ≤ ε') (hA : A ≤ A') :
    NumberFieldGenusCondition_3 g n₀ n₁ N₀ m X b e u ε' A' := by
  intro f hf
  obtain ⟨Z, hZImpl⟩ := h f hf
  refine ⟨Z, fun E _ _ _ T c q hh y l hZE hc hq hu hy hl hpd hinf hfin => ?_⟩
  have h0 : 0 ≤ hh := (valueNonneg_2 hp _).trans hq
  have hE : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
  exact (hZImpl E T c q hh y l hZE hc hq hu hy hl hpd hinf hfin).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hA (mul_le_mul_of_nonneg_right hε h0)) hE))

theorem castMax : FrameConditionCondition_2 := by
  intro hp hcrImpl h2 g n hg
  obtain ⟨n₀, n₁, N₀, A₀, h0, h1, hValueNeZero_44, A, hA⟩ := h2 g n hg
  obtain ⟨castInProof_2, hMulEqMulNonneg_8, hasCompactSupportInProof_5⟩ := hcrImpl g ((N₀ + 1) ^ 2)
  refine ⟨n₀, n₁, N₀, max A₀ 0 + castInProof_2 * max A₀ 0 + 1, h0, h1, hValueNeZero_44,
    fun m s n' p ε => castInProof_2 + A m s n' p (min ε 1), ?_⟩
  intro F K _ _ _ _ _ _ C hToNatIdentity
  obtain ⟨X, s, b, e, V, hS, hH, hM⟩ := hA F K C hToNatIdentity
  have hH0 : 0 ≤ C.H + 1 := by have := valueNonneg_2 hp (fun m : C.G.support => C.G.coeff m); unfold ComputableIrreducibleCondition.H; linarith
  have hB : 0 ≤ max A₀ 0 := le_max_right _ _
  have hBA : A₀ ≤ max A₀ 0 + castInProof_2 * max A₀ 0 + 1 := by
    have := le_max_left A₀ 0; have := mul_nonneg hMulEqMulNonneg_8 hB; linarith
  have hV : V ≤ castInProof_2 * (ht b + 1) := hasCompactSupportInProof_5 K X s b V hS.branch ((addGePow hS.card 1).2 _ le_rfl) hH
  have hb : ht b ≤ max A₀ 0 * (C.H + 1) :=
    hS.height.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hH0)
  have hF : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  obtain ⟨M, hM0Impl, lamInProof_80, hMaxEqMaxLe⟩ := hS.isOpenMemTarget
  refine ⟨X, s, b, e, ⟨hS.branch, hS.card, hS.ne, hS.intermediateFieldAlgebraicNumbers, hS.rat,
    hS.height.trans (mul_le_mul_of_nonneg_right hBA hH0),
    ⟨M, hM0Impl, lamInProof_80.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBA hH0) hF), hMaxEqMaxLe⟩⟩,
    fun m hm r n' p u hu ε hε => ?_⟩
  have key : V + min ε 1 * (C.H + 1) + A m s n' p (min ε 1) ≤
      (max A₀ 0 + castInProof_2 * max A₀ 0 + 1) * (C.H + 1) + (castInProof_2 + A m s n' p (min ε 1)) := by
    have e1 := mul_le_mul_of_nonneg_left hb hMulEqMulNonneg_8
    have e2 := mul_le_mul_of_nonneg_right (min_le_right ε 1) hH0
    have e3Impl := mul_nonneg hB hH0
    nlinarith
  exact valueNonnegFinrank_2 hp (hM m hm r n' p u hu (min ε 1) (lt_min hε one_pos)) (min_le_left _ _) key

end Arithmetic.Parshin.DataImpl
