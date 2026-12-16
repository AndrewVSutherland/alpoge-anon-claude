import P.ArithmeticHyperbolicity.LogGeneralType.BirationalData
import P.ArithmeticHyperbolicity.LogGeneralType.MvPolynomialIsHomogeneousCondition

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting Arithmetic.Hyperbolic.MulEdivSelfLeLtEdivAddOneMulSelfTheory

namespace Arithmetic.Hyperbolic.Log

namespace CharZeroIffHinnerTheory

theorem mvPolynomialEqAeval_11 {k : Type} [Field k] [Algebra k ℂ] {N : ℕ} (y : Space N)
    (p : MvPolynomial (Fin N) k) : eval y (map (algebraMap k ℂ) p) = aeval y p := by
  rw [eval_map, aeval_def]

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem mvPolynomialIsHomogeneous_81 [Algebra k ℂ] (Y₀ Y : Model k K) (S : Set (Space (Y.M + 1)))
    (hS : MvPolynomialIsHomogeneousCondition_18 (k := k) Y.x S) :
    ∃ (dA dBImpl : ℕ) (a₀ : Fin (Y₀.M + 1) → MvPolynomial (Fin (Y.M + 1)) k)
      (b : Fin (Y.M + 1) → MvPolynomial (Fin (Y₀.M + 1)) k) (h : MvPolynomial (Fin (Y.M + 1)) k)
      (q : K),
      q ≠ 0 ∧ (∀ i, (a₀ i).IsHomogeneous (1 + dA)) ∧ (∀ l, (b l).IsHomogeneous (1 + dBImpl)) ∧
        (∀ i, aeval Y.x (a₀ i) = q * Y₀.x i) ∧ aeval Y.x h ≠ 0 ∧
          ∀ y ∈ S, ∀ l, aeval (fun i => aeval y (a₀ i)) (b l) = aeval y h * y l := by
  obtain ⟨dA, A, IsNoetherianRingIsAlgebraicCondition, hA, _, hAevalNeZero_4, aevalInProof_86⟩ := mvPolynomialEqAlgebraMap (k := k) Y.x 0 Y.x_zero Y₀.x
    (fun i => by rw [Y.adjoin_x]; exact IntermediateField.mem_top)
  obtain ⟨dBImpl, b, tendstoInProof_16, hbt, hb0Impl⟩ :=
    mvPolynomialNeZero_36 (AlgHom.id k K) Y₀.x 0 Y₀.x_zero Y.x Y.x_zero
    (fun l => by simp only [AlgHom.id_apply]; rw [Y₀.adjoin_x]; exact IntermediateField.mem_top)
  have hAx : (fun i => aeval Y.x (A i)) = fun i => aeval Y.x IsNoetherianRingIsAlgebraicCondition * Y₀.x i :=
    funext fun i => by rw [aevalInProof_86, mul_comm]
  have hAevalIdentity_78 : ∀ (p : MvPolynomial (Fin (Y₀.M + 1)) k) (m : ℕ), p.IsHomogeneous m →
      aeval Y.x (aeval A p) = aeval Y.x IsNoetherianRingIsAlgebraicCondition ^ m * aeval Y₀.x p := fun p m hp => by
    rw [aevalIdentity_27, hAx, aevalIdentity_107 hp]
  refine ⟨dA, dBImpl, fun i => X 0 * A i, b, X 0 ^ dBImpl * aeval A (b 0), aeval Y.x IsNoetherianRingIsAlgebraicCondition, hAevalNeZero_4,
    fun i => (isHomogeneous_X _ _).mul (hA i), tendstoInProof_16, fun i => ?_, ?_, fun y hy l => ?_⟩
  · rw [map_mul, aeval_X, Y.x_zero, one_mul, aevalInProof_86, mul_comm]
  · rw [map_mul, map_pow, aeval_X, Y.x_zero, one_pow, one_mul, hAevalIdentity_78 _ _ (tendstoInProof_16 0)]
    exact mul_ne_zero (pow_ne_zero _ hAevalNeZero_4) hb0Impl
  · have hH : (X 0 * aeval A (b l) - X l * aeval A (b 0) :
        MvPolynomial (Fin (Y.M + 1)) k).IsHomogeneous (1 + dA * (1 + dBImpl)) :=
      ((isHomogeneous_X _ _).mul ((tendstoInProof_16 l).aeval A hA)).sub
        ((isHomogeneous_X _ _).mul ((tendstoInProof_16 0).aeval A hA))
    have h0 := ((hS y).1 hy).2 _ _ hH (by
      rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, hAevalIdentity_78 _ _ (tendstoInProof_16 l), hAevalIdentity_78 _ _ (tendstoInProof_16 0),
        hbt l, Y.x_zero]
      ring)
    rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, sub_eq_zero] at h0
    have hvImpl : (fun i => aeval y (X 0 * A i)) = fun i => y 0 * aeval y (A i) :=
      funext fun i => by rw [map_mul, aeval_X]
    rw [hvImpl, aevalIdentity_107 (tendstoInProof_16 l), ← aevalIdentity_27 y A, map_mul, map_pow, aeval_X]
    linear_combination y 0 ^ dBImpl * h0

end CharZeroIffHinnerTheory

open CharZeroIffHinnerTheory in
theorem charZeroRingHom_2 : SmoothModelBirationalCondition := by
  intro iSupConstZero_2 hLog sigmaInProof_5 xZero_2 midInProof_2 k K _ _ _ _ Y n s d e g G hn htrImpl hg hgx hG hEvalNeZero hMod
  have : CharZero k := (RingHom.charZero_iff (algebraMap k ℂ).injective).mpr inferInstance
  obtain ⟨Y', hY'⟩ := hLog k K Y n s d g htrImpl hg hgx
  obtain ⟨C, ω, ε, hHinnerHY, hMin, hinner⟩ := sigmaInProof_5 k K Y Y' n s d g htrImpl hg hY'
  obtain ⟨ξ, D, lamIdentity, ζ, hNo, hsecImpl⟩ := xZero_2 k K Y Y' n s d _ _ g ω ε htrImpl hMin
  have hcone : MvPolynomialIsHomogeneousCondition_18 (k := k) Y'.x C.pts := hHinnerHY.1
  obtain ⟨dA, dBImpl, a₀, b, h, q, hq, ha₀, hb, hax, hhx, hidImpl⟩ :=
    mvPolynomialIsHomogeneous_81 Y Y' C.pts hcone
  have hvan : ∀ y ∈ C.pts, ∀ (H : MvPolynomial (Fin (Y'.M + 1)) k) (m : ℕ), H.IsHomogeneous m →
      aeval Y'.x H = 0 → aeval y H = 0 := fun y hy H m hH h0 => ((hcone y).1 hy).2 H m hH h0
  have haxImpl : (fun i => aeval Y'.x (a₀ i)) = fun i => q * Y.x i := funext hax
  have hbound : ∀ y ∈ C.valuationBound_6, aeval y (h * aeval a₀ G) ≠ 0 →
      ∃ B, ∀ᶠ x in nhds y, C.DerivCondition x B := by
    intro y hy hy0
    rw [map_mul] at hy0
    have hh : aeval y h ≠ 0 := left_ne_zero_of_mul hy0
    have polynomialEval_19 : aeval (fun i => aeval y (a₀ i)) G ≠ 0 := by
      have := right_ne_zero_of_mul hy0
      rwa [aevalIdentity_27] at this
    refine iSupConstZero_2 (Y'.M + 1) n (Y.M + 1) (1 + dBImpl) (1 + dA) C
      {y : Space (Y.M + 1) | BombieriLang.AdditiveToMulCondition Y y ∧ ∃ l, aeval y (g l) ≠ 0} {y | aeval y G = 0}
      (fun i => map (algebraMap k ℂ) (a₀ i)) (fun l => map (algebraMap k ℂ) (b l))
      (map (algebraMap k ℂ) h) (fun h0 => h0.1.1 rfl) ?_ hMod (by omega) (fun i => (hb i).map _)
      (fun i => (ha₀ i).map _) ?_ ?_ y hy ?_ ?_
    · rintro z ⟨⟨hz0Impl, hzG⟩, l, hl⟩ c hc
      have hcz : c • z = fun i => c * z i := rfl
      refine ⟨⟨smul_ne_zero hc hz0Impl, fun G' e' hG' h0 => ?_⟩, l, ?_⟩
      · rw [hcz, aevalIdentity_107 hG', hzG G' e' hG' h0, mul_zero]
      · rw [hcz, aevalIdentity_107 (hg l)]
        exact mul_ne_zero (pow_ne_zero _ hc) hl
    · intro z hz
      obtain ⟨a, e₁, c, ha, hane, l, hl⟩ := hinner z hz
      have hAevalEqMul_2 : (fun i => aeval Y'.x (a i)) = fun i => c * Y.x i := funext fun i => (ha i).2
      refine ⟨fun i => map (algebraMap k ℂ) (a i), ?_, fun z' hz' i i' => ?_⟩
      · simp only [mvPolynomialEqAeval_11]
        refine ⟨⟨hane, fun G' e' hG' h0 => ?_⟩, l, hl⟩
        rw [← aevalIdentity_27]
        refine hvan z hz.1 _ _ (hG'.aeval a fun i => (ha i).1) ?_
        rw [aevalIdentity_27, hAevalEqMul_2, aevalIdentity_107 hG', h0, mul_zero]
      · simp only [eval_mul, mvPolynomialEqAeval_11]
        have h0 := hvan z' hz' (a i * a₀ i' - a i' * a₀ i) _
          (((ha i).1.mul (ha₀ i')).sub ((ha i').1.mul (ha₀ i))) (by
            rw [map_sub, map_mul, map_mul, (ha i).2, (ha i').2, hax, hax]
            ring)
        rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
        exact h0
    · intro z hz l
      simp only [mvPolynomialEqAeval_11]
      exact hidImpl z hz l
    · rwa [mvPolynomialEqAeval_11]
    · intro hmem
      apply polynomialEval_19
      simpa only [mvPolynomialEqAeval_11, Set.mem_ofPred_eq] using hmem
  have hNeInProof : aeval Y'.x (h * aeval a₀ G) ≠ 0 := by
    rw [map_mul, aevalIdentity_27, haxImpl, aevalIdentity_107 hG]
    exact mul_ne_zero hhx (mul_ne_zero (pow_ne_zero _ hq) hEvalNeZero)
  obtain ⟨m, j, w, hjm, hw, hW⟩ := midInProof_2 k K n Y' C ω ε ξ D lamIdentity ζ (h * aeval a₀ G) hn hHinnerHY hNo hNeInProof
    (fun y hy hy0 => hbound y hy hy0)
  exact hsecImpl m j w hjm hw hW

end Arithmetic.Hyperbolic.Log
