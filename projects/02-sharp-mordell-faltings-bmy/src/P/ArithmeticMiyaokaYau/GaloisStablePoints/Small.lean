import P.ArithmeticMiyaokaYau.GaloisStablePoints.ArithmeticEffectiveFormCondition
import P.ArithmeticMiyaokaYau.GaloisStablePoints.IsNonarchimedeanIff

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open Parshin Parshin.PluricanonicalDegree
open Module FunctionFieldCurves NumberField DynamicalSetting
open scoped Classical

private theorem vLeCast {V M submoduleInProof_30 χ L f d castInProof_2 η A' W V₀ expAevalIdentity matrixInProof_19 ε ε₁ ε₂ a H hb : ℝ} (hM : 1 ≤ M) (hf : 0 < f) (hfd : f ≤ d)
    (hL : 0 ≤ L) (hasCompactSupportInProof_5 : 0 ≤ castInProof_2) (hH : 0 ≤ H) (hε : 0 < ε) (h1 : 0 < ε₁) (h2 : 0 < ε₂)
    (hη : η = ε₁ * (hb + 1)) (hW : hb ≤ W) (hWa : W ≤ a * (H + 1)) (hLamMembership : expAevalIdentity ≤ matrixInProof_19)
    (e1 : castInProof_2 * ε₁ * a ≤ ε / 3) (e2 : ε₂ ≤ ε / 3) (e3Impl : ε₂ * (ε₁ + castInProof_2) * a ≤ ε / 3) (e4 : ε₂ * castInProof_2 * d ≤ ε)
    (h : V ≤ M * ((submoduleInProof_30 + χ * L) / f + castInProof_2 * η) + A' + (V₀ + ε₂ * (H + 1) + expAevalIdentity) + ε₂ * (η + castInProof_2 * (W + L + 1))) :
    V ≤ V₀ + M * ((submoduleInProof_30 + (χ + ε) * L) / f + ε * H) +
      (M * (castInProof_2 * ε₁ * (a + 1)) + A' + ε₂ + matrixInProof_19 + ε₂ * (ε₁ + castInProof_2) * (a + 1)) := by
  have hM0Impl : 0 ≤ M := by linarith
  have b1Impl : η ≤ ε₁ * (a * (H + 1) + 1) := by
    rw [hη]; exact mul_le_mul_of_nonneg_left (by linarith) h1.le
  have b2Impl : castInProof_2 * η ≤ ε / 3 * H + castInProof_2 * ε₁ * (a + 1) := by
    have := mul_le_mul_of_nonneg_left b1Impl hasCompactSupportInProof_5
    have := mul_le_mul_of_nonneg_right e1 hH
    nlinarith
  have b3Impl : M * (castInProof_2 * η) ≤ M * (ε / 3 * H + castInProof_2 * ε₁ * (a + 1)) := mul_le_mul_of_nonneg_left b2Impl hM0Impl
  have b4Impl : ε₂ * (H + 1) ≤ M * (ε / 3) * H + ε₂ := by
    have := mul_le_mul_of_nonneg_right e2 hH
    have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
    linarith
  have pointSubmoduleLePow : ε₂ * (η + castInProof_2 * (W + 1)) ≤ M * (ε / 3) * H + ε₂ * (ε₁ + castInProof_2) * (a + 1) := by
    have c1 : castInProof_2 * (W + 1) ≤ castInProof_2 * (a * (H + 1) + 1) := mul_le_mul_of_nonneg_left (by linarith) hasCompactSupportInProof_5
    have c2 : ε₂ * (η + castInProof_2 * (W + 1)) ≤ ε₂ * ((ε₁ + castInProof_2) * (a * (H + 1) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) h2.le
    have c3Impl := mul_le_mul_of_nonneg_right e3Impl hH
    have ofNatCond : ε / 3 * H ≤ M * (ε / 3) * H := by
      have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
      linarith
    nlinarith
  have phiInProof : ε₂ * castInProof_2 * L ≤ M * (ε * L / f) := by
    have c1 : ε₂ * castInProof_2 ≤ ε / f := by
      rw [le_div_iff₀ hf]
      exact (mul_le_mul_of_nonneg_left hfd (by positivity)).trans e4
    have c2 : ε₂ * castInProof_2 * L ≤ ε * L / f := by
      have := mul_le_mul_of_nonneg_right c1 hL
      rwa [div_mul_eq_mul_div] at this
    have : 0 ≤ (M - 1) * (ε * L / f) := mul_nonneg (by linarith) (by positivity)
    linarith
  have phiInProof_2 : (submoduleInProof_30 + (χ + ε) * L) / f = (submoduleInProof_30 + χ * L) / f + ε * L / f := by ring
  rw [phiInProof_2]
  nlinarith

private theorem small {α : Type} [CardNatAbsCondition α] {x : α → ℝ} {y : α → AbsInvData} (hx : lamInProof x) (hy : lamInProof y) :
    ∃ e : α → ℝ, lamInProof (fun a => inlEqOne (e a)) ∧ ∀ a, 0 < (y a).val → 0 < e a ∧ e a * x a ≤ (y a).val / 3 :=
  ⟨fun a => (y a).val / (3 * (|x a| + 1)), hy.lamGt_6 (by fun_prop) fun a => by linarith [abs_nonneg (x a)],
    fun a h => ⟨by positivity, by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [le_abs_self (x a)]⟩⟩

theorem coreMatrixGt : LamConditionCondition_10 := by
  intro pl ch ⟨c₁, t₁, finsuppAntidiagIffDegree⟩ ⟨c₂, c₃, t₂, t₃, core⟩ ⟨cN, isAdicCompleteIdeal_2, A, matrixGt_3, tA, t₄, ar⟩
  obtain ⟨f₁, u₁, v₁⟩ := small (α := ℕ × ℕ × ℕ × ℕ × ℕ × AbsInvData) (y := fun p => p.2.2.2.2.2)
    (x := fun p => c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1) * |isAdicCompleteIdeal_2 (p.1, p.2.1)|) (by fun_prop) (by fun_prop)
  have w₁ : lamInProof f₁ := u₁.lamGt_22
  obtain ⟨f₂, lamSubmodule, v₂⟩ := small (α := ℕ × ℕ × ℕ × ℕ × ℕ × AbsInvData) (y := fun p => p.2.2.2.2.2)
    (x := fun p => (f₁ p + c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1)) * |isAdicCompleteIdeal_2 (p.1, p.2.1)| +
      c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1) * p.2.2.2.1 + 1) (by fun_prop) (by fun_prop)
  have w₂ : lamInProof f₂ := lamSubmodule.lamGt_22
  have w₃ : lamInProof fun p : ℕ × ℕ × ℕ × ℕ × ℕ × AbsInvData => A (p.1, p.2.1, p.2.2.1, p.2.2.2.2.1,
      ∑ s ∈ Finset.range (cN (p.1, p.2.1) + 1), c₁ (p.2.2.2.1, s, inlEqOne (f₁ p)), inlEqOne (f₂ p)) :=
    t₄.comp (.evalEqZero (by fun_prop) (.evalEqZero (by fun_prop) (.evalEqZero (by fun_prop) (.evalEqZero (by fun_prop) (.evalEqZero
      (AbsSumLeSumAbsAddLeAddLeftTheory.contDiffAtEqFderiv_2 (f := fun q : (ℕ × ℕ × ℕ × ℕ × ℕ × AbsInvData) × ℕ => c₁ (q.1.2.2.2.1, q.2, inlEqOne (f₁ q.1)))
        (t₁.comp (.evalEqZero (by fun_prop) (.evalEqZero (by fun_prop) (u₁.comp (by fun_prop))))) (by fun_prop)) lamSubmodule)))))
  refine ⟨cN, isAdicCompleteIdeal_2, fun p => p.2.2.2.2.1 * (p.2.2.2.2.1 - 1) / 2 *
      (c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1) * f₁ p * (|isAdicCompleteIdeal_2 (p.1, p.2.1)| + 1)) +
      c₃ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1, p.2.2.2.2.1) + f₂ p + A (p.1, p.2.1, p.2.2.1, p.2.2.2.2.1,
      ∑ s ∈ Finset.range (cN (p.1, p.2.1) + 1), c₁ (p.2.2.2.1, s, inlEqOne (f₁ p)), inlEqOne (f₂ p)) +
      f₂ p * (f₁ p + c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1)) * (|isAdicCompleteIdeal_2 (p.1, p.2.1)| + 1), matrixGt_3, tA,
    .lamGtAdd (.lamGtAdd (by fun_prop) w₃) (by fun_prop), fun g n hg => ?_⟩
  obtain ⟨n₀, n₁, N₀, A₀, matrixInProof_52, eA, h₀, h₁, hodd, completionEqZero⟩ := ar g n hg
  refine ⟨N₀, A₀, matrixInProof_52, eA, fun J d m ε hm hε => ⟨_, rfl, ?_⟩⟩
  obtain ⟨castInProof_2, eCImpl, hasCompactSupportInProof_5, polynomialPadicAlgCl_2⟩ := core g d N₀ J hg
  obtain ⟨A', factorialBoundTransEq, hc⟩ := polynomialPadicAlgCl_2 m hm
  obtain ⟨p1, e1⟩ := v₁ (g, n, J, d, m, inlEqOne ε) hε
  obtain ⟨p2, e2⟩ := v₂ (g, n, J, d, m, inlEqOne ε) hε
  dsimp only at e1 e2 ⊢
  rw [← matrixInProof_52, ← eA, ← eCImpl] at e1 e2 ⊢
  rw [← factorialBoundTransEq]
  generalize f₁ (g, n, J, d, m, inlEqOne ε) = ε₁ at p1 e1 e2 ⊢
  generalize f₂ (g, n, J, d, m, inlEqOne ε) = ε₂ at p2 e2 ⊢
  obtain ⟨a, singleIdentity⟩ : ∃ a, a = ∑ s ∈ Finset.range (N₀ + 1), c₁ (d, s, inlEqOne ε₁) := ⟨_, rfl⟩
  rw [← singleIdentity]
  choose P hZImpl hP using fun s => finsuppAntidiagIffDegree d s ε₁ p1
  clear matrixInProof_52 eA eCImpl factorialBoundTransEq v₁ v₂ w₃ core ar
  intro F K _ _ _ _ _ _ C hd hgen
  obtain ⟨Y, s, b, e, V, hsmImpl, hV, algebraMapInProof_147⟩ := completionEqZero F K C hgen
  refine ⟨Y, s, b, V, ⟨hsmImpl.branch, ⟨hsmImpl.branch.inj, hsmImpl.ne, hsmImpl.intermediateFieldAlgebraicNumbers⟩, hsmImpl.rat.1, hsmImpl.card⟩, hsmImpl.height, hV, ?_⟩
  intro E _ _ _ R N f γ γ' hFE hR hli hspImpl hno
  have hN : N = dim g m := by
    have := finrank_span_eq_card hli
    rw [hspImpl, ((ch K Y).1 g m hgen hg hm).1] at this
    simpa using this.symm
  subst hN
  obtain ⟨p, hp, r, u, hspanImpl, hmo⟩ := hP s F hd b ⟨hsmImpl.branch.inj, hsmImpl.ne, hsmImpl.intermediateFieldAlgebraicNumbers⟩
  have ha : ∀ j, primrecInProof_2 (p.2 j) ≤ a := fun j => (hZImpl s p hp j).trans (singleIdentity ▸ Finset.single_le_sum
    (f := fun s => c₁ (d, s, inlEqOne ε₁)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by have := hsmImpl.card; omega)))
  have hb0Impl : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hH : 0 ≤ C.H := (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have key := hc F K n C E Y n₀ n₁ s r b u e R f γ γ' A₀ _ ε₂ _ hFE hd hgen h₀ h₁ hodd (by have := hspanImpl.1; omega)
    (by positivity) hsmImpl hmo (algebraMapInProof_147 J m hm r p.1 a p.2 u ha hspanImpl ε₂ p2) hR hspImpl hno
  have hE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hm2Impl : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have x1 : 0 ≤ ε₂ * (castInProof_2 * d) := by positivity
  have x2Impl : 0 ≤ ε₂ * ((ε₁ + castInProof_2) * |A₀|) := by positivity
  have fin := vLeCast (M := m * (m - 1) / 2) (d := d) (a := |A₀|) (H := C.H) (ε := ε) (by nlinarith) hF
    (by exact_mod_cast hd) (pl.plain F).2.2.2.1 hasCompactSupportInProof_5 hH hε p1 p2 rfl hsmImpl.height
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)) le_rfl (by linarith) (by linarith)
    (by linarith) (by linarith) key
  rw [div_le_iff₀' hE] at fin
  exact fin

end Arithmetic.EffectiveFormImpl
