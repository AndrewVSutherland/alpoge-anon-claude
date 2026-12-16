import P.MilnorWoodMethod.CoverReprojections.ArithmeticCondition
import P.MilnorWoodMethod.CoverReprojections.NormLeRange

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis.TopologicalSpaceMetricTheory
open Hyperbolic (Space detIdentity)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {f : Fin n → X → ℂ} {h u H : X → ℂ}

def ArithmeticAbelianHeightsCondition_14 (U : SpaceMvPolynomialIsCoveringMapOnData X n) (h φ : X → ℂ) : Prop :=
  ∃ (N : ℕ) (G : X → ℂ), U.MvPolynomialEvalCondition_3 G ∧ ∀ x ∈ U.Ω, h x ≠ 0 → G x = h x ^ N * φ x

private theorem ArithmeticAbelianHeightsCondition_14.opensConditionGtNorm (hu : U.MvPolynomialEvalCondition_3 u) : ArithmeticAbelianHeightsCondition_14 U h u :=
  ⟨0, u, hu, fun x _ _ => by simp⟩

private theorem ArithmeticAbelianHeightsCondition_14.add {φ ψ : X → ℂ} (hh : U.MvPolynomialEvalCondition_3 h) (hφ : ArithmeticAbelianHeightsCondition_14 U h φ) (hψ : ArithmeticAbelianHeightsCondition_14 U h ψ) :
    ArithmeticAbelianHeightsCondition_14 U h fun x => φ x + ψ x := by
  obtain ⟨N, G, hG, e⟩ := hφ
  obtain ⟨N', G', hG', e'⟩ := hψ
  refine ⟨N + N', _, addGt_28 (mulGt_5 (powGt_4 hh N') hG) (mulGt_5 (powGt_4 hh N) hG'),
    fun x hx h₀ => ?_⟩
  rw [e x hx h₀, e' x hx h₀]
  ring

private theorem ArithmeticAbelianHeightsCondition_14.mul {φ ψ : X → ℂ} (hφ : ArithmeticAbelianHeightsCondition_14 U h φ) (hψ : ArithmeticAbelianHeightsCondition_14 U h ψ) :
    ArithmeticAbelianHeightsCondition_14 U h fun x => φ x * ψ x := by
  obtain ⟨N, G, hG, e⟩ := hφ
  obtain ⟨N', G', hG', e'⟩ := hψ
  refine ⟨N + N', _, mulGt_5 hG hG', fun x hx h₀ => ?_⟩
  rw [e x hx h₀, e' x hx h₀]
  ring

theorem mvPolynomialGt_29 (hf : ∀ i, U.MvPolynomialEvalCondition_3 (f i)) (hh : U.MvPolynomialEvalCondition_3 h) (Q : MvPolynomial (Fin n) ℂ) :
    ArithmeticAbelianHeightsCondition_14 U h fun x => MvPolynomial.eval (fun i => f i x / h x) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using ArithmeticAbelianHeightsCondition_14.opensConditionGtNorm (cGt_2 a)
  | add P Q hP hQ => simpa only [map_add] using hP.add hh hQ
  | mul_X P i hP =>
    have hi : ArithmeticAbelianHeightsCondition_14 U h fun x => f i x / h x := ⟨1, f i, hf i, fun x _ h₀ => by field_simp⟩
    simpa only [map_mul, MvPolynomial.eval_X] using hP.mul hi

theorem evalGt_23 (hf : ∀ i, U.MvPolynomialEvalCondition_3 (f i)) (hh : U.MvPolynomialEvalCondition_3 h) (hu : U.MvPolynomialEvalCondition_3 u)
    (Q : Polynomial (MvPolynomial (Fin n) ℂ)) :
    ArithmeticAbelianHeightsCondition_14 U h fun x => Q.eval₂ (MvPolynomial.eval fun i => f i x / h x) (u x) := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => simpa only [Polynomial.eval₂_add] using hP.add hh hQ
  | monomial k P =>
    simpa only [Polynomial.eval₂_monomial] using
      (mvPolynomialGt_29 hf hh P).mul (ArithmeticAbelianHeightsCondition_14.opensConditionGtNorm (powGt_4 hu k))

theorem spaceEqMvPolynomial (Q : Polynomial (MvPolynomial (Fin n) ℂ)) : ∃ (C : ℝ) (M : ℕ), 0 < C ∧
    ∀ (a : Space n) (s : ℂ), Q.eval₂ (MvPolynomial.eval a) s = 0 →
      ‖MvPolynomial.eval a Q.leadingCoeff‖ * ‖s‖ ≤ C * (1 + detIdentity a) ^ M := by
  choose B hB b using fun k => spaceLeDetIdentity (Q.coeff k)
  refine ⟨∑ k ∈ Finset.range (Q.natDegree + 1), B k, ∑ k ∈ Finset.range (Q.natDegree + 1), (Q.coeff k).totalDegree,
    Finset.sum_pos (fun k _ => hB k) Finset.nonempty_range_add_one, fun a s hs => ?_⟩
  rw [Polynomial.eval₂_eq_sum_range] at hs
  refine (normLeRange_4 (c := fun k => MvPolynomial.eval a (Q.coeff k)) hs).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => (b k a).trans (mul_le_mul_of_nonneg_left ?_ (hB k).le)
  exact pow_le_pow_right₀ (oneLeDetIdentity a)
    (Finset.single_le_sum (f := fun k => (Q.coeff k).totalDegree) (fun _ _ => Nat.zero_le _) hk)

def ValuationFrameCondition (U : SpaceMvPolynomialIsCoveringMapOnData X n) (H : X → ℂ) (D : MvPolynomial (Fin n) ℂ) (C : ℝ) (M : ℕ) (t : Space n) (x : X) : Prop :=
  (∀ j, ‖MvPolynomial.eval t D‖ * ‖U.p x j‖ ≤ C * (1 + detIdentity t) ^ M) ∧
    ‖MvPolynomial.eval t D‖ * ‖(MvPolynomial.eval (U.p x) U.Δ)⁻¹‖ ≤ C * (1 + detIdentity t) ^ M ∧
      ‖MvPolynomial.eval t D‖ * ‖(H x)⁻¹‖ ≤ C * (1 + detIdentity t) ^ M

omit [TopologicalSpace X] in
private theorem dNeMvPolynomial_4 {ι : Type} [Fintype ι] {S : Set X} {t : X → Space n} {v : ι → X → ℂ}
    (hvImpl : ∀ i, ∃ (P : MvPolynomial (Fin n) ℂ) (C : ℝ) (M : ℕ), P ≠ 0 ∧ 0 < C ∧ ∀ x ∈ S,
      ‖MvPolynomial.eval (t x) P‖ * ‖v i x‖ ≤ C * (1 + detIdentity (t x)) ^ M) :
    ∃ (D : MvPolynomial (Fin n) ℂ) (C : ℝ) (M : ℕ), D ≠ 0 ∧ ∀ x ∈ S, ∀ i,
      ‖MvPolynomial.eval (t x) D‖ * ‖v i x‖ ≤ C * (1 + detIdentity (t x)) ^ M := by
  classical
  choose P C M hP hC b using hvImpl
  choose B hB b' using fun i => spaceLeDetIdentity (∏ j ∈ Finset.univ.erase i, P j)
  refine ⟨∏ i, P i, ∑ i, B i * C i, ∑ i, ((∏ j ∈ Finset.univ.erase i, P j).totalDegree + M i),
    Finset.prod_ne_zero_iff.2 fun i _ => hP i, fun x hx i => ?_⟩
  have h₁ := oneLeDetIdentity (t x)
  have hBi := (hB i).le
  have hpos : ∀ j ∈ Finset.univ, 0 ≤ B j * C j := fun j _ => (mul_pos (hB j) (hC j)).le
  calc _ = ‖MvPolynomial.eval (t x) (∏ j ∈ Finset.univ.erase i, P j)‖ *
        (‖MvPolynomial.eval (t x) (P i)‖ * ‖v i x‖) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul, norm_mul]; ring
    _ ≤ B i * (1 + detIdentity (t x)) ^ (∏ j ∈ Finset.univ.erase i, P j).totalDegree * (C i * (1 + detIdentity (t x)) ^ M i) :=
        mul_le_mul (b' i _) (b i x hx) (by positivity) (by positivity)
    _ = B i * C i * (1 + detIdentity (t x)) ^ ((∏ j ∈ Finset.univ.erase i, P j).totalDegree + M i) := by ring
    _ ≤ _ := mul_le_mul (Finset.single_le_sum hpos (Finset.mem_univ i)) (pow_le_pow_right₀ h₁
        (Finset.single_le_sum (f := fun i => (∏ j ∈ Finset.univ.erase i, P j).totalDegree + M i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) (by positivity) (Finset.sum_nonneg hpos)

private theorem normLeBound_5 (al : AlgebraicImpl) (hU : U.IsConnectedCondition) (hf : ∀ i, U.MvPolynomialEvalCondition_3 (f i)) (hh : U.MvPolynomialEvalCondition_3 h)
    (hi : U.Indep f h) {g g' : X → ℂ} (hg : U.MvPolynomialEvalCondition_3 g) (hg' : U.MvPolynomialEvalCondition_3 g') (g₀ : ∃ x ∈ U.Ω, g' x ≠ 0) :
    ∃ (P : MvPolynomial (Fin n) ℂ) (C : ℝ) (M : ℕ), P ≠ 0 ∧ 0 < C ∧ ∀ x ∈ U.Ω, h x ≠ 0 → g' x ≠ 0 →
      ‖MvPolynomial.eval (fun i => f i x / h x) P‖ * ‖g x / g' x‖ ≤ C * (1 + detIdentity fun i => f i x / h x) ^ M := by
  obtain ⟨Q, hQ, x₀, -, -, -, hQ'⟩ := (al n X U h hU hh).2 f g g' hf hi hg hg' g₀
  obtain ⟨C, M, hC, b⟩ := spaceEqMvPolynomial Q
  refine ⟨Q.leadingCoeff, C, M, Polynomial.leadingCoeff_ne_zero.2 ?_, hC,
    fun x hx h₀ h₁ => b _ _ (hQ x hx h₀ h₁)⟩
  rintro rfl
  simp at hQ'

theorem existsMvPolynomial_11 (al : AlgebraicImpl) (hU : U.IsConnectedCondition) (hf : ∀ i, U.MvPolynomialEvalCondition_3 (f i)) (hh : U.MvPolynomialEvalCondition_3 h)
    (hi : U.Indep f h) (hH : U.MvPolynomialEvalCondition_3 H) (H₀ : ∃ x ∈ U.Ω, H x ≠ 0) :
    ∃ (D : MvPolynomial (Fin n) ℂ) (C : ℝ) (M : ℕ), D ≠ 0 ∧ ∀ x ∈ U.Ω, h x ≠ 0 → H x ≠ 0 →
      ValuationFrameCondition U H D C M (fun i => f i x / h x) x := by
  have one : ∃ x ∈ U.Ω, (1 : ℂ) ≠ 0 := hU.2.nonempty.imp fun x hx => ⟨hx, one_ne_zero⟩
  obtain ⟨D, C, M, hD, b⟩ := dNeMvPolynomial_4 (S := {x ∈ U.Ω | h x ≠ 0 ∧ H x ≠ 0}) (t := fun x i => f i x / h x)
    (v := Sum.elim (fun j x => U.p x j)
      (fun c : Bool => cond c (fun x => (MvPolynomial.eval (U.p x) U.Δ)⁻¹) fun x => (H x)⁻¹)) (by
      rintro (j | _ | _)
      · obtain ⟨P, C, M, hP, hC, b⟩ := normLeBound_5 al hU hf hh hi (mvPolynomialGt_3 (.X j)) (cGt_2 1) one
        exact ⟨P, C, M, hP, hC, fun x hx => by simpa using b x hx.1 hx.2.1 one_ne_zero⟩
      · obtain ⟨P, C, M, hP, hC, b⟩ := normLeBound_5 al hU hf hh hi (cGt_2 1) hH H₀
        exact ⟨P, C, M, hP, hC, fun x hx => by simpa using b x hx.1 hx.2.1 hx.2.2⟩
      · obtain ⟨P, C, M, hP, hC, b⟩ := normLeBound_5 al hU hf hh hi (cGt_2 1) (mvPolynomialGt_3 U.Δ)
          (hU.2.nonempty.imp fun x hx => ⟨hx, hU.1.2.1 x hx⟩)
        exact ⟨P, C, M, hP, hC, fun x hx => by simpa using b x hx.1 hx.2.1 (hU.1.2.1 x hx.1)⟩)
  exact ⟨D, C, M, hD, fun x hx h₀ h₁ => ⟨fun j => b x ⟨hx, h₀, h₁⟩ (.inl j), b x ⟨hx, h₀, h₁⟩ (.inr true),
    b x ⟨hx, h₀, h₁⟩ (.inr false)⟩⟩

end Arithmetic.MilnorWood.BranchedCoverAnalysis.TopologicalSpaceMetricTheory
