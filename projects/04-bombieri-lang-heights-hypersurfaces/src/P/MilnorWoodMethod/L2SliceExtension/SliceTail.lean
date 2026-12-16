import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

namespace fIdentityAll

open MeasureTheory Set
open scoped ENNReal NNReal
open Hyperbolic (Space detIdentity)

def NumberFieldFinrankCondition_5 (n : ℕ) : Prop := ∃ C : ℝ≥0, ∀ (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n)
  (ι : Type) [Fintype ι] (g : ι → X → ℂ) (c : ℝ), U.MvPolynomialEvalCondition → (∀ i, U.OpensDifferentiableAtToMulData (g i)) → 0 ≤ c →
    ∀ x₀ ∈ U.Ω, 0 < sNeMass g x₀ →
    ∃ F ∈ U.specialisesLeLogHeight (U.charpolyIdentity g c (n + 1)), F x₀ = 1 ∧ (∀ x ∈ U.detLogIff (U.p x₀), x ≠ x₀ → F x = 0) ∧
      U.eNNRealLeMetric (fun x => ‖F x‖ₑ ^ 2 * U.charpolyIdentity g c (n + 1) x) ≤
        ENNReal.ofReal ((C : ℝ) * (1 + detIdentity (U.p x₀)) ^ n * sNeMass g x₀ ^ (-c))

theorem valueNonneg_9 {m : ℕ} (v : Space m) : 0 ≤ detIdentity v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem detIdentityIdentity_12 {m : ℕ} (v : Space (m + 1)) : detIdentity v = ‖v 0‖ ^ 2 + detIdentity (Fin.tail v : Space m) := by
  unfold detIdentity
  rw [Fin.sum_univ_succ]
  rfl

theorem integralIdentity_44 (G : Space 0 → ℝ≥0∞) : ∫⁻ ξ, G ξ = G 0 := by
  have h : G = fun _ => G 0 := funext fun ξ => congrArg G (Subsingleton.elim ξ 0)
  rw [h, lintegral_const, volume_pi, Measure.pi_univ]
  simp

theorem aevalIff : NumberFieldFinrankCondition_5 0 := by
  classical
  refine ⟨1, ?_⟩
  intro X _ U ι _ g c _ _ _ x₀ hx₀ hs
  let F : X → ℂ := fun x => if x = x₀ then 1 else 0
  have hsum : U.eNNRealLeMetric (fun x => ‖F x‖ₑ ^ 2 * U.charpolyIdentity g c (0 + 1) x) =
      ENNReal.ofReal (sNeMass g x₀ ^ (-c)) := by
    unfold SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
    rw [integralIdentity_44]
    have hmem : x₀ ∈ U.detLogIff 0 := ⟨hx₀, Subsingleton.elim _ _⟩
    rw [tsum_eq_single (⟨x₀, hmem⟩ : U.detLogIff 0)]
    · simp only [F, SpaceMvPolynomialIsCoveringMapOnData.charpolyIdentity, ite_true]
      have h0 : detIdentity (U.p x₀) = 0 := by simp [detIdentity]
      rw [h0, ENNReal.ofReal_rpow_of_pos hs]
      simp
    · intro y hy
      have : (y : X) ≠ x₀ := fun h => hy (Subtype.ext h)
      simp [F, this]
  refine ⟨F, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro O σ _
    have h : F ∘ σ = fun _ => (F ∘ σ) 0 := funext fun ξ => congrArg (F ∘ σ) (Subsingleton.elim ξ 0)
    rw [h]
    exact differentiableOn_const _
  · intro x hx
    have : x ≠ x₀ := fun h => hx (h ▸ hx₀)
    simp [F, this]
  · rw [hsum]; exact ENNReal.ofReal_lt_top
  · simp [F]
  · intro x _ hNeInProof
    simp [F, hNeInProof]
  · rw [hsum]
    simp

theorem sliceNeZero_2 {X : Type} {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (x₀ : X)
    (h : MvPolynomial.eval (U.p x₀) U.Δ ≠ 0) :
    (U.slice (Fin.cons (U.p x₀ 0) 0)).Δ ≠ 0 := by
  intro h0
  apply h
  have h1 := congrArg (MvPolynomial.eval (Fin.tail (U.p x₀))) h0
  simp only [SpaceMvPolynomialIsCoveringMapOnData.slice, map_zero] at h1
  rw [MvPolynomial.aeval_eq_bind₁, MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁] at h1
  rw [MvPolynomial.eval]
  convert h1 using 2
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [Fin.tail]

theorem succImpl (sliceInProof_18 : ValuationSubringMvPolynomial_3) (fIdentity : EtaleCoordinatesCoordConstPrimesData) (n : ℕ) (ih : NumberFieldFinrankCondition_5 n) : NumberFieldFinrankCondition_5 (n + 1) := by
  obtain ⟨C₁, hC₁⟩ := ih
  obtain ⟨C₂, hC₂⟩ := fIdentity n
  refine ⟨C₂ * C₁, ?_⟩
  intro X _ U ι _ g c hU hg hc x₀ hx₀ hs
  set a : Space (n + 1) := Fin.cons (U.p x₀ 0) 0 with ha
  have hΔ : (U.slice a).Δ ≠ 0 := sliceNeZero_2 U x₀ (hU.2.1 x₀ hx₀)
  obtain ⟨hS, -, reflInProof_11, -⟩ := (sliceInProof_18 n X U hU).2 a hΔ
  have hmemS : ∀ x ∈ U.Ω, U.p x 0 = U.p x₀ 0 → x ∈ (U.slice a).Ω := by
    intro x hx hx0
    refine ⟨hx, ?_⟩
    simp [a, hx0]
  have hSliceEqHmemS : x₀ ∈ (U.slice a).Ω := hmemS x₀ hx₀ rfl
  obtain ⟨f, hf, hf1, rEqZero, hfm⟩ :=
    hC₁ X (U.slice a) ι g c hS (fun i => reflInProof_11 _ (hg i)) hc x₀ hSliceEqHmemS hs
  obtain ⟨F, hF, hFf, monicInProof_34⟩ := hC₂ X U a ι g c (n + 1) hU hΔ hg hc (by omega) f hf
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · rw [hFf hSliceEqHmemS]; exact hf1
  · intro x hx hNeInProof
    have hxp : U.p x = U.p x₀ := hx.2
    have hxS : x ∈ (U.slice a).Ω := hmemS x hx.1 (by rw [hxp])
    rw [hFf hxS]
    refine rEqZero x ⟨hxS, ?_⟩ hNeInProof
    show Fin.tail (U.p x) = Fin.tail (U.p x₀)
    rw [hxp]
  · have hna : detIdentity a = ‖U.p x₀ 0‖ ^ 2 := by
      rw [detIdentityIdentity_12]
      have : detIdentity (Fin.tail a : Space n) = 0 := by simp [detIdentity, a, Fin.tail]
      rw [this]; simp [a]
    have hnp := detIdentityIdentity_12 (U.p x₀)
    have hT := valueNonneg_9 (Fin.tail (U.p x₀) : Space n)
    have hA : 0 ≤ ‖U.p x₀ 0‖ ^ 2 := by positivity
    have hscImpl : 0 ≤ sNeMass g x₀ ^ (-c) := Real.rpow_nonneg hs.le _
    have key : (1 + detIdentity a) * (1 + detIdentity (Fin.tail (U.p x₀) : Space n)) ^ n ≤
        (1 + detIdentity (U.p x₀)) ^ (n + 1) := by
      rw [pow_succ', hna, hnp]
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) n)
        (pow_nonneg (by linarith) n) (by linarith)
    calc _ ≤ _ := monicInProof_34
      _ ≤ (C₂ : ℝ≥0∞) * ENNReal.ofReal (1 + detIdentity a) * ENNReal.ofReal
            ((C₁ : ℝ) * (1 + detIdentity ((U.slice a).p x₀)) ^ n * sNeMass g x₀ ^ (-c)) := by gcongr
      _ = ENNReal.ofReal ((C₂ : ℝ) * (1 + detIdentity a) *
            ((C₁ : ℝ) * (1 + detIdentity (Fin.tail (U.p x₀) : Space n)) ^ n * sNeMass g x₀ ^ (-c))) := by
          rw [← ENNReal.ofReal_coe_nnreal (p := C₂), ← ENNReal.ofReal_mul C₂.coe_nonneg,
            ← ENNReal.ofReal_mul (p := (C₂ : ℝ) * (1 + detIdentity a))
              (mul_nonneg C₂.coe_nonneg (by linarith [valueNonneg_9 a]))]
          rfl
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          push_cast
          have e1 : (C₂ : ℝ) * (1 + detIdentity a) *
              ((C₁ : ℝ) * (1 + detIdentity (Fin.tail (U.p x₀) : Space n)) ^ n * sNeMass g x₀ ^ (-c)) =
              ((C₂ : ℝ) * C₁ * sNeMass g x₀ ^ (-c)) *
                ((1 + detIdentity a) * (1 + detIdentity (Fin.tail (U.p x₀) : Space n)) ^ n) := by ring
          have e2 : (C₂ : ℝ) * C₁ * (1 + detIdentity (U.p x₀)) ^ (n + 1) * sNeMass g x₀ ^ (-c) =
              ((C₂ : ℝ) * C₁ * sNeMass g x₀ ^ (-c)) * (1 + detIdentity (U.p x₀)) ^ (n + 1) := by ring
          rw [e1, e2]
          exact mul_le_mul_of_nonneg_left key
            (mul_nonneg (mul_nonneg C₂.coe_nonneg C₁.coe_nonneg) hscImpl)

theorem all (sliceInProof_18 : ValuationSubringMvPolynomial_3) (fIdentity : EtaleCoordinatesCoordConstPrimesData) : ∀ n, NumberFieldFinrankCondition_5 n
  | 0 => aevalIff
  | n + 1 => succImpl sliceInProof_18 fIdentity n (all sliceInProof_18 fIdentity n)

end fIdentityAll

theorem fIdentityAll : ArithmeticCondition_352 := by
  intro _ sliceInProof_18 fIdentity n
  obtain ⟨C, hC⟩ := fIdentityAll.all sliceInProof_18 fIdentity n
  exact ⟨C, hC⟩

end Arithmetic.MilnorWood.L2Extension
