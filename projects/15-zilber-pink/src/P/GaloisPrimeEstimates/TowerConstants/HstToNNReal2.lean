module
public import P.GaloisPrimeEstimates.TowerConstants.Restrict
public import P.GaloisPrimeEstimates.TowerConstants.PrimesIsRatConditionMono
public import P.GaloisPrimeEstimates.TowerConstants.FinitePlaceLeInfinitePlace
public import P.GaloisPrimeEstimates.BumpProfiles.ConeIdentity
public import P.GaloisPrimeEstimates.BumpProfiles.MaxMin

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.hstInProof_2 {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hab : ∀ P ∈ ω.S, a P = b P) {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ} (h : w.SrcCompatAevalIffTgtData ω S n a q B e) :
    w.SrcCompatAevalIffTgtData ω S n b q B e := by
  intro X hX
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h X hX
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE => by rw [← hab P hP]; exact hd P hP E hE⟩

theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.mono' {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.SrcCompatAevalIffTgtData ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') :
    w.SrcCompatAevalIffTgtData ω S n a q B' e' := fun X hX => (h X hX).mono hB he

theorem digitsIdentity (g : ℝ → ℝ≥0) (θ : ℝ≥0) :
    (fun i μ => digitsInProof g i μ - θ) = digitsInProof fun μ => g μ - θ := by
  funext i μ
  by_cases h : i = 0 <;> simp [digitsInProof, h]

theorem digitsIdentity_2 (c : ℝ≥0) (g : ℝ → ℝ≥0) : c • digitsInProof g = digitsInProof (c • g) := by
  funext i μ
  by_cases h : i = 0 <;> simp [digitsInProof, h]

theorem toNNRealEqMaxMin_2 {η : ℝ} (hη : 0 < η) (x : ℝ) :
    (1 / η).toNNReal * (η * maxMin_2 η x).toNNReal = (maxMin_2 η x).toNNReal := by
  rw [← Real.toNNReal_mul (by positivity)]
  congr 1
  field_simp

private theorem primesGt {ω : TotalDegreeRegularCondition} {S : ℝ} (hS : 1 ≤ S) (differentiableOnEqExp : ∀ P ∈ ω.S, Real.log P ≤ S)
    {g : Nat.Primes → ℝ → ℝ≥0} (hgm : ∀ P ∈ ω.S, Measurable (g P)) (hgb : ∀ P ∈ ω.S, ∀ μ, (g P μ : ℝ) ≤ S) :
    MeasurableConditionCardCondition ω S 1 (fun P (_ : Unit) => digitsInProof (g P)) := by
  refine ⟨fun P hP => ⟨fun _ => measurableCondition (hgm P hP) ⟨S.toNNReal, fun μ => ?_⟩, fun _ m μ => ?_⟩,
    ?_, fun P hP => ?_⟩
  · exact (Real.le_toNNReal_iff_coe_le (by linarith)).2 (hgb P hP μ)
  · show ((digitsInProof (g P) m μ : ℝ≥0) : ℝ) ≤ S
    by_cases h : m = 0
    · simp only [digitsInProof, h, if_true]
      exact hgb P hP μ
    · simp only [digitsInProof, h, if_false, Pi.zero_apply, NNReal.coe_zero]
      linarith
  · simp only [Fintype.card_unit, Nat.cast_one]
    exact hS
  · simpa using differentiableOnEqExp P hP

theorem PairMemDomUpperData.primesGtToNNReal_3 {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S G η l : ℝ} (hreg : UltrafilterFilterAtTopUniformOnData ω S G) (hη : 0 < η)
    (hLe_61 : η ≤ 1 / 5) (hSBound_7 : 1 / η ≤ S) (differentiableOnEqExp : ∀ P ∈ ω.S, Real.log P ≤ S) {q q₁ : ℕ} [NeZero q] [NeZero q₁] (hq : MatrixPosCardBitsData ω S 1 (fun _ : Unit => q))
    (hq₁ : MatrixPosCardBitsData ω S 1 (fun _ : Unit => q₁)) (hqqImpl : (q : ℝ) * S ^ 20 ≤ q₁) {f : Nat.Primes → ℝ → ℝ≥0}
    (hfm : ∀ P, Measurable (f P)) (hfb : ∀ P μ, (f P μ : ℝ) ≤ 3)
    (hf : ∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * maxMin_2 η (μ / l)).toNNReal)
    {B e : ℝ} (hB : B ≤ G) (hB' : B + 2 * S ^ 30 ≤ G) (he : e ≤ 1) (heImpl : e + 2 / S ≤ 1)
    (hce : (1 / η) * (e + 2 / S) ≤ 1)
    (h : w.SrcCompatAevalIffTgtData ω S 1 (fun P (_ : Unit) => digitsInProof (f P)) (fun _ => q₁) B e) :
    w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => (maxMin_2 η (μ / l)).toNNReal)
      (fun _ => q) ((1 / η) * (B + 2 * S ^ 30)) ((1 / η) * (e + 2 / S) + 1 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1
  set θ : ℝ≥0 := (2 - η / 2).toNNReal with hθ
  have hAlgebraMapEqIntermediateField : (θ : ℝ) ≤ S := by
    rw [hθ, Real.coe_toNNReal _ (by linarith)]
    linarith
  have hst : MeasurableConditionCardCondition ω S 1 (fun P (_ : Unit) => digitsInProof (f P)) :=
    primesGt (by linarith) differentiableOnEqExp (fun P _ => hfm P) (fun P _ μ => (hfb P μ).trans (by linarith))
  have hσ : 2 * (Fintype.card Unit : ℝ) ≤ S := by simp; linarith
  have h1 := h.aevalEqRange hreg hst hσ hq₁ hq (fun _ => hqqImpl) hAlgebraMapEqIntermediateField hB he
  have hfam : (fun (P : Nat.Primes) (α : Unit) (i : ℕ) (μ : ℝ) => digitsInProof (f P) i μ - θ) =
      fun P (_ : Unit) => digitsInProof fun μ => f P μ - θ := by
    funext P α
    exact digitsIdentity (f P) θ
  rw [hfam] at h1
  have hgt : ∀ P ∈ ω.S, ∀ μ, ((f P μ - θ : ℝ≥0) : ℝ) ≤ η / 2 := by
    intro P hP μ
    rw [hf P hP μ, Real.coe_toNNReal _ (mul_nonneg hη.le (maxMinNonneg hη _))]
    have := maxMinBound hη (μ / l)
    nlinarith
  have hst' : MeasurableConditionCardCondition ω S 1 (fun P (_ : Unit) => digitsInProof fun μ => f P μ - θ) :=
    primesGt (by linarith) differentiableOnEqExp (fun P _ => (hfm P).sub measurable_const)
      (fun P hP μ => (hgt P hP μ).trans (by linarith))
  set c : ℝ≥0 := (1 / η).toNNReal with hc
  have hCoeToNNRealIdentity_2 : (c : ℝ) = 1 / η := by rw [hc, Real.coe_toNNReal _ (by positivity)]
  have hcSImpl : (c : ℝ) ≤ S := by rw [hCoeToNNRealIdentity_2]; exact hSBound_7
  have hsmImpl : (c • fun (P : Nat.Primes) (_ : Unit) => digitsInProof fun μ => f P μ - θ) =
      fun P (_ : Unit) => digitsInProof (c • fun μ => f P μ - θ) := by
    funext P α
    simp only [Pi.smul_apply]
    exact digitsIdentity_2 c _
  have hPrimesEqBy_2 : MeasurableConditionCardCondition ω S 1 (c • fun (P : Nat.Primes) (_ : Unit) => digitsInProof fun μ => f P μ - θ) := by
    rw [hsmImpl]
    refine primesGt (by linarith) differentiableOnEqExp (fun P _ => ((hfm P).sub measurable_const).const_smul c) ?_
    intro P hP μ
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    rw [hCoeToNNRealIdentity_2]
    have := hgt P hP μ
    have h0 : (0 : ℝ) ≤ ((f P μ - θ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    calc 1 / η * ((f P μ - θ : ℝ≥0) : ℝ) ≤ 1 / η * (η / 2) := by gcongr
      _ = 1 / 2 := by field_simp
      _ ≤ S := by linarith
  have h2 := h1.smul hreg hst' hcSImpl hPrimesEqBy_2 hq hB' heImpl (by rw [hCoeToNNRealIdentity_2]; exact hce)
  rw [hCoeToNNRealIdentity_2] at h2
  refine PairMemDomUpperData.SrcCompatAevalIffTgtData.hstInProof_2 (fun P hP => ?_) h2
  funext α
  simp only [Pi.smul_apply]
  rw [digitsIdentity_2]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hf P hP μ, hc]
  exact toNNRealEqMaxMin_2 hη _

end ZeroFreeHalfPlane
