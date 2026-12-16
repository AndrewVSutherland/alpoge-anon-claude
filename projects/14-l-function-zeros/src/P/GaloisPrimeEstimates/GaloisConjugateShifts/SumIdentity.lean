module

public import P.GaloisPrimeEstimates.GaloisConjugateShifts.ArtinLSeries
public import P.GaloisPrimeEstimates.GaloisConjugateShifts.Restrict
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtData
public import P.GaloisPrimeEstimates.ProfileRealization.Reindex3
public import P.GaloisPrimeEstimates.DigitExpansions.CoeMinCoeSubDef
public import P.GaloisPrimeEstimates.ProfileRealization.Reindex2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.PrimesIsGaloisTheory

open ArtinLSeries.GaloisConjugateShifts

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem artinLSeries_43 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a b : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ}
    (h : SubmoduleExpIdentityCondition w ω S n a q B e) (hab : ∀ P ∈ ω.S, a P = b P) : SubmoduleExpIdentityCondition w ω S n b q B e := by
  intro X hX
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h X hX
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE => by rw [← hab P hP]; exact hd P hP E hE⟩

open Classical in
theorem monoInProof_16 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : SubmoduleExpIdentityCondition w ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : SubmoduleExpIdentityCondition w ω S n a q B' e' :=
  fun X hX => (h X hX).mono hB he

open Classical in
theorem artinLSeries_51 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ} (h : SubmoduleExpIdentityCondition w ω S n a q B e) (hq : ∀ α, q α = q' α) :
    SubmoduleExpIdentityCondition w ω S n a q' B e := by
  obtain rfl : q = q' := funext hq
  exact h

open Classical in
theorem eqvGt_2 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {σ σ' : Type} [Fintype σ]
    [Fintype σ'] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hst : MeasurableConditionCardCondition ω S n a) {q' : σ' → ℕ}
    [∀ α, NeZero (q' α)] (eqv : σ ≃ σ') {B e : ℝ} (h : SubmoduleExpIdentityCondition w ω S n a (fun α => q' (eqv α)) B e) :
    SubmoduleExpIdentityCondition w ω S n (fun P i => a P (eqv.symm i.1, i.2)) q' B e := by
  intro X hX
  have hX' : IsUniformLocal fun o α => X (eqv α) o := by
    have := ExportDependsOnTheory.submoduleIndep hX (Equiv.piCongrLeft (fun α => expIdentity w.D (q' α)) eqv).symm
    convert this using 2
    funext α
    simp
  have h1 := (h (fun α => X (eqv α)) hX').reindexImpl hst (eqv.prodCongr (Equiv.refl (L ≃ₐ[ℚ] L)))
  have key : ∀ α₁ α₂ : σ', α₁ = α₂ → w.submoduleInProof_5 1 (X α₁) = w.submoduleInProof_5 1 (X α₂) := by
    rintro _ _ rfl
    rfl
  have h2 : eqvInProof_8 w (fun α => X (eqv α)) ∘ (eqv.prodCongr (Equiv.refl (L ≃ₐ[ℚ] L))).symm = eqvInProof_8 w X := by
    funext i o
    show i.2 • w.submoduleInProof_5 1 (X (eqv (eqv.symm i.1))) o = i.2 • w.submoduleInProof_5 1 (X i.1) o
    rw [key _ _ (eqv.apply_symm_apply i.1)]
  rw [h2] at h1
  exact h1

theorem elimGt_15 {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {ν : Type} [Fintype ν]
    {A : Nat.Primes → ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hA : MeasurableConditionCardCondition ω S n A)
    (hcard : 2 * (Fintype.card (ν × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) (θ : ℝ≥0) :
    MeasurableConditionCardCondition ω S n fun P (i : (ν ⊕ ν) × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α j μ => min (A P (α, i.2) j μ) θ) (fun α j μ => A P (α, i.2) j μ - θ) i.1 := by
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, hA.2.2⟩
  · rintro ⟨α | α, τ⟩
    exacts [((hA.1 P hP).1 (α, τ)).measurableConditionGtMin θ, ((hA.1 P hP).1 (α, τ)).subIdentity_16 θ]
  · rintro ⟨α | α, τ⟩ m μ
    · exact (NNReal.coe_le_coe.2 (min_le_left _ _)).trans ((hA.1 P hP).2 (α, τ) m μ)
    · exact (NNReal.coe_le_coe.2 tsub_le_self).trans ((hA.1 P hP).2 (α, τ) m μ)
  · have : (Fintype.card ((ν ⊕ ν) × (L ≃ₐ[ℚ] L)) : ℝ) = 2 * Fintype.card (ν × (L ≃ₐ[ℚ] L)) := by
      simp only [Fintype.card_prod, Fintype.card_sum]
      push_cast
      ring
    rw [this]
    exact hcard

def sumIdentity_11 (σ : Type) (r : ℕ) : (σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r)) ≃ σ × Fin (2 ^ (r + 1)) :=
  (Equiv.prodSumDistrib σ (Fin (2 ^ r)) (Fin (2 ^ r))).symm.trans
    (Equiv.prodCongr (Equiv.refl σ) (equivOfBijective_3 r))

theorem sumIdentityEqInl (σ : Type) (r : ℕ) (α : σ) (j : Fin (2 ^ r)) :
    sumIdentity_11 σ r (Sum.inl (α, j)) = (α, equivOfBijective_3 r (Sum.inl j)) := by
  simp [sumIdentity_11]

theorem sumIdentityEqInr (σ : Type) (r : ℕ) (α : σ) (j : Fin (2 ^ r)) :
    sumIdentity_11 σ r (Sum.inr (α, j)) = (α, equivOfBijective_3 r (Sum.inr j)) := by
  simp [sumIdentity_11]

end ArtinLSeries.GaloisConjugateShifts.PrimesIsGaloisTheory
