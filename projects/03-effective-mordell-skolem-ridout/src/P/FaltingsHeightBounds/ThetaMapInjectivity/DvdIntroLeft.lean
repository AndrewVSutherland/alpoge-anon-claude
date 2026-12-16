module
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition8

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private theorem mvPolynomialIff_5 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    P ∈ idealMvPolynomial_3 L i τ M ↔
      ∀ z, eval (fun c => expInProof_2 M τ z c) (P.map i) = 0 := by
  rw [idealMvPolynomial_3, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => expInProof_2 M τ z c) P
  rw [MvPolynomial.coe_eval₂Hom, Pi.zero_apply, MvPolynomial.eval_map]
  exact Eq.congr_left h

private theorem cIdentity_31 (hM : 0 < M) (c : CharZeroDerivationRankGermData g M) :
    modLt hM 1 c = c := by
  refine Prod.ext rfl (funext fun j => Fin.ext ?_)
  simp [modLt, Nat.mod_eq_of_lt (c.2 j).isLt]

private theorem oneIdentity_194 (c : CharZeroDerivationRankGermData g M) : expInProof_14 M 1 c = 1 := by
  simp [expInProof_14, Nat.div_eq_of_lt (c.2 _).isLt]

private theorem powNeZeroNeEq (hM : 0 < M) {L : Type} [Field L] (i : L →+* ℂ)
    (hζ : ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) (φ : ℂ ≃+* ℂ) (hφ : ∀ a, φ (i a) = i a) :
    φ (expInProof_17 M 1) = expInProof_17 M 1 := by
  obtain ⟨ζ, hζ⟩ := hζ
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero _ hM.ne'
  have hi : IsPrimitiveRoot (i ζ) (M ^ 2) := hζ.map_of_injective i.injective
  have he : IsPrimitiveRoot (expInProof_17 M 1) (M ^ 2) := by
    have := Complex.isPrimitiveRoot_exp (M ^ 2) hM2
    simpa [expInProof_17, mul_div_assoc] using this
  have : NeZero (M ^ 2) := ⟨hM2⟩
  obtain ⟨j, -, hj⟩ := hi.eq_pow_of_pow_eq_one he.pow_eq_one
  rw [← hj, ← map_pow, hφ]

variable (M) in
private theorem infinitePlaceRingHom (hM : 0 < M)
    (hNZ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → expInProof M τ ≠ 0)
    (hC : CoprimeExpCondition g M hM) (hS : MatrixSiegelCondition_120 g M)
    (hR : ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
      SymplecticGroupSiegelCondition M γ → SiegelImpl τ →
        idealMvPolynomial_3 ℂ (RingHom.id ℂ) (matrixInProof_64 γ τ) M = idealMvPolynomial_3 ℂ (RingHom.id ℂ) τ M)
    (hD : NumberFieldIdealCondition_23) : MatrixSiegelCondition_46 g M := by
  intro τ hτ L _ _ i y hy hζ
  obtain ⟨infinitePlaceInProof, hInfinitePlaceNonneg⟩ := hy
  have matrixCondition_91 : ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) →
      ∀ P ∈ idealMvPolynomial_3 ℂ (RingHom.id ℂ) τ M,
        P.map (φ : ℂ →+* ℂ) ∈ idealMvPolynomial_3 ℂ (RingHom.id ℂ) τ M := by
    intro φ hφ P hP
    obtain ⟨τ', κ, hτ', hθ, hrel⟩ := hC φ 1 (Nat.coprime_one_left M)
      (by simpa using powNeZeroNeEq hM i hζ φ hφ) (Equiv.refl _)
      (fun c => (cIdentity_31 hM c).symm) τ hτ
    simp only [oneIdentity_194, one_mul, Equiv.refl_apply] at hθ hrel
    have hIcoMembership : expInProof M τ' = (κ * φ infinitePlaceInProof) • (i ∘ y) := by
      funext c
      have := congrFun hθ c
      rw [hInfinitePlaceNonneg] at this
      simpa [hφ, mul_assoc] using this
    have hInfinitePlaceDistinct : infinitePlaceInProof ≠ 0 := by
      rintro rfl
      exact hNZ τ hτ (by simpa using hInfinitePlaceNonneg)
    have hprop : expInProof M τ' = (κ * φ infinitePlaceInProof / infinitePlaceInProof) • expInProof M τ := by
      rw [hIcoMembership, hInfinitePlaceNonneg, smul_smul, div_mul_cancel₀ _ hInfinitePlaceDistinct]
    have hNeInProof : κ * φ infinitePlaceInProof / infinitePlaceInProof ≠ 0 := by
      intro h0
      exact hNZ τ' hτ' (by rw [hprop, h0, zero_smul])
    obtain ⟨γ, hγ, rfl⟩ := hS τ τ' hτ hτ' ⟨_, hNeInProof, hprop⟩
    rw [← hR γ τ hγ hτ, mvPolynomialIff_5, MvPolynomial.map_id]
    rw [mvPolynomialIff_5, MvPolynomial.map_id] at hP
    exact (hrel P).mp hP
  have hcomap : Ideal.comap (MvPolynomial.map i) (idealMvPolynomial_3 ℂ (RingHom.id ℂ) τ M) =
      idealMvPolynomial_3 L i τ M := by
    ext P
    rw [Ideal.mem_comap, mvPolynomialIff_5, mvPolynomialIff_5, MvPolynomial.map_id]
  rw [← hcomap]
  exact hD L i _ _ matrixCondition_91

theorem dvdInProof_2 : ArithmeticAbelianHeightsCondition_335 := by
  intro hNZ hC hS hR hD g
  obtain ⟨M₁, hM₁, h₁⟩ := hC g
  obtain ⟨M₂, hM₂, h₂⟩ := hS g
  obtain ⟨M₃, hComputable, h₃⟩ := hR g
  obtain ⟨M₄, hComputable_2, h₄⟩ := hNZ g
  refine ⟨M₁ * M₂ * M₃ * M₄, by positivity, fun M hM hdvd => ?_⟩
  have d₁ : M₁ ∣ M :=
    (Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans hdvd))
  have d₂ : M₂ ∣ M :=
    (Dvd.intro_left _ rfl).trans ((Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans hdvd))
  have d₃ : M₃ ∣ M := (Dvd.intro_left _ rfl).trans ((Dvd.intro _ rfl).trans hdvd)
  have rationalInProof_4 : M₄ ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  exact infinitePlaceRingHom M hM (h₄ M hM rationalInProof_4) (h₁ M hM d₁) (h₂ M hM d₂)
    (fun γ τ hγ hτ => h₃ M hM d₃ γ τ hγ hτ) hD

end Arithmetic.AbelianHeights
