module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition3
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ENNRealLeSum

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private theorem existsMvPolynomial_24 {L : Type} [Field L] (hM : 0 < M)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F)
    (k : intermediateFieldInProof_4 hM ρ) :
    ∃ PQ : MvPolynomial (CharZeroDerivationRankGermData g M) L × MvPolynomial (CharZeroDerivationRankGermData g M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := by
  have hle : intermediateFieldInProof_4 hM ρ ≤ IntermediateField.adjoin L (Set.range ρ) := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨c, rfl⟩
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
  have hrange : Algebra.adjoin L (Set.range ρ) = ρ.range := by
    rw [← AlgHom.coe_range, Algebra.adjoin_eq]
  obtain ⟨r, hr, s, hs, hk⟩ := IntermediateField.mem_adjoin_iff_div.mp (hle k.2)
  rw [hrange] at hr hs
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hs
  by_cases hQ : ρ Q = 0
  · refine ⟨(0, 1), by simp, ?_⟩
    simp [hk, hQ]
  · exact ⟨(P, Q), hQ, hk⟩

private theorem equivIdentity_53 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => expInProof_2 M τ z c) P z =
      mvPolynomialEval_3 i τ (Equiv.refl _) (fun _ => 1) P z := by
  have h := eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => expInProof_2 M τ z c) P
  simp only [Pi.evalRingHom_apply] at h
  rw [coe_eval₂Hom, h]
  simp only [mvPolynomialEval_3, Equiv.refl_apply, one_mul]
  rfl

private theorem continuousGt_46 {L : Type} [Field L] (i : L →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    Continuous (mvPolynomialEval_3 i τ (Equiv.refl _) (fun _ => 1) P) := by
  have hθ : Continuous fun z : Fin g → ℂ =>
      fun c : CharZeroDerivationRankGermData g M => (1 : ℂ) * expInProof_2 M τ z ((Equiv.refl _) c) :=
    continuous_pi fun c => continuous_const.mul
      (ExistsPartitionApproximatesLinearTheory.differentiableGt hτ.2 c).continuous
  have h : mvPolynomialEval_3 i τ (Equiv.refl _) (fun _ => 1) P =
      fun z => eval (fun c => (1 : ℂ) * expInProof_2 M τ z ((Equiv.refl _) c)) (map i P) := by
    funext z
    exact eval₂_eq_eval_map _ _ _
  rw [h]
  exact (continuous_eval _).comp hθ

theorem hconeReduceDIte : NumberFieldMatrixCondition_36 := by
  intro g M hM L _ _ i τ F _ _ ρ hτ hcone k hk
  have hex := existsMvPolynomial_24 hM ρ k
  obtain ⟨hQ, hKIdentity⟩ := hex.choose_spec
  simp only [mvPolynomialInProof_34, hex, ↓reduceDIte] at hk
  set P := hex.choose.1
  set Q := hex.choose.2
  have hcont : Continuous fun z => mvPolynomialEval_3 i τ (Equiv.refl _) (fun _ => 1) P z *
      mvPolynomialEval_3 i τ (Equiv.refl _) (fun _ => 1) Q z :=
    (continuousGt_46 i hτ P).mul (continuousGt_46 i hτ Q)
  have hae : (fun z => mvPolynomialEval_3 i τ (Equiv.refl _) (fun _ => 1) P z *
      mvPolynomialEval_3 i τ (Equiv.refl _) (fun _ => 1) Q z) =ᵐ[volume] fun _ => (0 : ℂ) := by
    filter_upwards [hk] with z hz
    rcases div_eq_zero_iff.mp hz with h | h <;> simp [h]
  have hzeroImpl := (hcont.ae_eq_iff_eq volume continuous_const).mp hae
  have hmem : P * Q ∈ idealMvPolynomial_3 L i τ M := by
    rw [idealMvPolynomial_3, RingHom.mem_ker]
    funext z
    rw [map_mul, Pi.mul_apply, equivIdentity_53,
      equivIdentity_53]
    exact congrFun hzeroImpl z
  rw [RingHomKerCondition] at hcone
  rw [← hcone, RingHom.mem_ker, map_mul] at hmem
  have hP : ρ P = 0 := (mul_eq_zero.mp hmem).resolve_right hQ
  apply Subtype.ext
  rw [hKIdentity, hP, zero_div]
  rfl

end Arithmetic.AbelianHeights
