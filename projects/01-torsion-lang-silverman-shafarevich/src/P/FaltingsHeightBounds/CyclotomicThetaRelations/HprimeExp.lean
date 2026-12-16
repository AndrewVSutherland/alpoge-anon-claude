module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private lemma ringHomIffEval (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ) :
    P ∈ idealMvPolynomial_7 ℂ (RingHom.id ℂ) τ M σ ε ↔
      ∀ z, eval (fun c => ε c * expInProof_2 M τ z (σ c)) P = 0 := by
  rw [idealMvPolynomial_7, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) = RingHom.id ℂ :=
    RingHom.ext fun _ => rfl
  have h := RingHom.congr_fun (comp_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ))
    (fun c z => ε c * expInProof_2 M τ z (σ c)) (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)) P
  rw [hc] at h
  have h' : (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ))
      (fun c z => ε c * expInProof_2 M τ z (σ c)) P) z =
        eval (fun c => ε c * expInProof_2 M τ z (σ c)) P := h
  rw [Pi.zero_apply, h']

private lemma ringHomIffEval_2 (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ) :
    P ∈ idealMvPolynomial_7 ℂ (RingHom.id ℂ) τ M (Equiv.refl _) (fun _ => 1) ↔
      ∀ z, eval (fun c => expInProof_2 M τ z c) P = 0 := by
  rw [ringHomIffEval]
  simp only [one_mul, Equiv.refl_apply]

private lemma evalIdentity_488 (φ : ℂ →+* ℂ) (x : CharZeroDerivationRankGermData g M → ℂ)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ) :
    φ (eval x P) = eval (fun c => φ (x c)) (P.map φ) := by
  rw [eval_map, eval, coe_eval₂Hom, eval₂_comp_left]
  rfl

theorem hprimeExp : ArithmeticAbelianHeightsCondition_101 := by
  intro hhom hprime hdescInProof_5 hpeq hprimeInProof_5 g M hM hg hM2 hMDivisibility_3 hSLeUniv φ k hk hφ σ hσ τ hτ
  obtain ⟨τ', κ, hτ', mvPolynomialInProof_1019, hptImpl⟩ := hSLeUniv φ k hk hφ σ hσ τ hτ
  set ε : CharZeroDerivationRankGermData g M → ℂ := expInProof_14 M k
  have hMvPolynomial_25 : ∀ P : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ,
      (∀ z, eval (fun c => ε c * expInProof_2 M τ' z (σ c)) (P.map (φ : ℂ →+* ℂ)) = 0) →
        ∀ z, eval (fun c => expInProof_2 M τ z c) P = 0 := by
    intro P hP z
    obtain ⟨r, z', hDistLeE⟩ := hptImpl z
    have h0 := hhom g M τ' σ ε hg hM hτ' (P.map (φ : ℂ →+* ℂ)) hP r z'
    rw [← hDistLeE] at h0
    have h1 : (φ : ℂ →+* ℂ) (eval (fun c => expInProof_2 M τ z c) P) = 0 := by
      rw [evalIdentity_488]
      exact h0
    exact (map_eq_zero_iff (φ : ℂ →+* ℂ) φ.injective).1 h1
  refine ⟨τ', κ, hτ', mvPolynomialInProof_1019, fun P => ⟨?_, hMvPolynomial_25 P⟩⟩
  set I := idealMvPolynomial_7 ℂ (RingHom.id ℂ) τ M (Equiv.refl _) (fun _ => 1) with hI
  set J := idealMvPolynomial_7 ℂ (RingHom.id ℂ) τ' M σ ε
  have hJI : J ≤ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I := by
    intro Q hQ
    have hHomogeneousRestrictScalars : (Q.map (φ.symm : ℂ →+* ℂ)).map (φ : ℂ →+* ℂ) = Q := by
      rw [MvPolynomial.map_map]
      have : (φ : ℂ →+* ℂ).comp (φ.symm : ℂ →+* ℂ) = RingHom.id ℂ :=
        RingHom.ext fun a => φ.apply_symm_apply a
      rw [this, MvPolynomial.map_id]
    have hmem : Q.map (φ.symm : ℂ →+* ℂ) ∈ I := by
      rw [hI, ringHomIffEval_2]
      apply hMvPolynomial_25
      rw [hHomogeneousRestrictScalars]
      exact (ringHomIffEval τ' σ ε Q).1 hQ
    rw [← hHomogeneousRestrictScalars]
    exact Ideal.mem_map_of_mem _ hmem
  have hIp : I.IsPrime := hprime g M τ (Equiv.refl _) (fun _ => 1) hτ
  have hJpImpl : J.IsPrime := hprime g M τ' σ ε hτ'
  have hIdealEqBy_27 : (Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I).IsPrime := by
    have := Ideal.map_isPrime_of_equiv (MvPolynomial.mapEquiv (CharZeroDerivationRankGermData g M) φ) (I := I)
    exact this
  have hind := hprimeInProof_5 (CharZeroDerivationRankGermData g M) φ I (g + 1)
    (hdescInProof_5 g M τ (Equiv.refl _) (fun _ => 1) hg hM2 hMDivisibility_3 hτ (fun _ => one_ne_zero)).1
  have hnot := (hdescInProof_5 g M τ' σ ε hg hM2 hMDivisibility_3 hτ' (fun c => Complex.exp_ne_zero _)).2
  have heq : J = Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I :=
    hpeq (CharZeroDerivationRankGermData g M) J _ (g + 1) hJpImpl hIdealEqBy_27 hJI hind hnot
  intro hP
  have qParamInProof_5 : P ∈ I := by
    rw [hI, ringHomIffEval_2]
    exact hP
  have hPJ : P.map (φ : ℂ →+* ℂ) ∈ J := by
    rw [heq]
    exact Ideal.mem_map_of_mem _ qParamInProof_5
  exact (ringHomIffEval τ' σ ε _).1 hPJ

end Arithmetic.AbelianHeights
