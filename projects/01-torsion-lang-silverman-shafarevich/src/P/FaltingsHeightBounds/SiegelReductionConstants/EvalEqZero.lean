import P.FaltingsHeightBounds.ThetaMapInjectivity.LtOfLeOfLtMulLeMulLeft

noncomputable section

namespace Arithmetic.AbelianHeights.HomBindEvenIffTwoDvdTheory

open Complex Matrix ThetaCharacteristics.K ExplicitAbelianVarieties MvPolynomial

theorem evalEqZero_71 (g N k : ℕ) (hN : 0 < N) (hN2 : 2 ∣ N) (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (CharZeroDerivationRankGermData g N) ℂ) (hτ : SiegelImpl τ) (hG : G.IsHomogeneous k)
    (hvan : ∀ p q, eval (expInProof_9 N τ (elimCexp τ (N * k.factorial) p q)) G = 0) (z : Fin g → ℂ) :
    eval (expInProof_9 N τ z) G = 0 := by
  have h : subringMvPolynomial τ := hτ
  by_contra hz
  set G' : MvPolynomial (CharZeroDerivationRankGermData g N) ℂ :=
    bind₁ (fun c => C (ex (arithmeticAbelianHeights_95 N c ⬝ᵥ arithmeticAbelianHeights_44 N c)) * X c) G with bindInProof_10
  have hG' : G'.IsHomogeneous k := by
    simpa using hG.aeval (fun c => C (ex (arithmeticAbelianHeights_95 N c ⬝ᵥ arithmeticAbelianHeights_44 N c)) * X c)
      (fun c => (isHomogeneous_X ℂ c).C_mul _)
  have ev : ∀ a : V (Fin g), eval (valuationIdentity_4 N τ a) G' =
      ex (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity τ a) ^ k * eval (expInProof_9 N τ (mapsToIdentity τ a)) G := by
    intro a
    rw [← mvPolynomialIdentity_5 hG, bindInProof_10]
    change eval₂Hom (RingHom.id ℂ) (valuationIdentity_4 N τ a) (bind₁ _ G) = _
    rw [eval₂Hom_bind₁]
    change eval (fun c => eval (valuationIdentity_4 N τ a)
      (C (ex (arithmeticAbelianHeights_95 N c ⬝ᵥ arithmeticAbelianHeights_44 N c)) * X c)) G = _
    refine congrArg (fun x => eval x G) ?_
    funext c
    simp only [eval_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, expInProof_9, belowEqIsLeft h,
      ← mul_assoc, ← addEqMul_2]
    congr 2
    ring
  obtain ⟨a0, rfl⟩ := zIdentity_30 h z
  set H : MvPolynomial (Fin 1 × toLexInProof (Fin g) N) ℂ := rename (fun c : CharZeroDerivationRankGermData g N => ((0 : Fin 1), c)) G'
    with hPInProof_3
  have hw : H.IsWeightedHomogeneous (fun v : Fin 1 × toLexInProof (Fin g) N => (Pi.single v.1 1 : Fin 1 → ℕ)) fun _ => k := by
    intro d hd
    have hH : H.IsHomogeneous k := hG'.rename_isHomogeneous
    have := hH hd
    funext j
    simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at this
    rw [← this, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Pi.smul_apply, Subsingleton.elim v.1 j, Pi.single_eq_same, smul_eq_mul, mul_one]
  obtain ⟨l, hl⟩ := keyEval g N (N * k.factorial) k 1 τ {H} h (even_iff_two_dvd.2 hN2)
    (Nat.mul_pos hN (Nat.factorial_pos k)).ne' dvd_rfl
    (by rw [Finset.sum_singleton]; exact (totalDegree_rename_le _ _).trans hG'.totalDegree_le)
    (by
      intro H' hHImpl
      rw [Finset.mem_singleton] at hHImpl
      subst hHImpl
      refine ⟨⟨fun _ => k, hw⟩, fun _ => a0, ?_⟩
      rw [hPInProof_3, eval_rename]
      change eval (valuationIdentity_4 N τ a0) G' ≠ 0
      rw [ev]
      exact mul_ne_zero (pow_ne_zero _ (valueNeZero_7 _)) hz)
  have hAlgebraMapNeZero := hl H (Finset.mem_singleton_self _)
  rw [hPInProof_3, eval_rename] at hAlgebraMapNeZero
  change eval (valuationIdentity_4 N τ (nNeValuation (N * k.factorial) (l 0))) G' ≠ 0 at hAlgebraMapNeZero
  rw [ev, elimCexpIdentity_4, hvan, mul_zero] at hAlgebraMapNeZero
  exact hAlgebraMapNeZero rfl

end Arithmetic.AbelianHeights.HomBindEvenIffTwoDvdTheory

