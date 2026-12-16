import P.LocalDegreesAtPrimes.LipschitzStepBounds.PostCarrier

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValuationSubringMvPolynomial
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms RadialMetricAction ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem

theorem hsSub_2 : ArithmeticCondition_191 := by
  intro c2 A k E ℓ s u j G hk hs hus h₀ hs'
  have := Fact.mk ℓ.2
  set T := (A.pl ℓ).T
  set V : Fin (j + 1) → A.M.Sub Unit := fun i =>
      (E.ringHomBound ((s : ℚ), 1)).step ((E.sumR : ℝ) - j - (i : ℕ) * k)
  set Z := T.subInProof ((G : ℝ) * padicValInt ℓ u)
      (A.realize ℓ ((E.ringHomBound ((s : ℚ), 1)).step ((E.sumR : ℝ) - j - G * k)))
  have e0 : rationalImage (PadicValIntPureTheory.ev 0 (j + 1)) (E.sections (j + 1)) = (E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - j) := by
    have q : atTopElim ((0 : ℤ), (1 : ℤ)) = ((0 : ℚ), 1) := by simp [atTopElim]
    have := IsCoprimePadicValIntTheory.evalDistinctEqStep E (p := ((0 : ℤ), (1 : ℤ))) (q ▸ h₀) j
    rw [q] at this
    simpa using this
  have hPadicValIntEqBy_2 : (padicValInt ℓ u : ℝ) ≤ padicValInt ℓ s := by
    have h := (padicValInt_dvd_iff (p := ℓ) (padicValInt ℓ u) s).1 ((padicValInt_dvd u).trans hus)
    exact_mod_cast h.resolve_left hs
  have term : ∀ i : Fin (j + 1), T.scale ((i : ℕ) * padicValInt ℓ s) (A.realize ℓ (V i)) ≤ Z := by
    intro i
    have hC := (A.isPure_and_localRank_eq_rank ℓ (V i)).1
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · refine le_trans ?_ le_sup_left
      have h1 : T.scale ((i : ℕ) * padicValInt ℓ s) (A.realize ℓ (V i)) ≤ A.realize ℓ (V i) := by
        have := subAddCancelSubNonnegLe (T := T) (mul_nonneg (Nat.cast_nonneg (i : ℕ))
            (Nat.cast_nonneg (padicValInt ℓ s))) hC.1
        rwa [sIdentity hC.1] at this
      refine h1.trans ((A.realize ℓ).mono (L2Filtration.anti _ ?_))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · refine le_trans ?_ le_sup_right
      refine ((monotoneInProof _ hC.1 hSSIdentityMem).2 hC.2.1).trans (subAddCancelSubNonnegLe ?_ hSSIdentityMem)
      have : (G : ℝ) ≤ (i : ℕ) := by exact_mod_cast hi
      have h0 : (0 : ℝ) ≤ padicValInt ℓ u := Nat.cast_nonneg _
      have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      nlinarith
  have key : (A.realize ℓ (E.sections (j + 1))).map (PadicValIntPureTheory.ev 0 (j + 1)) ≤ Z := by
    have split := IsCoprimePadicValIntTheory.adjugateEqOne (g := !![1, -s; 0, 1])
        (by simp [Matrix.det_fin_two]) (j + 1)
    refine (monoIdentity _ ((A.realize ℓ).mono (c2 A k E s j hk hs'))).trans ?_
    rw [grpOverIdentity_3 ℓ split, SubmoduleSystem.Sub.hIdentity, PadicValIntPureTheory.ev, matrixIdentity_38]
    have ev : (((!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * 0 +
        (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * 1,
        (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * 0 +
        (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * 1)) =
        (-s, 1) := by simp
    rw [ev, ← PadicValIntPureTheory.ev, grpOverEqUniv]
    refine PadicValIntPureTheory.univLeZ _ _ fun i => ?_
    rw [PadicValIntPureTheory.depIdentity_2, A.map_smul_eq_scale_padicValInt ℓ _ (A.isPure_and_localRank_eq_rank ℓ _).1.1 _ (pow_ne_zero _ (neg_ne_zero.2 hs)),
      PadicValIntPureTheory.padicValIntIdentity_2 ℓ, show padicValInt ℓ (-s) = padicValInt ℓ s by simp [padicValInt]]
    exact term i
  calc T.rel (A.realize ℓ ((E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - j))) Z
      ≤ T.rel (A.realize ℓ (rationalImage (PadicValIntPureTheory.ev 0 (j + 1)) (E.sections (j + 1))))
          ((A.realize ℓ (E.sections (j + 1))).map (PadicValIntPureTheory.ev 0 (j + 1))) +
        T.rel ((A.realize ℓ (E.sections (j + 1))).map (PadicValIntPureTheory.ev 0 (j + 1))) Z := by
        rw [e0]
        exact MeasuredSubmoduleSystem.relBound_2 _ _ _ _
    _ = A.localImageDefectENNReal ℓ (PadicValIntPureTheory.ev 0 (j + 1)) (E.sections (j + 1)) := by
        rw [T.rel_eq_zero_of_le key, add_zero]
        rfl

end Arithmetic.E.ValuationSubringMvPolynomial
