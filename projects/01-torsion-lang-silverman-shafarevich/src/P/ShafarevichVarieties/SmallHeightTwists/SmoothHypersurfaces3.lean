import P.ShafarevichVarieties.SmallHeightTwists.Szpiro
import P.ShafarevichVarieties.SmallHeightTwists.FinsuppAntidiagEvalEq
set_option autoImplicit false

open SmoothHypersurfaces.SpanBoundArithmeticActionCondition MvPolynomial in
theorem SmoothHypersurfaces.smoothHypersurfaces_29 : SmoothHypersurfaces.SmoothHypersurfacesCondition → SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3 → SmoothHypersurfaces.CharZeroValuationSubringCondition → SmoothHypersurfaces.NumberFieldMvPolynomialCondition_11 := by
  intro el constantCoeffEqAdd ilImpl n d r d2
  obtain ⟨e⟩ := el n d
  obtain ⟨c₁, h₁⟩ := aevalIdentity fun l => evalGt_4 (Fin n) (e.φ l)
  obtain ⟨c₂, h₂⟩ := aevalIdentity fun p : Fin e.s × Fin n × Fin n => evalGt_3 (e.G p.1 p.2.1 p.2.2)
  obtain ⟨c, c0, l₁, l₂⟩ : ∃ c, 1 ≤ c ∧ c₁ ≤ c ∧ c₂ ≤ c := ⟨c₁ + c₂ + 1, by omega, by omega, by omega⟩
  refine ⟨(n + 1) * c ^ (r + 1) + ((finsuppAntidiagUniv n d).card * d + 1) * c * (r + 1), fun L _ _ F H hr H1 hom smImpl sz => ?_⟩
  obtain ⟨b, b0Impl, b1Impl, b2Impl⟩ := den (by omega) hom fun α => (sz α).1
  obtain ⟨M, hM⟩ : ∃ M, M = H ^ ((finsuppAntidiagUniv n d).card * d + 1) := ⟨_, rfl⟩
  have M1Impl : 1 ≤ M := hM ▸ one_le_pow₀ H1
  have MBImpl : M ≤ c * M ^ c := by simpa using mono M1Impl c0 c0
  have B1Impl := M1Impl.trans MBImpl
  have hPowEqLeMulOfOneLeLeft : (c * M ^ c) ^ (r + 1) ≤ (n + 1) * (c * M ^ c) ^ (r + 1) := le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left n.cast_nonneg)
  have T := mono H1 (Nat.le_add_right ((n + 1) * c ^ (r + 1)) (((finsuppAntidiagUniv n d).card * d + 1) * c * (r + 1))) (Nat.le_add_left _ _)
  rw [pow_mul H, pow_mul H, ← hM, Nat.cast_mul, Nat.cast_succ n, Nat.cast_pow, mul_assoc, ← mul_pow] at T
  have u0 : (b : L) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 b0Impl.ne')
  have co : ∀ (ι : L →+* ℂ) α, ‖(map ι (C ((b : L) ^ d) * F)).coeff α‖ ≤ M := fun ι α => by
    rw [coeff_map, coeff_C_mul, map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast, hM, pow_succ, pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ b.cast_nonneg b1Impl d) ((sz α).2 ι) (norm_nonneg _) (by positivity)
  have subgroupZMod_6 : IsSmoothForm (C ((b : L) ^ d) * F) := fun k _ φ x a g => by
    have z := (_root_.map_ne_zero φ).2 u0
    simp only [pderiv_C_mul, eval₂_mul, eval₂_C, mul_eq_zero, z, false_or] at a g
    exact smImpl k φ x a g
  have it : ∀ α, IsIntegral ℤ ((C ((b : L) ^ d) * F).coeff α) := fun α => by rw [coeff_C_mul]; exact b2Impl α
  have hom' := hom.C_mul ((b : L) ^ d)
  refine ⟨b, ?_⟩
  generalize C ((b : L) ^ d) * F = F' at co subgroupZMod_6 it hom' ⊢
  obtain ⟨l, finsuppStrictBound⟩ := e.ne L F' (Nat.cast_ne_zero.2 (by omega)) hom' subgroupZMod_6
  have idealInProof_6 : ∀ ψ, IsIntegral ℤ (val F' ψ) := fun ψ =>
    show eval₂ (Int.castRingHom L) (fun α => F'.coeff α) ψ ∈ integralClosure ℤ L from eval₂_mem (fun _ _ => intCast_mem _ _) it
  have zModMatrix := fun ι : L →+* ℂ => ((constantCoeffEqAdd n L F').2.2.2.2.2.1 ℂ ι).2.2.2.1
  have wbImpl : ∀ ι : L →+* ℂ, ‖ι (val F' (e.φ l))‖ ≤ c * M ^ c := fun ι => by
    rw [← zModMatrix ι]
    exact (h₁ l).le l₁ _ 0 M M1Impl (co ι) (by simp)
  obtain ⟨D, D0Impl, ⟨z, existsEqNegOfNatSmul, hz⟩, hD⟩ := idealEqLog hr (idealInProof_6 _) finsuppStrictBound B1Impl wbImpl
  refine ⟨D, b0Impl, D0Impl, ?_, it, fun O x hXMemValuationSubring ⟨i, hi⟩ => ?_, fun ι => ⟨fun α => (co ι α).trans (MBImpl.trans ((le_self_pow₀ B1Impl r.succ_ne_zero).trans (hPowEqLeMulOfOneLeLeft.trans T))),
    evalLeUniv (fun j => (hom'.map ι).pderiv) (by omega) (by positivity) fun x i x1 xiImpl => ?_⟩⟩
  · obtain ⟨ι⟩ : Nonempty (L →+* ℂ) := inferInstance
    refine (hD ι).trans (le_trans ?_ (hPowEqLeMulOfOneLeLeft.trans T))
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (wbImpl ι) (by positivity)
  · have io : ∀ y : L, IsIntegral ℤ y → y ∈ O := fun y h => (ilImpl.1 L 1 y one_pos).2 ⟨0, by rwa [pow_zero, one_mul]⟩ O (by rw [Nat.cast_one, map_one])
    have q := congrArg (fun P => O.valuation (eval x P)) (e.cert L F' hom' l i)
    simp only [map_mul, map_pow, eval_C, eval_X, hi, one_pow, mul_one, map_sum] at q
    by_contra g
    have s := O.valuation.map_sum_lt (s := Finset.univ) (f := fun j => eval x (map (val F') (e.G l i j)) * eval x (pderiv j F'))
      ((_root_.map_ne_zero O.valuation).2 (Nat.cast_ne_zero.2 D0Impl.ne' : (D : L) ≠ 0)) fun j _ => by
        rw [map_mul]
        exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (eval_mem (fun a _ => by rw [coeff_map]; exact io _ (idealInProof_6 _)) hXMemValuationSubring))).trans_lt
          (not_le.1 fun a => g ⟨j, a⟩)
    rw [← q, hz, map_mul] at s
    exact s.not_ge (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (io z existsEqNegOfNatSmul)))
  · have q := congrArg (eval x) (e.cert ℂ (map ι F') (hom'.map ι) l i)
    simp only [map_mul, map_pow, eval_C, eval_X, xiImpl, one_pow, mul_one, map_sum, zModMatrix] at q
    have s : ‖ι (val F' (e.φ l))‖ ≤ ∑ _j : Fin n, c * M ^ c * ‖fun j => eval x (pderiv j (map ι F'))‖ := by
      rw [q]
      refine norm_sum_le_of_le _ fun j _ => (norm_mul_le _ _).trans (mul_le_mul ((h₂ (l, i, j)).le l₂ _ x M M1Impl (co ι) x1) ?_ (norm_nonneg _) (by positivity))
      exact norm_le_pi_norm (fun j => eval x (pderiv j (map ι F'))) j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
    refine le_trans ?_ (mul_le_mul_of_nonneg_right T (norm_nonneg _))
    refine (((Nat.one_le_cast (α := ℝ)).2 D0Impl).trans (hD ι)).trans ((mul_le_mul_of_nonneg_right s (by positivity)).trans ?_)
    have t0 := mul_nonneg (pow_nonneg (zero_le_one.trans B1Impl) (r + 1)) (norm_nonneg fun j => eval x (pderiv j (map ι F')))
    generalize (c : ℝ) * M ^ c = B at t0 ⊢
    rw [pow_succ] at t0 ⊢
    linarith
