import P.EffectiveAbelianVarieties.RiemannForms.ComputableMatrixConditionCondition
import P.EffectiveAbelianVarieties.RiemannForms.FactorOdd
import P.EffectiveAbelianVarieties.RiemannForms.EvalIdentityFixCut

namespace ExplicitAbelianVarieties

open Matrix NumberField Module BotLtDvdMulTheory AlgebraicNumberSetting ThetaConstants ThetaConstants.repEqZero subgroupInProof_3

variable {M β : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem bGt_2 (h : ComputableCondition_2 M C) (level : ∀ g, factorialInProof_6 g ∣ M g) (b : ℕ) :
    ComputableMatrixCondition_2 fun _ => b := computableGtMatrix_3 h level b

theorem computableBound_2 {f : ℕ × ℕ → ℕ} {k : ℕ → ℕ} (hf : Computable f) (hk : Computable k) :
    ∃ m : ℕ → ℕ, Computable m ∧ ∀ n, ∀ g ≤ k n, f (n, g) ≤ m n :=
  ⟨fun n => ((List.range (k n + 1)).map fun g => f (n, g)).sum, by fun_prop, fun n _ => rangeBound_3 fun g => f (n, g)⟩

theorem levelComputable (h : IsWeightedHomogeneousLogHeightTheory.ComputableCondition) : ComputableMatrixCondition_2 id := by
  obtain ⟨M, C, hM, hC, h, level⟩ := computableDivisibility h
  obtain ⟨S, hS, s⟩ := existsIsIntegralFunctionField
  have hComputableEqFunProp : Computable fun n => 32 * n := by fun_prop
  obtain ⟨m, cm, hm⟩ := computableBound_2 (hM.comp .snd) hComputableEqFunProp
  have addBound_2 := computableTowerConst
  have cp : Computable factorialInProof_21 := by
    unfold factorialInProof_21
    fun_prop
  obtain ⟨D, continuousGtFderiv, hD⟩ : ∃ D : ℕ → ℕ, Computable D ∧ ∀ n, factorialInProof_4 (factorialInProof_21 n + m n) = D n :=
    ⟨_, Computable.comp (f := factorialInProof_4) (by unfold factorialInProof_4; fun_prop) (AlgebraicNumberSetting.affineHeightIdeal.add cp cm), fun _ => rfl⟩
  obtain ⟨c, cc, hc⟩ := computableBound_2 (f := fun x => ((List.range (D x.1 + 1)).map (C x.2)).sum)
    (AlgebraicNumberSetting.affineHeightIdeal.computableGtSum (AlgebraicNumberSetting.affineHeightIdeal.map (by fun_prop) (hC.comp (Computable.snd.comp .fst) .snd))) hComputableEqFunProp
  replace hc (n g) (l : g ≤ 32 * n) (d) (l' : d ≤ D n) : C g d ≤ c n := (rangeBound_3 _ l').trans (hc n g l)
  obtain ⟨e, ce, he⟩ := computableBound_2
    (f := fun x => M x.2 ^ x.2 * M x.2 ^ x.2 * (M x.2 ^ x.2 * M x.2 ^ x.2)) (by fun_prop) hComputableEqFunProp
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((flatMapComputableGt ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, AlgebraicNumberSetting.affineHeightIdeal.computableGtSum (AlgebraicNumberSetting.affineHeightIdeal.map computableGtPow_2 (AlgebraicNumberSetting.affineHeightIdeal.computableGt_3 .snd)), fun _ => rfl⟩
  obtain ⟨Y, hY, y⟩ : ∃ Y : ℕ → ℕ, Computable Y ∧ ∀ n, Y n =
      towerConstImpl (D n) * (towerConstFactorial_2 n n * (towerConstFactorial_2 n n).factorial + towerConstFactorial_2 n n + 1) := by
    obtain ⟨P, countablePolynomial, p⟩ : ∃ P : ℕ → ℕ, Computable P ∧ ∀ n, towerConstFactorial_2 n n = P n := by
      unfold towerConstFactorial_2
      generalize towerConstImpl = τ, factorialInProof_21 = d at addBound_2 cp ⊢
      exact ⟨fun n => d n + n + 3 ^ (τ (d n) * (n * n.factorial + n + 1)), by fun_prop, fun _ => rfl⟩
    simp only [p]
    generalize towerConstImpl = τ at addBound_2 ⊢
    exact ⟨fun n => τ (D n) * (P n * (P n).factorial + P n + 1), by fun_prop, fun _ => rfl⟩
  refine ⟨fun n => S ((W (3 ^ (c n * (1 + Y n) + D n)) + 1) ^ e n + 16 * n) + 3 ^ (c n * (1 + Y n) + D n),
    by fun_prop, fun n K _ A σ U t u hb (hA : _ ≤ n) hK good x => ?_⟩
  specialize hm n
  specialize hD n
  specialize hc n
  specialize he n
  specialize y n
  beta_reduce
  generalize m n = m, D n = D, c n = c, e n = e, Y n = Y at hm hD hc he y ⊢
  have g₁ : 8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A ≤ 32 * n := by omega
  have g₄ : 8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A * 4 ≤ 32 * n := by omega
  obtain ⟨Ω, factor, own, k⟩ := matrixNumberField n n K A σ U t u hb hA hK good x
  obtain ⟨j, mapsToIdentity, pr⟩ := existsMatrixOfReal factor.1
  refine ⟨Ω, j, factor, ?_, mapsToIdentity, ?_⟩
  · obtain ⟨M₀, h8Impl, θ⟩ := h (8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A)
    obtain ⟨L, _, z, rfl, deg, metricStrictBound⟩ := own _ (factorialInProof_21 n + m) M₀ h8Impl
      (le_add_right (le_add_left (by omega))) (le_add_left (hm _ g₁))
    rw [hD] at deg metricStrictBound
    have le : n ≤ towerConstFactorial_2 n n := le_add_right le_add_self
    exact (z.ltPowSelf M₀ h8Impl (le_add_left deg) (θ.heightLeFinrank_3 z (hc _ g₁ _ deg)
      (metricStrictBound.trans (Nat.cast_le.2 (by rw [y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, h8Impl, θ⟩ := h (8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (finrankIdentity_13 (b := factorialInProof_21 n + m) M₀ h8Impl le_self_add
    (le_add_left (hm _ g₄)))
  refine (s _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr (mapsToIdentity.existsSubalgebraAlgebraicIndependent.formDet
    (H := 3 ^ (c * (1 + Y) + D)) M₀ h8Impl (level _) (le_add_right ?_) fun V ⟨hV, N, hN, weierstrassPIdentity⟩ => ?_)).mono le_self_add
  · rw [sumInProof_5, ← w]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (he _ g₄))
  obtain ⟨L, _, z, rfl, deg, metricStrictBound⟩ := p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [weierstrassPIdentity, ← iffAddSubgroupMatrix, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg metricStrictBound
  rw [← y] at metricStrictBound
  exact ⟨L, ‹_›, z, rfl, (le_add_left deg).trans (Nat.lt_pow_self (by decide)).le,
    mulHeightLePow (θ.heightLeFinrank_3 z (hc _ g₄ _ deg) metricStrictBound)⟩

theorem computableFactorial_29 (hβ : Computable β) (f : ComputableAddSubgroupCondition_2) (q : ComputableNumberFieldCondition_8) (s : ComputableMatrixCondition_2 β) :
    ComputableFactorialCondition_3 β := by
  obtain ⟨F, hF, f⟩ := f
  obtain ⟨Q, hQ, q⟩ := q
  obtain ⟨S, hS, s⟩ := s
  have := computableInProof_2
  have hH : Computable fun x : ℕ × ℕ => Q (factorialTowerConst (β x.1 + 8 + x.2.factorial) + S x.1 +
      (9 * β x.1 + (F (S x.1 + 16 * β x.1 + x.2)).factorial)) := by
    generalize factorialTowerConst = p at this ⊢
    fun_prop
  refine ⟨fun n k => Q (factorialTowerConst (β n + 8 + k.factorial) + S n + (9 * β n + (F (S n + 16 * β n + k)).factorial)),
    hH, fun n k K _ A σ U t u hb hA hK good x Ω ⟨mvPowerSeriesPderiv, N, hN, ker, exp⟩ => ?_⟩
  obtain ⟨W, j, factor, low, mapsToIdentity, span⟩ := s n K A σ U t u hb hA hK good x
  have inside := f _ _ (S n + 16 * β n + k) _ W j Ω (by omega) factor mapsToIdentity (span.mono (by omega))
    ⟨mvPowerSeriesPderiv, N, hN, ker, fun v hvImpl => by
      obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left k (S n + 16 * β n))
      rw [ha, mul_nsmul]
      exact nsmul_mem (exp v hvImpl) a⟩
  have k₀ := k.factorial_ne_zero
  obtain ⟨T, out, -⟩ := unionEqNumberField K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := inlInrDet (A := comapIffValuation A) (g := GaloisIsCommMonObjOfIsProperOfTheory.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ mvPowerSeriesPderiv hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := liftNumberField (n := β n + 8 + k.factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.detNeAlgebraMap k₀ r)
    (by omega) k₀ le_add_self fun _ => B.natDegreeEqQ k₀ r
  exact eq ▸ q _ _ _ _ L z W (le_add_left (by omega)) (Nat.factorial_ne_zero _)
    (le_add_right (le_add_right (le_add_right deg))) factor.1 (low.mono (le_add_right le_add_self)) (eq.symm ▸ inside)

end ExplicitAbelianVarieties
