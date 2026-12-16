module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition3

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

private lemma mvPolynomialIdentity_7 {A B σ : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (f : σ → A)
    (p : MvPolynomial σ ℤ) : φ (aeval f p) = aeval (φ ∘ f) p := by
  simp only [aeval_def, hom_eval₂]
  congr 1
  exact Subsingleton.elim _ _

private lemma aevalIdentity_325 {A σ : Type*} [CommRing A] (w : σ → ℕ) (f : σ → A) (t : A)
    {m : ℕ} (p : MvPolynomial σ ℤ) (hp : p.IsWeightedHomogeneous w m) :
    aeval (fun v => t ^ w v * f v) p = t ^ m * aeval f p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hp (mem_support_iff.mp hd)
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum]
  rw [← hw, Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul, mul_comm (w _)]
  ring

private lemma aevalIdentity_852 {A ι κ : Type*} [CommRing A] {n G : ℕ}
    (d : Fin n → MvPolynomial (ι ⊕ κ) ℤ)
    (hd : ∀ j, (d j).IsWeightedHomogeneous (Sum.elim (fun _ => 0) (fun _ => 1)) ((j + 1) * G))
    (u : ι → A) (v : κ → A) (t V : A) :
    (V * t ^ G) ^ n + ∑ j : Fin n, aeval (Sum.elim u fun c => v c * t) (d j) *
        (V * t ^ G) ^ (n - 1 - (j : ℕ)) =
      t ^ (G * n) * (V ^ n + ∑ j : Fin n, aeval (Sum.elim u v) (d j) * V ^ (n - 1 - (j : ℕ))) := by
  have hsub : (Sum.elim u fun c => v c * t) = fun s =>
      t ^ (Sum.elim (fun _ => 0) (fun _ => 1) s : ℕ) * Sum.elim u v s := by
    funext s
    cases s <;> simp [mul_comm]
  rw [hsub, mul_add, Finset.mul_sum]
  congr 1
  · rw [mul_pow, ← pow_mul, mul_comm]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [aevalIdentity_325 _ _ _ _ (hd j), mul_pow, ← pow_mul]
    have hj : (j + 1 : ℕ) + (n - 1 - j) = n := by omega
    have : G * n = (j + 1) * G + G * (n - 1 - j) := by
      conv_lhs => rw [← hj]
      ring
    rw [this, pow_add]
    ring

private lemma isIntegralInProof_111 {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {n : ℕ} (c : Fin n → R) (w : A)
    (h : w ^ n + ∑ j : Fin n, algebraMap R A (c j) * w ^ (n - 1 - (j : ℕ)) = 0) :
    IsIntegral R w := by
  classical
  refine ⟨Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (n - 1 - (j : ℕ)),
    ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rcases n with _ | n
    · simp
    · refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun j _ => ?_
      refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
      exact_mod_cast (by omega : n + 1 - 1 - (j : ℕ) < n + 1)
  · simpa [Polynomial.eval₂_finsetSum] using h

theorem hbaseHform : ArithmeticAbelianHeightsCondition_149 := by
  intro hq hexpImpl hLogBound_36 hbase hinj hFilterGtMvPolynomial hrw hχ g M hM N₁ h4 hU τ hτ L _ _ i y κ hκ _ F _ _ ρ hρ m₀
    helimInProof L' _ _ _ K' _ _ _ _ _ _ b a β hyb hx0 hform hdu
  classical
  have hθ : ∀ c, expInProof M τ c = κ * i (y c) := fun c => by
    simpa using congrFun hκ c
  have hValueNonneg_22 : κ ≠ 0 := by
    rintro rfl
    obtain ⟨T, hT, hNeInProof⟩ := hχ g M hM h4 τ hτ
    obtain ⟨c, hcTImpl, -⟩ := hT.2.surjOn (show ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} by simp)
    apply hNeInProof
    simp only [mvPolynomialInProof_24, map_prod, eval_X, expInProof_4]
    exact Finset.prod_eq_zero (Finset.mem_coe.mp hcTImpl) (by simp [hθ])
  have hb0Impl : expInProof M τ b ≠ 0 := by
    rw [hθ]
    exact mul_ne_zero hValueNonneg_22 ((map_ne_zero i).mpr hyb)
  have key : ∀ e : Fin (g + 1) → CharZeroDerivationRankGermData g M, ∃ V : intermediateFieldInProof_4 hM ρ,
      exteriorPowerMulti L (fun j => expInProof_10 hM ρ (e j)) =
        (V * algebraMap L (intermediateFieldInProof_4 hM ρ) (y b ^ 2)) • m₀.algebraMapCoeff L _ ∧
      ∃ (n : ℕ) (d : Fin n → MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℤ),
        (∀ j, (d j).IsWeightedHomogeneous (Sum.elim (fun _ => 0) (fun _ => 1))
          ((j + 1) * (g + 1))) ∧
        ((N₁ : intermediateFieldInProof_4 hM ρ) * V) ^ n + ∑ j : Fin n,
          aeval (Sum.elim (fun c => algebraMap L (intermediateFieldInProof_4 hM ρ) (y c / y b))
            (expInProof_10 hM ρ)) (d j) * ((N₁ : intermediateFieldInProof_4 hM ρ) * V) ^ (n - 1 - (j : ℕ))
          = 0 := by
    intro e
    obtain ⟨c, hc⟩ := hLogBound_36 g L (intermediateFieldInProof_4 hM ρ) m₀
      (exteriorPowerMulti L fun j => expInProof_10 hM ρ (e j))
    have hA : algebraMap L (intermediateFieldInProof_4 hM ρ) (y b ^ 2) ≠ 0 :=
      (map_ne_zero _).mpr (pow_ne_zero 2 hyb)
    obtain ⟨V, hcVImpl⟩ : ∃ V, V * algebraMap L (intermediateFieldInProof_4 hM ρ) (y b ^ 2) = c :=
      ⟨c / algebraMap L (intermediateFieldInProof_4 hM ρ) (y b ^ 2), div_mul_cancel₀ c hA⟩
    refine ⟨V, by rw [hcVImpl]; exact hc, ?_⟩
    obtain ⟨n, d, hd, hidImpl⟩ := hU (fun s => Option.elim s (e 0) fun j => e j.succ) b
    refine ⟨n, d, hd, ?_⟩
    have hRealEqTrue := hrw g M hM τ hτ L i y κ hκ hValueNonneg_22 F ρ hρ m₀ helimInProof b e V hyb
      (by rw [smul_smul, hcVImpl]; exact hc)
    let subst : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M →
        MvPolynomial (Option (CharZeroDerivationRankGermData g M)) L :=
      Sum.elim (fun c => MvPolynomial.C (y c / y b)) (fun c => X (some c))
    let P : MvPolynomial (Option (CharZeroDerivationRankGermData g M)) L :=
      ((N₁ : MvPolynomial (Option (CharZeroDerivationRankGermData g M)) L) * X none) ^ n + ∑ j : Fin n,
        aeval subst (d j) * ((N₁ : MvPolynomial (Option (CharZeroDerivationRankGermData g M)) L) * X none) ^
          (n - 1 - (j : ℕ))
    let k : Option (CharZeroDerivationRankGermData g M) → intermediateFieldInProof_4 hM ρ :=
      fun o => Option.elim o V (expInProof_10 hM ρ)
    have hAevalIdentity_168 : (⇑(aeval k : MvPolynomial _ L →ₐ[L] intermediateFieldInProof_4 hM ρ).toRingHom ∘ subst) =
        Sum.elim (fun c => algebraMap L (intermediateFieldInProof_4 hM ρ) (y c / y b))
          (expInProof_10 hM ρ) := by
      funext s
      cases s <;> simp [subst, k]
    have coreInProof : aeval k P = ((N₁ : intermediateFieldInProof_4 hM ρ) * V) ^ n + ∑ j : Fin n,
          aeval (Sum.elim (fun c => algebraMap L (intermediateFieldInProof_4 hM ρ) (y c / y b))
            (expInProof_10 hM ρ)) (d j) *
            ((N₁ : intermediateFieldInProof_4 hM ρ) * V) ^ (n - 1 - (j : ℕ)) := by
      simp only [P, map_add, map_pow, map_mul, map_natCast, map_sum, aeval_X]
      refine congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => ?_)
      rw [← hAevalIdentity_168, ← mvPolynomialIdentity_7]
      rfl
    rw [← coreInProof]
    apply hinj g M hM L i τ F ρ hτ hρ
    obtain ⟨hr, logHeightLeFinrank⟩ := hFilterGtMvPolynomial g M hM L i τ F ρ hτ hρ
    filter_upwards [logHeightLeFinrank _ P k, MeasureTheory.ae_all_iff.2 hr, hRealEqTrue] with z hz hDistLeE hAevalEqInl
    rw [hz]
    set t := (expInProof_2 M τ z (arithmeticAbelianHeights_5 hM))⁻¹
    set valuationBound_9 := fun o => mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ
      ((k o : intermediateFieldInProof_4 hM ρ) : F) z
    have hs : (⇑(eval₂Hom i valuationBound_9) ∘ subst) = Sum.elim
        (fun c => expInProof M τ c / expInProof M τ b)
        (fun c => expInProof_2 M τ z c * t) := by
      funext s
      cases s with
      | inl c => simp [subst, hθ, map_div₀, mul_div_mul_left _ _ hValueNonneg_22]
      | inr c => simp [subst, valuationBound_9, k, hDistLeE c, div_eq_mul_inv, t]
    have submoduleZMod_125 : valuationBound_9 none =
        matrixElim_4 M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) b *
          t ^ (g + 1) := by
      simp [valuationBound_9, k, hAevalEqInl, div_eq_mul_inv, inv_pow, t]
    show eval₂Hom i valuationBound_9 P = 0
    have htermImpl : ∀ j, eval₂Hom i valuationBound_9 (aeval subst (d j)) = aeval (Sum.elim
        (fun c => expInProof M τ c / expInProof M τ b)
        (fun c => expInProof_2 M τ z c * t)) (d j) := fun j => by
      rw [← hs]
      exact mvPolynomialIdentity_7 _ _ _
    simp only [P, map_add, map_pow, map_mul, map_natCast, map_sum, eval₂Hom_X', htermImpl, submoduleZMod_125]
    rw [show ∀ w : ℂ, (N₁ : ℂ) * (w * t ^ (g + 1)) = N₁ * w * t ^ (g + 1) from fun w => by ring,
      aevalIdentity_852 d hd (fun c => expInProof M τ c / expInProof M τ b)
        (fun c => expInProof_2 M τ z c) t, hidImpl τ hτ hb0Impl z, mul_zero]

  choose V hVW hVeqImpl using key
  set x0 : K' := algebraMapIntermediateField hM ρ (a 0)
  have hW : exteriorPowerMulti L' (fun j => (algebraMapIntermediateField hM ρ (a j) : K')) =
      ∑ e : Fin (g + 1) → CharZeroDerivationRankGermData g M, (∏ j, algebraMap L' K' (a j (e j))) •
        ((algebraMap (intermediateFieldInProof_4 hM ρ) K' (V e) * algebraMap L K' (y b ^ 2)) •
          m₀.algebraMapCoeff L' K') := by
    rw [show (fun j => (algebraMapIntermediateField hM ρ (a j) : K')) = fun j => ∑ c, algebraMap L' K' (a j c) *
        algebraMap (intermediateFieldInProof_4 hM ρ) K' (expInProof_10 hM ρ c) from rfl, hexpImpl]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hb := hbase g L (intermediateFieldInProof_4 hM ρ) m₀ L' K' (fun j => expInProof_10 hM ρ (e j)) _
      (hVW e)
    rw [map_mul, ← IsScalarTower.algebraMap_apply] at hb
    exact congrArg _ hb
  have hExteriorPowerGt : x0 ^ (g + 1) • exteriorPower.ιMulti K' g (fun j : Fin g =>
      KaehlerDifferential.D L' K' ((algebraMapIntermediateField hM ρ (a j.succ) : K') / x0)) =
      exteriorPowerMulti L' (fun j => (algebraMapIntermediateField hM ρ (a j) : K')) :=
    hq g L' K' (fun j => (algebraMapIntermediateField hM ρ (a j) : K')) hx0
  have hNeInProof : algebraMap L K' (y b ^ 2) • m₀.algebraMapCoeff L' K' ≠ 0 :=
    smul_ne_zero ((map_ne_zero _).2 (pow_ne_zero 2 hyb)) hform
  have hβ : x0 ^ (g + 1) * β = ∑ e : Fin (g + 1) → CharZeroDerivationRankGermData g M,
      (∏ j, algebraMap L' K' (a j (e j))) * algebraMap (intermediateFieldInProof_4 hM ρ) K' (V e) := by
    apply smul_left_injective K' hNeInProof
    simp only
    rw [← smul_smul, ← hdu, hExteriorPowerGt, hW, Finset.sum_smul]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [mul_smul]
  have hY : ∀ c, algebraMap L K' (y c / y b) ∈ Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun evalInProof : Fin (g + 1) × CharZeroDerivationRankGermData g M => algebraMap L' K' (a evalInProof.1 evalInProof.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (intermediateFieldInProof_4 hM ρ) K' (expInProof_10 hM ρ c) / x0)) :=
    fun c => Algebra.subset_adjoin (Or.inl (Or.inr ⟨c, rfl⟩))
  have hR : ∀ c, algebraMap (intermediateFieldInProof_4 hM ρ) K' (expInProof_10 hM ρ c) / x0 ∈ Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun evalInProof : Fin (g + 1) × CharZeroDerivationRankGermData g M => algebraMap L' K' (a evalInProof.1 evalInProof.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (intermediateFieldInProof_4 hM ρ) K' (expInProof_10 hM ρ c) / x0)) :=
    fun c => Algebra.subset_adjoin (Or.inr ⟨c, rfl⟩)
  have hA : ∀ j c, algebraMap L' K' (a j c) ∈ Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun evalInProof : Fin (g + 1) × CharZeroDerivationRankGermData g M => algebraMap L' K' (a evalInProof.1 evalInProof.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (intermediateFieldInProof_4 hM ρ) K' (expInProof_10 hM ρ c) / x0)) :=
    fun j c => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(j, c), rfl⟩)))
  have hint : ∀ e, IsIntegral (Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun evalInProof : Fin (g + 1) × CharZeroDerivationRankGermData g M => algebraMap L' K' (a evalInProof.1 evalInProof.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (intermediateFieldInProof_4 hM ρ) K' (expInProof_10 hM ρ c) / x0)))
      ((N₁ : K') * algebraMap (intermediateFieldInProof_4 hM ρ) K' (V e) * x0⁻¹ ^ (g + 1)) := by
    intro e
    obtain ⟨n, d, hd, hE⟩ := hVeqImpl e
    refine isIntegralInProof_111
      (fun j => aeval (Sum.elim (fun c => ⟨_, hY c⟩) (fun c => ⟨_, hR c⟩)) (d j)) _ ?_
    have hToRIdentity : ∀ j, algebraMap (Algebra.adjoin ℤ
        (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
          Set.range (fun evalInProof : Fin (g + 1) × CharZeroDerivationRankGermData g M => algebraMap L' K' (a evalInProof.1 evalInProof.2)) ∪
          Set.range (fun c => algebraMap L K' (y c / y b)) ∪
          Set.range (fun c => algebraMap (intermediateFieldInProof_4 hM ρ) K' (expInProof_10 hM ρ c) / x0)))
        K' (aeval (Sum.elim (fun c => ⟨_, hY c⟩) (fun c => ⟨_, hR c⟩)) (d j)) =
        aeval (Sum.elim (fun c => algebraMap L K' (y c / y b))
          (fun c => algebraMap (intermediateFieldInProof_4 hM ρ) K' (expInProof_10 hM ρ c) * x0⁻¹)) (d j) := by
      intro j
      rw [← RingHom.coe_coe (algebraMap _ K'), mvPolynomialIdentity_7]
      refine congrArg (fun f => aeval f (d j)) (funext fun s => ?_)
      cases s <;> simp [div_eq_mul_inv]
    simp only [hToRIdentity]
    rw [aevalIdentity_852 d hd (fun c => algebraMap L K' (y c / y b))
      (fun c => algebraMap (intermediateFieldInProof_4 hM ρ) K' (expInProof_10 hM ρ c)) x0⁻¹]
    have hEImpl : ((N₁ : K') * algebraMap (intermediateFieldInProof_4 hM ρ) K' (V e)) ^ n + ∑ j : Fin n,
        aeval (Sum.elim (fun c => algebraMap L K' (y c / y b))
          (fun c => algebraMap (intermediateFieldInProof_4 hM ρ) K' (expInProof_10 hM ρ c))) (d j) *
        ((N₁ : K') * algebraMap (intermediateFieldInProof_4 hM ρ) K' (V e)) ^ (n - 1 - (j : ℕ)) = 0 := by
      have h := congrArg (algebraMap (intermediateFieldInProof_4 hM ρ) K') hE
      rw [map_zero] at h
      rw [← h]
      simp only [map_add, map_pow, map_mul, map_natCast, map_sum]
      refine congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => ?_)
      refine congrArg₂ _ ?_ rfl
      rw [mvPolynomialIdentity_7]
      refine congrArg (fun f => aeval f (d j)) (funext fun s => ?_)
      cases s <;> simp [← IsScalarTower.algebraMap_apply]
    rw [hEImpl, mul_zero]
  have hMulMemO : (N₁ : K') * β = ∑ e : Fin (g + 1) → CharZeroDerivationRankGermData g M,
      (∏ j, algebraMap L' K' (a j (e j))) *
        ((N₁ : K') * algebraMap (intermediateFieldInProof_4 hM ρ) K' (V e) * x0⁻¹ ^ (g + 1)) := by
    have hx : x0 ^ (g + 1) ≠ 0 := pow_ne_zero _ hx0
    have hβ' : β = (∑ e : Fin (g + 1) → CharZeroDerivationRankGermData g M,
        (∏ j, algebraMap L' K' (a j (e j))) * algebraMap (intermediateFieldInProof_4 hM ρ) K' (V e)) *
          x0⁻¹ ^ (g + 1) := by
      rw [← hβ, inv_pow]
      field_simp
    rw [hβ', Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [hMulMemO]
  refine IsIntegral.sum _ fun e _ => IsIntegral.mul (IsIntegral.prod _ fun j _ => ?_) (hint e)
  exact isIntegral_algebraMap (x := (⟨_, hA j (e j)⟩ : Algebra.adjoin ℤ _))

end Arithmetic.AbelianHeights
