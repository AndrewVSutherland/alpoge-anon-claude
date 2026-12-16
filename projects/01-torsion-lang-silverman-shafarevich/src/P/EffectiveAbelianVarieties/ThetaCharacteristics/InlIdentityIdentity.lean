import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Submodule
import P.EffectiveAbelianVarieties.ThetaCharacteristics.PadicAlgClCondition2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ExistsPrime
import P.EffectiveAbelianVarieties.ThetaCharacteristics.XMemRange
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SurjectiveIffValuation2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.RingAut
import P.EffectiveAbelianVarieties.ThetaCharacteristics.InlIdentity
import P.EffectiveAbelianVarieties.ComplexUniformization.RelativeInequalityAt
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.IsOpenEmbeddingAway
import P.EffectiveAbelianVarieties.EtaleCoordinates.EtaleCoordinates
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsCoveringMapOnExpExistsUniqueEq
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Count

namespace submoduleInProof_12.H

open NumberField AlgebraicNumberSetting AllData Matrix Complex
open ThetaCharacteristics.K (V toLexInProof subringMvPolynomial intermediateFieldInProof algebraicIndependentEqZero mvPolynomialEqAeval weierstrassPIdentity sym mapsToIdentity Cone inlIdentity ex OpensDifferentiableAtToMulData)
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω Ω' u : Matrix ν ν ℂ} {T : V ν →ₗ[ℝ] V ν} {N : ℕ}

theorem fEqZero_28 (s : subringMvPolynomial Ω) {k m : ℕ} (h₀ : m ≠ 0) (h₁ : 2 * k ∣ m) {F : V ν → ℂ}
    (h₂ : OpensDifferentiableAtToMulData Ω (2 * k : ℕ) F) (h₃ : ∀ l, algebraicIndependentEqZero (2 * k : ℕ) (weierstrassPIdentity l) F = F)
    (h₄ : ∀ a, ValuationLamCondition m a → F a = 0) : F = 0 :=
  fEqZero_22 s h₀ h₁ h₂ h₃ h₄

theorem coneGtUniv (s : subringMvPolynomial Ω) : Cone Set.univ (ThetaCharacteristics.K.periodPair 2 Ω) ∧
    ChartsAndUniformization.submonoidInProof_5 Set.univ (fun _ : Unit => ThetaCharacteristics.K.periodPair 2 Ω) ∧ FormsNcardCondition Set.univ (ThetaCharacteristics.K.periodPair 2 Ω) 4 := by
  refine ⟨⟨isOpen_univ, isPreconnected_univ, analyticOnNhdUniv s, fun u _ => valueNeZero_162 s u, (isCompactEqAdd_2 s).imp fun K k =>
    ⟨k.1, Set.subset_univ _, fun u _ => (k.2 u).imp fun x m => ⟨m.1, (addIff_2 s).2 m.2⟩⟩,
    fun u _ t c => s.tEqZero⟩, fun u _ u' _ h N hN => ?_, fun k r P a b => ?_⟩
  · obtain ⟨l, rfl⟩ := (addIff_2 s).1 (h ())
    filter_upwards [(continuous_sub_right (mapsToIdentity Ω (weierstrassPIdentity l))).continuousAt.preimage_mem_nhds
      (by rwa [add_sub_cancel_right])] with w m
    exact ⟨_, m, fun _ => (addIff_2 s).2 ⟨l, (sub_add_cancel _ _).symm⟩⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (s.valueNeZero_10 even_two two_ne_zero 0)
  obtain ⟨Q, hQ⟩ := s.algebraMapEqAeval
  have f := fun a' => mvPolynomialIdentity_236 s ((a a').mul (MvPolynomial.isHomogeneous_X ℂ i))
  have := s.dimBound (k := 2 * (2 * (k + 1))) (by omega) (fun a => (f a).1) (fun a l => by
    rw [(f a).2, Even.neg_one_zpow (by push_cast; exact (even_two_mul _).mul_right _), one_smul])
    (Fintype.linearIndependent_iff.2 fun g e => Fintype.linearIndependent_iff.1 b g ?_)
  · simpa [← mul_assoc] using this
  have m : (∑ a, MvPolynomial.C (g a) * P a).IsHomogeneous k :=
    .sum _ _ _ fun j _ => (a j).C_mul _
  have z := not_not.1 fun n => OpensDifferentiableAtToMulData.valueNeZero_20 s (mvPolynomialIdentity_236 s m).1
    (mvPolynomialIdentity_236 s (MvPolynomial.isHomogeneous_X ℂ i)).1 n (fun z => hi (by simpa using congrFun z 0))
    (funext fun y => by simpa [Finset.sum_mul, mul_assoc] using congrFun e y)
  funext ⟨u, _⟩
  obtain ⟨y, rfl⟩ := Q.surjective u
  obtain ⟨c, -, p⟩ := cNeInlIdentity s y
  have := subringMvPolynomial.mvPolynomialIdentity_13 m c (inlIdentity 2 Ω y)
  rw [congrFun z y, ← p, ← hQ] at this
  simpa using this

theorem inlIdentityIdentity_17 (s : subringMvPolynomial Ω) (s' : subringMvPolynomial Ω') (h : ∀ a, ∃ (a' : V ν) (x : ℂ), inlIdentity 2 Ω a = x • inlIdentity 2 Ω' a')
    (h₀ : ∃ x : ℂ, inlIdentity 2 Ω 0 = x • inlIdentity 2 Ω' 0) :
    ∃ T u, ValuationSubringOverCondition 1 T Ω Ω' u ∧ ∀ a, ∃ x : ℂ, inlIdentity 2 Ω a = x • inlIdentity 2 Ω' (T a) := by
  obtain ⟨P, hP⟩ := s.algebraMapEqAeval
  obtain ⟨P', hP'⟩ := s'.algebraMapEqAeval
  have v : ∀ a a', (∃ x : ℂ, inlIdentity 2 Ω a = x • inlIdentity 2 Ω' a') ↔
      ∃ x : ℂ, ThetaCharacteristics.K.periodPair 2 Ω (P a) = x • ThetaCharacteristics.K.periodPair 2 Ω' (P' a') := fun a a' => by
    obtain ⟨c, p, q⟩ := cNeInlIdentity s a
    obtain ⟨c', p', q'⟩ := cNeInlIdentity s' a'
    rw [hP, hP', q, q']
    exact ⟨fun ⟨x, e⟩ => ⟨c * x * c'⁻¹, by rw [e, smul_smul, smul_smul, inv_mul_cancel_right₀ p']⟩,
      fun ⟨x, e⟩ => ⟨c⁻¹ * (x * c'), by rw [mul_smul, mul_smul, ← e, inv_smul_smul₀ p]⟩⟩
  obtain ⟨u, hu⟩ := existsFderivFilterUpwards s s' (fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    exact (h a).elim fun a' e => ⟨_, (v a a').1 e⟩) (by simpa using (v 0 0).1 h₀)
  let T : V ν →ₗ[ℝ] V ν := P'.symm.toLinearMap ∘ₗ u.toLinearMap.restrictScalars ℝ ∘ₗ P.toLinearMap
  have t : ∀ a, P' (T a) = u (P a) := fun a => P'.apply_symm_apply _
  have k : ∀ a, ∃ x : ℂ, inlIdentity 2 Ω a = x • inlIdentity 2 Ω' (T a) := fun a => (v _ _).2 (t a ▸ hu _)
  have n := s.valueNeZero_10 even_two two_ne_zero
  have n' := s'.valueNeZero_10 even_two two_ne_zero
  choose x hx using id k
  have x0 : ∀ a, x a ≠ 0 := fun a z => n a (by rw [hx, z, zero_smul])
  have i : ∀ l, ∃ l', T (weierstrassPIdentity l) = weierstrassPIdentity l' := fun l => by
    have := s.inlIdentityEqSym even_two 0 l
    rw [zero_add, hx, hx 0, map_zero, smul_smul, ← eq_inv_smul_iff₀ (x0 _), smul_smul] at this
    simpa using s'.injectiveInlIdentity this
  have comapIffValuation : ∀ {W : Matrix ν ν ℂ}, subringMvPolynomial W → ∀ b, Continuous (inlIdentity 2 W · b) := fun w b =>
    (w.differentiableAtGtTop.algebraicIndependentEqZero w _).continuousInProof.comp (continuous_const_smul _)
  have c : Continuous x := continuous_iff_continuousAt.2 fun a => by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (n' (T a))
    have c' := ((comapIffValuation s' j).comp T.continuous_of_finiteDimensional).continuousAt (x := a)
    refine ((comapIffValuation s j).continuousAt.div c' hj).congr ((c'.eventually_ne hj).mono fun y e => ?_)
    exact (div_eq_iff e).2 (congrFun (hx y) j)
  let β : V ν →ₗ[ℝ] V ν →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun a b => sym a b - sym (T a) (T b))
    (fun _ _ _ => by simp only [map_add, ThetaCharacteristics.K.SpanBoundArithmeticActionCondition.symIdentity_8]; ring)
    (fun _ _ _ => by simp only [map_smul, ThetaCharacteristics.K.SpanBoundArithmeticActionCondition.symIdentity, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [map_add, ThetaCharacteristics.K.SpanBoundArithmeticActionCondition.symIdentity_7]; ring)
    (fun _ _ _ => by simp only [map_smul, ThetaCharacteristics.K.SpanBoundArithmeticActionCondition.symIdentity_3, smul_eq_mul]; ring)
  have q : ∀ l a, x (a + weierstrassPIdentity l) = exp (Real.pi * I * 4 * β a (weierstrassPIdentity l)) * x a := fun l a => by
    obtain ⟨l', e⟩ := i l
    have := s.inlIdentityEqSym even_two a l
    rw [hx, hx a, map_add, e, s'.inlIdentityEqSym even_two, smul_smul, smul_smul, ← e] at this
    rw [eq_div_of_mul_eq (ThetaCharacteristics.K.SpanBoundArithmeticActionCondition.valueNeZero _) (smul_left_injective ℂ (n' _) this), mul_div_right_comm,
      ex, ex, ← exp_sub]
    congr 2
    simp only [β, LinearMap.mk₂_apply]
    push_cast
    ring
  have z : ∀ l l', β (weierstrassPIdentity l) (weierstrassPIdentity l') = 0 := fun l l' => by
    have := isCoveringMapOnExpExistsUniqueEq c x0 (β := fun a b => Real.pi * I * 4 * β a b) (fun l => continuous_const.mul
      (continuous_ofReal.comp (β.flip l).continuous_of_finiteDimensional))
      (fun a b l => by simp [mul_add]) (q l) (q l')
    have := ofReal_injective (mul_left_cancel₀ (by simp) this)
    simp only [β, LinearMap.mk₂_apply] at this ⊢
    rw [ThetaCharacteristics.K.SpanBoundArithmeticActionCondition.symIdentity_4 (weierstrassPIdentity l'), ThetaCharacteristics.K.SpanBoundArithmeticActionCondition.symIdentity_4 (T (weierstrassPIdentity l'))] at this
    linarith
  refine ⟨T, LinearMap.toMatrix' u.toLinearMap, ⟨one_ne_zero, fun a b => ?_, fun a => ?_, fun l => ?_⟩, k⟩
  · exact (sub_eq_zero.1 (LinearMap.congr_fun (ThetaCharacteristics.K.nEqZero (N := β.flip b) fun l =>
      LinearMap.congr_fun (ThetaCharacteristics.K.nEqZero (z l)) b) a)).symm
  · rw [← hP', t, hP, LinearMap.toMatrix'_mulVec]
    rfl
  · simpa using i l

theorem inlIdentityIdentity : ∃ Φ, MvPolynomialValuationCondition Φ ∧ ∀ (n m : ℕ) (ν : Type) [Fintype ν] [DecidableEq ν]
    (Ω Ω' : Matrix ν ν ℂ), Fintype.card ν ≤ n → m ≠ 0 → Φ n ∣ m → subringMvPolynomial Ω → subringMvPolynomial Ω' →
    (∀ b : toLexInProof ν m, ∃ x : ℂ, inlIdentity 2 Ω (mvPolynomialEqAeval b) = x • inlIdentity 2 Ω' (mvPolynomialEqAeval b)) →
      ∃ T u, ValuationSubringOverCondition 1 T Ω Ω' u ∧ One m T := by
  obtain ⟨Φ, ⟨c₁, c₂, c₃⟩, h⟩ := existsSubalgebraAlgebraicIndependent
  refine ⟨fun n => 2 * (2 * Φ (n + 4)), ⟨Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) (c₁.comp
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 4)))),
    fun a b k => by have := c₂ (Nat.add_le_add_right k 4); beta_reduce; omega,
    fun n => by have := c₃ (n + 4); beta_reduce; omega⟩, fun n m ν _ _ Ω Ω' g m0 d s s' k => ?_⟩
  have := NeZero.mk m0
  have n₀ := s.valueNeZero_10 even_two two_ne_zero
  have k' : ∀ a, ValuationLamCondition m a → ∃ x : ℂ, inlIdentity 2 Ω a = x • inlIdentity 2 Ω' a := fun a ⟨_, l, e⟩ => by
    obtain ⟨r, hr⟩ := ThetaCharacteristics.K.SpanBoundArithmeticActionCondition.polynomialIdentity (m := m) l
    obtain ⟨l', e'⟩ := hr 0
    rw [show ThetaCharacteristics.K.SpanBoundArithmeticActionCondition.up (0 : toLexInProof ν m) = 0 from rfl, zero_add, zero_add] at e'
    obtain rfl : a = mvPolynomialEqAeval r + weierstrassPIdentity l' := by
      rw [ThetaCharacteristics.K.SpanBoundArithmeticActionCondition.wittVectorIdentity, ← inv_smul_smul₀ (NeZero.ne (m : ℝ)) a, e, e', ThetaCharacteristics.K.SpanBoundArithmeticActionCondition.addIdentity_8,
        ThetaCharacteristics.K.SpanBoundArithmeticActionCondition.symEq, smul_add, Int.cast_natCast, inv_smul_smul₀ (NeZero.ne _)]
    obtain ⟨x, hx⟩ := k r
    exact ⟨x, by rw [s.inlIdentityEqSym even_two, s'.inlIdentityEqSym even_two, hx, smul_comm]⟩
  obtain ⟨P', hP'⟩ := s'.algebraMapEqAeval
  obtain ⟨T, u, r, t⟩ := inlIdentityIdentity_17 s s' (fun a => by
    by_contra! no
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (n₀ a)
    obtain ⟨Q, q₁, q₂, q₃⟩ := h (n + 4) _ _ _ _ (Set.range fun p : toLexInProof ν 2 × toLexInProof ν 2 =>
      MvPolynomial.C (inlIdentity 2 Ω a p.1) * .X p.2 - .C (inlIdentity 2 Ω a p.2) * .X p.1) (by simp; omega)
      (coneGtUniv s').1 (fun k r P a b => ((coneGtUniv s').2.2 k r P a b).trans
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _)) (by
        rintro _ ⟨p, rfl⟩
        exact ⟨1, by omega, (MvPolynomial.isHomogeneous_C_mul_X _ _).sub
          (MvPolynomial.isHomogeneous_C_mul_X _ _)⟩) (fun z _ => by
        by_contra! w
        obtain ⟨y, rfl⟩ := P'.surjective z
        obtain ⟨x, e⟩ := (mulIff_36 (x := inlIdentity 2 Ω a) (valueNeZero_162 s' (P' y))).2 fun i j => by
          simpa [sub_eq_zero] using w _ ⟨(i, j), rfl⟩
        obtain ⟨c, -, e'⟩ := cNeInlIdentity s' y
        exact no y _ (by rw [e, hP', e', smul_smul])) i
    have m := (MvPolynomial.isHomogeneous_X_pow (R := ℂ) i (Φ (n + 4))).sub q₂
    have := congrFun (fEqZero_28 s m0 d (mvPolynomialIdentity_236 s m).1 (mvPolynomialIdentity_236 s m).2 fun b o => by
      obtain ⟨x, e⟩ := k' b o
      rw [e, s'.inlIdentityEqPow, smul_smul, subringMvPolynomial.mvPolynomialIdentity_13 m, map_sub, ← q₃ _ trivial]
      simp) a
    rw [map_sub, (Ideal.span_le (I := RingHom.ker (MvPolynomial.eval (inlIdentity 2 Ω a)))).2 (by
      rintro _ ⟨p, rfl⟩
      simp [mul_comm]) q₁] at this
    exact pow_ne_zero _ hi (by simpa using this)) (k' 0 ⟨m0, 0, by simp [ThetaCharacteristics.K.SpanBoundArithmeticActionCondition.valueEqZero_40]⟩)
  refine ⟨T, u, r, fun l => ?_⟩
  obtain ⟨x, p⟩ := t ((m : ℝ)⁻¹ • weierstrassPIdentity l)
  obtain ⟨y, q⟩ := k' ((m : ℝ)⁻¹ • weierstrassPIdentity l) ⟨m0, l, smul_inv_smul₀ (NeZero.ne _) _⟩
  have x0 : x ≠ 0 := fun z => n₀ _ (by rw [p, z, zero_smul])
  refine (s'.injectiveInlIdentity (c := x⁻¹ * y) (by rw [mul_smul, ← q, p, inv_smul_smul₀ x0])).imp fun l' e => ?_
  rw [map_smul, inv_smul_eq_iff₀ (NeZero.ne _), smul_add, smul_inv_smul₀ (NeZero.ne _)] at e
  exact e

end submoduleInProof_12.H
