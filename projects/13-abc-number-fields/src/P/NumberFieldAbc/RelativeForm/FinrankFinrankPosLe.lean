import P.NumberFieldAbc.DenominatorBounds.EffectiveFormLiftCondition2
import P.NumberFieldAbc.HasseDerivatives.ElimInr
import P.NumberFieldAbc.DenominatorBounds.Hcover

noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
open ArithmeticProofFramework Arithmetic.V Arithmetic.V.UniformlyEncardCondition Polynomial NumberField

theorem etaleLamElim : IdealMvPolynomialCondition_9 := by
  intro γ σ ν ζ φ 𝒜 I M E τ ℬ e B δ C r ρ hE etaleLam hτ hℬ hB F _ _ J c t ϑ a b hD hc hcJ htJ hValuePos_4 hDne hW
      hβ hzf hzi hδ
  let t' : σ ⊕ Option ν → F := Sum.elim (fun l => t (.inl l)) fun o => o.elim ϑ fun l => t (.inr l)
  have ht't : t' ∘ Sum.map id some = t := by
    funext l
    cases l <;> rfl
  have hEvalDerivationEqZero : (𝒜.W.map (derivationInProof_2 c t)).eval ϑ = 0 := by
    rw [eval_map]
    exact hW
  have hW' : (derivative (𝒜.W.map (derivationInProof_2 c t))).eval ϑ ≠ 0 := by
    rw [derivative_map, eval_map]
    exact etaleLam F c t ϑ hc hDne hW
  have hN : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h | h
    · have h1 := (Polynomial.Monic.natDegree_eq_zero 𝒜.monic).1 h
      rw [evalDerivation, h1, eval₂_one] at hW
      exact absurd hW one_ne_zero
    · exact h
  have hτ1 := mvPolynomialEqOne_2 hN hE hτ F
  have hBD : derivationInProof_2 c t' ℬ.D ≠ 0 := by
    have h := hℬ.ne_zero F c t'
    dsimp only at h
    rw [ht't] at h
    refine h hDne hEvalDerivationEqZero hW' (fun f => ?_) (by rw [hτ1]; exact one_ne_zero)
    rw [eval_map]
    exact hβ f
  have hvImpl := hℬ.values F c t' (isUnit_iff_ne_zero.2 hBD)
  dsimp only at hvImpl
  rw [ht't] at hvImpl
  simp only [show t' (.inr none) = ϑ from rfl] at hvImpl
  obtain ⟨u, hu, -, hvImpl⟩ := hvImpl
  have hη : (𝒜.W.map (derivationInProof_2 c t)).eval ϑ * u = 0 := by rw [hEvalDerivationEqZero, zero_mul]
  have hAD : derivationInProof_2 c t 𝒜.D ≠ 0 := hDne
  have hDerivativeIdentity_6 : ∀ f, evalDerivation c t' 0 (ℬ.β f) / derivationInProof_2 c t' ℬ.D =
      evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D := by
    intro f
    obtain ⟨-, hWittVectorEqEval, -⟩ := hvImpl f
    have h := hWittVectorEqEval (evalDerivation c t' 0 (ℬ.β f) / derivationInProof_2 c t' ℬ.D) (mul_div_cancel₀ _ hBD)
    rw [eq_div_iff hAD, mul_comm, h, eval_map]
    rfl
  have key : ∀ f (Z : Base 𝒜.W.natDegree M ζ → F),
      (∀ w, derivationInProof_2 c t' ℬ.D * Z w = evalDerivation c t' 0 (ℬ.z f w)) →
      ∀ w, Z w = 0 ∨ Z w = 1 ∨ Z w = -1 ∨ ∃ i, Z w = evalDerivation c t ϑ (𝒜.z f i) / derivationInProof_2 c t 𝒜.D := by
    intro f Z hZImpl
    obtain ⟨hLatticeEqBy, -, hCons⟩ := hvImpl f
    obtain ⟨h1, h2, h3, h4⟩ := hCons Z hZImpl
    simp only [hη, neg_zero] at h1 h2 h3
    have hDerivationNeNeZero : ((𝒜.β f).map (derivationInProof_2 c t)).eval ϑ ≠ 0 := hLatticeEqBy.ne_zero
    have hinl : ∀ j : Fin 𝒜.W.natDegree, Z (.inl j) = if (j : ℕ) + 1 =
        𝒜.W.natDegree then -1 else 0 := by
      intro j
      have hj := j.isLt
      rw [h1 j]
      split_ifs with h
      · have e1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have e0 : 𝒜.W.natDegree - (j : ℕ) - 1 = 0 := by omega
        rw [e0, e1, hasseDeriv_one, pow_zero, pow_one, mul_one]
        linear_combination -hu
      · rw [zero_pow (by omega), mul_zero, zero_mul]
    intro w
    rcases w with j | ⟨_ | i, j⟩ | ⟨⟩
    · rw [hinl]
      split_ifs
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
    · have h := h3 j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        exact Or.inr (Or.inl (mul_left_cancel₀ hDerivationNeNeZero (h.trans (mul_one _).symm)))
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left hDerivationNeNeZero)
    · have h := h2 i j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        refine Or.inr (Or.inr (Or.inr ⟨i, ?_⟩))
        rw [eq_div_iff hAD, mul_comm, h, eval_map]
        rfl
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left hAD)
    · rw [show (fun j => Z (.inl j)) = _ from funext hinl, hτ1, one_mul] at h4
      exact Or.inr (Or.inl h4)
  have hZImpl : ∀ f w, derivationInProof_2 c t' ℬ.D * (evalDerivation c t' 0 (ℬ.z f w) / derivationInProof_2 c t' ℬ.D) =
      evalDerivation c t' 0 (ℬ.z f w) :=
    fun f w => by field_simp
  have hFinrankIdentity : AbcStatement.ht (0 : F) ≤ C * J := by
    have h0 : AbcStatement.ht (0 : F) = 0 := by simp [AbcStatement.ht, Height.logHeight₁_zero]
    have hn : 0 ≤ AbcStatement.ht ϑ := div_nonneg (Height.zero_le_logHeight₁ ϑ) (Nat.cast_nonneg _)
    rw [h0]
    exact hn.trans hValuePos_4
  refine hB F J c t' 0 a b hD hc hcJ ?_ hFinrankIdentity hBD ?_ ?_ ?_ ?_ ?_
  · rintro (l | _ | l)
    exacts [htJ _, hValuePos_4, htJ _]
  · rw [evalDerivation, hℬ.trivial, eval₂_X]
  · intro f h0
    have h := hDerivativeIdentity_6 f
    rw [h0, zero_div] at h
    exact div_ne_zero (hβ f) hAD h.symm
  · intro w i
    exact oneBound_9 w (hzf w) (key (b w) _ (hZImpl (b w)) i)
  · intro v i
    exact oneBound_56 v (hzi v) (key (a v) _ (hZImpl (a v)) i)
  · rw [show (fun f => evalDerivation c t' 0 (ℬ.β f) / derivationInProof_2 c t' ℬ.D) = _ from funext hDerivativeIdentity_6]
    exact hδ

end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl

end

noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module Arithmetic.V Arithmetic.WittVectorMethod.RationalPointInProof modularFormCard
open Arithmetic.V.DegreeOneTransfer (specialize SubmoduleDenCondition MvPolynomialDenCondition MvPolynomialIsHomogeneousCondition_5)
open Arithmetic.V.EffectiveForm (Bounded)
open Arithmetic.V.EffectiveForm.ModelProximityRelations.LiftCondition_15 (denNum_2 boundedDegree)
open Fintype (card)

namespace EffectiveFormLiftCondition_3

theorem denNum_9 (hL : NumberFieldLogFinrankCondition) {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' B B' : ℕ} {ρ J : ℝ}
    {c : γ → 𝓞 F}
    {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : 𝓞 F} (h : NumberFieldDenMvPolynomialMonData den num k B ρ J c z τ M)
    (hk : k ≤ k')
    (hB : B' ≤ B) (hJImpl : 0 ≤ J) : NumberFieldDenMvPolynomialMonData den num k' B' ρ J c z τ M where
  logInProof := ((hL F).2 B').2.2 B hB |>.trans h.logInProof
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  denNeZero := h.denNeZero
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hJImpl)⟩

end EffectiveFormLiftCondition_3

end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl

end

noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module Arithmetic.V Arithmetic.WittVectorMethod.RationalPointInProof modularFormCard
  Arithmetic.V.DegreeOneTransfer
open AbcStatement (ht)
open Arithmetic.V.EffectiveForm (Bounded NumberFieldQuotOfSizeCondition)
open Fintype (card)

namespace EffectiveFormLiftCondition

theorem mulGt_16 {γ F R : Type} [Fintype γ] [Field F] [NumberField F] [CommRing R]
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → F} (hc : AevalCondition_2 I c) (m : 𝓞 F) (y : γ → 𝓞 F)
    (hy : ∀ g, algebraMap (𝓞 F) F (y g) = algebraMap (𝓞 F) F m * c g) (s : 𝓞 F →+* R) (u : R)
    (hu : s m * u = 1) : AevalCondition_2 I fun g => u * s (y g) := by
  intro P hP
  have h0 : aeval c P = 0 := hc P hP
  set D := P.totalDegree
  have hF := MvPowerSeriesCondition.evalEqSupport (Int.castRingHom F) P D le_rfl (algebraMap (𝓞 F) F m) c
  rw [← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom, h0, mul_zero] at hF
  set X : 𝓞 F := ∑ a ∈ P.support, Int.castRingHom (𝓞 F) (P.coeff a) * m ^ (D - a.degree) * ∏ i,
      y i ^ a i
    with hX
  have hClosedBallMembership : X = 0 := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [hX, map_zero, hF, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, hy]
  have hR := MvPowerSeriesCondition.evalEqSupport (Int.castRingHom R) P D le_rfl (s m) fun g => u * s (y g)
  have hSumMemSupport : ∑ a ∈ P.support, Int.castRingHom R (P.coeff a) * s m ^ (D - a.degree) * ∏ i,
      (s m * (u * s (y i))) ^ a i
      = s X := by
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, ← mul_assoc, hu, one_mul]
  rw [hSumMemSupport, hClosedBallMembership, map_zero, ← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom] at hR
  have hunit : IsUnit (s m ^ D) := (isUnit_iff_exists_inv.mpr ⟨u, hu⟩).pow D
  exact hunit.mul_right_eq_zero.mp hR

theorem finrankFinrankPosLe {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : normFinrank x ≤ varLocalHeight x := by
  have h := ((Arithmetic.V.DegreeOneTransfer.finrankFinrankPos F).2 x 0).2.2.2.2.2.2.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold normFinrank
  rw [div_le_iff₀ hd]
  linarith

end EffectiveFormLiftCondition

end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl

end
