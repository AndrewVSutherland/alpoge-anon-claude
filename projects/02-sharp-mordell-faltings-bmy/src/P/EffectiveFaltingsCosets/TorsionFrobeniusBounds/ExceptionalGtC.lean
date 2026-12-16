module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.GCondition2
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.HcardHclos

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace PointConditionCondition_2
open MvPolynomial Arithmetic.V.EffectiveForm

theorem algebraicIndependentIff {E K n : Type} [Field E] [CharZero E] [Algebra.IsAlgebraic ℚ E] [Field K]
    [CharZero K] [Algebra E K] (x : n → K) : AlgebraicIndependent E x ↔ AlgebraicIndependent ℚ x :=
  ⟨fun h => h.restrictScalars (algebraMap ℚ E).injective, fun h => h.extendScalars E⟩

theorem algebraicIndependent_23 {K n : Type} [Field K] [CharZero K] {x : n → K}
    (h : AlgebraicIndependent (gen (Empty.elim : Empty → K)) x) : AlgebraicIndependent ℚ x :=
  h.restrictScalars (algebraMap ℚ _).injective

theorem algebraMapEqA_9 (E K : Type) [Field E] [CharZero E] [Field K] [CharZero K] [Algebra E K] :
    ∃ ρ : gen (Empty.elim : Empty → K) →+* E, ∀ a, algebraMap E K (ρ a) = a := by
  have hb : gen (Empty.elim : Empty → K) = ⊥ := by simp [gen, Set.range_eq_empty]
  refine ⟨(algebraMap ℚ E).comp ((IntermediateField.botEquiv ℚ K).toRingHom.comp
    (IntermediateField.equivOfEq hb).toRingHom), fun a => ?_⟩
  have key : ((IntermediateField.equivOfEq hb a : (⊥ : IntermediateField ℚ K)) : K) = a := rfl
  set b := IntermediateField.equivOfEq hb a
  have hb' : (b : K) = algebraMap ℚ K (IntermediateField.botEquiv ℚ K b) := by
    conv_lhs => rw [← (IntermediateField.botEquiv ℚ K).symm_apply_apply b]
    rw [IntermediateField.botEquiv_symm]
    rfl
  rw [← key, hb']
  simp [eq_ratCast, b]

theorem boundedDegreeRename {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {P : MvPolynomial σ ℤ}
    (hP : Bounded g P) : Bounded g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem aevalIdentity_95 {E K σ τ : Type} [CommRing E] [CommRing K] [Algebra E K] (v : σ → K) (w : τ → E)
    (Q : MvPolynomial (σ ⊕ τ) ℤ) :
    aeval v (map ((aeval w : MvPolynomial τ ℤ →ₐ[ℤ] E) : MvPolynomial τ ℤ →+* E) (sumAlgEquiv ℤ σ τ Q)) =
      aeval (Sum.elim v fun t => algebraMap E K (w t)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp [hp, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

theorem exceptionalGtC {E K τ : Type} [Field E] [Field K] [Algebra E K] {v : τ → K}
    (hvImpl : AlgebraicIndependent E v) {c : E} {m : ℕ} (h : AlgOfSize m v (algebraMap E K c)) :
    Exceptional m fun _ : Unit => c := by
  classical
  obtain ⟨H, hH0, boundedDegree_138, hHEqSpan⟩ := h
  let e : Option τ ≃ τ ⊕ Unit := Equiv.optionEquivSumPUnit τ
  set P := sumAlgEquiv ℤ τ Unit (rename e H) with hP
  have hP0 : P ≠ 0 := by
    rw [hP, map_ne_zero_iff _ (sumAlgEquiv ℤ τ Unit).injective]
    exact (map_ne_zero_iff _ (rename_injective e e.injective)).2 hH0
  obtain ⟨d, hd⟩ := ne_zero_iff.1 hP0
  refine ⟨P.coeff d, hd, ValuationConditionPointCondition.boundedDegreeSumAlgEquiv (boundedDegreeRename e.injective boundedDegree_138) d, ?_⟩
  have hvalImpl : aeval v (map ((aeval fun _ : Unit => c : MvPolynomial Unit ℤ →ₐ[ℤ] E) : MvPolynomial Unit ℤ →+* E) P) = 0 := by
    rw [hP, aevalIdentity_95, aeval_rename]
    convert hHEqSpan using 3
    funext o
    cases o <;> rfl
  have h0 := congrArg (fun q => q.coeff d) (hvImpl.eq_zero_of_aeval_eq_zero _ hvalImpl)
  rw [MvPolynomial.coeff_map] at h0
  simpa using h0

end PointConditionCondition_2
end Corollaries.LogCotangent
