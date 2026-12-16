import P.SiegelModularVarieties.AnalyticZeroLoci.ExistsRatNearIsAlgebraicRat
import P.SiegelModularVarieties.AnalyticZeroLoci.SubmoduleCompletionCondition
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds.Z
open PureShimura PureShimura.Z MvPolynomial
open SiegelModularVarieties.F (AlgebraicNumbersImpl idealMvPolynomial_5)
variable {j t R s : ℕ} {F : ℕ → ℕ} {κ ι : Type} {η y : κ → ℂ} {I : Fin s → κ}
theorem monotoneSubmoduleCompletion (g : submoduleCompletion F) (t : ℕ) {k : ℕ} (j R : ℕ) (h : k ≤ 9 * t := by omega) : A k (F^[j] R) ≤ F^[t + j] R :=
  (K.powBoundInProof_5 g h _).trans_eq (Function.iterate_add_apply F t j R).symm
theorem aevalEqZero_30 (h : y ∈ Yv η) (Q : MvPolynomial κ ℤ) (e : aeval η Q = 0) : aeval y Q = 0 := by
  rw [← aeval_map_algebraMap ℚ] at e ⊢; exact aevalEqZero_21 h _ e
theorem optionEquivLeftEqAeval_5 {K S : Type} [CommRing S] [CommRing K] [Algebra S K] (x : κ → K) (c : κ) (Q : MvPolynomial (Option (Fin s)) S) :
    aeval x (rename (fun o : Option (Fin s) => o.elim c I) Q) = aeval (fun o : Option _ => o.elim (x c) (x ∘ I)) Q :=
  (aeval_rename _ _ _).trans (congrArg (aeval · Q) (funext fun o => by cases o <;> rfl))
theorem submoduleInProof_22.linearIndependentMemSubmodule (h : submoduleInProof_22 R η I) : MvPolynomialMemEvalIsPrimeData η I := ⟨h.1, fun c => by_contra fun t => (h.2 c).elim fun Q q => q.2.2 (by
  rw [map_injective _ (algebraMap ℤ ℚ).injective_int ((algebraicIndependent_iff.1 (AlgebraicIndependent.option_iff.2 ⟨h.1, t⟩) _
    ((aeval_map_algebraMap ℚ _ Q).trans q.2.1)).trans (map_zero _).symm), map_zero, map_zero])⟩
theorem submoduleInProof_22.subringLinearMap (h : submoduleInProof_22 R η I) (e : idealMvPolynomial_5 AlgebraicNumbersImpl y = idealMvPolynomial_5 AlgebraicNumbersImpl η) : submoduleInProof_22 R y I := by
  have a : y ∈ Yv η := by rw [Yv, ← e]; exact artinLSeriesLocalResolutionDataEq
  have b : η ∈ Yv y := by rw [Yv, e]; exact artinLSeriesLocalResolutionDataEq
  exact ⟨algebraicIndependent_iff.2 fun Q q => algebraicIndependent_iff.1 h.1 Q (aevalEqZero_21 (aevalRenameMvPolynomialMem I b) Q q), fun c => (h.2 c).imp fun Q q =>
    ⟨q.1, (optionEquivLeftEqAeval_5 y c Q).symm.trans (aevalEqZero_30 a _ ((optionEquivLeftEqAeval_5 η c Q).trans q.2.1)),
      fun u => q.2.2 ((optionEquivLeftEqAeval_5 η c _).symm.trans (aevalEqZero_30 b _ ((optionEquivLeftEqAeval_5 y c _).trans u)))⟩⟩
theorem sLeCard [Fintype κ] (h : AlgebraicIndependent ℚ (η ∘ I)) : s ≤ Fintype.card κ :=
  (Fintype.card_fin s).ge.trans (Fintype.card_le_of_injective I (.of_comp h.injective))
theorem algebraicNumbersIdentity_6 (τ : ℂ ≃+* ℂ) (h : ∀ a ∈ AlgebraicNumbersImpl, τ a = a) : idealMvPolynomial_5 AlgebraicNumbersImpl (τ ∘ η) = idealMvPolynomial_5 AlgebraicNumbersImpl η := by
  have e : ∀ Q : MvPolynomial κ AlgebraicNumbersImpl, aeval (τ ∘ η) Q = τ (aeval η Q) := fun Q =>
    (comp_aeval_apply η ({ τ.toRingHom with commutes' := fun a => h a a.2 } : ℂ →ₐ[AlgebraicNumbersImpl] ℂ) Q).symm
  exact idealIdentity_5 (aevalEqZero_12.2 fun Q q => by rw [e, q, map_zero]) (aevalEqZero_12.2 fun Q q => τ.injective (by rw [← e, q, map_zero]))
theorem indepIff_2 {k : IntermediateField ℚ ℂ} {x : κ → k} : SiegelModularVarieties.IntegralClosureBounds.Indep x R ↔ SiegelModularVarieties.IntegralClosureBounds.Indep (fun c => (x c : ℂ)) R :=
  forall₂_congr fun f _ => imp_congr_left ((map_eq_zero_iff k.val.toRingHom.toIntAlgHom k.val.injective).symm.trans
    (by rw [comp_aeval_apply]; rfl))
theorem zMemAlgebraicNumbers {z : ℂ} (h : IsAlgebraicSubringCondition R z) : z ∈ AlgebraicNumbersImpl := h.elim fun P p =>
  mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars (algebraMap ℤ ℚ).injective_int ⟨P, p.1, p.2.2.2⟩)
theorem evalRingHomIdentity_2 (b : ContainsSpecialLinearImpl R) : matrixInProof_9 R (1 : MvPolynomial κ ℂ) :=
  AckLeAckLtAckRightTheory.matrixMvPolynomial_4 (Int.cast_one (R := ℂ) ▸ AckLeAckLtAckRightTheory.subringInProof_14 (by exact_mod_cast K.P.starIdentity b) (K.P.starIdentity b))
theorem submoduleMatrix_10 : A 1 R = ack 6 R := rfl
attribute [local irreducible] A
variable [Fintype κ] (q : IndepCondition_2) (b : ContainsSpecialLinearImpl R) (n : Fintype.card κ ≤ R) (h : submoduleInProof_22 R η I) {P : ι → MvPolynomial κ ℂ}
  (p : ∀ i, matrixInProof_9 R (P i) ∧ eval η (P i) ≠ 0)
include q b n h p
theorem submoduleInProof_22.fderivIdentity : submoduleInProof_22 (A 6 R) (Sum.elim η fun i => (eval η (P i))⁻¹) (Sum.inl ∘ I) := by
  classical
  exact ⟨h.1, Sum.rec (fun c => (h.2 c).mono (rBound_3 6 R)) fun i => addIdentity_20 5 1 R ▸ q s κ η I _ (logLePow_3 b (rBound_3 1 R)) (n.trans (rBound_3 1 R))
    (h.mono (rBound_3 1 R)) _ (K.rangeIffLeTrans b n (evalRingHomIdentity_2 b) (p i).1 (p i).2 ((inv_mul_cancel₀ (p i).2).trans (map_one _).symm))⟩
theorem submoduleInProof_22.ext [Fintype ι] (sp : ProofCondition) (n' : Fintype.card ι ≤ R) {ν : Type} [Fintype ν] (π : ν → κ)
    {I' : Fin s → ν} (e : π ∘ I' = I) {x : ν → ℂ} (m : x ∈ Yv (η ∘ π)) (g : SiegelModularVarieties.IntegralClosureBounds.Indep (x ∘ I') (A 7 R)) :
    ∃ y ∈ Yv η, y ∘ π = x ∧ ∀ i, eval y (P i) ≠ 0 := by
  obtain ⟨ξ, rfl, e2, pr⟩ : ∃ ξ : κ ⊕ ι → ℂ, ξ ∘ .inl = η ∧ (∀ i, ξ (.inr i) * eval η (P i) = 1) ∧ submoduleInProof_22 (A 6 R) ξ (.inl ∘ I) :=
    ⟨_, rfl, fun i => inv_mul_cancel₀ (p i).2, h.fderivIdentity q b n p⟩
  subst e
  have c1 : Fintype.card (κ ⊕ ι) ≤ A 6 R := Fintype.card_sum.trans_le ((Nat.add_le_add n n').trans ((two_mul R).ge.trans
    ((Nat.mul_le_mul_right R (by omega)).trans ((K.mulLeAck_3 R).trans ((ack_le_ack (by omega) le_rfl).trans (submoduleMatrix_10.ge.trans (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) R)))))))
  obtain ⟨y, a, c⟩ := sp s _ ξ _ _ (logLePow_3 b (rBound_3 6 R)) c1 pr ν (Sum.inl ∘ π) I' rfl x m (indepInProof_15 g (addEqAck 6 R).ge)
  have a' := aevalRenameMvPolynomialMem Sum.inl a
  refine ⟨y ∘ .inl, a', c, fun i u => ?_⟩
  obtain ⟨Q, hQ⟩ : P i ∈ Set.range (map (algebraMap AlgebraicNumbersImpl ℂ)) := mem_range_map_iff_coeffs_subset.2 fun z w =>
    (mem_coeffs_iff.1 w).elim fun m v => ⟨⟨_, zMemAlgebraicNumbers ((p i).1.2 m)⟩, v.2.symm⟩
  have v : ∀ x : κ → ℂ, aeval x Q = eval x (P i) := fun x => by rw [← hQ, eval_map, aeval_def]
  have := aevalEqZero_12.1 a (X (.inr i) * rename .inl Q - 1) (by rw [map_sub, map_mul, aeval_rename, aeval_X, map_one, v, e2, sub_self])
  rw [map_sub, map_mul, aeval_rename, v, u, mul_zero, map_one, zero_sub] at this
  exact one_ne_zero (neg_eq_zero.1 this)
end PureShimuraBounds.Z
