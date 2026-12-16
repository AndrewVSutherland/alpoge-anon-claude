module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.MvPolynomialIsHomogeneousCondition6Mono
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition_3
open MvPolynomial Arithmetic.V.EffectiveForm

theorem algebraMapIdentity_221 {E Ω ι : Type} [Field E] [IsAlgClosed E] [CharZero E] [Field Ω] [Algebra E Ω]
    (W : ι → Ω) (Xb : ι → E) (hspec : MvPolynomialAevalCondition_3 E W Xb) {M : ℕ}
    (hrel : ∀ h : MvPolynomial ι ℤ, Bounded M h → aeval Xb h = 0 → aeval W h = 0) (j : ι)
    (hj : Exceptional M fun _ : Unit => Xb j) : W j = algebraMap E Ω (Xb j) := by
  obtain ⟨H, hH0, boundedDegree_138, cardFinset⟩ := hj
  have h1 : aeval W (rename (fun _ : Unit => j) H) = 0 :=
    hrel _ (boundedDegree_138.rename _) (by rw [aeval_rename]; exact cardFinset)
  rw [aeval_rename] at h1
  have hint : IsIntegral E (W j) := by
    refine IsAlgebraic.isIntegral (not_not.1 fun htrImpl => hH0 ?_)
    have hind : AlgebraicIndependent E fun _ : Unit => W j := algebraicIndependent_unique_type_iff.2 htrImpl
    have h2 : aeval (fun _ : Unit => W j) (MvPolynomial.map (algebraMap ℤ E) H) = 0 := by
      rw [aeval_map_algebraMap]; exact h1
    have h3 := algebraicIndependent_iff.1 hind _ h2
    exact MvPolynomial.map_injective _ (RingHom.injective_int _) (by rw [h3, map_zero])
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one E _
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hint))
  have h2 := hspec (X j - C c) (by rw [map_sub, aeval_X, aeval_C, hc, sub_self])
  rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at h2
  rw [← hc, h2]
  rfl

theorem aevalIdentity_37 {k L : Type} [Field k] [CommRing L] [Algebra k L] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) (y : Fin (r + 1) → L) :
    aeval y (GeneratedCotangent.specialise θ q) = aeval (fun o : Option (Fin (r + 1)) => o.elim (algebraMap k L θ) y) q := by
  rw [GeneratedCotangent.specialise]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp]

theorem aevalCondition_2 (S : UltrafilterTendstoTendstoCharZero) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {w : Fin (S.r + 1) → S.E}
    (ho : S.ω.AevalCondition o ξ) (h : MvPolynomialAevalCondition_3 S.E ξ w) : S.ω.AevalCondition o w := by
  refine ⟨ho.1, ?_, fun i => ?_⟩
  · have := h (X o - 1) (by rw [map_sub, aeval_X, map_one, ho.2.1, sub_self])
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at this
  · have e : ∀ {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (x : Fin (S.r + 1) → L),
        aeval x (MvPolynomial.map (algebraMap S.k S.E) (S.ρ i)) = aeval x (S.ρ i) := fun x =>
      aeval_map_algebraMap _ _ _
    have := h _ (by rw [e, ho.2.2 i])
    rwa [e] at this

theorem arithmeticActionIdentity_30 (S : UltrafilterTendstoTendstoCharZero) (σ : S.E ≃ₐ[S.k] S.E) (j : ℕ) : S.arithmeticActionImpl σ ^ j = S.arithmeticActionImpl (σ ^ j) := by
  induction j with
  | zero => rw [pow_zero, pow_zero, S.arithmeticActionEqEval]
  | succ j ih => rw [pow_succ, ih, pow_succ, S.arithmeticActionIdentity]

theorem arithmeticActionGtRep (S : UltrafilterTendstoTendstoCharZero) (σ : S.E ≃ₐ[S.k] S.E) {x : S.G.Point S.E} {w : Fin (S.r + 1) → S.E} (h : x.SrcCompatAevalIffTgtData w) :
    (S.arithmeticActionImpl σ x).SrcCompatAevalIffTgtData fun l => σ (w l) :=
  S.G.pointGtHIdentityGt S.homogeneous (σ : S.E →ₐ[S.k] S.E) h

theorem mapOneMapZeroGt (S : UltrafilterTendstoTendstoCharZero) (σ : S.E ≃ₐ[S.k] S.E) {o : Fin (S.r + 1)} {w : Fin (S.r + 1) → S.E}
    (ho : S.ω.AevalCondition o w) : S.ω.AevalCondition o fun l => σ (w l) := by
  refine ⟨ho.1, show σ (w o) = 1 by rw [ho.2.1, map_one], fun i => ?_⟩
  rw [← AlgHom.coe_ofClass σ, ← MvPolynomial.comp_aeval_apply]
  exact (congrArg σ (ho.2.2 i)).trans (map_zero σ)

theorem aevalConditionGt (S : UltrafilterTendstoTendstoCharZero) {g : ℕ} {θ : S.k} (hS : S.GenCardCondition g θ) {Ω₁ ι : Type} [Field Ω₁]
    [Algebra S.k Ω₁] (W : ι → Ω₁) (Xb : ι → S.E) {M : ℕ} (hGLeM : 2 + g ≤ M)
    (hrel : ∀ h : MvPolynomial ι ℤ, Bounded M h → aeval Xb h = 0 → aeval W h = 0) (vecInProof : ι)
    (hAlgebraMapIdentity_22 : W vecInProof = algebraMap S.k Ω₁ θ) (hLogBound_91 : Xb vecInProof = algebraMap S.k S.E θ) (evalEqUniv : Fin (S.r + 1) → ι)
    {o : Fin (S.r + 1)} (ho : S.ω.AevalCondition o fun l => Xb (evalEqUniv l)) : S.ω.AevalCondition o fun l => W (evalEqUniv l) := by
  obtain ⟨_, ⟨-, -, -, -, -, -, hLogEqS, -⟩, -⟩ := hS
  refine ⟨ho.1, ?_, fun i => ?_⟩
  · have h1 : Xb (evalEqUniv o) = 1 := ho.2.1
    have h := hrel (X (evalEqUniv o) - 1) (((boundedDegreeMvPolynomial _).intermediateFieldGt (boundedDegreeMvPolynomial_2 _)).mono (by omega))
      (by rw [map_sub, aeval_X, map_one, h1, sub_self])
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  · obtain ⟨q, hq, hqe⟩ := hLogEqS i
    let f : Option (Fin (S.r + 1)) → ι := fun o' => o'.elim vecInProof evalEqUniv
    have e : ∀ {L : Type} [Field L] [Algebra S.k L] (v : ι → L), v vecInProof = algebraMap S.k L θ →
        aeval v (rename f q) = aeval (fun l => v (evalEqUniv l)) (S.ρ i) := by
      intro L _ _ v hvImpl
      rw [aeval_rename, ← hqe, aevalIdentity_37]
      refine congrArg (fun y => aeval y q) (funext fun o' => ?_)
      cases o' <;> simp [f, hvImpl]
    have h := hrel (rename f q) ((hq.rename f).mono (by omega)) (by rw [e Xb hLogBound_91, ho.2.2 i])
    rwa [e W hAlgebraMapIdentity_22] at h

end Corollaries.LogCotangent.GPointConditionCondition_3
