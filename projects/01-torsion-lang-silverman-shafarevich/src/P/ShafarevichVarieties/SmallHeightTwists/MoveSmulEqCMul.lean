import P.ShafarevichVarieties.ReductionOfIdeals.ComponentsSummandData
import P.ShafarevichVarieties.RegularPluriforms.TransitionMap4
import P.ShafarevichVarieties.SmallHeightTwists.GeneralLinearGroupAlgebraicClosure
import P.ShafarevichVarieties.SmallHeightTwists.AlgebraicClosureExistsDegreeEqOfMemLifts
set_option autoImplicit false

namespace ProjectiveVarieties.D
open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.B Set
namespace subgroupInProof_6
variable {N q D : ℕ} {K : Type} [Field K] {I : Ideal (AddSubmonoidSubmoduleCarrier N K)} {G : Fin q → AddSubmonoidSubmoduleCarrier N K}

theorem moveGt (o : IdealIdentitySummandData) {g : GL (Fin N) K} (s : SubmoduleSpanCondition_36 D (move g I) G) (h : GL (Fin N) K) :
    SubmoduleSpanCondition_36 D (move (g * h) I) fun j => subst h.val (G j) := fun f => by
  have c : ∀ (a b : GL (Fin N) K) (f : AddSubmonoidSubmoduleCarrier N K), a * b = 1 → subst b.val (subst a.val f) = f := fun a b f e => by
    rw [(o.subst N K f).2.1, ← Units.val_mul, e, Units.val_one, (o.subst N K f).1]
  obtain ⟨f, rfl⟩ : ∃ f', subst h.val f' = f := ⟨_, c h⁻¹ h f (inv_mul_cancel h)⟩
  have l : Function.LeftInverse (subst (h⁻¹).val) (subst h.val) := fun f => c h h⁻¹ f (mul_inv_cancel h)
  have e := Submodule.apply_mem_span_image_iff_mem_span (s := range G) (x := f)
    (f := (aeval fun i => ∑ j, C (h.val i j) * X j : AddSubmonoidSubmoduleCarrier N K →ₐ[K] AddSubmonoidSubmoduleCarrier N K).toLinearMap) l.injective
  rw [← range_comp] at e
  rw [← (o.move N K I g).2.2.1 h, (o.move N K (move g I) h).2.1 f]
  exact (e.trans (s f)).trans (and_congr_right fun _ => ⟨(o.subst N K f).2.2.1 _ D, fun u =>
    (congrArg (·.IsHomogeneous D) (l f)).mp ((o.subst N K _).2.2.1 _ D u)⟩)

theorem spanIdentity_80 (s : SubmoduleSpanCondition_36 D I G) (m : GL (Fin q) K) : SubmoduleSpanCondition_36 D I fun j => ∑ i, C (m.val j i) * G i := fun f => by
  refine Iff.trans (SetLike.ext_iff.1 (le_antisymm (Submodule.span_le.2 (range_subset_iff.2 fun j => ?_))
    (Submodule.span_le.2 (range_subset_iff.2 fun j => ?_))) f) (s f)
  · exact (Submodule.mem_span_range_iff_exists_fun K).2 ⟨m.val j, Finset.sum_congr rfl fun i _ => smul_eq_C_mul _ _⟩
  · refine (Submodule.mem_span_range_iff_exists_fun K).2 ⟨(m⁻¹).val j, ?_⟩
    simp only [← smul_eq_C_mul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, Units.inv_mul, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]

variable [CharZero K]
theorem existsCastSubmatrix {g : Matrix (Fin N) (Fin N) ℚ} (h : SubringClosureCondition_2 g) : ∃ u : GL (Fin N) K, u.val = Matrix.of fun i j => (g i j : K) := by
  obtain ⟨g', e, -⟩ := h
  exact ⟨⟨(Rat.castHom K).mapMatrix g, (Rat.castHom K).mapMatrix g', by rw [← map_mul, e, map_one],
    by rw [← map_mul, mul_eq_one_comm.1 e, map_one]⟩, rfl⟩

theorem inj {y y' : Fin q × finsuppAntidiagUniv N D → K} (h : ringHomBound (mvPolynomialInProof_385 N D q) y = ringHomBound (mvPolynomialInProof_385 N D q) y') : y = y' := by
  have e : ∀ (y : Fin q × finsuppAntidiagUniv N D → K) i, (ringHomBound (mvPolynomialInProof_385 N D q) y i.1).coeff i.2.1 = y i := fun y i =>
    (congrArg (·.coeff i.2.1) (FinsuppAntidiagExtRatTheory.mapSumMapMonomialGt (aeval y : _ →ₐ[ℚ] K).toRingHom fun α => X (i.1, α))).trans ((matrixCondition_9.prodGt _ i.2).trans (aeval_X y i))
  funext i
  rw [← e y i, h, e]

variable {ι : Type} {n s : ℕ} {U : Fin q → AddSubmonoidSubmoduleCarrier N (MvPolynomial ι ℚ)} {ψ : Fin s → MvPolynomial ι ℚ} (o : IdealIdentitySummandData)
include o
theorem polynomialIdentity_2 [Fintype ι] (fb : CharZeroAlgebraicClosureCondition_2) (evalEqSuccAbove : ProjectiveVarietiesCondition_16) (lo : CharZeroMvPolynomialCondition_22) (singleMembership : MvPolynomialAlgebraicClosure_2) (hom : ∀ j, (U j).IsHomogeneous D) {E : Type} [Field E]
    [CharZero E] {y : ι → E} (top : IntermediateField.adjoin ℚ (range y) = ⊤) (ha : ∀ O, ValuationCondition ψ O y ↔ SubtypeCondition (N - (n + 1)) O (ringHomBound U y)) :
    (∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ y' : ι → K, InjInjectivePadicValNatData y y' → aeval y' u ≠ 0 → ¬ BaseConditionTrdegCondition n D (ringHomBound U y')) ∨ ∃ (p : ℕ) (τ : Fin p → E),
      CharZeroIntermediateFieldCondition_55 y ψ τ ∧ ∀ (u₀ : MvPolynomial ι ℚ) (w : Fin p → MvPolynomial ι ℚ), (∀ i, aeval y (w i) = aeval y u₀ * τ i) →
        ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ v : Fin p → K, ∃ c : Finset (AddSubmonoidSubmoduleCarrier (n + 1) K), ∀ y' : ι → K, InjInjectivePadicValNatData y y' →
          aeval y' (u * u₀) ≠ 0 → BaseConditionTrdegCondition n D (ringHomBound U y') → (∀ i, v i = aeval y' (w i) / aeval y' u₀) →
            ∃ z ∈ c, AlgebraicClosureBirationalCase (inrBound (gen (ringHomBound U y'))) z := by
  by_cases pxImpl : BaseConditionTrdegCondition n D (ringHomBound U y)
  swap
  · obtain ⟨u, u0, h⟩ := o.summandInProof_4 N n D E (Fin q) _ y _ top hom
    exact .inl ⟨u, u0, fun y' k ne p => pxImpl (h K y' k ne p)⟩
  obtain ⟨fa, R, _, _, x, g1, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := pxImpl
  obtain ⟨pt, -, -, up⟩ := o.effectiveInProof N D E R (Fin q) _ x fa.1 g1
  obtain ⟨⟨R', _, _, j, valuationEqMatrix⟩, up⟩ := up (AlgebraicClosure E) (algebraMap E _)
  obtain ⟨p, m, τ, π, ind, hAlgebraMapNeZero_2, differentiableOnGtEval, fr⟩ := fb N n D E R R' (Fin q) _ y _ x j top fa pt g2 continuousLinearMapInProof subgroupInProof_2 valuationEqMatrix
  refine .inr ⟨p, τ, lo E _ s p y ψ τ top (evalEqSuccAbove E _ s p m y ψ τ π top ind hAlgebraMapNeZero_2 fun O v => ?_), fun u₀ w hw => ?_⟩
  · have t : ((∀ i, y i ∈ O) ∧ SubtypeCondition (N - (n + 1)) O (ringHomBound U y)) ↔
        (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1 :=
      ⟨fun h => (ha O).2 h.2, fun h => ⟨h.1, (ha O).1 h⟩⟩
    have := fr O v
    rwa [t] at this
  · obtain ⟨u, χ, u0, h⟩ := singleMembership N n D E (Fin q) _ y _ top hom p τ u₀ w R' _ hw (up R' j continuousLinearMapInProof valuationEqMatrix).1 (valuationEqMatrix.2.2.trans g2) differentiableOnGtEval
    refine ⟨u, u0, fun v => ⟨{map (aeval v : _ →ₐ[ℚ] K).toRingHom χ}, fun y' k ne p' e => ⟨_, Finset.mem_singleton_self _, ?_⟩⟩⟩
    rw [_root_.funext e]
    exact h K y' k ne p'

theorem fixedFieldMemIcc {a : ι → MvPolynomial ((Fin N × Fin N ⊕ Fin q × Fin q) ⊕ ι) ℚ} (ijImpl : ∀ y y' : ι → K, ringHomBound U y = ringHomBound U y' → y = y')
    (h2 : ∀ (y : ι → K) γ j, ringHomBound U (matrixEqExp a γ y) j = ∑ j', C (γ (.inr (j, j'))) * subst (Matrix.of fun i i' => γ (.inl (i, i'))) (ringHomBound U y j'))
    {y : ι → K} {g : GL (Fin N) K} (sd : SubmoduleSpanCondition_36 D (move g I) (ringHomBound U y)) :
    (∀ γ ∈ matrixInl N q, ∃ g, SubmoduleSpanCondition_36 D (move g I) (ringHomBound U (matrixEqExp a (Rat.cast ∘ γ) y))) ∧
      ∀ y', (∃ g, SubmoduleSpanCondition_36 D (move g I) (ringHomBound U y')) → ∃ γ, y' = matrixEqExp a γ y := by
  refine ⟨fun γ hγ => ?_, fun y' ⟨g', flagInProof_2⟩ => ?_⟩
  · obtain ⟨h, e⟩ := existsCastSubmatrix (K := K) hγ.1
    obtain ⟨m, e'⟩ := existsCastSubmatrix (K := K) hγ.2
    have := spanIdentity_80 (moveGt o sd h) m
    rw [e, e'] at this
    rw [_root_.funext (h2 y (Rat.cast ∘ γ))]
    exact ⟨g * h, this⟩
  · have := moveGt o sd (g⁻¹ * g')
    rw [mul_inv_cancel_left] at this
    generalize g⁻¹ * g' = h at this
    choose m hm using fun j => (Submodule.mem_span_range_iff_exists_fun K).1
      ((this (ringHomBound U y' j)).2 ((flagInProof_2 _).1 (Submodule.subset_span ⟨j, rfl⟩)))
    refine ⟨Sum.elim (fun u => h.val u.1 u.2) fun u => m u.1 u.2, ijImpl _ _ (_root_.funext fun j => ?_)⟩
    rw [h2, ← hm]
    exact Finset.sum_congr rfl fun i _ => smul_eq_C_mul _ (m j i)
end subgroupInProof_6

attribute [local irreducible] mvPolynomialInProof_385 finsuppAntidiagUniv in
theorem polynomialSingleMembershipMap : IdealIdentitySummandData → CharZeroAlgebraicClosureCondition_2 → ProjectiveVarietiesCondition_16 → CharZeroMvPolynomialCondition_22 → CharZeroAdjoinCondition_3 → MvPolynomialMvPolynomialCondition_5 → CharZeroIdealCondition_7 → MvPolynomialAlgebraicClosure_2 → CharZeroIntermediateFieldCondition_28 := by
  intro o fb evalEqSuccAbove lo of polynomialInProof lb singleMembership N n d K _ _ T fg
  obtain ⟨D, q, lb⟩ := lb N n d
  obtain ⟨s, ψ, a, ac, hom, ha⟩ := polynomialInProof N (N - (n + 1)) D q
  obtain ⟨c, hc⟩ := of _ _ K s a ψ _ T ac fg (AddSubmonoidSubmoduleCarrier (n + 1) K) (fun y => BaseConditionTrdegCondition n D (ringHomBound (mvPolynomialInProof_385 N D q) y))
    (fun y χ => AlgebraicClosureBirationalCase (inrBound (gen (ringHomBound (mvPolynomialInProof_385 N D q) y))) χ) fun E _ _ y top => subgroupInProof_6.polynomialIdentity_2 o fb evalEqSuccAbove lo singleMembership hom top ((ha E).2 y).1
  refine ⟨c, fun I valuationLtOne => ?_⟩
  obtain ⟨l1, l2Impl⟩ := lb K T I valuationLtOne
  obtain ⟨h1, h2⟩ := ha K
  obtain ⟨y, ⟨g, sd⟩, χ, m, n0, R, _, _, x, t, rangeIdentity_3, r⟩ := hc {y | ∃ g, SubmoduleSpanCondition_36 D (move g I) (ringHomBound (mvPolynomialInProof_385 N D q) y)}
    ⟨fun y h => h.elim fun g sd => subgroupInProof_6.fixedFieldMemIcc o (fun _ _ => subgroupInProof_6.inj) (fun y => (h2 y).2) sd, fun O hO => by
      obtain ⟨g, G, sd, go⟩ := l2Impl O hO
      obtain ⟨y, rfl⟩ := h1 G (l1 g G sd).2.1.1
      exact ⟨y, ⟨g, sd⟩, ((h2 y).1 O).2 go⟩⟩ fun y h => h.elim fun g sd => (l1 g _ sd).2
  rw [(l1 g _ sd).1, (o.move N K I g).2.2.2.2.2.1] at rangeIdentity_3
  exact ⟨χ, m, n0, R, inferInstance, inferInstance, _, t, PrimesSubCondition.valuationStrictBound o.move rangeIdentity_3, r⟩

end ProjectiveVarieties.D
