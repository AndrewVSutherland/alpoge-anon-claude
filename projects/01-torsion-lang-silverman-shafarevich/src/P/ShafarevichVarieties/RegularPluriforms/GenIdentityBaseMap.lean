import P.ShafarevichVarieties.RegularPluriforms.TangentTangentSmoothHypersurfaces
import P.ShafarevichVarieties.AffinePatches.NiceCan

set_option autoImplicit false
noncomputable section

open MvPolynomial Set

namespace ProjectiveVarieties.B
open AdjoinInsertAdjoinMapCoordZeroTheory

theorem logHeightDistinct.fderivEqAdd {N : ℕ} {A E J : Type} [CommRing A] [CommRing E] (f : A →+* E) (G : J → AddSubmonoidSubmoduleCarrier N A) (q : MvPolynomial (J × (Fin N →₀ ℕ)) ℤ) : mvPolynomialInProof_133 (toAffinePoint f G) q = f (mvPolynomialInProof_133 G q) :=
  RingHom.congr_fun (show mvPolynomialInProof_133 (toAffinePoint f G) = f.comp (mvPolynomialInProof_133 G) from MvPolynomial.ringHom_ext (fun c => by simp) fun u => by simp [mvPolynomialInProof_133, toAffinePoint, coeff_map]) q

theorem genIdentityBaseMap : RingsProductRootAdaptData → AddSubmonoidCondition_2 → SubalgebraAlgebraicNumbersCondition → ProjectiveVarietiesCondition_39 → ProjectiveVarietiesCondition_33 → ProjectiveVarietiesCondition_34 → ProjectiveVarietiesCondition_35 → ProjectiveVarietiesCondition_19 → ProjectiveVarietiesCondition_10 → ProjectiveVarietiesCondition_22 → AlgebraicNumbersCondition_6 := by
  intro o hvImpl genIdentity pa psImpl existsIsUnitFactorial_2 pm pu el ilImpl N n d p E R J H _ _ _ _ _ _ τ δ G x₀ base dim aMemIntermediateField gt va finsuppAntidiagIffDegree _
  obtain ⟨u, u', hvImpl⟩ := hvImpl N n d
  obtain ⟨el⟩ := el N (N - (n + 1)) d J
  obtain ⟨u₁, ilImpl⟩ := ilImpl N n d u u' J el
  choose T₀ f₀ sp using fun h => o.hMap_13 N n d 0 0 E _ _ (finsuppAntidiagIffDegree h).1
  obtain ⟨t, ht⟩ := ((el.good E ⊤ _ (finsuppAntidiagIffDegree none).1.1).1 (by
    have s : Function.Surjective (⊤ : ValuationSubring E).subtype := fun a => ⟨⟨a, ValuationSubring.mem_top a⟩, rfl⟩
    choose G₀ e using fun j => map_surjective _ s (G none j)
    refine ⟨G₀, funext e, fun K _ φ x h => ?_⟩
    obtain ⟨ι, κ, g, -, w⟩ := (sp none _ _ G₀ Subtype.val_injective (fun a _ => s a) (funext e)).2.1 K φ x h
    exact ⟨ι, κ, right_ne_zero_of_mul (eval₂_mul φ x ▸ w)⟩)).2
  have castAddEqEval : mvPolynomialInProof_133 (G none) (el.φ t) ≠ 0 := fun q => zero_ne_one (((congrArg _ q).trans (map_zero _)).symm.trans ht)
  obtain ⟨⟨m, y, A₀, r₀, hy⟩, -⟩ := o.rings AlgebraicNumbersImpl E p τ δ (insert (mvPolynomialInProof_133 (G none) (el.φ t))⁻¹ ((⋃ h, T₀ h) ∪ ((⋃ h, ⋃ j, range (G h j).coeff) ∪ ⋃ i, ⋃ j, δ i '' range (G none j).coeff))) base
    (((finite_iUnion f₀).union ((finite_iUnion fun _ => finite_iUnion fun _ => fin _).union (finite_iUnion fun i => finite_iUnion fun _ => (fin _).image _))).insert _)
  simp only [insert_subset_iff, union_subset_iff, iUnion_subset_iff] at hy
  obtain ⟨y1Impl, y2, hRLeY, maxInProof⟩ := hy
  have submoduleSubfield_4 : range y ⊆ A₀ := r₀.gen ▸ Algebra.subset_adjoin
  have evalEqZero_3 : ∀ A : Subalgebra AlgebraicNumbersImpl E, A₀ ≤ A → ∀ h, ∃ F₁ : J → AddSubmonoidSubmoduleCarrier N A, toAffinePoint (A.val : A →+* E) F₁ = G h ∧ IsHomogeneousGenCondition n d 0 0 F₁ := fun A l h => by
    choose F₁ e using fun j => lift A (G h j) fun x m => l (submoduleSubfield_4 (hRLeY h j m))
    exact ⟨F₁, funext e, sp h A _ _ Subtype.val_injective (fun x m => ⟨⟨x, l (submoduleSubfield_4 (y2 h m))⟩, rfl⟩) (funext e)⟩
  choose δ₀ hδ₀ using fun i => finrankBound A₀ (δ i) (r₀.keep i)
  let τ₀ : Fin p → A₀ := fun i => ⟨τ i, submoduleSubfield_4 (r₀.mem ⟨i, rfl⟩)⟩
  let y₀ : Fin m → A₀ := fun i => ⟨y i, submoduleSubfield_4 ⟨i, rfl⟩⟩
  obtain ⟨κ, valuationLePow⟩ := o.bounded AlgebraicNumbersImpl E p m A₀ τ₀ δ δ₀ y₀ base r₀ hδ₀ (u₁ + u' + 1)
  obtain ⟨r, L, _, _, _, _, η, D, ω, x, arrGt, pMemIdeal, int⟩ := genIdentity N n d p E R J H τ δ G x₀ base dim aMemIntermediateField gt va finsuppAntidiagIffDegree m κ y A₀ r₀ fun j α => submoduleSubfield_4 (hRLeY none j ⟨α, rfl⟩)
  obtain ⟨N', d', q, e, q', l, S, G', P, z, polynomialInProof⟩ := pa AlgebraicNumbersImpl E L J n r m p κ τ δ y A₀ η D ω base r₀ arrGt N d (Option H) G x pMemIdeal
  choose T₁ f₁ psImpl using fun h h' => psImpl AlgebraicNumbersImpl E L J n r m p κ τ δ y A₀ η D ω base r₀ arrGt N d N' d' q e q' l S (G h) (x h) (x h') G' (P h) (P h') z (pMemIdeal h) (polynomialInProof h) (polynomialInProof h')
  choose T₂ f₂ existsIsUnitFactorial_2 using fun h => existsIsUnitFactorial_2 AlgebraicNumbersImpl E L J n r m p κ τ δ y A₀ η D ω base r₀ arrGt N d N' d' q e q' l S (G h) (x h) (x h) G' (P h) (P h) z (pMemIdeal h) (polynomialInProof h) (polynomialInProof h)
  obtain ⟨T₃, f₃, pu⟩ := pu AlgebraicNumbersImpl E L J n r m p κ τ δ y A₀ η D ω base r₀ arrGt N d N' d' q e q' l S _ _ _ G' _ _ z (pMemIdeal none) (polynomialInProof none) (polynomialInProof none)
  obtain ⟨filterEmb, f₄, pm⟩ := pm AlgebraicNumbersImpl E L J n r m p κ τ δ y A₀ η D ω base r₀ arrGt N d N' d' q e q' l S _ _ _ G' _ _ z (pMemIdeal none) (polynomialInProof none) (polynomialInProof none)
  obtain ⟨c, θ, ϑ, ν, chartAtIdentity, iter, statement_eq_proof_type⟩ := hvImpl ⟨N, n, d, N', d', r, q, e, l, S⟩ J (Fin q') rfl rfl rfl
  refine ⟨N', d', r, q, e, q', u, u', l, S, c, θ, ϑ, ν, G', chartAtIdentity, (polynomialInProof none).evalEqZero_3, statement_eq_proof_type, fun T submoduleInProof_51 => ?_⟩
  obtain ⟨Δ, A, hAevalGt, r₁, hT⟩ := (o.rings AlgebraicNumbersImpl E p τ δ ((T ∪ (((⋃ h, ⋃ h', T₁ h h') ∪ ⋃ h, T₂ h) ∪ (T₃ ∪ filterEmb))) ∪ (((⋃ j, range (G' j).coeff) ∪ ⋃ h, ⋃ β, range ((P h).h β).coeff) ∪
    ((⋃ h, ⋃ β, range ((P h).u β).coeff) ∪ ⋃ h, ⋃ β, ⋃ i, ⋃ j, range ((P h).ψ β i j).coeff))) base ((submoduleInProof_51.union (((finite_iUnion fun h => finite_iUnion (f₁ h)).union (finite_iUnion f₂)).union
      (f₃.union f₄))).union (((finite_iUnion fun _ => fin _).union (finite_iUnion fun _ => finite_iUnion fun _ => fin _)).union ((finite_iUnion fun _ => finite_iUnion fun _ => fin _).union
        (finite_iUnion fun _ => finite_iUnion fun _ => finite_iUnion fun _ => finite_iUnion fun _ => fin _))))).2 m y A₀ r₀
  simp only [union_subset_iff, iUnion_subset_iff] at hT
  obtain ⟨⟨t0, ⟨t1, t2⟩, t3Impl, univPiFinset⟩, ⟨c1, c2⟩, c3Impl, ofNatCond⟩ := hT
  have eA : A = Algebra.adjoin AlgebraicNumbersImpl (insert (aeval τ Δ)⁻¹ (A₀ : Set E)) := by
    rw [r₁.gen, Fin.range_cons, r₀.gen, Algebra.adjoin_insert_adjoin]
  have h : A₀ ≤ A := fun w m => eA ▸ Algebra.subset_adjoin (.inr m)
  have fg : A.FG := Subalgebra.fg_def.2 ⟨_, finite_range _, r₁.gen.symm⟩
  choose F₁ g₁ hIooCarrier_4 using evalEqZero_3 A h
  choose δ₁ hδ₁ using fun i => finrankBound A (δ i) (r₁.keep i)
  choose G₁ hDLeG using fun j => lift A _ (c1 j)
  choose polynomialMvPolynomial_6 submoduleGt_4 using fun g β => lift A _ (c2 g β)
  choose ComapIdentityIsGaloisCondition euImpl using fun g β => lift A _ (c3Impl g β)
  choose hGenData hValueEqZero_31 using fun g β i j => lift A _ (ofNatCond g β i j)
  let P₁ : Option H → GenData ⟨N, n, d, N', d', r, q, e, l, S⟩ A := fun g => ⟨polynomialMvPolynomial_6 g, ComapIdentityIsGaloisCondition g, hGenData g⟩
  have ePImpl : ∀ g, (P₁ g).toAffinePoint (A.val : A →+* E) = P g := fun g => by simp only [GenData.toAffinePoint, P₁, submoduleGt_4, euImpl, hValueEqZero_31]
  have hMulEqLam_2 : toAffinePoint (A.val : A →+* E) G₁ = G' := funext hDLeG
  let τ₁ : Fin p → A := fun i => Subalgebra.inclusion h (τ₀ i)
  let y₁ : Fin m → A := fun i => Subalgebra.inclusion h (y₀ i)
  let y₂ : Fin (m + 1) → A := fun i => ⟨(Fin.cons (aeval τ Δ)⁻¹ y : Fin (m + 1) → E) i, r₁.gen.ge (Algebra.subset_adjoin ⟨i, rfl⟩)⟩
  have psImpl := fun g g' => psImpl g g' A τ₁ y₁ _ G₁ _ _ fg (t1 g g') (fun _ => rfl) (fun _ => rfl) (g₁ g) hMulEqLam_2 (ePImpl g) (ePImpl g')
  have injectiveIdentity : ∀ g, AddSubmonoidIterBaseInclusionData AlgebraicNumbersImpl u u' θ ϑ ν (F₁ g) G₁ (P₁ g) := fun g =>
    ⟨iter, hIooCarrier_4 g, (psImpl g g).1, (psImpl g g).2.1, existsIsUnitFactorial_2 g A τ₁ y₁ _ G₁ _ _ fg (t2 g) (fun _ => rfl) (fun _ => rfl) (g₁ g) hMulEqLam_2 (ePImpl g) (ePImpl g)⟩
  obtain ⟨B₁, ilImpl⟩ := ilImpl AlgebraicNumbersImpl E p (m + 1) A τ₁ δ δ₁ y₂ base r₁ hδ₁ N' d' r q e l S (Fin q') θ ϑ ν _ G₁ _ (injectiveIdentity none)
  obtain ⟨B, hB⟩ := valuationLePow Δ A h δ₁ _ _ _ u u' θ ϑ ν _ G₁ _ (B₁ * p) hAevalGt eA (fun U Φ sh => (o.hMap_31 AlgebraicNumbersImpl E p (m + 1) A τ₁ δ δ₁ y₂ base r₁ hδ₁ U Φ sh).1) (injectiveIdentity none)
    (pu A τ₁ y₁ _ G₁ _ _ fg t3Impl (fun _ => rfl) (fun _ => rfl) (g₁ none) hMulEqLam_2 (ePImpl none) (ePImpl none) ⟨evalEqZero_3 A₀ le_rfl none, int⟩)
    (pm A τ₁ y₁ _ G₁ _ _ fg univPiFinset (fun _ => rfl) (fun _ => rfl) (g₁ none) hMulEqLam_2 (ePImpl none) (ePImpl none)) fun φ R v R1Impl hR => by
      have le : ∀ w : A, (w : E) ∈ range y → ‖φ w‖ ≤ R := fun w ⟨i, e⟩ => (show y₁ i = w from Subtype.ext e) ▸ hR i
      have cf : ∀ j α, ((F₁ none j).coeff α : E) = (G none j).coeff α := fun j α => g₁ none ▸ (coeff_map (A.val : A →+* E) (F₁ none j) α).symm
      rcases eq_or_ne v 0 with rfl | v0
      · rw [powGt_2, MultilinearMap.map_coord_zero _ 0 (by simp [differentiableOnGtFderiv])]
        simp
      have p0 : 0 < p := Nat.pos_of_ne_zero fun e => v0 (funext fun i => (e ▸ i : Fin 0).elim0)
      have w : mvPolynomialInProof_133 (F₁ none) (el.φ t) * ⟨(mvPolynomialInProof_133 (G none) (el.φ t))⁻¹, h (submoduleSubfield_4 y1Impl)⟩ = 1 := Subtype.ext (by
        have := logHeightDistinct.fderivEqAdd (A.val : A →+* E) (F₁ none) (el.φ t)
        rw [g₁] at this
        exact (congrArg (· * _) this.symm).trans (mul_inv_cancel₀ castAddEqEval))
      refine ackBound (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (by rw [← norm_mul, ← map_mul, w, map_one, norm_one]) (le _ y1Impl)
        (ilImpl φ t 1 ![v] R (p * ‖v‖ * R) R1Impl (by have := norm_pos_iff.2 v0; positivity) fun g α => ⟨le _ (hRLeY none g ⟨α, (cf g α).symm⟩), fun i => ?_⟩)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖v‖ * R) fun j _ => ?_).trans_eq (by simp [mul_assoc]))
      rw [norm_mul, Subsingleton.elim i 0]
      exact mul_le_mul (norm_le_pi_norm v j) (le _ (maxInProof j g ⟨_, ⟨α, rfl⟩, by rw [hδ₁, cf]⟩)) (norm_nonneg _) (norm_nonneg _)
  exact ⟨m + 1, A, τ₁, y₂, δ₁, F₁, G₁, P₁, B, rfl, r₁, t0, hδ₁, hMulEqLam_2, fun g => ⟨g₁ g, injectiveIdentity g, (psImpl none g).2.2⟩, hB⟩

end ProjectiveVarieties.B
