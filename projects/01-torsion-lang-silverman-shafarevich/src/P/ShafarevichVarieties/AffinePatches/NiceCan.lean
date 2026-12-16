import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData

set_option autoImplicit false
noncomputable section

open MvPolynomial Set

namespace ProjectiveVarieties.AdjoinInsertAdjoinMapCoordZeroTheory
variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem fin {σ : Type} (f : MvPolynomial σ E) : (range f.coeff).Finite :=
  ((f.support.finite_toSet.image f.coeff).insert 0).subset (range_subset_iff.2 fun m =>
    (eq_or_ne (f.coeff m) 0).imp id fun h => ⟨m, mem_support_iff.2 h, rfl⟩)

theorem lift {σ : Type} (A : Subalgebra k E) (f : MvPolynomial σ E) (h : range f.coeff ⊆ A) : ∃ g : MvPolynomial σ A, map (A.val : A →+* E) g = f :=
  ⟨∑ m ∈ f.support, monomial m ⟨f.coeff m, h ⟨m, rfl⟩⟩, by
    rw [map_sum]
    exact (Finset.sum_congr rfl fun m _ => map_monomial _ _ _).trans f.as_sum.symm⟩

theorem finrankBound (A : Subalgebra k E) (δ : Derivation k E E) (h : ∀ x ∈ A, δ x ∈ A) : ∃ δ' : Derivation k A A, ∀ x : A, (δ' x : E) = δ x :=
  ⟨Derivation.mk' { toFun := fun x => ⟨δ x, h x x.2⟩, map_add' := fun a b => Subtype.ext (map_add δ (a : E) b), map_smul' := fun c a => Subtype.ext (δ.map_smul c (a : E)) }
    fun a b => Subtype.ext (δ.leibniz (a : E) b), fun _ => rfl⟩

theorem zeroMulIsHomogeneousOne {N n d a b : ℕ} {A J : Type} [CommRing A] {G : J → AddSubmonoidSubmoduleCarrier N A} (h : IsHomogeneousGenCondition n d a b G) : IsHomogeneousGenCondition n d 0 0 G := by
  obtain ⟨h1, h2, e, γ, -, h3⟩ := h
  refine ⟨h1, h2, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one (Fin N) A, fun K _ φ x x0 hx => ?_⟩
  obtain ⟨w, -, li, sp, -⟩ := h3 K φ x x0 hx
  exact ⟨w, 1, li, sp, one_ne_zero, fun _ _ => by simp⟩

theorem coeffMapEq_2 (tb : ElimInrCoeffCondition) {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (F : LieSubmoduleSubmoduleCondition_2 s N A) : toAffinePoint φ (valueEqZero_11 d F) = valueEqZero_11 d (map φ F) := by
  obtain ⟨⟨ε, -, hε⟩, -⟩ := tb s N d
  funext β
  ext α
  rw [toAffinePoint, hε, coeff_map, coeff_map, hε]

theorem ackBound {x z ψ w B R v : ℝ} {u u₁ p : ℕ} (hx : 0 ≤ x) (hψ : 0 ≤ ψ) (hw : 0 ≤ w) (h1 : ψ * w = 1) (h2 : w ≤ R)
    (h : x * ψ ^ (u * 1) ≤ (B * R ^ u₁ * (p * v * R)) ^ 1 * z) : x ≤ B * p * R ^ (u₁ + u + 1) * v * z := by
  rw [mul_one, pow_one] at h
  calc x = x * ψ ^ u * w ^ u := by rw [mul_assoc, ← mul_pow, h1, one_pow, mul_one]
    _ ≤ B * R ^ u₁ * (p * v * R) * z * R ^ u :=
      mul_le_mul h (pow_le_pow_left₀ hw h2 u) (pow_nonneg hw u) ((mul_nonneg hx (pow_nonneg hψ u)).trans h)
    _ = _ := by ring
end ProjectiveVarieties.AdjoinInsertAdjoinMapCoordZeroTheory

namespace ProjectiveVarieties
open AdjoinInsertAdjoinMapCoordZeroTheory
attribute [local irreducible] elimInr_3 aevalInProof elimInrMonomial valueEqZero_11

theorem boundedDegree_70 : CramerGeneratesSolutionsGlobalData → ArithmeticUnivCondition → ComputableFactorialCondition → CharZeroDerivationCondition → ProjectiveVarietiesCondition_31 → ProjectiveVarietiesCondition_37 → ProjectiveVarietiesCondition_29 → ProjectiveVarietiesCondition_26 → ProjectiveVarietiesCondition_38 → FderivMvPolynomialCondition → ProjectiveVarietiesCondition_20 → BoundedDegreeImpl → AlgebraicNumbersSubalgebraCondition := by
  intro o hvImpl genIdentity coeffIffRange pa psImpl existsIsUnitFactorial_2 pu pm sl ilImpl valuationLePow s N n d a b p E _ _ τ δ F ha hb base aMemIntermediateField inj _
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbersImpl E).injective
  obtain ⟨u, u', hvImpl⟩ := hvImpl N n d
  obtain ⟨el⟩ := o.globalInProof_3 s N (N - (n + 1)) d
  obtain ⟨u₁, ilImpl⟩ := ilImpl s N n d u u' el
  obtain ⟨t, ht⟩ := ((el.good E ⊤ F aMemIntermediateField.valueEqZero_17).1 ((o.globalInProof s N n d a b E F).1 aMemIntermediateField).2.2).2
  have castAddEqEval : mvPolynomialElimInr_2 F (el.φ t) ≠ 0 := fun q => zero_ne_one (((congrArg _ q).trans (map_zero _)).symm.trans ht)
  obtain ⟨T₀, f₀, sp⟩ := o.hMap_13 N n d a b E _ _ aMemIntermediateField.nice.1
  obtain ⟨⟨m, y, A₀, r₀, hy⟩, -⟩ := coeffIffRange AlgebraicNumbersImpl E p τ δ (insert (mvPolynomialElimInr_2 F (el.φ t))⁻¹ (T₀ ∪ (range F.coeff ∪ ⋃ i, δ i '' range F.coeff))) base
    ((f₀.union ((fin F).union (finite_iUnion fun i => (fin F).image _))).insert _)
  have submoduleSubfield_4 : range y ⊆ A₀ := r₀.gen ▸ Algebra.subset_adjoin
  have evalEqZero_3 : ∀ A : Subalgebra AlgebraicNumbersImpl E, A₀ ≤ A → ∃ F₁ : LieSubmoduleSubmoduleCondition_2 s N A, map (A.val : A →+* E) F₁ = F ∧ toAffinePoint (A.val : A →+* E) (valueEqZero_11 d F₁) = valueEqZero_11 d F ∧ IsHomogeneousGenCondition n d a b (valueEqZero_11 d F₁) := fun A h => by
    obtain ⟨F₁, e⟩ := lift A F fun x m => h (submoduleSubfield_4 (hy (.inr (.inr (.inl m)))))
    have e' := (coeffMapEq_2 o.valueEqZero_11 (d := d) _ F₁).trans (congrArg _ e)
    exact ⟨F₁, e, e', sp A _ _ Subtype.val_injective (fun x m => ⟨⟨x, h (submoduleSubfield_4 (hy (.inr (.inl m))))⟩, rfl⟩) e'⟩
  obtain ⟨F₀, -, g₀, -, -, e₀, γ₀, can⟩ := evalEqZero_3 A₀ le_rfl
  choose δ₀ hδ₀ using fun i => finrankBound A₀ (δ i) (r₀.keep i)
  let τ₀ : Fin p → A₀ := fun i => ⟨τ i, submoduleSubfield_4 (r₀.mem ⟨i, rfl⟩)⟩
  let y₀ : Fin m → A₀ := fun i => ⟨y i, submoduleSubfield_4 ⟨i, rfl⟩⟩
  obtain ⟨κ, valuationLePow⟩ := valuationLePow AlgebraicNumbersImpl E p m A₀ τ₀ δ δ₀ y₀ base r₀ hδ₀ (u₁ + u' + 1)
  obtain ⟨r, L, _, _, _, _, l₀, S₀, x, D, ω, mvPolynomialInProof_4⟩ := genIdentity s N n d a b p E τ δ F ha hb base aMemIntermediateField inj m e₀ κ y A₀ _ γ₀ r₀ g₀ can
  obtain ⟨N', d', q, e, q', l, S, G', P, z, polynomialInProof⟩ := pa AlgebraicNumbersImpl E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) aMemIntermediateField.nice.1.1 can mvPolynomialInProof_4
  obtain ⟨T₁, f₁, psImpl⟩ := psImpl AlgebraicNumbersImpl E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) aMemIntermediateField.nice.1.1 can mvPolynomialInProof_4 N' d' q e q' l S G' P z polynomialInProof
  obtain ⟨T₂, f₂, existsIsUnitFactorial_2⟩ := existsIsUnitFactorial_2 AlgebraicNumbersImpl E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) aMemIntermediateField.nice.1.1 can mvPolynomialInProof_4 N' d' q e q' l S G' P z polynomialInProof
  obtain ⟨T₃, f₃, pu⟩ := pu AlgebraicNumbersImpl E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) aMemIntermediateField.nice.1.1 can mvPolynomialInProof_4 N' d' q e q' l S G' P z polynomialInProof
  obtain ⟨filterEmb, f₄, pm⟩ := pm AlgebraicNumbersImpl E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) aMemIntermediateField.nice.1.1 can mvPolynomialInProof_4 N' d' q e q' l S G' P z polynomialInProof
  obtain ⟨c, θ, ϑ, ν, chartAtIdentity, iter⟩ := hvImpl ⟨N, n, d, N', d', r, q, e, l, S⟩ (CardZModCondition s N d) (Fin q') rfl rfl rfl
  refine ⟨N', d', r, q, e, q', u, u', l, S, c, θ, ϑ, ν, G', chartAtIdentity, polynomialInProof.evalEqZero_3, fun T submoduleInProof_51 => ?_⟩
  obtain ⟨Δ, A, hAevalGt, r₁, hT⟩ := (coeffIffRange AlgebraicNumbersImpl E p τ δ ((T ∪ (T₁ ∪ T₂ ∪ (T₃ ∪ filterEmb))) ∪ (((⋃ j, range (G' j).coeff) ∪ ⋃ β, range (P.h β).coeff) ∪
    ((⋃ β, range (P.u β).coeff) ∪ ⋃ β, ⋃ i, ⋃ j, range (P.ψ β i j).coeff))) base ((submoduleInProof_51.union ((f₁.union f₂).union (f₃.union f₄))).union
      (((finite_iUnion fun _ => fin _).union (finite_iUnion fun _ => fin _)).union ((finite_iUnion fun _ => fin _).union
        (finite_iUnion fun _ => finite_iUnion fun _ => finite_iUnion fun _ => fin _))))).2 m y A₀ r₀
  simp only [union_subset_iff, iUnion_subset_iff] at hT
  obtain ⟨⟨t0, ⟨t1, t2⟩, t3Impl, univPiFinset⟩, ⟨c1, c2⟩, c3Impl, ofNatCond⟩ := hT
  have eA : A = Algebra.adjoin AlgebraicNumbersImpl (insert (aeval τ Δ)⁻¹ (A₀ : Set E)) := by
    rw [r₁.gen, Fin.range_cons, r₀.gen, Algebra.adjoin_insert_adjoin]
  have h : A₀ ≤ A := fun w m => eA ▸ Algebra.subset_adjoin (.inr m)
  have fg : A.FG := Subalgebra.fg_def.2 ⟨_, finite_range _, r₁.gen.symm⟩
  obtain ⟨F₁, iooCarrier, g₁, hIooCarrier_4⟩ := evalEqZero_3 A h
  choose δ₁ hδ₁ using fun i => finrankBound A (δ i) (r₁.keep i)
  choose G₁ hDLeG using fun j => lift A _ (c1 j)
  choose polynomialMvPolynomial_6 submoduleGt_4 using fun β => lift A _ (c2 β)
  choose ComapIdentityIsGaloisCondition euImpl using fun β => lift A _ (c3Impl β)
  choose hGenData hValueEqZero_31 using fun β i j => lift A _ (ofNatCond β i j)
  let P₁ : GenData ⟨N, n, d, N', d', r, q, e, l, S⟩ A := ⟨polynomialMvPolynomial_6, ComapIdentityIsGaloisCondition, hGenData⟩
  have ePImpl : P₁.toAffinePoint (A.val : A →+* E) = P := by simp only [GenData.toAffinePoint, P₁, submoduleGt_4, euImpl, hValueEqZero_31]
  have hMulEqLam_2 : toAffinePoint (A.val : A →+* E) G₁ = G' := funext hDLeG
  let τ₁ : Fin p → A := fun i => Subalgebra.inclusion h (τ₀ i)
  let y₁ : Fin m → A := fun i => Subalgebra.inclusion h (y₀ i)
  let y₂ : Fin (m + 1) → A := fun i => ⟨(Fin.cons (aeval τ Δ)⁻¹ y : Fin (m + 1) → E) i, r₁.gen.ge (Algebra.subset_adjoin ⟨i, rfl⟩)⟩
  have psImpl := psImpl A τ₁ y₁ _ G₁ P₁ fg t1 (fun _ => rfl) (fun _ => rfl) g₁ hMulEqLam_2 ePImpl
  have injectiveIdentity : AddSubmonoidIterBaseInclusionData AlgebraicNumbersImpl u u' θ ϑ ν (valueEqZero_11 d F₁) G₁ P₁ := ⟨iter, zeroMulIsHomogeneousOne hIooCarrier_4, psImpl.1, psImpl.2, existsIsUnitFactorial_2 A τ₁ y₁ _ G₁ P₁ fg t2 (fun _ => rfl) (fun _ => rfl) g₁ hMulEqLam_2 ePImpl⟩
  have m1 : aevalInProof (1 : GL (Fin N) A).val F₁ = F₁ := (o.aevalInProof s N A F₁).1
  obtain ⟨B₁, ilImpl⟩ := ilImpl AlgebraicNumbersImpl E p (m + 1) A τ₁ δ δ₁ y₂ base r₁ hδ₁ N' d' r q e l S (Fin q') θ ϑ ν F₁ G₁ P₁ 1 injectiveIdentity
    ((support_map_of_injective F₁ (f := (A.val : A →+* E)) Subtype.val_injective).ge.trans (iooCarrier.symm ▸ aMemIntermediateField.valueEqZero_17)) (m1.symm ▸ zeroMulIsHomogeneousOne hIooCarrier_4)
  rw [m1] at ilImpl
  obtain ⟨B, hB⟩ := valuationLePow Δ A h δ₁ _ _ _ u u' θ ϑ ν _ G₁ P₁ (B₁ * p) hAevalGt eA (fun U Φ sh => (sl AlgebraicNumbersImpl E p (m + 1) A τ₁ δ δ₁ y₂ base r₁ hδ₁ U Φ sh).1) injectiveIdentity
    (pu A τ₁ y₁ _ G₁ P₁ fg t3Impl (fun _ => rfl) (fun _ => rfl) g₁ hMulEqLam_2 ePImpl) (pm A τ₁ y₁ _ G₁ P₁ fg univPiFinset (fun _ => rfl) (fun _ => rfl) g₁ hMulEqLam_2 ePImpl) fun φ R v R1Impl hR => by
      have le : ∀ w : A, (w : E) ∈ range y → ‖φ w‖ ≤ R := fun w ⟨i, e⟩ => (show y₁ i = w from Subtype.ext e) ▸ hR i
      have cf : ∀ α, (F₁.coeff α : E) = F.coeff α := fun α => iooCarrier ▸ (coeff_map (A.val : A →+* E) F₁ α).symm
      rcases eq_or_ne v 0 with rfl | v0
      · rw [powGt_2, MultilinearMap.map_coord_zero _ 0 (by simp [differentiableOnGtFderiv])]
        simp
      have p0 : 0 < p := Nat.pos_of_ne_zero fun e => v0 (funext fun i => (e ▸ i : Fin 0).elim0)
      have w : mvPolynomialElimInr_2 F₁ (el.φ t) * ⟨(mvPolynomialElimInr_2 F (el.φ t))⁻¹, h (submoduleSubfield_4 (hy (.inl rfl)))⟩ = 1 := Subtype.ext (by
        have := ((o.aevalInProof s N A F₁).2.2.2.2.2.1 E (A.val : A →+* E)).2.2.2.1 (el.φ t)
        rw [iooCarrier] at this
        exact (congrArg (· * _) this.symm).trans (mul_inv_cancel₀ castAddEqEval))
      refine ackBound (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (by rw [← norm_mul, ← map_mul, w, map_one, norm_one]) (le _ (hy (.inl rfl)))
        (ilImpl φ t 1 ![v] R (p * ‖v‖ * R) R1Impl (by have := norm_pos_iff.2 v0; positivity) fun α => ⟨le _ (hy (.inr (.inr (.inl ⟨α, (cf α).symm⟩)))), fun i => ?_⟩)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖v‖ * R) fun j _ => ?_).trans_eq (by simp [mul_assoc]))
      rw [norm_mul, Subsingleton.elim i 0]
      exact mul_le_mul (norm_le_pi_norm v j) (le _ (hy (.inr (.inr (.inr (mem_iUnion.2 ⟨j, _, ⟨α, rfl⟩, by rw [hδ₁, cf]⟩)))))) (norm_nonneg _) (norm_nonneg _)
  exact ⟨m + 1, A, τ₁, y₂, δ₁, F₁, G₁, P₁, B, rfl, r₁, t0, hδ₁, iooCarrier, hMulEqLam_2, injectiveIdentity, hB⟩

end ProjectiveVarieties
