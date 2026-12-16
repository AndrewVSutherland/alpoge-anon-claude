import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.AlternantForms.UnionBasic
import P.ShafarevichVarieties.RegularPluriforms.TranscendentalAlgebraMap
set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces Matrix
open SmoothHypersurfaces.LieSubmoduleSubmoduleCondition (existsInjInjective_2)

namespace ProjectiveVarieties
namespace DetSmulInvMulVecEqCramerOneApplyNeTheory
variable {k E : Type} [Field k] [Field E] [Algebra k E] {s N n d p a b : ℕ}

theorem zeroMulIsHomogeneousOne {J : Type} {G : J → AddSubmonoidSubmoduleCarrier N E} (h : IsHomogeneousGenCondition n d a b G) : IsHomogeneousGenCondition n d 0 0 G := by
  obtain ⟨h1, h2, e, γ, -, h3⟩ := h
  refine ⟨h1, h2, 0, fun _ _ => 1, fun _ _ => by rw [zero_mul]; exact isHomogeneous_one _ _, fun k _ φ x x0 hx => ?_⟩
  obtain ⟨w, c, li, sp, -⟩ := h3 k φ x x0 hx
  exact ⟨w, 1, li, sp, one_ne_zero, fun l S => by simp⟩

theorem aevalEqZero_180 (g : Matrix (Fin N) (Fin N) E) : aevalInProof g (0 : LieSubmoduleSubmoduleCondition_2 s N E) = 0 := map_zero (aeval _)

attribute [local irreducible] elimInr_3 aevalInProof elimInrMonomial

theorem all {G : LieSubmoduleSubmoduleCondition_2 s N E} (hG : SupportElimInrCondition d G) (Q : E → Prop) (q0 : Q 0) (h : ∀ α : elimInr_3 s N d, Q (G.coeff α.1)) (α) :
    Q (G.coeff α) := by
  by_cases m : α ∈ elimInr_3 s N d
  · exact h ⟨α, m⟩
  · rw [notMem_support_iff.1 fun h' => m (hG h')]
    exact q0

theorem adjoinEqTop (constantCoeffEqAdd : AevalCondition_4) {τ : Fin p → E} {δ : Fin p → Derivation k E E} (bs : ElimInrCondition τ δ) {F : LieSubmoduleSubmoduleCondition_2 s N E}
    (inj : ∀ (D : Derivation k E E) Y, supportMonomial_4 D F = instMulActionInProof Y F → D = 0) (g : GL (Fin N) E) (v : Fin p → E)
    (hvImpl : ∀ α, ∑ a, v a * δ a ((aevalInProof g.val F).coeff α) = 0) : v = 0 := by
  have ap : ∀ x, (∑ a, v a • δ a : Derivation k E E) x = ∑ a, v a * δ a x := fun x => by
    have := map_sum (Derivation.coeFnAddMonoidHom : Derivation k E E →+ E → E) (fun a => v a • δ a) Finset.univ
    exact (congrFun this x).trans (Finset.sum_apply _ _ _)
  generalize (∑ a, v a • δ a : Derivation k E E) = D at ap
  obtain ⟨c1, -, -, c2⟩ := (constantCoeffEqAdd s N E (aevalInProof g.val F)).2.2.2.2.2.2.2.2.2 k D
  have z : supportMonomial_4 D (aevalInProof g.val F) = 0 := MvPolynomial.ext _ _ fun α => (c1 α).trans ((ap _).trans (hvImpl α))
  have e := c2 g⁻¹
  rw [z, aevalEqZero_180, zero_add, (constantCoeffEqAdd s N E F).2.1, Units.mul_inv, (constantCoeffEqAdd s N E F).1] at e
  funext b
  have := ap (τ b)
  rw [inj _ _ e] at this
  simpa [bs.dual] using this.symm

end DetSmulInvMulVecEqCramerOneApplyNeTheory
open DetSmulInvMulVecEqCramerOneApplyNeTheory
attribute [local irreducible] elimInr_3 aevalInProof elimInrMonomial

theorem starIdentityIdealMap : CramerGeneratesSolutionsGlobalData → CharZeroIntermediateFieldCondition_4 → AlgebraicNumbersSubalgebraCondition → SubalgebraDerivationCondition_2 → MatrixCondition_18 → SpacePtsConditionCondition_3 → IsAlgClosedMatrixConditionCondition → ValuationSubringOverCondition_9 := by
  intro o natDegreeEqQ starIdentity_2 cl logLeNatAbs subInProof_11 idealInProof_2 s N n d a₀ b₀ p E _ _ τ δ F a0 b0Impl bs aMemIntermediateField inj J _ h hp
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbersImpl E).injective
  obtain ⟨_⟩ : Nonempty (Algebra AlgebraicNumbersImpl ℂ) := supIdentity
  have := Fintype.ofFinite J
  have constantCoeffEqAdd := o.aevalInProof
  obtain ⟨e⟩ := o.globalInProof_3 s N (N - (n + 1)) d
  obtain ⟨N', d', r, q, e', q', u, u', l, S, c, θ, ϑ, ν, G', idealIdentity, instFam, rings⟩ := starIdentity_2 s N n d a₀ b₀ p E τ δ F a0 b0Impl bs aMemIntermediateField inj
  obtain ⟨hIdealIdentity_97, f₇, h₇⟩ := cl N' (r * n) d' p (Fin q') c θ AlgebraicNumbersImpl E G' idealIdentity instFam
  have gj := fun j => (((o.globalInProof s N n d a₀ b₀ E F).1 aMemIntermediateField).1 (h j)).1
  choose T f hT' using fun j => o.hMap_13 N n d 0 0 E _ _ (zeroMulIsHomogeneousOne (gj j).nice.1)
  obtain ⟨q₀, A', ε, D, z, lc, evalEqFderiv⟩ := natDegreeEqQ AlgebraicNumbersImpl E p τ hIdealIdentity_97 bs.fg bs.basis f₇
  have ex : ∀ (D : Derivation AlgebraicNumbersImpl E E) x, D x = ∑ a, D (τ a) * δ a x := fun D x =>
    (((o.smoothHypersurfaces AlgebraicNumbersImpl E).2.2 E).2 p τ δ bs.basis bs.dual D x).trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  choose g hg using fun μ => (lc μ).1
  obtain ⟨L, hL⟩ : ∃ L : J → (Fin p → elimInr_3 s N d) → Matrix (Fin p) (Fin p) E,
      ∀ j α, (of fun a b => δ a ((aevalInProof (h j).val F).coeff (α b).1))⁻¹ = L j α := ⟨_, fun _ _ => rfl⟩
  obtain ⟨m, A, τ₁, y, δ₁, F₁, G₁, P, B, hPowIdentity_20, ring, hT, hδ, iooCarrier, hDLeG, injectiveIdentity, valuationLePow⟩ := rings ((⋃ μ, (g μ : Set E)) ∪
    (Set.range fun μ => (ε μ)⁻¹) ∪ (Set.range fun x : Fin q₀ × Fin p × Fin p => D x.1 x.2.1 (τ x.2.2)) ∪
    (Set.range fun x : (J × (Fin p → elimInr_3 s N d)) × Fin p × Fin p => L x.1.1 x.1.2 x.2.1 x.2.2) ∪
    (Set.range fun x : J × Fin N × Fin N => (h x.1).val x.2.1 x.2.2) ∪
    (Set.range fun x : J × Fin N × Fin N => ((h x.1)⁻¹).val x.2.1 x.2.2) ∪ hIdealIdentity_97 ∪ ⋃ j, T j)
    ((((((((Set.finite_iUnion fun μ => (g μ).finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)).union f₇).union (Set.finite_iUnion f))
  subst hPowIdentity_20
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.iUnion_subset_iff] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, t3Impl⟩, univPiFinset⟩, powBoundInProof_10⟩, submoduleIffSubalgebra⟩, t8⟩, t10⟩ := hT
  have hF' : SupportElimInrCondition d F₁ := fun α hα => aMemIntermediateField.valueEqZero_17 (by
    rwa [← iooCarrier, support_map_of_injective F₁ (f := (A.val : A →+* E)) Subtype.val_injective])
  choose h' submoduleGt_4 using fun j => existsInjInjective_2 A (h j) (fun a b => powBoundInProof_10 (j, a, b)) fun a b => submoduleIffSubalgebra (j, a, b)
  have em : ∀ j, MvPolynomial.map (A.val : A →+* E) (aevalInProof (h' j).val F₁) = aevalInProof (h j).val F := fun j => by
    rw [((constantCoeffEqAdd s N A F₁).2.2.2.2.2.1 E _).1, submoduleGt_4, iooCarrier]
  have hSupportMonomialIdentity_2 := logLeNatAbs AlgebraicNumbersImpl E p m A τ₁ δ δ₁ y bs ring hδ ⟨N, n, d, N', d', r, q, e', l, S⟩ (CardZModCondition s N d) (Fin q')
  obtain ⟨M, M0, M1Impl, M2⟩ : ∃ M : Option (Fin q₀ ⊕ J × Fin e.t × (Fin p → elimInr_3 s N d)) → Matrix (Fin p) (Fin p) A,
      M none = 1 ∧ (∀ μ a b, (M (some (.inl μ)) a b : E) = D μ a (τ₁ b)) ∧
        ∀ j t α a b, (M (some (.inr (j, t, α))) a b : E) = L j α a b :=
    ⟨fun x => x.elim 1 (Sum.elim (fun μ => of fun a b => ⟨_, t3Impl (μ, a, b)⟩)
      fun x => of fun a b => ⟨_, univPiFinset ((x.1, x.2.2), a, b)⟩), rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  have key : ∀ x, ∃ (w : ℕ) (a : Fin w → A) (b : A), InfinitePlaceFinitePlaceCondition_2 ϑ ν δ₁ G₁ P (M x) a b ∧ x.elim (IsUnit b) fun x =>
      ∀ O : ValuationSubring E, x.elim (fun μ => ∀ a ∈ A' μ, a ∈ O) (fun x =>
        O.valuation (mvPolynomialElimInr_2 (aevalInProof (h x.1).val F) (e.φ x.2.1)) = 1 ∧ ∀ α, (aevalInProof (h x.1).val F).coeff α ∈ O ∧
          ∀ i, ∑ c, L x.1 x.2.2 i c * δ c ((aevalInProof (h x.1).val F).coeff α) ∈ O) →
        (∀ β, (a β : E) ∈ O) ∧ O.valuation (b : E) = 1 := by
    rintro (_ | μ | ⟨j, t, α⟩)
    · obtain ⟨w, a, B', -, hB⟩ := h₇ A A 1 δ δ₁ (M none) G₁ ⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range _, ring.gen.symm⟩,
        A.one_mem, one_ne_zero, fun t ht => A.mul_mem A.one_mem (t8 ht), fun b => ⟨ring.keep b, by simp⟩⟩ le_rfl (by simp) hDLeG
        fun b x => ((Finset.sum_eq_single b (fun a _ n => by rw [M0, one_apply_ne' n]; simp) (by simp)).trans
          (by rw [M0, one_apply_eq, hδ]; simp)).symm
      exact ⟨w, a, 1, hSupportMonomialIdentity_2 (Fin w) u u' θ ϑ ν (valueEqZero_11 d F₁) G₁ P _ a B' injectiveIdentity hB, isUnit_one⟩
    · obtain ⟨w, a, B', hy, hB⟩ := h₇ (A' μ) A (ε μ) (D μ) δ₁ (M (some (.inl μ))) G₁ (lc μ)
        (hg μ ▸ Algebra.adjoin_le (t1 μ)) (t2 μ) hDLeG fun b x => (ex _ _).trans
          (Finset.sum_congr rfl fun a _ => by rw [hδ, M1Impl])
      exact ⟨w, a, 1, hSupportMonomialIdentity_2 (Fin w) u u' θ ϑ ν (valueEqZero_11 d F₁) G₁ P _ a B' injectiveIdentity hB, fun O hO => ⟨fun β => hO _ (hy β), map_one _⟩⟩
    · obtain ⟨w, a, ha, fb⟩ := subInProof_11 AlgebraicNumbersImpl E p m A τ₁ δ δ₁ y bs ring hδ s N n d N' d' r q e' l S (Fin q') u u' θ ϑ ν e F₁ G₁ P
        (h' j) t (M (some (.inr (j, t, α)))) injectiveIdentity hF' (hT' j A (A.val : A →+* E) _ Subtype.val_injective
          (fun x hx => ⟨⟨x, t10 j hx⟩, rfl⟩) ((LieSubmoduleSubmoduleCondition.maxInProof_3 o.valueEqZero_11 _ _).trans (congrArg _ (em j))))
      have hc : ∀ β, (((aevalInProof (h' j).val F₁).coeff β : A) : E) = (aevalInProof (h j).val F).coeff β := fun β =>
        em j ▸ (coeff_map (A.val : A →+* E) _ _).symm
      have hvImpl : ((mvPolynomialElimInr_2 (aevalInProof (h' j).val F₁) (e.φ t) : A) : E) = mvPolynomialElimInr_2 (aevalInProof (h j).val F) (e.φ t) :=
        em j ▸ (((constantCoeffEqAdd s N A _).2.2.2.2.2.1 E (A.val : A →+* E)).2.2.2.1 _).symm
      refine ⟨w, a, _, fb, fun O hO => ⟨ha (O.toSubring.comap (A.val : A →+* E)) fun β => ⟨?_, fun i => ?_⟩, ?_⟩⟩
      · exact (congrArg (· ∈ O) (hc β)).mpr (hO.2 β).1
      · refine (congrArg (· ∈ O) ((map_sum (A.val : A →+* E) _ _).trans (Finset.sum_congr rfl fun c _ => ?_))).mpr
          ((hO.2 β).2 i)
        exact (congrArg₂ (· * ·) (M2 j t α i c) ((hδ c _).trans (congrArg (δ c) (hc β))) :)
      · rw [Subalgebra.coe_pow, hvImpl, map_pow, hO.1, one_pow]
  choose w a b fb hQ using key
  obtain ⟨m', π, hAlgebraMapNeZero_2, hs⟩ := idealInProof_2 AlgebraicNumbersImpl E p m A τ₁ δ δ₁ y bs ring hδ inferInstance ⟨N, n, d, N', d', r, q, e', l, S⟩ (CardZModCondition s N d)
    (Fin q') _ (fun x => Fin (w x)) u u' θ ϑ ν (valueEqZero_11 d F₁) G₁ P M a b B hp injectiveIdentity valuationLePow fb ⟨none, M0, hQ none⟩
  have zMod_11 : ∀ i, ((ackMembership τ₁ i : A) : E) = ackMembership (fun i => (τ₁ i : E)) i := fun i => Fin.cases rfl (fun _ => rfl) i
  refine ⟨m', π, hAlgebraMapNeZero_2, fun O hO => ⟨?_, fun j valuationLtOne => ?_⟩⟩
  · obtain ⟨μ, u1, primrecGtUnpair, wittVector⟩ := evalEqFderiv O hO
    obtain ⟨R, hR, iR⟩ := fderivIdentity O (of fun b i => D μ b (z μ i) / z μ i) primrecGtUnpair wittVector
    obtain ⟨k1Impl, k2Impl⟩ := hQ (some (.inl μ)) O u1
    refine ⟨z μ, R * of fun a b => D μ a (τ₁ b), ?_, fun i => transcendentalAlgebraMap O π _ R _ iR fun I => ?_⟩
    · rw [Matrix.mul_assoc, ← hR]
      congr 1
      ext b i
      rw [mul_apply, of_apply, ex, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => (mul_div_assoc _ _ _).symm
    · have := hs O hO _ k1Impl k2Impl i I
      simp only [M1Impl, zMod_11] at this
      exact this
  · obtain ⟨u1, t, primrecGtUnpair⟩ := (e.good E O _ (gj j).valueEqZero_17).1 valuationLtOne
    obtain ⟨α, v1, v2⟩ := factorialBound O (fun a (β : elimInr_3 s N d) => δ a ((aevalInProof (h j).val F).coeff β.1)) fun v hvImpl =>
      adjoinEqTop constantCoeffEqAdd bs inj (h j) v (all (gj j).valueEqZero_17 (fun x => ∑ a, v a * δ a x = 0) (by simp) hvImpl)
    rw [hL] at v1 v2
    obtain ⟨k1Impl, k2Impl⟩ := hQ (some (.inr (j, t, α))) O ⟨primrecGtUnpair, fun β => ⟨u1 β,
      all (gj j).valueEqZero_17 (fun x => ∀ i, ∑ c, L j α i c * δ c x ∈ O) (fun i => by simp) v2 β⟩⟩
    refine ⟨fun b => (α b).1, L j α, v1, fun i I => ?_⟩
    have := hs O hO _ k1Impl k2Impl i I
    simp only [M2, zMod_11] at this
    exact this

end ProjectiveVarieties
