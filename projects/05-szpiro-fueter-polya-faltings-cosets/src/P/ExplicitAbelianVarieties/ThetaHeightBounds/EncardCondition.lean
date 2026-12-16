import P.ExplicitAbelianVarieties.ThetaHeightBounds.AddSubgroupZmultiples
import P.ExplicitAbelianVarieties.ThetaHeightBounds.MatrixCard

namespace IsLeftHeightTheory

open IsWeightedHomogeneousLogHeightTheory MvPolynomial NumberField Height Module Function Set

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {n r : ℕ} {F : Type} [Field F] [NumberField F]
  {Z ι σ : Type} [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] {f : σ → ι} {R : ι →
    MvPolynomial (Z ⊕ ι) ℤ}
  {z : Z → F}

omit [NumberField F] in
private theorem subtypeErase_2 [DecidableEq Z] {A : Finset Z} {G : Z → MvPolynomial Z ℤ}
    (hz : SubmoduleColIdentityCondition (Subtype.val : A → Z) G z) {G' : MvPolynomial A ℤ}
      (h0 : aeval (z ∘ Subtype.val) G' = 0) {s : A}
    (hs : aeval (z ∘ Subtype.val) (pderiv s G') ≠ 0) :
    SubmoduleColIdentityCondition (Subtype.val : A.erase s → Z) (update G s (rename Subtype.val G')) z where
  zero l hl := by
    by_cases hls : l = s
    · rw [hls, update_self, aeval_rename, h0]
    · rw [update_of_ne hls]
      exact hz.zero l (by simpa [hls] using hl)
  unique w hw0 hw := by
    have h1 : ∀ t : A, t ≠ s → w t = 0 := fun t ht =>
      hw0 ⟨t, Finset.mem_erase.2 ⟨fun h => ht (Subtype.ext h), t.2⟩⟩
    have h2 := hw s (by simp)
    rw [update_self, valuationIdentityIdentity_11, valuationIdentity_5, Finset.sum_eq_single s (fun t _ ht => by
      simp [h1 t ht]) (by simp)] at h2
    refine hz.unique w (fun t => ?_) fun l hl => ?_
    · by_cases ht : t = s
      · exact ht ▸ (mul_eq_zero.1 h2).resolve_right hs
      · exact h1 t ht
    · have hlAImpl : l ∉ A := by simpa using hl
      rw [← update_of_ne (fun     h : l = s => hlAImpl (h ▸ s.2)) (rename Subtype.val G') G]
      exact hw l (by simp [hlAImpl])

private theorem polynomialIdentityLeCard_2 (h : MvPolynomialCardCondition_3 e C) (hf : Injective f) {P : Set (ι →
    F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, SubmoduleColIdentityCondition f (fun b => detLogIff z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, BijectiveOfRealCondition f (fun b => detLogIff z (R b)) x v →
        η + Fintype.card σ * logHeight x ≤ logHeight (inlInProof_3 v))
    {T : ℕ} (hd : OverValuationCondition_2 r T f P) (t : ℕ) :
    ∀ (n : ℕ) (A : Finset Z) (G : Z → MvPolynomial Z ℤ), A.card < t →
      Fintype.card Z + r * Fintype.card ι ≤ n →
      r ≤ n → (∀ b ∉ range f, MatrixDerivationCondition Sum.isLeft n (R b)) → (∀ i ∉ A, MatrixDerivationCondition (fun _ => ()) n (G i)) →
      SubmoduleColIdentityCondition (Subtype.val : A → Z) G z → (polynomialIdentity_2 e)^[t] n ≤ T →
      r * η ≤ (Fintype.card Z + 1) * logHeight z + μ +
        (∑ m ∈ Finset.range T, C m (finrank ℚ F) : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  induction t with
  | zero => exact fun _ _ _ h0 => absurd h0 (Nat.not_lt_zero _)
  | succ t ih =>
  intro n A G hA hn hr hR hG hz hT
  have hT' : polynomialIdentity_2 e n ≤ T := (nLePolynomialIdentity e t _).trans hT
  have hs : n ≤ polynomialIdentity_2 e n := nLePolynomialIdentity e 1 n
  by_cases hc : ∃ H : MvPolynomial (A ⊕ Fin r × σ) ℤ, H ≠ 0 ∧ MatrixDerivationCondition elimEqMatrix (e n) H ∧
    detLogIff (z ∘ Subtype.val) H = 0
  · obtain ⟨H, h0, hH, hz0Impl⟩ := hc
    obtain ⟨G₀, h1, h2, h3⟩ := gNeAeval h0
      (by simpa using submoduleMatrixRename (β' :=
        fun _ => ()) (fun _ => ()) (fun _ => rfl) injective_id hH) hz0Impl
    obtain ⟨G', h4, h5, s, h6Impl⟩ := aevalIdentity_73 h1 h2 h3
    refine ih (polynomialIdentity_2 e n) _ _ (by
      have := Finset.card_erase_lt_of_mem s.2; omega) (hn.trans hs) (hr.trans hs)
      (fun b hb => sizeInProof_2 (hR b hb) hs) (fun i hi => ?_) (subtypeErase_2 hz h5 h6Impl) hT
    by_cases his : i = s
    · rw [his, update_self]
      exact submoduleMatrixRename (fun _ => ()) (fun _ => rfl) Subtype.val_injective
        (sizeInProof_2 h4 ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
    · rw [update_of_ne his]
      exact sizeInProof_2 (hG i (by simpa [his] using hi)) hs
  have hAZ : Fintype.card A ≤ Fintype.card Z := Fintype.card_subtype_le _
  obtain ⟨S, hS, hmem⟩ := hMemS (ι := A ⊕ Fin r × σ) (n := n) (by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (add_le_add hAZ (Nat.mul_le_mul_left r (Fintype.card_le_of_injective f hf))).trans hn)
      (e n)
  obtain ⟨x, hx, hNeInProof⟩ :=
    hd ((S.filter fun H => H ≠ 0 ∧ MatrixDerivationCondition elimEqMatrix (e n) H).image (detLogIff (z ∘ Subtype.val)))
    (by
      refine (Finset.sum_le_card_nsmul _ _ (e n) (Finset.forall_mem_image.2 fun H hH =>
        (totalDegreeBound_3 _ H).trans (Finset.mem_filter.1 hH).2.2.2.1)).trans (le_trans ?_ hT')
      refine (Nat.mul_le_mul_right _ (Finset.card_image_le.trans
        ((Finset.card_filter_le _ _).trans hS))).trans ?_
      rw [mul_comm]
      exact Nat.le_add_left _ _)
    (Finset.forall_mem_image.2 fun H hH => have := (Finset.mem_filter.1 hH).2
      ⟨fun h0 => hc ⟨H, this.1, this.2, h0⟩, IsWeightedHomogeneousSingleCondition.detLogIff _ this.2.1⟩)
  obtain ⟨H, h0, hH, hz0Impl⟩ | ⟨v, hvImpl, hI⟩ := logHeightLeCard_3 h hf Subtype.val_injective hn
    (fun i hi => hG i (by simpa using hi)) hR hz fun j => (hP _ (hx j)).1
  · exact absurd hz0Impl (hNeInProof _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hmem H hH.2.1 hH.2.2,
      h0, hH⟩)))
  have h1 : r * η + Fintype.card σ * ∑ j, logHeight (x j) ≤ ∑ j, logHeight (inlInProof_3 (v j)) := by
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (hP _ (hx j)).2.2 _ (hvImpl j)
  have h2 : ∑ j, logHeight (x j) ≤ r * μ := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ μ fun j _ => (hP _ (hx j)).2.1
  have h3 : 0 ≤ logHeight z := logHeight_nonneg z
  have h4 : (1 / (n + 1) : ℝ) * (logHeight z + ∑ j, logHeight (x j)) ≤ logHeight z + μ := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hr) hμ,
      mul_nonneg h3 (Nat.cast_nonneg (α := ℝ) n)]
  have h5 : 0 ≤ 1 + Real.log |(discr F : ℝ)| :=
    add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  have h6Impl : C n (finrank ℚ F) ≤ ∑ m ∈ Finset.range T, C m (finrank ℚ F) :=
    Finset.single_le_sum (f := fun m => C m (finrank ℚ F)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (lt_of_lt_of_le (by unfold polynomialIdentity_2; omega) hT'))
  nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 h6Impl) h5,
    mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hAZ) h3]

theorem mulLeCard_3 (h : MvPolynomialCardCondition_3 e C) (hf : Injective f)
    (hn : Fintype.card Z + r * Fintype.card ι ≤ n) (hr : r ≤ n)
    (hR : ∀ b ∉ range f, MatrixDerivationCondition Sum.isLeft n (R b)) {P : Set (ι → F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, SubmoduleColIdentityCondition f (fun b => detLogIff z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, BijectiveOfRealCondition f (fun b => detLogIff z (R b)) x v →
        η + Fintype.card σ * logHeight x ≤ logHeight (inlInProof_3 v))
    (hd : OverValuationCondition_2 r (bound e n) f P) :
    r * η ≤ (Fintype.card Z + 1) * logHeight z + μ +
      (∑ m ∈ Finset.range (bound e n), C m (finrank ℚ F) : ℕ) * (1 + Real.log |(discr F : ℝ)|) :=
  polynomialIdentityLeCard_2 h hf hμ hP hd (n + 1) n Finset.univ 0
    (Nat.lt_succ_of_le (le_self_add.trans hn)) hn hr hR
    (fun i hi => absurd (Finset.mem_univ i) hi) ⟨fun _ _ => map_zero _, fun _ hw _ =>
      funext fun i => hw ⟨i, Finset.mem_univ i⟩⟩ le_rfl

end IsLeftHeightTheory

section

open ExplicitBounds.DimCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix NumberField

section
variable {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (ExplicitBoundsCarrier (Fin g)))

def ActionCondition (q : ℕ) (F : FinInProof (Fin g) → ℂ) : Prop :=
  DifferentiableExpCondition Ω q F ∧ ∀ l ∈ L, expDifferentiable q (explicitBounds_6 l) F = F

noncomputable def isOfFinOrderEqValuationIdentity (r : ℕ) (t : ExplicitBoundsCarrier (Fin g)) (a : FinInProof (Fin g)) : ℂ :=
  expDifferentiable 1 (explicitBounds_6 t) (expInProof_6 Ω) ((r : ℝ) • a)

variable {L}

def MatrixAlgCondition (u : AddMonoid.End (ExplicitBoundsCarrier (Fin g) ⧸ L)) (n : ℕ) (a a' : ExplicitBoundsCarrier (Fin g)) : Prop :=
  u ((n : ℚ)⁻¹ • a : ExplicitBoundsCarrier (Fin g)) = ((n : ℚ)⁻¹ • a' : ExplicitBoundsCarrier (Fin g))

def ActionCondition_2 (σ : RingAut ℂ) (u : AddMonoid.End (ExplicitBoundsCarrier (Fin g) ⧸ L))
    (F F' : FinInProof (Fin g) → ℂ) : Prop :=
  ∀ a, ∃ n ≠ 0, ∀ a', MatrixAlgCondition u n a a' → σ (F (explicitBounds_6 a)) = F' (explicitBounds_6 a')

end

structure SubgroupRingAutMatrixActionData (g k : ℕ) (Γ : Subgroup (RingAut ℂ)) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  lattice : AddSubgroup (ExplicitBoundsCarrier (Fin g))
  action : Γ →* AddMonoid.End (ExplicitBoundsCarrier (Fin g) ⧸ lattice)
  pNeEval : IsSymmPosDefCondition Ω
  ne_zero : k ≠ 0
  le : lattice ≤ submoduleInProof_55 _
  exponent : ∀ l ∈ submoduleInProof_55 _, k • l ∈ lattice
  pairing : ∀ (σ : Γ) a b, ∃ n ≠ 0, ∀ a' b', MatrixAlgCondition (action σ) n a a' → MatrixAlgCondition (action σ) n b b' →
    σ.1 (expInProof_3 (explicitBounds_7 a b : ℚ)) = expInProof_3 (explicitBounds_7 a' b' : ℚ)
  conjugate : ∀ σ : Γ, ∃ r ≠ 0, ∃ F ≠ 0, ∃ F', ActionCondition Ω lattice (r ^ 2) F ∧
    ActionCondition Ω lattice (r ^ 2) F' ∧
    ActionCondition_2 σ.1 (action σ) F F'

namespace SubgroupRingAutMatrixActionData

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : SubgroupRingAutMatrixActionData g k Γ)

def isLocalRingIdentity : Set (ExplicitBoundsCarrier (Fin g) ⧸ X.lattice) := {y | ∀ σ, X.action σ y = y}

def MvPolynomialTotalDegreeCondition_7 (r : ℕ) : Prop := ∀ F, ActionCondition X.Ω X.lattice (r ^ 2) F →
  (∀ a : ExplicitBoundsCarrier (Fin g), (a : ExplicitBoundsCarrier (Fin g) ⧸ X.lattice) ∈ X.isLocalRingIdentity →
    F (explicitBounds_6 a) = 0) → F = 0

structure LinearMatrixAdjointActionData (p : ExplicitBoundsCarrier (Fin g) →ₗ[ℚ] ExplicitBoundsCarrier (Fin g)) (c : ℕ) : Prop where
  linear : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a,
    explicitBounds_3 X.Ω (explicitBounds_6 (p a)) = N *ᵥ explicitBounds_3 X.Ω (explicitBounds_6 a)
  adjoint : ∀ a b, explicitBounds_7 (p a) b = explicitBounds_7 a (p b)
  idempotent : ∀ a, p (p a) = p a
  proper : p ≠ LinearMap.id
  denominator : ∀ l ∈ X.lattice, c • p l ∈ X.lattice
  intermediateFieldAlgebraicNumbers : ∀ σ a, ∃ a', X.action σ (p a) = p a'

end SubgroupRingAutMatrixActionData

def ComputableNumberFieldCondition_6 : Prop :=
  ∃ D : ℕ → ℕ, Computable D ∧ ∀ (t : ℕ) (K : intermediateFieldInProof_5) [NumberField K] (A : OverSpecGrpData K),
  topologicalKrullDimUnbotD A + Module.finrank ℚ K ≤ t → ∃ (Γ : _) (X : SubgroupRingAutMatrixActionData (8 * topologicalKrullDimUnbotD A) 1 Γ),
    Γ.index ≠ 0 ∧ Γ.index ≤ D t ∧
    {P : AlgebraMapCarrier_2 A | IsOfFinAddOrder P ∧ ∀ s : explicitBoundsDimCondition K,
      s • P = P}.encard ≤ X.isLocalRingIdentity.encard

def IndexEncardCondition : Prop := ∀ g Γ (X : SubgroupRingAutMatrixActionData g 1 Γ), Γ.index ≠ 0 →
  ∃ Y : SubgroupRingAutMatrixActionData (g * Γ.index) 1 ⊤, X.isLocalRingIdentity.encard ≤ Y.isLocalRingIdentity.encard

def PrimeIsAlgClosedCondition_2 : Prop :=
  ∃ H : ℕ → ℕ, Computable H ∧ ∀ g k r t Γ (X : SubgroupRingAutMatrixActionData g k Γ), g + k + r ≤ t → r ≠ 0 →
  Even r → ¬ X.MvPolynomialTotalDegreeCondition_7 r → ∃ p, X.LinearMatrixAdjointActionData p (H t).factorial ∧
    ∀ y ∈ X.isLocalRingIdentity, ∃ a, (H t).factorial • y = (p a : ExplicitBoundsCarrier (Fin g))

def EncardCondition_2 : Prop := ∀ g k c Γ (X : SubgroupRingAutMatrixActionData g k Γ) p, c ≠ 0 → X.LinearMatrixAdjointActionData p c →
  ∃ g' < g, ∃ Y : SubgroupRingAutMatrixActionData g' (k * k * c) Γ,
    {y ∈ X.isLocalRingIdentity | ∃ a, y = (p a : ExplicitBoundsCarrier (Fin g))}.encard ≤ Y.isLocalRingIdentity.encard

end ExplicitAbelianVarieties

end
