import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData

noncomputable section

open MvPolynomial

namespace ProjectiveVarieties.B1Impl

variable {s N d c : ℕ}

abbrev U (s N d : ℕ) : Type := MvPolynomial (elimInr_3 s N d) ℤ

def aevalIdentity_2 {A : Type} [CommRing A] (F : LieSubmoduleSubmoduleCondition_2 s N A) : U s N d →+* A :=
  eval₂Hom (Int.castRingHom A) fun α => F.coeff α.1

def DerivationMatrixCondition (s N d : ℕ) : LieSubmoduleSubmoduleCondition_2 s N (U s N d) := elimInrMonomial (d := d) (X : elimInr_3 s N d → U s N d)

abbrev J (s N c d : ℕ) : Type := CardZModCondition s N d ⊕ ((Fin c → CardZModCondition s N d) × (Fin c → Fin N))

def subgroupEquiv {A : Type} [CommRing A] (c d : ℕ) (F : LieSubmoduleSubmoduleCondition_2 s N A) : J s N c d → AddSubmonoidSubmoduleCarrier N A :=
  Sum.elim (valueEqZero_11 d F) fun p : (Fin c → CardZModCondition s N d) × (Fin c → Fin N) => adjugateEqPerm (valueEqZero_11 d F) p.1 p.2

theorem mapSumMapMonomialEq {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : elimInr_3 s N d → A) :
    map f (elimInrMonomial x) = elimInrMonomial (f ∘ x) := by
  simp only [elimInrMonomial, map_sum, map_monomial, Function.comp]

theorem mvPolynomialInProof_390 {A : Type} [CommRing A] (F : LieSubmoduleSubmoduleCondition_2 s N A) (α : elimInr_3 s N d) : aevalIdentity_2 F (X α) = F.coeff α.1 := by
  simp [aevalIdentity_2]

theorem mapMatrixIdentity_5 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : LieSubmoduleSubmoduleCondition_2 s N A) :
    aevalIdentity_2 (d := d) (map f F) = f.comp (aevalIdentity_2 F) := by
  apply MvPolynomial.ringHom_ext <;> intro <;> simp [aevalIdentity_2, coeff_map]

theorem aevalIdentityEqF_2 (k : InrGtFlowData) {A : Type} [CommRing A] (F : LieSubmoduleSubmoduleCondition_2 s N A) (hF : SupportElimInrCondition d F) :
    map (aevalIdentity_2 F) (DerivationMatrixCondition s N d) = F := by
  rw [DerivationMatrixCondition, mapSumMapMonomialEq]
  have : (aevalIdentity_2 (d := d) F) ∘ (X : elimInr_3 s N d → U s N d) = fun α => F.coeff α.1 := funext fun α => mvPolynomialInProof_390 F α
  rw [this]
  exact ((k.aevalInProof s N A F).2.2.2.1 d hF).2.2.2

theorem aevalElimInr_3 (k : InrGtFlowData) : SupportElimInrCondition d (DerivationMatrixCondition s N d) :=
  ((k.aevalInProof s N (U s N d) 0).2.2.2.2.1 d (X : elimInr_3 s N d → U s N d)).1

theorem genIdentity_18 (k : InrGtFlowData) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : LieSubmoduleSubmoduleCondition_2 s N A)
    (β : CardZModCondition s N d) : valueEqZero_11 d (map f F) β = map f (valueEqZero_11 d F β) := by
  obtain ⟨e, -, he⟩ := (k.valueEqZero_11 s N d).1
  ext α
  rw [he, coeff_map, coeff_map, he]

theorem subgroupEquivIdentity_16 (k : InrGtFlowData) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : LieSubmoduleSubmoduleCondition_2 s N A) :
    toAffinePoint f (subgroupEquiv c d F) = subgroupEquiv c d (map f F) := by
  have ht : valueEqZero_11 d (map f F) = toAffinePoint f (valueEqZero_11 d F) := funext fun β => genIdentity_18 k f F β
  funext j
  rcases j with β | p
  · exact (genIdentity_18 k f F β).symm
  · show map f (adjugateEqPerm (valueEqZero_11 d F) p.1 p.2) = adjugateEqPerm (valueEqZero_11 d (map f F)) p.1 p.2
    rw [ht, ((k.gen N A (CardZModCondition s N d) (valueEqZero_11 d F)).2.2.2 B f).2.1 c p.1 p.2]

theorem coeffIdentity_179 (k : InrGtFlowData) {A : Type} [CommRing A] (F : LieSubmoduleSubmoduleCondition_2 s N A) (hF : SupportElimInrCondition d F) :
    subgroupEquiv c d F = toAffinePoint (aevalIdentity_2 F) (subgroupEquiv c d (DerivationMatrixCondition s N d)) := by
  rw [subgroupEquivIdentity_16 k, aevalIdentityEqF_2 k F hF]

theorem evalEqZero_132 (k : InrGtFlowData) {A K : Type} [CommRing A] [Field K] (φ : A →+* K) (F : LieSubmoduleSubmoduleCondition_2 s N A) (x : Fin N → K) :
    subringInProof_3 (gen (subgroupEquiv c d F)) φ x ↔ subringInProof_3 (gen (valueEqZero_11 d F)) φ x ∧ ∀ (ι : Fin c → CardZModCondition s N d) (κ : Fin c → Fin N), eval₂ φ x (adjugateEqPerm (valueEqZero_11 d F) ι κ) = 0 := by
  rw [((k.gen N A (J s N c d) (subgroupEquiv c d F)).1 K φ x).1, ((k.gen N A (CardZModCondition s N d) (valueEqZero_11 d F)).1 K φ x).1]
  simp only [subgroupEquiv, Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, and_assoc]

theorem evalEqZero_77 (k : InrGtFlowData) {A K : Type} [CommRing A] [Field K] (φ : A →+* K) (F : LieSubmoduleSubmoduleCondition_2 s N A) (hF : SupportElimInrCondition d F)
    (x : Fin N → K) : subringInProof_3 (gen (subgroupEquiv c d (DerivationMatrixCondition s N d))) (φ.comp (aevalIdentity_2 F)) x ↔ subringInProof_3 (gen (subgroupEquiv c d F)) φ x := by
  rw [((k.gen N (U s N d) (J s N c d) (subgroupEquiv c d (DerivationMatrixCondition s N d))).1 K (φ.comp (aevalIdentity_2 F)) x).1,
    ((k.gen N A (J s N c d) (subgroupEquiv c d F)).1 K φ x).1, coeffIdentity_179 k F hF]
  simp only [toAffinePoint, eval₂_map]

theorem aevalIdentityEqMatrix_4 (k : InrGtFlowData) {A : Type} [CommRing A] (F : LieSubmoduleSubmoduleCondition_2 s N A) (hF : SupportElimInrCondition d F)
    (I : Fin N × Fin N → elimInr s N →₀ ℕ) : aevalIdentity_2 F (matrixInProof_85 I (DerivationMatrixCondition s N d)).det = (matrixInProof_85 I F).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply,
    ← ((k.aevalInProof s N (U s N d) (DerivationMatrixCondition s N d)).2.2.2.2.2.1 A (aevalIdentity_2 F)).2.2.1 I, aevalIdentityEqF_2 k F hF]

theorem renameEqAevalIdentity_2 {A : Type} [CommRing A] (F : LieSubmoduleSubmoduleCondition_2 s N A) (w : U s N d) :
    mvPolynomialElimInr_2 F (rename Subtype.val w) = aevalIdentity_2 F w := by
  simp only [mvPolynomialElimInr_2, aevalIdentity_2, coe_eval₂Hom, eval₂_rename]
  rfl

def genSubgroupEquiv (s N c d : ℕ) : Set (U s N d) :=
  {u | u ≠ 0 ∧ ∃ e : ℕ, ∀ l : Fin N, (C u : AddSubmonoidSubmoduleCarrier N (U s N d)) * X l ^ e ∈ gen (subgroupEquiv c d (DerivationMatrixCondition s N d))}

theorem genIff_5 {u : U s N d} : u ∈ genSubgroupEquiv s N c d ↔
    u ≠ 0 ∧ ∃ e : ℕ, ∀ l : Fin N, (C u : AddSubmonoidSubmoduleCarrier N (U s N d)) * X l ^ e ∈ gen (subgroupEquiv c d (DerivationMatrixCondition s N d)) := Iff.rfl

def CoeffConstantZeroCondition (s N d : ℕ) : Set (U s N d) := {u | ∃ I, (matrixInProof_85 I (DerivationMatrixCondition s N d)).det = u}

theorem matrixIff_52 {u : U s N d} : u ∈ CoeffConstantZeroCondition s N d ↔ ∃ I, (matrixInProof_85 I (DerivationMatrixCondition s N d)).det = u := Iff.rfl

theorem idealIdentity_74 (S : Set (U s N d)) : ∃ T : Finset (U s N d), ↑T ⊆ S ∧ Ideal.span S = Ideal.span (T : Set _) := by
  obtain ⟨T, hT, h⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1
    (IsNoetherian.noetherian (Submodule.span (U s N d) S))
  exact ⟨T, hT, h⟩

theorem comapEqValuation {A K : Type} [CommRing A] [Field K] (ρ : A →+* K) {S : Set A} {T : Finset A}
    (h : Ideal.span S = Ideal.span (T : Set A)) {u : A} (hu : u ∈ S) (hρ : ρ u ≠ 0) : ∃ t ∈ T, ρ t ≠ 0 := by
  by_contra hc
  push Not at hc
  have hle : Ideal.span (T : Set A) ≤ RingHom.ker ρ := Ideal.span_le.2 fun t ht => RingHom.mem_ker.2 (hc t ht)
  have hu' : u ∈ Ideal.span (T : Set A) := by rw [← h]; exact Ideal.subset_span hu
  exact hρ (RingHom.mem_ker.1 (hle hu'))

abbrev IsCMCondition (EvalPderivCondition matrixInProof_55 : Finset (U s N d)) : Type := {x // x ∈ EvalPderivCondition} × {x // x ∈ matrixInProof_55}

def HFCondition (s N : ℕ) (f : LieSubmoduleSubmoduleCondition_2 s N ℂ → (Fin N → ℂ) → ℂ) : Prop :=
  ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ (F : LieSubmoduleSubmoduleCondition_2 s N ℂ) (R : ℝ) (x : Fin N → ℂ), 1 ≤ R → (∀ α, ‖F.coeff α‖ ≤ R) →
    (∀ i, ‖x i‖ ≤ 1) → ‖f F x‖ ≤ C * R ^ D

theorem HFCondition.mono {C C' R : ℝ} {D D' : ℕ} (hR : 1 ≤ R) (hC : 0 ≤ C) (hC' : C ≤ C') (hD : D ≤ D') :
    C * R ^ D ≤ C' * R ^ D' :=
  mul_le_mul hC' (pow_le_pow_right₀ hR hD) (pow_nonneg (zero_le_one.trans hR) _) (hC.trans hC')

theorem HFCondition.add {f g : LieSubmoduleSubmoduleCondition_2 s N ℂ → (Fin N → ℂ) → ℂ} (hf : HFCondition s N f) (hg : HFCondition s N g) :
    HFCondition s N fun F x => f F x + g F x := by
  obtain ⟨C, D, hC, h⟩ := hf
  obtain ⟨C', D', hC', h'⟩ := hg
  refine ⟨C + C', D + D', add_nonneg hC hC', fun F R x hR hF hx => ?_⟩
  calc ‖f F x + g F x‖ ≤ ‖f F x‖ + ‖g F x‖ := norm_add_le _ _
    _ ≤ C * R ^ D + C' * R ^ D' := add_le_add (h F R x hR hF hx) (h' F R x hR hF hx)
    _ ≤ C * R ^ (D + D') + C' * R ^ (D + D') :=
      add_le_add (HFCondition.mono hR hC le_rfl (Nat.le_add_right _ _)) (HFCondition.mono hR hC' le_rfl (Nat.le_add_left _ _))
    _ = (C + C') * R ^ (D + D') := by ring

theorem HFCondition.mul {f g : LieSubmoduleSubmoduleCondition_2 s N ℂ → (Fin N → ℂ) → ℂ} (hf : HFCondition s N f) (hg : HFCondition s N g) :
    HFCondition s N fun F x => f F x * g F x := by
  obtain ⟨C, D, hC, h⟩ := hf
  obtain ⟨C', D', hC', h'⟩ := hg
  refine ⟨C * C', D + D', mul_nonneg hC hC', fun F R x hR hF hx => ?_⟩
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h F R x hR hF hx) (h' F R x hR hF hx) (norm_nonneg _)
    (mul_nonneg hC (pow_nonneg (zero_le_one.trans hR) _))

theorem HFCondition.const (a : ℂ) : HFCondition s N fun _ _ => a := ⟨‖a‖, 0, norm_nonneg _, fun F R x _ _ _ => by simp⟩

theorem HFCondition.coeff (α : elimInr s N →₀ ℕ) : HFCondition s N fun F _ => F.coeff α :=
  ⟨1, 1, zero_le_one, fun F R x _ hF _ => by simpa using hF α⟩

theorem HFCondition.existsArithmeticAbelianHeights (i : Fin N) : HFCondition s N fun _ x => x i := ⟨1, 0, zero_le_one, fun F R x _ _ hx => by simpa using hx i⟩

theorem HFCondition.spec (w : U s N d) : HFCondition s N fun F _ => aevalIdentity_2 F w := by
  induction w using MvPolynomial.induction_on
  next a => simpa [aevalIdentity_2] using HFCondition.const (s := s) (N := N) (a : ℂ)
  next p q hp hq => simpa only [map_add] using hp.add hq
  next p α hp => simpa only [map_mul, mvPolynomialInProof_390] using hp.mul (HFCondition.coeff α.1)

theorem HFCondition.ev (q : AddSubmonoidSubmoduleCarrier N (U s N d)) : HFCondition s N fun F x => eval x (map (B1Impl.aevalIdentity_2 F) q) := by
  induction q using MvPolynomial.induction_on
  next a => simpa only [map_C, eval_C] using HFCondition.spec a
  next p q hp hq => simpa only [map_add] using hp.add hq
  next p i hp => simpa only [map_mul, map_X, eval_X] using hp.mul (HFCondition.existsArithmeticAbelianHeights i)

theorem HFCondition.valuationIdentity_2 {ι : Type} [Fintype ι] (f : ι → LieSubmoduleSubmoduleCondition_2 s N ℂ → (Fin N → ℂ) → ℂ) (h : ∀ i, HFCondition s N (f i)) :
    ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ i F R x, 1 ≤ R → (∀ α, ‖F.coeff α‖ ≤ R) → (∀ j, ‖x j‖ ≤ 1) →
      ‖f i F x‖ ≤ C * R ^ D := by
  choose C D hC h using h
  refine ⟨∑ i, C i, ∑ i, D i, Finset.sum_nonneg fun i _ => hC i, fun i F R x hR hF hx =>
    (h i F R x hR hF hx).trans (HFCondition.mono hR (hC i) (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i))
      (Finset.single_le_sum (fun j _ => Nat.zero_le (D j)) (Finset.mem_univ i)))⟩

end ProjectiveVarieties.B1Impl

namespace ProjectiveVarieties

open B1Impl

theorem mvPolynomialMonomial_3 : InrGtFlowData → SmoothHypersurfacesCondition := by
  intro k s N c d
  obtain ⟨EvalPderivCondition, hEqInProof_37, hIdealIdentity_100⟩ := idealIdentity_74 (genSubgroupEquiv s N c d)
  obtain ⟨matrixInProof_55, hEqInProof_35, hMatrixIdealIdentity⟩ := idealIdentity_74 (CoeffConstantZeroCondition s N d)
  have good : ∀ (L : Type) [Field L] (O : ValuationSubring L) (F : LieSubmoduleSubmoduleCondition_2 s N L), SupportElimInrCondition d F →
      (MvPolynomialSubtypeCondition c d O F ↔ (∀ α, F.coeff α ∈ O) ∧ ∃ p : IsCMCondition EvalPderivCondition matrixInProof_55, O.valuation (aevalIdentity_2 F (p.1.1 * p.2.1)) = 1) := by
    intro L _ O F hF
    constructor
    · rintro ⟨F₀, rfl, hR, I, hI⟩
      have h₀ : SupportElimInrCondition d F₀ := by
        have := hF
        rwa [SupportElimInrCondition, support_map_of_injective F₀ (f := O.subtype) fun a b h => Subtype.ext h] at this
      refine ⟨fun α => by rw [coeff_map]; exact (F₀.coeff α).2, ?_⟩
      have hd : ∀ j, (subgroupEquiv c d (DerivationMatrixCondition s N d) j).IsHomogeneous
          (Sum.elim (fun _ => d) (fun _ => c * (d - 1)) j : ℕ) := by
        rintro (β | ⟨ι, κ⟩)
        · exact ((k.valueEqZero_11 s N d).2 (U s N d) (DerivationMatrixCondition s N d) (aevalElimInr_3 k)).1 β
        · exact (k.gen N (U s N d) (CardZModCondition s N d) (valueEqZero_11 d (DerivationMatrixCondition s N d))).2.2.1 d c
            ((k.valueEqZero_11 s N d).2 (U s N d) (DerivationMatrixCondition s N d) (aevalElimInr_3 k)).1 ι κ
      obtain ⟨u, m, hu, hm⟩ := k.hYEqZero N (U s N d) (J s N c d) (IsLocalRing.ResidueField O)
        (subgroupEquiv c d (DerivationMatrixCondition s N d)) (Sum.elim (fun _ => d) (fun _ => c * (d - 1)))
        ((IsLocalRing.residue O).comp (aevalIdentity_2 F₀)) hd (by
          intro K _ ψ x hx
          have hx' := (evalEqZero_132 k _ F₀ x).1 ((evalEqZero_77 k (ψ.comp (IsLocalRing.residue O)) F₀ h₀ x).1 hx)
          obtain ⟨ι, κ, hNeInProof⟩ := hR K _ x hx'.1
          exact hNeInProof (hx'.2 ι κ))
      obtain ⟨ta, addBoundCls, hLogIdealEqBy_2⟩ := comapEqValuation ((IsLocalRing.residue O).comp (aevalIdentity_2 F₀)) hIdealIdentity_100
        (genIff_5.2 ⟨by rintro rfl; exact hu (map_zero _), m, hm⟩) hu
      obtain ⟨tb, htbImpl, htb'⟩ := comapEqValuation ((IsLocalRing.residue O).comp (aevalIdentity_2 F₀)) hMatrixIdealIdentity (matrixIff_52.2 ⟨I, rfl⟩) (by
        rw [RingHom.comp_apply, aevalIdentityEqMatrix_4 k F₀ h₀, IsLocalRing.residue_ne_zero_iff_isUnit]
        exact hI)
      refine ⟨(⟨ta, addBoundCls⟩, ⟨tb, htbImpl⟩), ?_⟩
      show O.valuation (aevalIdentity_2 (map O.subtype F₀) (ta * tb)) = 1
      rw [mapMatrixIdentity_5, RingHom.comp_apply]
      refine (O.valuation_eq_one_iff (aevalIdentity_2 F₀ (ta * tb))).1 ?_
      rw [map_mul]
      exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 hLogIdealEqBy_2).mul
        ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 htb')
    · rintro ⟨hO, ⟨⟨ta, addBoundCls⟩, ⟨tb, htbImpl⟩⟩, hvImpl⟩
      have hv' : O.valuation (aevalIdentity_2 F (ta * tb)) = 1 := hvImpl
      obtain ⟨-, m, hm⟩ := genIff_5.1 (hEqInProof_37 addBoundCls)
      obtain ⟨I, rfl⟩ := matrixIff_52.1 (hEqInProof_35 htbImpl)
      obtain ⟨F₀, hF₀, h₀⟩ : ∃ F₀ : LieSubmoduleSubmoduleCondition_2 s N O, map O.subtype F₀ = F ∧ SupportElimInrCondition d F₀ :=
        ⟨elimInrMonomial (d := d) fun α => ⟨F.coeff α.1, hO α.1⟩, by
          rw [mapSumMapMonomialEq]
          exact ((k.aevalInProof s N L F).2.2.2.1 d hF).2.2.2, ((k.aevalInProof s N O 0).2.2.2.2.1 d _).1⟩
      subst hF₀
      rw [mapMatrixIdentity_5, RingHom.comp_apply] at hv'
      have hu := (O.valuation_eq_one_iff (aevalIdentity_2 F₀ (ta * (matrixInProof_85 I (DerivationMatrixCondition s N d)).det))).2 hv'
      rw [map_mul] at hu
      unfold MvPolynomialSubtypeCondition ComplexCarrier
      refine ⟨F₀, rfl, fun K _ φ x hx => ?_, I, ?_⟩
      · by_contra hc
        push Not at hc
        have hdiscInProof_2 := (evalEqZero_77 k φ F₀ h₀ x).2 ((evalEqZero_132 k φ F₀ x).2 ⟨hx, hc⟩)
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hx.1
        have h1 := hdiscInProof_2.2 _ (hm i)
        simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, RingHom.comp_apply] at h1
        exact mul_ne_zero ((isUnit_of_mul_isUnit_left hu).map φ).ne_zero (pow_ne_zero m hi) h1
      · rw [← aevalIdentityEqMatrix_4 k F₀ h₀]
        exact isUnit_of_mul_isUnit_right hu
  have arch : ∃ (B : ℝ) (e : ℕ), 0 < B ∧ ∀ (p : IsCMCondition EvalPderivCondition matrixInProof_55) (F : LieSubmoduleSubmoduleCondition_2 s N ℂ) (R : ℝ), SupportElimInrCondition d F → 1 ≤ R →
      (∀ α, ‖F.coeff α‖ ≤ R) → ∀ x ∈ coneImpl (valueEqZero_11 d F), ‖x‖ = 1 → ∃ (ι : Fin c → CardZModCondition s N d) (κ : Fin c → Fin N),
        ‖aevalIdentity_2 F (p.1.1 * p.2.1)‖ ≤ B * R ^ e * ‖eval x (adjugateEqPerm (valueEqZero_11 d F) ι κ)‖ := by
    have hIsRatBound : ∀ p : IsCMCondition EvalPderivCondition matrixInProof_55, p.1.1 ≠ 0 ∧ ∃ m, ∀ l : Fin N,
        (C p.1.1 : AddSubmonoidSubmoduleCarrier N (U s N d)) * X l ^ m ∈ gen (subgroupEquiv c d (DerivationMatrixCondition s N d)) := fun p => genIff_5.1 (hEqInProof_37 p.1.2)
    choose hNeInProof m hm using hIsRatBound
    choose q hq using fun (p : IsCMCondition EvalPderivCondition matrixInProof_55) (i : Fin N) => Ideal.mem_span_range_iff_exists_fun.1 (hm p i)
    obtain ⟨C₁, D₁, hC₁, h₁⟩ := HFCondition.valuationIdentity_2 (ι := IsCMCondition EvalPderivCondition matrixInProof_55 × Fin N × J s N c d)
      (fun t F x => eval x (map (aevalIdentity_2 F) (q t.1 t.2.1 t.2.2))) fun t => HFCondition.ev (q t.1 t.2.1 t.2.2)
    obtain ⟨C₂, D₂, hC₂, h₂⟩ := HFCondition.valuationIdentity_2 (ι := IsCMCondition EvalPderivCondition matrixInProof_55) (fun p F _ => aevalIdentity_2 F p.2.1) fun p => HFCondition.spec p.2.1
    have hK : 0 ≤ (Fintype.card (J s N c d) : ℝ) * C₁ * C₂ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₁) hC₂
    refine ⟨Fintype.card (J s N c d) * C₁ * C₂ + 1, D₁ + D₂, by linarith, fun p F R hF hR hc x hx hx1 => ?_⟩
    have hR0Impl : 0 ≤ R := zero_le_one.trans hR
    have hx' : ∀ j, ‖x j‖ ≤ 1 := fun j => (norm_le_pi_norm x j).trans hx1.le
    obtain ⟨i, hi⟩ : ∃ i, 1 ≤ ‖x i‖ := by
      by_contra h
      push Not at h
      exact absurd hx1 (ne_of_lt ((pi_norm_lt_iff zero_lt_one).2 h))
    have key : aevalIdentity_2 F p.1.1 * x i ^ m p = ∑ j, eval x (map (aevalIdentity_2 F) (q p i j)) * eval x (subgroupEquiv c d F j) := by
      have := congrArg (fun w => eval x (map (aevalIdentity_2 F) w)) (hq p i)
      simp only [map_sum, map_mul, map_C, map_pow, map_X, eval_C, eval_X] at this
      rw [← this, coeffIdentity_179 k F hF]
      rfl
    rcases isEmpty_or_nonempty ((Fin c → CardZModCondition s N d) × (Fin c → Fin N)) with hE | hE
    · exfalso
      have : IsEmpty (J s N c d) :=
        ⟨fun j => j.elim (fun β => hE.false (fun _ => β, fun _ => i)) hE.false⟩
      have h0 := hq p i
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at h0
      rw [C_mul_X_pow_eq_monomial] at h0
      exact hNeInProof p (monomial_eq_zero.1 h0.symm)
    · obtain ⟨π, hπ⟩ := Finite.exists_max
        fun π : (Fin c → CardZModCondition s N d) × (Fin c → Fin N) => ‖eval x (adjugateEqPerm (valueEqZero_11 d F) π.1 π.2)‖
      refine ⟨π.1, π.2, ?_⟩
      have hG : ∀ j, ‖eval x (subgroupEquiv c d F j)‖ ≤ ‖eval x (adjugateEqPerm (valueEqZero_11 d F) π.1 π.2)‖ := by
        rintro (β | π')
        · have h0 : eval x (subgroupEquiv c d F (Sum.inl β)) = 0 := hx.2 β
          rw [h0, norm_zero]
          exact norm_nonneg _
        · exact hπ π'
      have ha : ‖aevalIdentity_2 F p.1.1‖ ≤ Fintype.card (J s N c d) * C₁ * R ^ D₁ *
          ‖eval x (adjugateEqPerm (valueEqZero_11 d F) π.1 π.2)‖ := by
        calc ‖aevalIdentity_2 F p.1.1‖ ≤ ‖aevalIdentity_2 F p.1.1‖ * ‖x i‖ ^ m p := le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hi)
          _ = ‖∑ j, eval x (map (aevalIdentity_2 F) (q p i j)) * eval x (subgroupEquiv c d F j)‖ := by rw [← key, norm_mul, norm_pow]
          _ ≤ ∑ j, ‖eval x (map (aevalIdentity_2 F) (q p i j))‖ * ‖eval x (subgroupEquiv c d F j)‖ :=
            (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul]))
          _ ≤ ∑ _j : J s N c d, C₁ * R ^ D₁ * ‖eval x (adjugateEqPerm (valueEqZero_11 d F) π.1 π.2)‖ :=
            Finset.sum_le_sum fun j _ => mul_le_mul (h₁ (p, i, j) F R x hR hc hx') (hG j) (norm_nonneg _)
              (mul_nonneg hC₁ (pow_nonneg hR0Impl _))
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      have hb := h₂ p F R x hR hc hx'
      rw [map_mul, norm_mul]
      calc ‖aevalIdentity_2 F p.1.1‖ * ‖aevalIdentity_2 F p.2.1‖ ≤ (Fintype.card (J s N c d) * C₁ * R ^ D₁ *
            ‖eval x (adjugateEqPerm (valueEqZero_11 d F) π.1 π.2)‖) * (C₂ * R ^ D₂) :=
            mul_le_mul ha hb (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₁)
              (pow_nonneg hR0Impl _)) (norm_nonneg _))
        _ = Fintype.card (J s N c d) * C₁ * C₂ * R ^ (D₁ + D₂) * ‖eval x (adjugateEqPerm (valueEqZero_11 d F) π.1 π.2)‖ := by ring
        _ ≤ (Fintype.card (J s N c d) * C₁ * C₂ + 1) * R ^ (D₁ + D₂) * ‖eval x (adjugateEqPerm (valueEqZero_11 d F) π.1 π.2)‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hR0Impl _))
              (norm_nonneg _)
  refine ⟨⟨Fintype.card (IsCMCondition EvalPderivCondition matrixInProof_55),
    fun l => rename Subtype.val (((Fintype.equivFin _).symm l).1.1 * ((Fintype.equivFin _).symm l).2.1),
    fun L _ O F hF => ?_, ?_⟩⟩
  · rw [good L O F hF]
    simp only [renameEqAevalIdentity_2]
    refine and_congr Iff.rfl ⟨fun ⟨p, hp⟩ => ⟨Fintype.equivFin _ p, by simpa using hp⟩, fun ⟨l, hl⟩ => ⟨_, hl⟩⟩
  · obtain ⟨B, e, hB, h⟩ := arch
    exact ⟨B, e, hB, fun l F R hF hR hc x hx hx1 => by
      simpa only [renameEqAevalIdentity_2] using h ((Fintype.equivFin _).symm l) F R hF hR hc x hx hx1⟩

end ProjectiveVarieties
