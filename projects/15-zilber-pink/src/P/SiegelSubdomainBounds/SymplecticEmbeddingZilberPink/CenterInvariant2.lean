import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.InstNoIndexOfNat

set_option autoImplicit false
noncomputable section
namespace SymplecticEmbeddingZilberPink.MapLieAddMemIffLeftTheory
open Matrix Complex SubdomainZilberPink Finset SymplecticEmbeddingZilberPink.B SymplecticEmbeddingZilberPink.VecDotProductVecVecEqZeroIffTheory
open SiegelModularVarieties (Pt matrixSymplecticGroup submoduleAddSubmonoid Lie idealMvPowerSeries_2 arithmeticActionImpl den OfRealFromRowsCondition existsSurjectiveMapRingHom pNeEval ofRealIdentity toR derivationInProof IntegralIdentityLogCondition minpolyIdentity submoduleInProof_2 normLeSingle SubringIsHomogeneousOneData coefficientNormImpl TendstoFilterCondition SubmoduleFinrankCondition ModelSequenceOfBlowupsCondition LieSubmoduleSubmoduleCondition LieSubmoduleSubmoduleCondition_3 BallEncardCondition matrixInProof_17 SubSubmoduleCondition submoduleSubmodule)
open PureShimura (LieLattice ad isKillingDistinct pts hermitianDomain complexDimension FrameMatrix IsFrame ArithmeticActionCondition_2 DimCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ} (c : UniformlyEncardCondition L J₀ g m) (h₀ : J₀ ∈ pts L)

theorem arithmeticMem (l1 : coefficientNormImpl) {𝔨 : Lie g} {τ : Pt g} (h : τ ∈ pNeEval g) : τ ∈ existsSurjectiveMapRingHom 𝔨 ↔ ofRealIdentity τ ∈ submoduleInProof_2 𝔨 :=
  ⟨fun ⟨_, _, a, b⟩ => (((l1 g).1 τ h).2.2.2.2 _).1 b ▸ a, fun a => ⟨h, _, a, (((l1 g).1 τ h).2.2.2.2 _).2 rfl⟩⟩

abbrev aevalIdentity_2 (U : Submodule ℚ (Fin n → ℚ)) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (U : Set (Fin n → ℚ)))

theorem castInProof_22 (X : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℚ) :
    (fun i => ((X.map (Int.cast : ℤ → ℚ) *ᵥ x) i : ℝ)) = X.map (Int.cast : ℤ → ℝ) *ᵥ fun i => (x i : ℝ) :=
  funext fun i => by simp [mulVec, dotProduct]

include h₀
theorem centerInvariant {𝔨 : Lie g} {U : Submodule ℚ (Fin n → ℚ)} (h1 : ∀ A ∈ 𝔨, ∃ x ∈ U, ∃ w, A = continuousLinearMapProj_2 ℚ c x + lowOnePoint ℚ c w)
    (h2 : ∀ x ∈ U, ∃ w, continuousLinearMapProj_2 ℚ c x + lowOnePoint ℚ c w ∈ 𝔨) (x : Fin n → ℝ) : x ∈ aevalIdentity_2 U ↔ ∃ w, continuousLinearMapProj_2 ℝ c x + lowOnePoint ℝ c w ∈ submoduleInProof_2 𝔨 := by
  refine ⟨fun h => ?_, fun ⟨w, h⟩ => ?_⟩
  · have : aevalIdentity_2 U ≤ (submoduleInProof_2 𝔨 ⊔ (lowOnePoint ℝ c).range).comap (continuousLinearMapProj_2 ℝ c) := Submodule.span_le.2 (by
      rintro _ ⟨x, a, rfl⟩
      obtain ⟨w, b⟩ := h2 x a
      refine Submodule.mem_sup.2 ⟨toR _, Submodule.subset_span ⟨_, b, rfl⟩, _, ⟨-fun i => (w i : ℝ), rfl⟩, ?_⟩
      rw [toRIdentity_4, toRIdentity_6, toRIdentity_8, map_neg, add_neg_cancel_right])
    obtain ⟨A, a, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 (this h)
    exact ⟨-w, by rwa [← e, map_neg, add_neg_cancel_right]⟩
  · have : submoduleInProof_2 𝔨 ≤ (aevalIdentity_2 U).map (continuousLinearMapProj_2 ℝ c) ⊔ (lowOnePoint ℝ c).range := Submodule.span_le.2 (by
      rintro _ ⟨A, a, rfl⟩
      obtain ⟨x, b, w, rfl⟩ := h1 A a
      exact Submodule.mem_sup.2 ⟨_, ⟨_, Submodule.subset_span ⟨x, b, rfl⟩, (toRIdentity_6 c x).symm⟩, _, ⟨_, (toRIdentity_8 c w).symm⟩,
        (toRIdentity_4 _ _).symm⟩)
    obtain ⟨_, ⟨y, b, rfl⟩, _, ⟨w', rfl⟩, e⟩ := Submodule.mem_sup.1 (this h)
    exact xEqY_11 c h₀ (commuteInProof_5 c w') (commuteInProof_5 c w) e ▸ b

theorem iffAevalIdentitySmulMemIff (l1 : coefficientNormImpl) (p : FamIsAlgClosedCondition) {𝔨 : Lie g} {U : Submodule ℚ (Fin n → ℚ)}
    (k : ∀ x, x ∈ aevalIdentity_2 U ↔ ∃ w, continuousLinearMapProj_2 ℝ c x + lowOnePoint ℝ c w ∈ submoduleInProof_2 𝔨) {τ : Pt g} {x : Fin n → ℝ} (o : c.subringMvPolynomial_3 τ x)
    (b : ∀ w, continuousLinearMapProj_2 ℝ c x + lowOnePoint ℝ c w ∈ submoduleInProof_2 𝔨 → τ ∈ existsSurjectiveMapRingHom 𝔨) : τ ∈ existsSurjectiveMapRingHom 𝔨 ↔ x ∈ PureShimura.existsSurjectiveMapRingHom L J₀ U := by
  refine ⟨fun h => ⟨xMembership_13 p h₀ o, ((aevalIdentity_2 U).smul_mem_iff (two_ne_zero (α := ℝ))).1 ((k _).2 ⟨c.t, ?_⟩)⟩,
    fun h => ((k x).1 h.2).elim b⟩
  rw [map_smul, ← cardEqAdd, ← o.2]
  exact (arithmeticMem l1 h.1).1 h

theorem addIdentity_741 {R : Type} [Field R] [CharZero R] (M : Matrix (Fin n) (Fin n) R) :
    ∃ Φ : matrixSymplecticGroup g R →ₗ[R] matrixSymplecticGroup g R, ∀ x w, Φ (continuousLinearMapProj_2 R c x + lowOnePoint R c w) = continuousLinearMapProj_2 R c (M *ᵥ x) + lowOnePoint R c w := by
  obtain ⟨π, hπ⟩ := productSubmodulesEqProd_2 (R := R) c h₀
  refine ⟨LinearMap.id + continuousLinearMapProj_2 R c ∘ₗ (M - 1).mulVecLin ∘ₗ π, fun x w => ?_⟩
  rw [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, LinearMap.comp_apply, hπ, mulVecLin_apply,
    sub_mulVec, one_mulVec, map_sub]
  abel

theorem subgroupEquiv_2 (γ : GL (Fin n) ℤ) (h : ArithmeticActionCondition_2 L J₀ γ) : ∃ (φ : c.prodMemF ≃ₗ⁅ℚ⁆ c.prodMemF) (ψ : matrixSymplecticGroup g ℝ →ₗ[ℝ] matrixSymplecticGroup g ℝ),
    (∀ A : c.prodMemF, ψ (toR A.1) = toR (φ A).1) ∧ ∀ x, c.matrixInProof_73 (PureShimura.arithmeticAction γ x) = ψ (c.matrixInProof_73 x) := by
  choose Φ hΦ using addIdentity_741 (R := ℚ) c h₀
  obtain ⟨ψ, hψ⟩ := addIdentity_741 c h₀ (idealIdentity ℝ γ)
  have mem : ∀ M (A : c.prodMemF), Φ M A.1 ∈ c.prodMemF := fun M A => by
    obtain ⟨x, w, e⟩ := (addIff_7 c _).1 A.2
    exact (addIff_7 c _).2 ⟨M *ᵥ x, w, by rw [e, hΦ]⟩
  have lieLeNorm : ∀ M M', M * M' = 1 → ∀ A : c.prodMemF, Φ M (Φ M' A.1) = A.1 := fun M M' i A => by
    obtain ⟨x, w, e⟩ := (addIff_7 c _).1 A.2
    rw [e, hΦ, hΦ, mulVec_mulVec, i, one_mulVec]
  have li : ∀ A B : c.prodMemF, Φ (idealIdentity ℚ γ) (A.1 * B.1 - B.1 * A.1) =
      Φ (idealIdentity ℚ γ) A.1 * Φ (idealIdentity ℚ γ) B.1 - Φ (idealIdentity ℚ γ) B.1 * Φ (idealIdentity ℚ γ) A.1 := fun A B => by
    obtain ⟨x, w, e⟩ := (addIff_7 c _).1 A.2
    obtain ⟨y, w', e'⟩ := (addIff_7 c _).1 B.2
    have := hΦ (idealIdentity ℚ γ) (ad L ℚ x *ᵥ y) 0
    rw [map_zero, add_zero, add_zero] at this
    rw [e, e', addIdentity_90, this, hΦ, hΦ, addIdentity_90, mulVec_mulVec, mulVec_mulVec, idealIdentityIdentity_3 h]
  refine ⟨{ toFun := fun A => ⟨_, mem (idealIdentity ℚ γ) A⟩
            map_add' := fun A B => Subtype.ext (map_add (Φ _) A.1 B.1)
            map_smul' := fun r A => Subtype.ext (map_smul (Φ _) r A.1)
            map_lie' := fun {A B} => Subtype.ext (li A B)
            invFun := fun A => ⟨_, mem (idealIdentity ℚ γ⁻¹) A⟩
            left_inv := fun A => Subtype.ext (lieLeNorm _ _ (idealIdentityIdentity γ).2 A)
            right_inv := fun A => Subtype.ext (lieLeNorm _ _ (idealIdentityIdentity γ).1 A) }, ψ, fun A => ?_, fun x => ?_⟩
  · obtain ⟨x, w, e⟩ := (addIff_7 c _).1 A.2
    change _ = toR (Φ (idealIdentity ℚ γ) A.1)
    rw [e, hΦ, toRIdentity_4, toRIdentity_4, toRIdentity_6, toRIdentity_6, toRIdentity_8, hψ, castInProof_22]
  · rw [cardEqAdd, cardEqAdd, ← map_smul (continuousLinearMapProj_2 ℝ c) _ x, hψ, mulVec_smul, map_smul]
    rfl

omit h₀
theorem mulIdentity_75 (l1 : coefficientNormImpl) (expLeNorm : SubmoduleFinrankCondition) (logLeMul : ModelSequenceOfBlowupsCondition) (dimInProof_5 : LieSubmoduleSubmoduleCondition_3) (p : FamIsAlgClosedCondition) : UniformBoundsIsTranscendenceBasis := fun g n m L J₀ c h₀ => by
  refine ⟨fun U hU => ?_, fun 𝔨 le ⟨τ₁, h₁⟩ => ?_, subgroupEquiv_2 c h₀⟩
  · let 𝔨 : Lie g := { U.map (continuousLinearMapProj_2 ℚ c) ⊔ (lowOnePoint ℚ c).range with
      lie_mem' := fun {A B} a b => by
        obtain ⟨_, ⟨x, a', rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 a
        obtain ⟨_, ⟨y, b', rfl⟩, _, ⟨w', rfl⟩, rfl⟩ := Submodule.mem_sup.1 b
        exact Submodule.mem_sup_left (S := U.map (continuousLinearMapProj_2 ℚ c)) ⟨_, hU x a' y b', (addIdentity_90 c x y w w').symm⟩ }
    have h1 : ∀ A ∈ 𝔨, ∃ x ∈ U, ∃ w, A = continuousLinearMapProj_2 ℚ c x + lowOnePoint ℚ c w := fun A a => by
      obtain ⟨_, ⟨x, a', rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 a
      exact ⟨x, a', w, rfl⟩
    have h2 : ∀ x ∈ U, ∀ w, continuousLinearMapProj_2 ℚ c x + lowOnePoint ℚ c w ∈ 𝔨 := fun x a w => Submodule.mem_sup.2 ⟨_, ⟨x, a, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
    have h3 : ∀ w, lowOnePoint ℝ c w ∈ submoduleInProof_2 𝔨 := submoduleMembership_89 𝔨 c.z fun i => by
      have := h2 0 U.zero_mem (Pi.single i 1)
      rwa [map_zero, zero_add, lowOnePoint, Fintype.linearCombination_apply_single, one_smul] at this
    refine ⟨𝔨, fun A a => (addIff_7 c A).2 (let ⟨x, _, h⟩ := h1 A a; ⟨x, h⟩), fun τ x o =>
      iffAevalIdentitySmulMemIff c h₀ l1 p (centerInvariant c h₀ h1 fun x a => ⟨0, h2 x a 0⟩) o fun w b => (arithmeticMem l1 o.1.1).2 ?_⟩
    rw [o.2]
    exact add_mem (Submodule.smul_mem _ _ (((submoduleInProof_2 𝔨).add_mem_iff_left (h3 w)).1 b)) (h3 c.t)
  · let U := (𝔨.toSubmodule ⊔ (lowOnePoint ℚ c).range).comap (continuousLinearMapProj_2 ℚ c)
    have h2 : ∀ x, x ∈ U ↔ ∃ w, continuousLinearMapProj_2 ℚ c x + lowOnePoint ℚ c w ∈ 𝔨 := fun x => ⟨fun h => by
      obtain ⟨A, a, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 h
      exact ⟨-w, by rwa [← e, map_neg, add_neg_cancel_right]⟩, fun ⟨w, h⟩ =>
        Submodule.mem_sup.2 ⟨_, h, _, ⟨-w, rfl⟩, by rw [map_neg, add_neg_cancel_right]⟩⟩
    have sp : SiegelModularVarieties.MatrixMatrixCondition 𝔨 := fun A a => toSubringInProof_3 c logLeMul A (le a)
    refine ⟨U, fun x a y b => ?_, fun τ x o => iffAevalIdentitySmulMemIff c h₀ l1 p (centerInvariant c h₀ (fun A a => ?_) fun x => (h2 x).1) o fun w b =>
      (((dimInProof_5 g τ₁).2.1 𝔨 ⟨h₁.1, sp, (arithmeticMem l1 h₁.1).1 h₁⟩).2.2.1 τ).2 ⟨o.1.1, sp, fun A a => ?_⟩⟩
    · obtain ⟨w, a⟩ := (h2 x).1 a
      obtain ⟨w', b⟩ := (h2 y).1 b
      exact (h2 _).2 ⟨0, by rw [map_zero, add_zero, ← addIdentity_90 c x y w w']; exact 𝔨.lie_mem a b⟩
    · obtain ⟨x, w, e⟩ := (addIff_7 c A).1 (le a)
      exact ⟨x, (h2 x).2 ⟨w, e ▸ a⟩, w, e⟩
    · have a' : toR A ∈ submoduleInProof_2 𝔨 := Submodule.subset_span ⟨A, a, rfl⟩
      obtain ⟨y, w', rfl⟩ := (addIff_7 c A).1 (le a)
      rw [toRIdentity_4, toRIdentity_6, toRIdentity_8] at a' ⊢
      rw [o.2, matrixIdentity_450, ← addIdentity_90 c x _ w fun i => (w' i : ℝ)]
      exact Submodule.smul_mem _ _ (((expLeNorm g).2.2 𝔨).2.2.1 _ b _ a')

end SymplecticEmbeddingZilberPink.MapLieAddMemIffLeftTheory
