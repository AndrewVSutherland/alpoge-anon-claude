module
public import P.GaloisPrimeEstimates.ResidueCoordinates.BasisRepr
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

theorem xInProof_10 {α β γ : Type} {A : MixedSampleSpace → α} {B : MixedSampleSpace → β} {Z : MixedSampleSpace → γ} (ha : IsDeterminedBy A Z)
    (hb : IsDeterminedBy B Z) : IsDeterminedBy (pairVariables A B) Z :=
  fun ω ω' e => Prod.ext (ha ω ω' e) (hb ω ω' e)

theorem xInProof_9 {α β γ : Type} {A : MixedSampleSpace → α} {B : MixedSampleSpace → β} {Z : MixedSampleSpace → γ} (h₁ : IsDeterminedBy A B)
    (h₂ : IsDeterminedBy B Z) : IsDeterminedBy A Z :=
  fun ω ω' e => h₁ ω ω' (h₂ ω ω' e)

theorem leAntisymmEq_3 {α β : Type} {A : MixedSampleSpace → α} {B : MixedSampleSpace → β} (hA : Loc A) (hB : Loc B) (h₁ : IsDeterminedBy A B)
    (h₂ : IsDeterminedBy B A) : H A = H B :=
  le_antisymm (logIdentityCardBoundLe hB h₁) (logIdentityCardBoundLe hA h₂)

theorem rangeBound_31 {α β : Type} {A : MixedSampleSpace → α} {Z : MixedSampleSpace → β} (h : IsDeterminedBy A Z)
    [Finite (Set.range Z)] : (Set.range A).ncard ≤ (Set.range Z).ncard := by
  have e : Set.range A = Set.range (fun c : Set.range Z => A c.2.choose) := by
    ext a
    constructor
    · rintro ⟨ω, rfl⟩
      exact ⟨⟨Z ω, ω, rfl⟩, h _ _ (⟨Z ω, ω, rfl⟩ : Set.range Z).2.choose_spec⟩
    · rintro ⟨c, rfl⟩
      exact ⟨_, rfl⟩
  rw [e, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Finite.card_range_le _

theorem distLeCard_18 {K : Type} [Field K] (W : GaussianGeometry K) {O : Type} [CommRing O] {D : Type} [Fintype D]
    [DecidableEq D] (b : Module.Basis D ℤ O) (𝔫 : Ideal O) (π : O) {q MvPolynomialIsHomogeneousCondition_2 Ω : ℕ} [NeZero q] [NeZero MvPolynomialIsHomogeneousCondition_2]
    {X'' : MixedSampleSpace → expIdentity D q} {Y₀ : MixedSampleSpace → expIdentity D MvPolynomialIsHomogeneousCondition_2} (hU : IsUniformLocal (pairVariables X'' Y₀)) (C : MixedSampleSpace → ℕ) (Y' : MixedSampleSpace → expIdentity D MvPolynomialIsHomogeneousCondition_2)
    (hC : IsDeterminedBy C (pairVariables X'' Y₀))
    (hY' : IsDeterminedBy Y' (pairVariables (fun ω => X'' ω - expIdentity_2 b q (π * lieLeNorm b (Y₀ ω))) Y₀)) {τ₀ : ℝ} (hτ : τ₀ ≤ 1 / 2)
    (f : expIdentity D q × ℕ → ((O ⧸ 𝔫) × (D → ℕ)) × expIdentity D MvPolynomialIsHomogeneousCondition_2) (g : ((O ⧸ 𝔫) × (D → ℕ)) × expIdentity D MvPolynomialIsHomogeneousCondition_2 → expIdentity D q × ℕ)
    (hf : eventProbability (fun ω => f (X'' ω, C ω) ≠
      ((Ideal.Quotient.mk 𝔫 (lieLeNorm b (X'' ω - expIdentity_2 b q (π * lieLeNorm b (Y₀ ω)))),
        elimInProof_10 Ω (X'' ω - expIdentity_2 b q (π * lieLeNorm b (Y₀ ω)))), Y' ω)) ≤ τ₀)
    (hg : eventProbability (fun ω => g ((Ideal.Quotient.mk 𝔫 (lieLeNorm b (X'' ω - expIdentity_2 b q (π * lieLeNorm b (Y₀ ω)))),
        elimInProof_10 Ω (X'' ω - expIdentity_2 b q (π * lieLeNorm b (Y₀ ω)))), Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀) :
    dist (entropyFiltration W (pairVariables X'' C))
      (entropyFiltration W (pairVariables (fun ω => (Ideal.Quotient.mk 𝔫 (lieLeNorm b (X'' ω - expIdentity_2 b q (π * lieLeNorm b (Y₀ ω)))),
        elimInProof_10 Ω (X'' ω - expIdentity_2 b q (π * lieLeNorm b (Y₀ ω))))) Y')) ≤
      2 * binEntropyBound τ₀ (Fintype.card D * Real.log q + Fintype.card D * Real.log MvPolynomialIsHomogeneousCondition_2) := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : MixedSampleSpace → expIdentity D q, X = fun ω => X'' ω - expIdentity_2 b q (π * lieLeNorm b (Y₀ ω)) := ⟨_, rfl⟩
  have hXIdentity_10 : ∀ ω, X'' ω - expIdentity_2 b q (π * lieLeNorm b (Y₀ ω)) = X ω := fun ω => by rw [hX]
  simp only [hXIdentity_10] at hf hg ⊢
  rw [← hX] at hY'
  set V : MixedSampleSpace → expIdentity D q × expIdentity D MvPolynomialIsHomogeneousCondition_2 := pairVariables X'' Y₀ with hV
  have hL : Loc V := hU.1
  have hFDivisibility : IsDeterminedBy X V := fun ω ω' e => by
    simp only [hX]; simp only [hV, Prod.ext_iff] at e; rw [e.1, e.2]
  set MvPolynomialCardCondition_5 : MixedSampleSpace → (O ⧸ 𝔫) × (D → ℕ) := fun ω => (Ideal.Quotient.mk 𝔫 (lieLeNorm b (X ω)), elimInProof_10 Ω (X ω)) with hEV
  set Z₁ : MixedSampleSpace → expIdentity D q × ℕ := pairVariables X'' C with dependsOnInProof_15
  set Z₂ : MixedSampleSpace → ((O ⧸ 𝔫) × (D → ℕ)) × expIdentity D MvPolynomialIsHomogeneousCondition_2 := pairVariables MvPolynomialCardCondition_5 Y' with hZNotMemLattice
  have hExtIffIdentity : IsDeterminedBy Z₁ V :=
    xInProof_10 (fun ω ω' e => by simp only [hV, Prod.ext_iff] at e; exact e.1) hC
  have hXInProof_9 : IsDeterminedBy MvPolynomialCardCondition_5 V := fun ω ω' e => by
    have h := hFDivisibility ω ω' e
    simp only [hEV, h]
  have hXInProof_6 : IsDeterminedBy Y' V :=
    xInProof_9 hY' (xInProof_10 hFDivisibility fun ω ω' e => by simp only [hV, Prod.ext_iff] at e; exact e.2)
  have hXInProof_10 : IsDeterminedBy Z₂ V := xInProof_10 hXInProof_9 hXInProof_6
  have hL₁ : Loc Z₁ := hL.rootSharpMordellConjecture hExtIffIdentity
  have hL₂ : Loc Z₂ := hL.rootSharpMordellConjecture hXInProof_10
  have hLocIdentity_18 : Loc (pairVariables Z₁ Z₂) := hL₁.evalEqZero hL₂
  set N : ℕ := q ^ Fintype.card D * MvPolynomialIsHomogeneousCondition_2 ^ Fintype.card D with hXIdentity_2
  have hcard : ∀ {α : Type} (A : MixedSampleSpace → α), IsDeterminedBy A V → (Set.range A).ncard ≤ N := by
    intro α A hA
    refine (rangeBound_31 hA).trans ((Set.ncard_le_ncard (Set.subset_univ _)).trans ?_)
    rw [Set.ncard_univ, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_zmod,
      Nat.card_eq_fintype_card]
  have hN : (Set.range (pairVariables Z₁ Z₂)).ncard ≤ N := hcard _ (xInProof_10 hExtIffIdentity hXInProof_10)
  set AevalCharZeroCondition : MixedSampleSpace → expIdentity D q × ℕ := fun ω => g (Z₂ ω) with hCenterEqTop
  set colIdentity_3 : MixedSampleSpace → ((O ⧸ 𝔫) × (D → ℕ)) × expIdentity D MvPolynomialIsHomogeneousCondition_2 := fun ω => f (Z₁ ω) with hSubsetIdentity
  have hXInProof_8 : IsDeterminedBy AevalCharZeroCondition Z₂ := fun ω ω' e => by
    show g (Z₂ ω) = g (Z₂ ω')
    rw [e]
  have hColIdentityIdentity_2 : IsDeterminedBy colIdentity_3 Z₁ := fun ω ω' e => by
    show f (Z₁ ω) = f (Z₁ ω')
    rw [e]
  have hpg : eventProbability (fun ω => pairVariables Z₁ Z₂ ω ≠ pairVariables AevalCharZeroCondition Z₂ ω) ≤ τ₀ := by
    refine le_of_eq_of_le (propextSubmoduleEq fun ω => ?_) hg
    constructor
    · intro h h'
      exact h (show (Z₁ ω, Z₂ ω) = (AevalCharZeroCondition ω, Z₂ ω) by rw [show AevalCharZeroCondition ω = Z₁ ω from h'])
    · intro h h'
      exact h (Prod.ext_iff.1 h').1.symm
  have hpf : eventProbability (fun ω => pairVariables Z₁ Z₂ ω ≠ pairVariables Z₁ colIdentity_3 ω) ≤ τ₀ := by
    refine le_of_eq_of_le (propextSubmoduleEq fun ω => ?_) hf
    constructor
    · intro h h'
      exact h (show (Z₁ ω, Z₂ ω) = (Z₁ ω, colIdentity_3 ω) by rw [show colIdentity_3 ω = Z₂ ω from h'])
    · intro h h'
      exact h (Prod.ext_iff.1 h').2.symm
  have hAddLeL : Loc (pairVariables AevalCharZeroCondition Z₂) := (hL₂.rootSharpMordellConjecture hXInProof_8).evalEqZero hL₂
  have frInProof_2 : Loc (pairVariables Z₁ colIdentity_3) := hL₁.evalEqZero (hL₁.rootSharpMordellConjecture hColIdentityIdentity_2)
  have hA := subLeBinEntropy hLocIdentity_18 hAddLeL hN
  have hB := subLeBinEntropy hLocIdentity_18 frInProof_2 hN
  have specInProof : IsDeterminedBy (pairVariables AevalCharZeroCondition Z₂) (pairVariables Z₁ Z₂) := fun ω ω' e => by
    have e2 : Z₂ ω = Z₂ ω' := (Prod.ext_iff.1 e).2
    exact Prod.ext (hXInProof_8 ω ω' e2) e2
  have specInProof_3 : IsDeterminedBy (pairVariables Z₁ colIdentity_3) (pairVariables Z₁ Z₂) := fun ω ω' e => by
    have e1 : Z₁ ω = Z₁ ω' := (Prod.ext_iff.1 e).1
    exact Prod.ext e1 (hColIdentityIdentity_2 ω ω' e1)
  have hPowIdentity_107 : H (pairVariables (pairVariables Z₁ Z₂) (pairVariables AevalCharZeroCondition Z₂)) = H (pairVariables Z₁ Z₂) :=
    leAntisymmEq_3 (hLocIdentity_18.evalEqZero hAddLeL) hLocIdentity_18 (fun ω ω' e => Prod.ext e (specInProof ω ω' e))
      (fun ω ω' e => (Prod.ext_iff.1 e).1)
  have hXInProof_14 : H (pairVariables AevalCharZeroCondition Z₂) = H Z₂ :=
    leAntisymmEq_3 hAddLeL hL₂ (fun ω ω' e => Prod.ext (hXInProof_8 ω ω' e) e) (fun ω ω' e => (Prod.ext_iff.1 e).2)
  have hColIdentityIdentity_4 : H (pairVariables (pairVariables Z₁ Z₂) (pairVariables Z₁ colIdentity_3)) = H (pairVariables Z₁ Z₂) :=
    leAntisymmEq_3 (hLocIdentity_18.evalEqZero frInProof_2) hLocIdentity_18 (fun ω ω' e => Prod.ext e (specInProof_3 ω ω' e))
      (fun ω ω' e => (Prod.ext_iff.1 e).1)
  have hColIdentityIdentity_5 : H (pairVariables Z₁ colIdentity_3) = H Z₁ :=
    leAntisymmEq_3 frInProof_2 hL₁ (fun ω ω' e => Prod.ext e (hColIdentityIdentity_2 ω ω' e)) (fun ω ω' e => (Prod.ext_iff.1 e).1)
  rw [hPowIdentity_107, hXInProof_14] at hA
  rw [hColIdentityIdentity_4, hColIdentityIdentity_5] at hB
  set T : ℝ := Fintype.card D * Real.log q + Fintype.card D * Real.log MvPolynomialIsHomogeneousCondition_2 with hT
  have hLogBound_38 : Real.log ((N : ℕ) : ℝ) = T := by
    rw [hT, hXIdentity_2, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Real.log_mul (pow_ne_zero _ (by exact_mod_cast NeZero.ne q))
        (pow_ne_zero _ (by exact_mod_cast NeZero.ne MvPolynomialIsHomogeneousCondition_2)), Real.log_pow, Real.log_pow]
  have mono : ∀ valuationLtOne_3 : ℝ, valuationLtOne_3 = eventProbability (fun ω => pairVariables Z₁ Z₂ ω ≠ pairVariables AevalCharZeroCondition Z₂ ω) ∨
      valuationLtOne_3 = eventProbability (fun ω => pairVariables Z₁ Z₂ ω ≠ pairVariables Z₁ colIdentity_3 ω) → valuationLtOne_3 ≤ τ₀ →
      Real.binEntropy valuationLtOne_3 + valuationLtOne_3 * Real.log ((N : ℕ) : ℝ) ≤ Real.binEntropy τ₀ + τ₀ * T := by
    intro valuationLtOne_3 hpe hle
    have hMeasureRealNonnegIdentity : 0 ≤ valuationLtOne_3 := by
      rcases hpe with rfl | rfl <;> exact valueNonneg_6 _
    have inlInProof_57 : 0 ≤ τ₀ := hMeasureRealNonnegIdentity.trans hle
    have submoduleDep_17 : Real.binEntropy valuationLtOne_3 ≤ Real.binEntropy τ₀ :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hMeasureRealNonnegIdentity, by linarith⟩ ⟨inlInProof_57, by linarith⟩ hle
    have hT0Impl : 0 ≤ T := by rw [← hLogBound_38]; exact Real.log_natCast_nonneg _
    rw [hLogBound_38]
    nlinarith
  have hA' : H (pairVariables Z₁ Z₂) - H Z₂ ≤ Real.binEntropy τ₀ + τ₀ * T :=
    hA.trans (mono _ (Or.inl rfl) hpg)
  have hB' : H (pairVariables Z₁ Z₂) - H Z₁ ≤ Real.binEntropy τ₀ + τ₀ * T :=
    hB.trans (mono _ (Or.inr rfl) hpf)
  calc dist (entropyFiltration W Z₁) (entropyFiltration W Z₂) ≤ √(H (pairVariables Z₁ Z₂) - H Z₂) + √(H (pairVariables Z₁ Z₂) - H Z₁) := dist_entropyFiltration_le_sqrt_condEntropy_add hL₁ hL₂
    _ ≤ binEntropyBound τ₀ T + binEntropyBound τ₀ T := add_le_add (Real.sqrt_le_sqrt hA') (Real.sqrt_le_sqrt hB')
    _ = 2 * binEntropyBound τ₀ T := by ring

end ZeroFreeHalfPlane.Field
