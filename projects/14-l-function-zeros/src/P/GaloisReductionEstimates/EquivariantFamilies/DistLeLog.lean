module

public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

theorem xInProof_8 {α β γ : Type} {A : MixedSampleSpace → α} {B : MixedSampleSpace → β} {Z : MixedSampleSpace → γ} (ha : IsDeterminedBy A Z)
    (hb : IsDeterminedBy B Z) : IsDeterminedBy (pairVariables A B) Z :=
  fun ω ω' e => Prod.ext (ha ω ω' e) (hb ω ω' e)

theorem xInProof_12 {α β γ : Type} {A : MixedSampleSpace → α} {B : MixedSampleSpace → β} {Z : MixedSampleSpace → γ} (h₁ : IsDeterminedBy A B)
    (h₂ : IsDeterminedBy B Z) : IsDeterminedBy A Z :=
  fun ω ω' e => h₁ ω ω' (h₂ ω ω' e)

theorem leAntisymmEq_4 {α β : Type} {A : MixedSampleSpace → α} {B : MixedSampleSpace → β} (hA : Loc A) (hB : Loc B) (h₁ : IsDeterminedBy A B)
    (h₂ : IsDeterminedBy B A) : H A = H B :=
  le_antisymm (logIdentityCardBoundLe hB h₁) (logIdentityCardBoundLe hA h₂)

theorem rangeBound_95 {α β : Type} {A : MixedSampleSpace → α} {Z : MixedSampleSpace → β} (h : IsDeterminedBy A Z)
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

theorem distLeLog_11 {K : Type} [Field K] (W : GaussianGeometry K) {q D Ω P : ℕ} [NeZero q] [NeZero D]
    {X'' : MixedSampleSpace → ZMod q} {Y₀ : MixedSampleSpace → ZMod D} (hU : IsUniformLocal (pairVariables X'' Y₀)) (C : MixedSampleSpace → ℕ) (Y' : MixedSampleSpace → ZMod D)
    (hC : IsDeterminedBy C (pairVariables X'' Y₀))
    (hY' : IsDeterminedBy Y' (pairVariables (fun ω => X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)) Y₀)) {τ₀ : ℝ} (hτ : τ₀ ≤ 1 / 2)
    (f : ZMod q × ℕ → ZMod P × ℕ × ZMod D) (g : ZMod P × ℕ × ZMod D → ZMod q × ℕ)
    (hf : eventProbability (fun ω => f (X'' ω, C ω) ≠
      ((((X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val : ZMod P)),
        (X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val / Ω, Y' ω)) ≤ τ₀)
    (hg : eventProbability (fun ω => g ((((X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val : ZMod P)),
        (X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val / Ω, Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀) :
    dist (entropyFiltration W (pairVariables X'' C))
      (entropyFiltration W (pairVariables (fun ω => ((((X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val : ZMod P)),
        (X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)).val / Ω)) Y')) ≤
      2 * binEntropyBound τ₀ (Real.log q + Real.log D) := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : MixedSampleSpace → ZMod q, X = fun ω => X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q) := ⟨_, rfl⟩
  have hXIdentity_10 : ∀ ω, X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q) = X ω := fun ω => by rw [hX]
  simp only [hXIdentity_10] at hf hg ⊢
  rw [← hX] at hY'
  set V : MixedSampleSpace → ZMod q × ZMod D := pairVariables X'' Y₀ with hV
  have hL : Loc V := hU.1
  have hFDivisibility : IsDeterminedBy X V := fun ω ω' e => by
    simp only [hX]; simp only [hV, Prod.ext_iff] at e; rw [e.1, e.2]
  set MvPolynomialCardCondition_5 : MixedSampleSpace → ZMod P × ℕ := fun ω => (((X ω).val : ZMod P), (X ω).val / Ω) with hEV
  set Z₁ : MixedSampleSpace → ZMod q × ℕ := pairVariables X'' C with dependsOnInProof_15
  set Z₂ : MixedSampleSpace → (ZMod P × ℕ) × ZMod D := pairVariables MvPolynomialCardCondition_5 Y' with hZNotMemLattice
  have hExtIffIdentity : IsDeterminedBy Z₁ V := xInProof_8 (fun ω ω' e => by simp only [hV, Prod.ext_iff] at e; exact e.1) hC
  have hXInProof_9 : IsDeterminedBy MvPolynomialCardCondition_5 V := fun ω ω' e => by
    have h := hFDivisibility ω ω' e
    simp only [hEV, h]
  have hXInProof_6 : IsDeterminedBy Y' V :=
    xInProof_12 hY' (xInProof_8 hFDivisibility fun ω ω' e => by simp only [hV, Prod.ext_iff] at e; exact e.2)
  have hXInProof_10 : IsDeterminedBy Z₂ V := xInProof_8 hXInProof_9 hXInProof_6
  have hL₁ : Loc Z₁ := hL.rootSharpMordellConjecture hExtIffIdentity
  have hL₂ : Loc Z₂ := hL.rootSharpMordellConjecture hXInProof_10
  have hLocIdentity_18 : Loc (pairVariables Z₁ Z₂) := hL₁.evalEqZero hL₂
  have hcard : ∀ {α : Type} (A : MixedSampleSpace → α), IsDeterminedBy A V → (Set.range A).ncard ≤ q * D := by
    intro α A hA
    refine (rangeBound_95 hA).trans ((Set.ncard_le_ncard (Set.subset_univ _)).trans ?_)
    rw [Set.ncard_univ, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have hN : (Set.range (pairVariables Z₁ Z₂)).ncard ≤ q * D := hcard _ (xInProof_8 hExtIffIdentity hXInProof_10)
  set AevalCharZeroCondition : MixedSampleSpace → ZMod q × ℕ := fun ω => g ((MvPolynomialCardCondition_5 ω).1, (MvPolynomialCardCondition_5 ω).2, Y' ω) with hCenterEqTop
  set colIdentity_3 : MixedSampleSpace → (ZMod P × ℕ) × ZMod D := fun ω => (((f (X'' ω, C ω)).1, (f (X'' ω, C ω)).2.1),
    (f (X'' ω, C ω)).2.2) with hSubsetIdentity
  have hXInProof_8 : IsDeterminedBy AevalCharZeroCondition Z₂ := fun ω ω' e => by
    simp only [hZNotMemLattice, Prod.ext_iff] at e; simp only [hCenterEqTop, hEV] at e ⊢
    rw [e.1.1, e.1.2, e.2]
  have hColIdentityIdentity_2 : IsDeterminedBy colIdentity_3 Z₁ := fun ω ω' e => by
    simp only [dependsOnInProof_15, Prod.ext_iff] at e; simp only [hSubsetIdentity]; rw [e.1, e.2]
  have hpg : eventProbability (fun ω => pairVariables Z₁ Z₂ ω ≠ pairVariables AevalCharZeroCondition Z₂ ω) ≤ τ₀ := by
    refine le_of_eq_of_le (propextSubmoduleEq fun ω => ?_) hg
    simp only [dependsOnInProof_15, hZNotMemLattice, hCenterEqTop, hEV, ne_eq, Prod.ext_iff, and_true]
    exact ⟨fun h h' => h ⟨h'.1.symm, h'.2.symm⟩, fun h h' => h ⟨h'.1.symm, h'.2.symm⟩⟩
  have hpf : eventProbability (fun ω => pairVariables Z₁ Z₂ ω ≠ pairVariables Z₁ colIdentity_3 ω) ≤ τ₀ := by
    refine le_of_eq_of_le (propextSubmoduleEq fun ω => ?_) hf
    simp only [dependsOnInProof_15, hZNotMemLattice, hSubsetIdentity, hEV, ne_eq, Prod.ext_iff, true_and]
    constructor
    · intro h h'; exact h ⟨⟨h'.1.symm, h'.2.1.symm⟩, h'.2.2.symm⟩
    · intro h h'; exact h ⟨h'.1.1.symm, h'.1.2.symm, h'.2.symm⟩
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
    leAntisymmEq_4 (hLocIdentity_18.evalEqZero hAddLeL) hLocIdentity_18 (fun ω ω' e => Prod.ext e (specInProof ω ω' e))
      (fun ω ω' e => (Prod.ext_iff.1 e).1)
  have hXInProof_14 : H (pairVariables AevalCharZeroCondition Z₂) = H Z₂ :=
    leAntisymmEq_4 hAddLeL hL₂ (fun ω ω' e => Prod.ext (hXInProof_8 ω ω' e) e) (fun ω ω' e => (Prod.ext_iff.1 e).2)
  have hColIdentityIdentity_4 : H (pairVariables (pairVariables Z₁ Z₂) (pairVariables Z₁ colIdentity_3)) = H (pairVariables Z₁ Z₂) :=
    leAntisymmEq_4 (hLocIdentity_18.evalEqZero frInProof_2) hLocIdentity_18 (fun ω ω' e => Prod.ext e (specInProof_3 ω ω' e))
      (fun ω ω' e => (Prod.ext_iff.1 e).1)
  have hColIdentityIdentity_5 : H (pairVariables Z₁ colIdentity_3) = H Z₁ :=
    leAntisymmEq_4 frInProof_2 hL₁ (fun ω ω' e => Prod.ext e (hColIdentityIdentity_2 ω ω' e)) (fun ω ω' e => (Prod.ext_iff.1 e).1)
  rw [hPowIdentity_107, hXInProof_14] at hA
  rw [hColIdentityIdentity_4, hColIdentityIdentity_5] at hB
  set T : ℝ := Real.log q + Real.log D with hT
  have hLogBound_38 : Real.log ((q * D : ℕ) : ℝ) = T := by
    rw [hT, Nat.cast_mul, Real.log_mul (by exact_mod_cast NeZero.ne q) (by exact_mod_cast NeZero.ne D)]
  have hLogNonneg : 0 ≤ T := by rw [← hLogBound_38]; exact Real.log_natCast_nonneg _
  have mono : ∀ valuationLtOne_3 : ℝ, valuationLtOne_3 = eventProbability (fun ω => pairVariables Z₁ Z₂ ω ≠ pairVariables AevalCharZeroCondition Z₂ ω) ∨
      valuationLtOne_3 = eventProbability (fun ω => pairVariables Z₁ Z₂ ω ≠ pairVariables Z₁ colIdentity_3 ω) → valuationLtOne_3 ≤ τ₀ →
      Real.binEntropy valuationLtOne_3 + valuationLtOne_3 * Real.log ((q * D : ℕ) : ℝ) ≤ Real.binEntropy τ₀ + τ₀ * T := by
    intro valuationLtOne_3 hpe hle
    have hMeasureRealNonnegIdentity : 0 ≤ valuationLtOne_3 := by
      rcases hpe with rfl | rfl <;> exact valueNonneg_6 _
    have inlInProof_57 : 0 ≤ τ₀ := hMeasureRealNonnegIdentity.trans hle
    have submoduleDep_17 : Real.binEntropy valuationLtOne_3 ≤ Real.binEntropy τ₀ :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hMeasureRealNonnegIdentity, by linarith⟩ ⟨inlInProof_57, by linarith⟩ hle
    rw [hLogBound_38]
    nlinarith
  have hA' : H (pairVariables Z₁ Z₂) - H Z₂ ≤ Real.binEntropy τ₀ + τ₀ * T :=
    hA.trans (mono _ (Or.inl rfl) hpg)
  have hB' : H (pairVariables Z₁ Z₂) - H Z₁ ≤ Real.binEntropy τ₀ + τ₀ * T :=
    hB.trans (mono _ (Or.inr rfl) hpf)
  calc dist (entropyFiltration W Z₁) (entropyFiltration W Z₂) ≤ √(H (pairVariables Z₁ Z₂) - H Z₂) + √(H (pairVariables Z₁ Z₂) - H Z₁) := dist_entropyFiltration_le_sqrt_condEntropy_add hL₁ hL₂
    _ ≤ binEntropyBound τ₀ T + binEntropyBound τ₀ T := add_le_add (Real.sqrt_le_sqrt hA') (Real.sqrt_le_sqrt hB')
    _ = 2 * binEntropyBound τ₀ T := by ring

end ZeroFreeHalfPlane
