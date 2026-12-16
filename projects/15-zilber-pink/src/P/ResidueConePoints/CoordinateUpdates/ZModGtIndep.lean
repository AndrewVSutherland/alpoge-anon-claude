module

public import P.ResidueConePoints.CoordinateUpdates.MatrixCard
public import P.ResidueConePoints.CoordinateUpdates.EBound
public import P.GaloisReductionEstimates.UniformModularVariables.LastHlast
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁]
  [DecidableEq σ₁] (j : σ₁)

theorem zModGtIndep {τ : ℝ} {M : ℕ} [NeZero M] {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [Fintype carrierInProof_14] (X : MixedSampleSpace → ZMod M)
    (T₀ : MixedSampleSpace → carrierInProof_13) (T₁ : MixedSampleSpace → carrierInProof_14) (hNormLeT : IsUniformLocal fun ω => (X ω, T₀ ω, T₁ ω))
    (V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ℤ) (hV : V none = lieLeNorm X)
    (locInl : ∀ a, Loc (V (some (.inl a))) ∧ IsDeterminedBy (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ IsDeterminedBy (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod (p ^ n)) (hE : SubmoduleCondition_2 τ E V) (v' : ℤ)
    (hInrGt_2 : eventProbability (fun ω => lieLeNorm (mvPolynomialPolynomial_2 X (fun ω => v' * V (some (.inr j)) ω)) ω ≠
      lieLeNorm X ω + v' * V (some (.inr j)) ω) ≤ τ) :
    ∃ (R₀ : MixedSampleSpace → σ₀ → ZMod (p ^ n)) (R₁ : MixedSampleSpace → σ₁ → ZMod (p ^ n)) (R₂ : MixedSampleSpace → ZMod (p ^ n))
      (E'' : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod (p ^ n)) (Z₀ : MixedSampleSpace → carrierInProof_13) (Z₁ : MixedSampleSpace → carrierInProof_14) (Z₂ : MixedSampleSpace → ZMod M),
      IsUniformLocal (fun ω => (R₂ ω, R₀ ω, R₁ ω)) ∧
      Indep (fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω)) (fun ω => (R₂ ω, R₀ ω, R₁ ω)) ∧
      IsUniformLocal (fun ω α => E'' α ω) ∧
      IsUniformLocal (fun ω => ((E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω, Z₂ ω),
        ((fun a => E'' (some (.inl a)) ω), Z₀ ω), ((fun b' => E'' (some (.inr b')) ω), Z₁ ω))) ∧
      (∀ (s : ZMod (p ^ n)) α, eventProbability (fun ω => submoduleZMod_3 E none (some (.inr j)) s α ω ≠
        submoduleZMod_3 E'' none (some (.inr j)) s α ω) ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) ∧
      IsDeterminedBy (fun ω => ((fun b' => E'' (some (.inr b')) ω), Z₁ ω)) (pairVariables T₁ R₁) ∧
      IsDeterminedBy (pairVariables T₁ R₁) (fun ω => ((fun b' => E'' (some (.inr b')) ω), Z₁ ω)) ∧
      IsDeterminedBy (fun ω => (E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω, Z₂ ω,
          (fun a => E'' (some (.inl a)) ω), Z₀ ω))
        (fun ω => (mvPolynomialPolynomial_2 X (fun ω => v' * V (some (.inr j)) ω) ω, R₂ ω, T₀ ω, R₀ ω)) ∧
      IsDeterminedBy (fun ω => (mvPolynomialPolynomial_2 X (fun ω => v' * V (some (.inr j)) ω) ω, R₂ ω, T₀ ω, R₀ ω))
        (fun ω => (E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω, Z₂ ω,
          (fun a => E'' (some (.inl a)) ω), Z₀ ω)) := by
  classical
  have hfunImpl : ∀ {Γ : Type} {Z : MixedSampleSpace → Γ} {V' : MixedSampleSpace → ℤ}, IsDeterminedBy V' Z → ∃ g : Γ → ℤ, ∀ ω, V' ω = g (Z ω) := by
    intro Γ Z V' h
    refine ⟨fun c => if hc : ∃ ω, Z ω = c then V' hc.choose else 0, fun ω => ?_⟩
    have hc : ∃ ω', Z ω' = Z ω := ⟨ω, rfl⟩
    dsimp only
    rw [dite_cond_eq_true (eq_true hc)]
    exact h _ _ hc.choose_spec.symm
  choose g₀ hg₀ using fun a => hfunImpl (locInl a).2
  choose g₁ hg₁ using fun b' => hfunImpl (hV₁ b').2
  have inlInProof_57 : 0 ≤ τ := le_trans (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.valueNonneg_6 _) (hE.2 none)
  have aMemB : ∀ B C : MixedSampleSpace → Prop, eventProbability (fun ω => B ω ∨ C ω) ≤ eventProbability B + eventProbability C :=
    fun B C => ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.addBound_5 fun ω hB hC h => h.elim hB hC
  have hSubmoduleMatrixEqMono : ∀ {A B C D : Type} {Z₁ : MixedSampleSpace → A} {Z₂ : MixedSampleSpace → B} {Y₁ : MixedSampleSpace → C} {Y₂ : MixedSampleSpace → D},
      IsDeterminedBy Z₁ Y₁ → IsDeterminedBy Z₂ Y₂ → IsDeterminedBy (pairVariables Z₁ Z₂) (pairVariables Y₁ Y₂) :=
    fun h₁ h₂ ω ω' h => Prod.ext (h₁ ω ω' (congrArg Prod.fst h)) (h₂ ω ω' (congrArg Prod.snd h))
  have hSubmodule_2 : ∀ {A B C : Type} {Z₁ : MixedSampleSpace → A} {Z₂ : MixedSampleSpace → B} {Z₃ : MixedSampleSpace → C},
      IsDeterminedBy Z₁ Z₂ → IsDeterminedBy Z₂ Z₃ → IsDeterminedBy Z₁ Z₃ := fun h h' ω ω' e => h ω ω' (h' ω ω' e)
  set elimInProof_4 := mvPolynomialPolynomial_2 X (fun ω => v' * V (some (.inr j)) ω) with hXs
  have hElimEqZMod : ∀ ω, elimInProof_4 ω = X ω + ((v' * g₁ j (T₁ ω) : ℤ) : ZMod M) := by
    intro ω
    simp only [hXs, mvPolynomialPolynomial_2, hg₁ j ω]
  have hYLePow : IsUniformLocal fun ω => (elimInProof_4 ω, T₀ ω, T₁ ω) := by
    let mvPolynomialInProof_12 : ZMod M × carrierInProof_13 × carrierInProof_14 ≃ ZMod M × carrierInProof_13 × carrierInProof_14 :=
      { toFun := fun y => (y.1 + ((v' * g₁ j y.2.2 : ℤ) : ZMod M), y.2.1, y.2.2)
        invFun := fun y => (y.1 - ((v' * g₁ j y.2.2 : ℤ) : ZMod M), y.2.1, y.2.2)
        left_inv := fun y => by simp
        right_inv := fun y => by simp }
    have e : (fun ω => (elimInProof_4 ω, T₀ ω, T₁ ω)) = fun ω => mvPolynomialInProof_12 (X ω, T₀ ω, T₁ ω) :=
      funext fun ω => by simp [mvPolynomialInProof_12, hElimEqZMod ω]
    rw [e]
    exact submoduleIndep hNormLeT mvPolynomialInProof_12
  have hLoc : Loc (fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω)) := Loc.evalEqZero hE.1.1 hNormLeT.1
  obtain ⟨R, aevalInProof_82, hCastSuccIdentity_2⟩ :=
    ArithmeticProofFramework.ResidueGeometry.isRatLeSqrt (ZMod (p ^ n) × (σ₀ → ZMod (p ^ n)) × (σ₁ → ZMod (p ^ n))) hLoc
  have algebraMapInProof_154 : IsDeterminedBy (fun ω => (elimInProof_4 ω, T₀ ω, T₁ ω)) (fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω)) := by
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, hX, h0, h1⟩ := h
    simp only [hElimEqZMod, hX, h0, h1]
  have hIndepIdentity : Indep (fun ω => (elimInProof_4 ω, T₀ ω, T₁ ω)) R := Indep.mono hCastSuccIdentity_2.symm algebraMapInProof_154 (submoduleInjectiveSubmodule R)
  have hU : IsUniformLocal (pairVariables (fun ω => (elimInProof_4 ω, T₀ ω, T₁ ω)) R) := indepIff.2 ⟨hYLePow, aevalInProof_82, hIndepIdentity⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : MixedSampleSpace → ZMod (p ^ n), R₂ = fun ω => (R ω).1 := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : MixedSampleSpace → σ₀ → ZMod (p ^ n), R₀ = fun ω => (R ω).2.1 := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : MixedSampleSpace → σ₁ → ZMod (p ^ n), R₁ = fun ω => (R ω).2.2 := ⟨_, rfl⟩
  have hP : IsUniformLocal (pairVariables (pairVariables elimInProof_4 R₂) (pairVariables (pairVariables T₀ R₀) (pairVariables T₁ R₁))) := by
    let ePImpl : (ZMod M × carrierInProof_13 × carrierInProof_14) × (ZMod (p ^ n) × (σ₀ → ZMod (p ^ n)) × (σ₁ → ZMod (p ^ n))) ≃
        (ZMod M × ZMod (p ^ n)) × (carrierInProof_13 × (σ₀ → ZMod (p ^ n))) × (carrierInProof_14 × (σ₁ → ZMod (p ^ n))) :=
      { toFun := fun u => ((u.1.1, u.2.1), (u.1.2.1, u.2.2.1), (u.1.2.2, u.2.2.2))
        invFun := fun w => ((w.1.1, w.2.1.1, w.2.2.1), (w.1.2, w.2.1.2, w.2.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [hR₂, hR₀, hR₁]
    exact submoduleIndep hU ePImpl
  obtain ⟨hP₂, hIndepIff_44, hi₂⟩ := indepIff.1 hP
  obtain ⟨hP₀, hP₁, hi₀₁⟩ := indepIff.1 hIndepIff_44
  obtain ⟨hElimIdentity_10, hIndepIff_20, hIndepIff_30⟩ := indepIff.1 hP₂
  obtain ⟨hIndepIff_48, hIndepIff_51, hi₀'⟩ := indepIff.1 hP₀
  obtain ⟨hOfComplex_6, hEInProof_8, hHahnSeries_2⟩ := indepIff.1 hP₁
  obtain ⟨E₀, distInProof_12⟩ : ∃ E₀ : MixedSampleSpace → σ₀ → ZMod (p ^ n), E₀ = fun ω a => E (some (.inl a)) ω := ⟨_, rfl⟩
  obtain ⟨E₁, hCoeffMemExpBound⟩ : ∃ E₁ : MixedSampleSpace → σ₁ → ZMod (p ^ n), E₁ = fun ω b => E (some (.inr b)) ω := ⟨_, rfl⟩
  obtain ⟨IdealIsAdicCompleteCondition, liminfInProof⟩ : ∃ IdealIsAdicCompleteCondition : MixedSampleSpace → ZMod (p ^ n),
      IdealIsAdicCompleteCondition = fun ω => E none ω + (v' : ZMod (p ^ n)) * E (some (.inr j)) ω := ⟨_, rfl⟩
  obtain ⟨infinitePlaceInProof, hInfinitePlaceNonneg⟩ : ∃ infinitePlaceInProof : carrierInProof_13 → σ₀ → ZMod (p ^ n), infinitePlaceInProof = fun t a => ((g₀ a t : ℤ) : ZMod (p ^ n)) :=
    ⟨_, rfl⟩
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁ : carrierInProof_14 → σ₁ → ZMod (p ^ n), κ₁ = fun t b => ((g₁ b t : ℤ) : ZMod (p ^ n)) :=
    ⟨_, rfl⟩
  obtain ⟨hZMod_23, lAlgebraMap⟩ : ∃ hZMod_23 : ZMod M → ZMod (p ^ n), hZMod_23 = fun x => (((x.val : ℕ) : ℤ) : ZMod (p ^ n)) :=
    ⟨_, rfl⟩
  have hByIdentity_13 : IsUniformLocal E₀ := by
    let f : (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) →+ (σ₀ → ZMod (p ^ n)) :=
      { toFun := fun e a => e (some (.inl a)), map_zero' := rfl, map_add' := fun _ _ => rfl }
    rw [distInProof_12]
    exact hE.1.comp (cardEqFintypeCardCardSubtype f fun c => ⟨fun α => Option.elim α 0 (Sum.elim c 0), rfl⟩)
  have hSubEqEquiv : IsUniformLocal E₁ := by
    let f : (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) →+ (σ₁ → ZMod (p ^ n)) :=
      { toFun := fun e b => e (some (.inr b)), map_zero' := rfl, map_add' := fun _ _ => rfl }
    rw [hCoeffMemExpBound]
    exact hE.1.comp (cardEqFintypeCardCardSubtype f fun c => ⟨fun α => Option.elim α 0 (Sum.elim 0 c), rfl⟩)
  have hByIdentity_248 : IsUniformLocal IdealIsAdicCompleteCondition := by
    let f : (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) →+ ZMod (p ^ n) :=
      AddMonoidHom.mk' (fun e => e none + (v' : ZMod (p ^ n)) * e (some (.inr j)))
        (fun a b => by simp only [Pi.add_apply]; ring)
    rw [liminfInProof]
    exact hE.1.comp (cardEqFintypeCardCardSubtype f fun c => ⟨fun α => Option.elim α c 0, by simp [f]⟩)

  have isSymmInProof_32 : eventProbability (fun ω => E₀ ω ≠ infinitePlaceInProof (T₀ ω)) ≤ Fintype.card σ₀ * τ := by
    refine le_trans (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun ω h => ?_) (le_trans (sumBound_3 Finset.univ
      (fun a ω => E (some (.inl a)) ω ≠ submoduleInProof_2 (p ^ n) (V (some (.inl a))) ω)) ?_)
    · by_contra hc
      push Not at hc
      exact h (funext fun a => by rw [distInProof_12, hInfinitePlaceNonneg]; simp only [hc a (Finset.mem_univ a), submoduleInProof_2, hg₀ a ω])
    · calc ∑ a ∈ Finset.univ, eventProbability (fun ω => E (some (.inl a)) ω ≠ submoduleInProof_2 (p ^ n) (V (some (.inl a))) ω)
          ≤ ∑ _a ∈ (Finset.univ : Finset σ₀), τ := Finset.sum_le_sum fun a _ => hE.2 _
        _ = Fintype.card σ₀ * τ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hτ₁ : eventProbability (fun ω => E₁ ω ≠ κ₁ (T₁ ω)) ≤ Fintype.card σ₁ * τ := by
    refine le_trans (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun ω h => ?_) (le_trans (sumBound_3 Finset.univ
      (fun b ω => E (some (.inr b)) ω ≠ submoduleInProof_2 (p ^ n) (V (some (.inr b))) ω)) ?_)
    · by_contra hc
      push Not at hc
      exact h (funext fun b => by rw [hCoeffMemExpBound, hκ₁]; simp only [hc b (Finset.mem_univ b), submoduleInProof_2, hg₁ b ω])
    · calc ∑ b ∈ Finset.univ, eventProbability (fun ω => E (some (.inr b)) ω ≠ submoduleInProof_2 (p ^ n) (V (some (.inr b))) ω)
          ≤ ∑ _b ∈ (Finset.univ : Finset σ₁), τ := Finset.sum_le_sum fun b _ => hE.2 _
        _ = Fintype.card σ₁ * τ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hIntermediateFieldIdentity_4 : eventProbability (fun ω => IdealIsAdicCompleteCondition ω ≠ hZMod_23 (elimInProof_4 ω)) ≤ 3 * τ := by
    refine le_trans (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe (B := fun ω => E none ω ≠ submoduleInProof_2 (p ^ n) (V none) ω ∨
      (E (some (.inr j)) ω ≠ submoduleInProof_2 (p ^ n) (V (some (.inr j))) ω ∨
        lieLeNorm elimInProof_4 ω ≠ lieLeNorm X ω + v' * V (some (.inr j)) ω)) fun ω h => ?_) ?_
    · by_contra hc
      simp only [not_or, not_not] at hc
      obtain ⟨h1, h2, h3⟩ := hc
      apply h
      have e3Impl : (((elimInProof_4 ω).val : ℤ) : ZMod (p ^ n)) =
          ((lieLeNorm X ω + v' * V (some (.inr j)) ω : ℤ) : ZMod (p ^ n)) := by
        rw [← h3]; rfl
      rw [liminfInProof, lAlgebraMap]
      simp only
      rw [h1, h2, e3Impl, hV]
      simp only [submoduleInProof_2, lieLeNorm]
      push_cast
      ring
    · refine le_trans (aMemB _ _) (le_trans (add_le_add le_rfl (aMemB _ _)) ?_)
      have := hE.2 none
      have := hE.2 (some (.inr j))
      linarith
  obtain ⟨hEBound_6, Z₁, hu₁, hf₁, hb₁, hp₁⟩ := eBound hOfComplex_6 hEInProof_8 hHahnSeries_2 κ₁ hSubEqEquiv hτ₁
  obtain ⟨hEBoundInfinitePlace, Z₀, minimalPeriodInProof, hf₀, hb₀, hp₀⟩ := eBound hIndepIff_48 hIndepIff_51 hi₀' infinitePlaceInProof hByIdentity_13 isSymmInProof_32
  obtain ⟨hEBound_5, Z₂, hIntegrableIdentity, hFLNePolynomial, hbL, hpL⟩ := eBound hElimIdentity_10 hIndepIff_20 hIndepIff_30 hZMod_23 hByIdentity_248 hIntermediateFieldIdentity_4
  obtain ⟨E'', hE''⟩ : ∃ E'' : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod (p ^ n), E'' = fun α => Option.elim α
      (fun ω => hEBound_5 ω - (v' : ZMod (p ^ n)) * hEBound_6 ω j)
      (Sum.elim (fun a ω => hEBoundInfinitePlace ω a) (fun b ω => hEBound_6 ω b)) := ⟨_, rfl⟩
  have hAddBound_21 : ∀ ω, E'' none ω = hEBound_5 ω - (v' : ZMod (p ^ n)) * hEBound_6 ω j := fun ω => by rw [hE'']; rfl
  have hE0 : ∀ a ω, E'' (some (.inl a)) ω = hEBoundInfinitePlace ω a := fun a ω => by rw [hE'']; rfl
  have hE1 : ∀ b ω, E'' (some (.inr b)) ω = hEBound_6 ω b := fun b ω => by rw [hE'']; rfl
  have hkeyImpl : ∀ ω, E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω = hEBound_5 ω := fun ω => by
    rw [hAddBound_21, hE1]; ring
  have hIndepIdentity_72 : Indep (pairVariables hEBoundInfinitePlace Z₀) (pairVariables hEBound_6 Z₁) := Indep.mono hi₀₁ hf₀ hf₁
  have hIndepIdentity_99 : Indep (pairVariables hEBound_5 Z₂) (pairVariables (pairVariables hEBoundInfinitePlace Z₀) (pairVariables hEBound_6 Z₁)) := Indep.mono hi₂ hFLNePolynomial (hSubmoduleMatrixEqMono hf₀ hf₁)
  refine ⟨R₀, R₁, R₂, E'', Z₀, Z₁, Z₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hR₂, hR₀, hR₁]; exact aevalInProof_82
  · rw [hR₂, hR₀, hR₁]; exact hCastSuccIdentity_2.symm
  · let g : ZMod (p ^ n) × (σ₀ → ZMod (p ^ n)) × (σ₁ → ZMod (p ^ n)) →+ (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) :=
      AddMonoidHom.mk' (fun w α => Option.elim α (w.1 - (v' : ZMod (p ^ n)) * w.2.2 j) (Sum.elim w.2.1 w.2.2))
        (fun a b => by
          funext α
          rcases α with _ | s
          · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Option.elim]; ring
          · rcases s with a' | b' <;> rfl)
    have hg : Function.Surjective g := fun e => ⟨(e none + (v' : ZMod (p ^ n)) * e (some (.inr j)),
      fun a => e (some (.inl a)), fun b => e (some (.inr b))), by
        funext α
        rcases α with _ | s
        · simp [g]
        · rcases s with a' | b' <;> rfl⟩
    have hW : IsUniformLocal (pairVariables hEBound_5 (pairVariables hEBoundInfinitePlace hEBound_6)) :=
      indepIff.2 ⟨submoduleSubmoduleHA hIntegrableIdentity, indepIff.2 ⟨submoduleSubmoduleHA minimalPeriodInProof, submoduleSubmoduleHA hu₁,
        Indep.mono hIndepIdentity_72 (submoduleInjective hEBoundInfinitePlace Z₀) (submoduleInjective hEBound_6 Z₁)⟩,
        Indep.mono hIndepIdentity_99 (submoduleInjective hEBound_5 Z₂) (hSubmoduleMatrixEqMono (submoduleInjective hEBoundInfinitePlace Z₀) (submoduleInjective hEBound_6 Z₁))⟩
    have e : (fun ω α => E'' α ω) = ⇑g ∘ pairVariables hEBound_5 (pairVariables hEBoundInfinitePlace hEBound_6) := by
      funext ω α
      rcases α with _ | s
      · simp [g, hAddBound_21]
      · rcases s with a' | b'
        · simp [g, hE0]
        · simp [g, hE1]
    rw [e]
    exact hW.comp (cardEqFintypeCardCardSubtype g hg)
  · simp only [hkeyImpl]
    simp only [hE0, hE1]
    exact indepIff.2 ⟨hIntegrableIdentity, indepIff.2 ⟨minimalPeriodInProof, hu₁, hIndepIdentity_72⟩, hIndepIdentity_99⟩

  · intro s α
    have hagreeImpl : ∀ ω, IdealIsAdicCompleteCondition ω = hZMod_23 (elimInProof_4 ω) → hEBound_5 ω = hZMod_23 (elimInProof_4 ω) → E₀ ω = infinitePlaceInProof (T₀ ω) → hEBoundInfinitePlace ω = infinitePlaceInProof (T₀ ω) →
        E₁ ω = κ₁ (T₁ ω) → hEBound_6 ω = κ₁ (T₁ ω) → ∀ β, E'' β ω = E β ω := by
      intro ω h1 h2 h3 h4 h5 h6Impl β
      rcases β with _ | a | b
      · rw [hAddBound_21, h2, ← h1, h6Impl, ← h5, liminfInProof, hCoeffMemExpBound]
        ring
      · rw [hE0, h4, ← h3, distInProof_12]
      · rw [hE1, h6Impl, ← h5, hCoeffMemExpBound]
    have hsh : ∀ ω, (∀ β, E'' β ω = E β ω) → submoduleZMod_3 E none (some (.inr j)) s α ω =
        submoduleZMod_3 E'' none (some (.inr j)) s α ω := by
      intro ω h
      simp only [submoduleZMod_3, Function.update_apply]
      split_ifs <;> simp only [h]
    calc eventProbability (fun ω => submoduleZMod_3 E none (some (.inr j)) s α ω ≠ submoduleZMod_3 E'' none (some (.inr j)) s α ω)
        ≤ eventProbability (fun ω => IdealIsAdicCompleteCondition ω ≠ hZMod_23 (elimInProof_4 ω) ∨ hEBound_5 ω ≠ hZMod_23 (elimInProof_4 ω) ∨ E₀ ω ≠ infinitePlaceInProof (T₀ ω) ∨
            hEBoundInfinitePlace ω ≠ infinitePlaceInProof (T₀ ω) ∨ E₁ ω ≠ κ₁ (T₁ ω) ∨ hEBound_6 ω ≠ κ₁ (T₁ ω)) :=
          ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun ω h => by
            by_contra hc
            simp only [not_or, not_not] at hc
            exact h (hsh ω (hagreeImpl ω hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2))
      _ ≤ 3 * τ + (3 * τ + (Fintype.card σ₀ * τ + (Fintype.card σ₀ * τ +
            (Fintype.card σ₁ * τ + Fintype.card σ₁ * τ)))) := by
          refine le_trans (aMemB _ _) (add_le_add hIntermediateFieldIdentity_4 (le_trans (aMemB _ _) (add_le_add hpL
            (le_trans (aMemB _ _) (add_le_add isSymmInProof_32 (le_trans (aMemB _ _) (add_le_add hp₀
              (le_trans (aMemB _ _) (add_le_add hτ₁ hp₁)))))))))
      _ ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ := by
          rw [Fintype.card_option, Fintype.card_sum]
          push_cast
          have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card σ₀)) inlInProof_57
          have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card σ₁)) inlInProof_57
          nlinarith
  · simp only [hE1]
    exact hf₁
  · simp only [hE1]
    exact hb₁
  · simp only [hkeyImpl, hE0]
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have a := hFLNePolynomial ω ω' (by simp only [pairVariables, h1, h2])
    have b := hf₀ ω ω' (by simp only [pairVariables, h3, h4])
    simp only [pairVariables, Prod.mk.injEq] at a b
    simp only [Prod.mk.injEq]
    exact ⟨a.1, a.2, b.1, b.2⟩
  · simp only [hkeyImpl, hE0]
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have a := hbL ω ω' (by simp only [pairVariables, h1, h2])
    have b := hb₀ ω ω' (by simp only [pairVariables, h3, h4])
    simp only [pairVariables, Prod.mk.injEq] at a b
    simp only [Prod.mk.injEq]
    exact ⟨a.1, a.2, b.1, b.2⟩

end ZeroFreeHalfPlane
