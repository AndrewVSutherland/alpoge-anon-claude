module
public import P.GaloisPrimeEstimates.WitnessUpdates.LoUpdate
public import P.GaloisPrimeEstimates.WitnessUpdates.AlgebraicNumbersIdentity
public import P.GaloisReductionEstimates.LiftingModels.MulBound
public import P.GaloisReductionEstimates.FiltrationReduction.HyyHy
public import P.GaloisPrimeEstimates.WitnessUpdates.PosGt
public import P.GaloisReductionEstimates.LiftingModels.ElimInr

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.UpdateCompEqOfInjectiveExistsNeOfTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

theorem logBound_31 {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) : Real.log (1 + h) ≤ T ^ 2 := by
  have hT0Impl : 0 < T := by linarith
  have h1 : 1 + h ≤ T ^ 63 := by
    have : T ^ 62 * 1 ≤ T ^ 62 * (T - 1) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have : 1 ≤ T ^ 62 := one_le_pow₀ (by linarith)
    nlinarith [pow_succ T 62]
  have h2 : Real.log (1 + h) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h2
  have h3 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos hT0Impl
  push_cast at h2
  nlinarith

theorem zModGt_17 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {Z : MixedSampleSpace → (A × B) × C} (h : IsUniformLocal Z) :
    IsUniformLocal (fun o => ((Z o).2, (Z o).1.1, (Z o).1.2)) := by
  let e : (A × B) × C ≃ C × A × B :=
    { toFun := fun s => (s.2, s.1.1, s.1.2)
      invFun := fun s => ((s.2.1, s.2.2), s.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ExportDependsOnTheory.submoduleIndep h e

theorem shiftGt {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [AddGroup A] {Z : MixedSampleSpace → (A × B) × C}
    (h : IsUniformLocal Z) (f : B → A) : IsUniformLocal (pairVariables (fun o => (Z o).1.1 + f (Z o).1.2) (fun o => (Z o).2)) := by
  let e : (A × B) × C ≃ (A × C) × B :=
    { toFun := fun s => ((s.1.1 + f s.1.2, s.2), s.1.2)
      invFun := fun s => ((s.1.1 - f s.2, s.2), s.1.2)
      left_inv := fun s => by simp
      right_inv := fun s => by simp }
  have h2 : IsUniformLocal (pairVariables (pairVariables (fun o => (Z o).1.1 + f (Z o).1.2) (fun o => (Z o).2)) (fun o => (Z o).1.2)) :=
    ExportDependsOnTheory.submoduleIndep h e
  exact ExportDependsOnTheory.submoduleSubmoduleHA h2

variable {D : Type} [Fintype D] [DecidableEq D] {ν κ : Type} [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]

def elimPos_4 (pos : κ → ν) (α₀ : κ) (y : ν) : Option (Option {α // α ≠ α₀}) → ν :=
  fun β => β.elim y fun β' => β'.elim (pos α₀) fun α => pos α.1

theorem injectiveElimPos {pos : κ → ν} (hpos : Function.Injective pos) {α₀ : κ} {y : ν} (hy : y ∉ Set.range pos) :
    Function.Injective (elimPos_4 pos α₀ y) := by
  intro β β' h
  rcases β with _ | _ | a <;> rcases β' with _ | _ | b <;> (try simp only [elimPos_4, Option.elim] at h)
  all_goals first
    | rfl
    | exact absurd (Set.mem_range.mpr ⟨_, h.symm⟩) hy
    | exact absurd (Set.mem_range.mpr ⟨_, h⟩) hy
    | exact absurd (hpos h) (Ne.symm b.2)
    | exact absurd (hpos h) a.2
    | exact congrArg (fun z => some (some z)) (Subtype.ext (hpos h))

theorem posGt_2 (AlgebraicNumbersImpl : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {pos : κ → ν} (hpos : Function.Injective pos) {α₀ : κ}
    {y : ν} (hy : y ∉ Set.range pos) (X : ∀ γ, MixedSampleSpace → expIdentity D (AlgebraicNumbersImpl γ)) (h : IsUniformLocal (fun o γ => X γ o)) :
    IsUniformLocal (fun o => ((X (pos α₀) o, X y o), fun α : {α // α ≠ α₀} => X (pos α.1) o)) := by
  have h1 := ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ProdCongrCastCastTheory.posGt AlgebraicNumbersImpl (elimPos_4 pos α₀ y) (injectiveElimPos hpos hy) X h
  let e : (∀ β, expIdentity D (AlgebraicNumbersImpl (elimPos_4 pos α₀ y β))) ≃
      ((expIdentity D (AlgebraicNumbersImpl (pos α₀)) × expIdentity D (AlgebraicNumbersImpl y)) × ∀ α : {α // α ≠ α₀}, expIdentity D (AlgebraicNumbersImpl (pos α.1))) :=
    { toFun := fun t => ((t (some none), t none), fun α => t (some (some α)))
      invFun := fun s β => match β with
        | none => s.1.2
        | some none => s.1.1
        | some (some α) => s.2 α
      left_inv := fun t => by funext β; rcases β with _ | _ | a <;> rfl
      right_inv := fun _ => rfl }
  exact ExportDependsOnTheory.submoduleIndep h1 e

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.UpdateCompEqOfInjectiveExistsNeOfTheory

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ValuationSubringAlgebraicNumbersNe_2.existsValuationSubringAlgebraic (hH : NeZeroMeasurableConditionCondition L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (realInProof : ℝ) (σ : L ≃ₐ[ℚ] L) (p : valuationSubringInProof L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbersImpl : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (bindInProof : ℝ) (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof) (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : ValuationSubringAlgebraicNumbersNe_3 K AlgebraicNumbersImpl a bindInProof Λ X x y lo hi pos α₀ lo' hi'),
    ∀ (hLEquiv : L ≃ₐ[ℚ] L) (Bd : ValuationSubringAlgebraicNumbersNe_2 I hLEquiv) (q : ℕ), 2 * matrixInProof_92 sc g ≤ q →
      (w.res p).ValuationLamCondition Bd.E.cur.D.saturatedFiltration OnePoint.infty q ≤ Bd.E.hyyHy (6 * Bd.E.curInProof * √sc.T) := by
  obtain ⟨c₂, hc₂⟩ := mulBoundInProof_109 hH
  refine ⟨max c₂ 1000, le_max_right _ _, ?_⟩
  intro c hc cF _ w sc g realInProof σ p κ realAlgebraicNumbers hSumIdentity_6 K ν hasFDerivAtApply realAlgebraicNumbers_4 AlgebraicNumbersImpl logMvPolynomial a bindInProof Λ X x y lo hi pos α₀ lo' hi' I hLEquiv Bd q hq
  have hx0 : pos α₀ = x := I.hPosEqX
  subst hx0
  have hTBound_2 : 100 ≤ sc.T := by
    rw [K.T_eq]
    have h := K.hRealBound
    calc (100 : ℝ) ≤ realInProof := h
      _ ≤ realInProof ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
  have hT0Impl : 0 < sc.T := by linarith
  have hC : 1 < Fintype.card Bd.C := by
    have hNeInProof : RingHom.ker p.1.ι ≠ ⊤ := RingHom.ker_ne_top _
    haveI : Nontrivial (𝓞 L ⧸ RingHom.ker p.1.ι) := Ideal.Quotient.nontrivial_iff.mpr hNeInProof
    have hpos : 0 < Fintype.card Bd.C := Fintype.card_pos_iff.mpr ⟨Bd.D.c₀⟩
    have h1 := Bd.D.card_eq
    haveI : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) := Nat.finite_of_card_ne_zero (by omega)
    have := Finite.one_lt_card (α := 𝓞 L ⧸ RingHom.ker p.1.ι)
    omega
  obtain ⟨w₀, hw₀⟩ := Fintype.exists_ne_of_one_lt_card hC Bd.D.c₀
  have hu : p.1.ι (Bd.D.ul w₀) ≠ 0 := by
    intro h0
    have hτ : Bd.E.divisorsImage.τ = σ := Bd.hE.1
    have key : p.1.ι (Bd.E.divisorsImage.τ • Bd.E.ul w₀) = p.1.ι (Bd.E.divisorsImage.τ • Bd.E.ul Bd.E.c₀) := by
      rw [hτ, K.frob, K.frob, Bd.E.hValueEqZero, Bd.hEqInProof_2, h0, map_zero]
    have := Bd.E.inj key
    rw [Bd.hEqInProof_7] at this
    exact hw₀ this
  have hh : Real.log (1 + NumberField.house ((Bd.D.ul w₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 :=
    UpdateCompEqOfInjectiveExistsNeOfTheory.logBound_31 hTBound_2 (NumberField.house_nonneg _) (Bd.D.normLeHeight w₀)
  have hDX : Bd.D.divisorsImage.X = X (pos α₀) := Bd.hD.2.2.1
  have hPowEqLtTwoPowSelf_2 : Bd.D.divisorsImage.U (.inr ()) = X y := Bd.hD.2.2.2.2.2.1
  have hEX : Bd.E.divisorsImage.X = X (pos α₀) := Bd.hE.2.2.1
  have hT := UpdateCompEqOfInjectiveExistsNeOfTheory.posGt_2 AlgebraicNumbersImpl I.aEqB_7 (α₀ := α₀) I.hYNotMemRange X I.valuationIdentity_2
  have hNormLeExp : IsUniformLocal (fun o => ((fun α : {α // α ≠ α₀} => Function.update X (pos α₀) (Bd.D.submoduleZMod_4 w₀) (pos α.1) o),
      Bd.D.divisorsImage.X o, Bd.D.Y o)) := by
    have h := UpdateCompEqOfInjectiveExistsNeOfTheory.zModGt_17 hT
    have e1 : ∀ α : {α // α ≠ α₀}, Function.update X (pos α₀) (Bd.D.submoduleZMod_4 w₀) (pos α.1) = X (pos α.1) :=
      fun α => Function.update_of_ne (I.aEqB_7.ne α.2) _ _
    simp only [e1, NeZeroAlgebraicNumbersCurData.Y, hDX, hPowEqLtTwoPowSelf_2]
    exact h
  have hUpdateEqBy_2 : IsUniformLocal (fun t α => Function.update X (pos α₀) (Bd.D.submoduleZMod_4 w₀) (pos α) t) := by
    have hb := UpdateCompEqOfInjectiveExistsNeOfTheory.shiftGt hT
      (fun b => expIdentity_2 (w.linearIndependentMemSubmodule 1) (AlgebraicNumbersImpl (pos α₀)) (Bd.D.ul w₀ * lieLeNorm (w.linearIndependentMemSubmodule 1) b))
    have hXv : Bd.D.submoduleZMod_4 w₀ = fun o => X (pos α₀) o + expIdentity_2 (w.linearIndependentMemSubmodule 1) (AlgebraicNumbersImpl (pos α₀)) (Bd.D.ul w₀ * lieLeNorm (w.linearIndependentMemSubmodule 1) (X y o)) := by
      funext o
      simp only [NeZeroAlgebraicNumbersCurData.submoduleZMod_4, NeZeroAlgebraicNumbersCurData.Y, hDX, hPowEqLtTwoPowSelf_2]
      rfl
    have hb' : IsUniformLocal (pairVariables (Bd.D.submoduleZMod_4 w₀) (TEqSumEmptyTheory.elimInr_4 (fun α => X (pos α)) α₀)) := by
      rw [hXv]; exact hb
    have h2 := TEqSumEmptyTheory.updateGt_2 (fun α => X (pos α)) α₀ hb'
    have hfunImpl := Function.update_comp_eq_of_injective' X I.aEqB_7 α₀ (Bd.D.submoduleZMod_4 w₀)
    have he : (fun t α => Function.update X (pos α₀) (Bd.D.submoduleZMod_4 w₀) (pos α) t) =
        fun t α => Function.update (fun i => X (pos i)) α₀ (Bd.D.submoduleZMod_4 w₀) α t := by
      funext t α; exact congrFun (congrFun hfunImpl α) t
    rw [he]; exact h2
  have hus : Bd.unitsEqMul_2 w₀ = K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (pos α)) (K.inlInrLeSelfPow fun α => I.ok.2 (pos α))
      (fun α => Function.update X (pos α₀) (Bd.D.submoduleZMod_4 w₀) (pos α)) := Bd.hExpIdentityGtPos _ hUpdateEqBy_2
  have hfo := hc₂ c ((le_max_left _ _).trans hc) cF w sc g realInProof σ p κ K α₀ (fun α => AlgebraicNumbersImpl (pos α))
    (K.inlInrLeSelfPow fun α => I.ok.2 (pos α)) I.algebraicNumbersPos_2 (fun α => Function.update X (pos α₀) (Bd.D.submoduleZMod_4 w₀) (pos α))
    (AlgebraicNumbersImpl y) Bd.D.divisorsImage.X Bd.D.Y I.algebraicNumbers (by exact_mod_cast I.ratio) hNormLeExp (Bd.D.ul w₀) hu hh
    (by show Function.update X (pos α₀) (Bd.D.submoduleZMod_4 w₀) (pos α₀) = _; rw [Function.update_self]; rfl)
  have hθ : conePairing (w.resInProof p (Bd.unitsEqMul_2 w₀)) (Bd.E.repEqZero Bd.E.divisorsImage.X) ≤ 6 * Bd.E.curInProof * √sc.T := by
    rw [hus, hEX, ← hDX]
    exact hfo
  have hθ₀ : 0 ≤ 6 * Bd.E.curInProof * √sc.T := by
    have h9Impl := zpow_nonneg hT0Impl.le (-9 : ℤ)
    unfold NeZeroAlgebraicNumbersCurData.curInProof
    exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) h9Impl)) (Real.sqrt_nonneg _)
  obtain ⟨V₀, locInl, hpr, hxn⟩ := Bd.algebraicNumbersPos w₀
  have hpr' : eventProbability (fun o => V₀ o ≠ Bd.E.divisorsImage.V none o + Bd.E.ul w₀ * Bd.E.divisorsImage.V (some (.inr ())) o) ≤ sc.τ / 4 := by
    rw [Bd.hEqInProof_2]; exact hpr
  exact Bd.E.resLeHyyHy w₀ V₀ locInl hpr' (Bd.unitsEqMul_2 w₀) hxn _ hθ₀ hθ q hq

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
