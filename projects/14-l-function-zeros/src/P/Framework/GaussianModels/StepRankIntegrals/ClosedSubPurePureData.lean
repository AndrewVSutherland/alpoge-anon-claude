module
public import P.Framework.GaussianModels.StepRankIntegrals.ClosedSubmoduleSystemAction
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.EvalEvalBound

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
open SubmoduleSystem.Sub ClosedSubmoduleSystem InfAssocFromRowsTheory
universe u

structure ClosedSubPurePureData (M : FiniteMassSubmoduleSystem.{0} ℚ) (T : ClosedSubmoduleSystem) where
  grpOver : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι
  pure : ∀ {ι} [Fintype ι] (S : M.Sub ι), T.IsPure (grpOver S) ∧ T.localRank (grpOver S) = FiniteMassSubmoduleSystem.rank S
  directSumSubmodules : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    grpOver (S.directSum S' : M.Sub (ι ⊕ κ)) = (grpOver S).directSum (grpOver S')
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    grpOver (S ⊓ S'.comap (intMatrixCast ℚ t)) = grpOver S ⊓ (grpOver S').comap t
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (grpOver S).map t ≤ grpOver (S.map (intMatrixCast ℚ t))

private theorem comapSubmoduleIdentity_101 {ι κ : Type} [Fintype ι] [Fintype κ] {M : FiniteMassSubmoduleSystem.{0} ℚ} {c : ℚ} (hc : IsUnit c)
    (t : Matrix κ ι ℚ) (A : M.Sub ι) (B : M.Sub κ) : A.map (c • t) = A.map t ∧ B.comap (c • t) = B.comap t :=
  ⟨Subtype.ext (by simp [arithmeticActionIdentity_22, Submodule.map_smul, hc.ne_zero]),
    Subtype.ext (by simp [arithmeticActionIdentity_22, Submodule.comap_smul, hc.ne_zero])⟩

theorem existsAtomMapF (M : FiniteMassSubmoduleSystem.{0} ℚ) (hm : M.mass = 1) (T : ClosedSubmoduleSystem) {A : Type} (U : A → M.Sub Unit)
    (V : A → T.Sub Unit) (gen : ∀ (ι : Type) [Fintype ι], M.genClosure (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.IsPure (V a)) (top : ∃ a, U a = ⊤ ∧ V a = T.o)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.localRank (T.inrBound (SubmoduleSystem.Sub.isUnitGtElim v fun i => V (a i))) = FiniteMassSubmoduleSystem.rank (columnSpan v fun i => U (a i))) :
    ∃ b : ClosedSubPurePureData M T, ∀ a, b.grpOver (U a) = V a := by
  obtain ⟨f, hU, hrk, hinf, hmapImpl⟩ := subIdentity_26 gen pure (top.imp fun _ h => h.1) rk
  have hi : ∀ {ι : Type} [Fintype ι] (S S' : M.Sub ι), (f ι (S ⊓ S')).1 = (f ι S).1 ⊓ (f ι S').1 :=
    fun S S' => congrArg Subtype.val (hinf _ S S')
  have mono : ∀ {ι : Type} [Fintype ι] {S S' : M.Sub ι}, S ≤ S' → (f ι S).1 ≤ (f ι
      S').1 := fun h => by
    rw [← inf_eq_left.2 h, hi]; exact inf_le_right
  have hs : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
      T.inrBound ((f ι S).1.map t) = (f κ (S.map (intMatrixCast ℚ t))).1 := fun t S => by rw [hmapImpl]; rfl
  have hle : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
      (f ι S).1.map t ≤ (f κ (S.map (intMatrixCast ℚ t))).1 := fun t S => hs t S ▸
    (inrBoundBound (T.map_mem_C t _ (f _ S).2.1) (monoIdentityLe t (f _ S).2.2.1)).2.1
  have hMatrixSub : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
      S.map (intMatrixCast ℚ t) ≤ S' → (f ι S).1 ≤ (f κ S').1.comap t := fun t S S' h =>
    comapSubmoduleIff.1 ((hle t S).trans (mono h))
  refine ⟨⟨⟨fun S => (f _ S).1, fun _ _ h => mono h⟩, fun S => ⟨(f _ S).2, hrk _ S⟩, fun S S' => ?_,
    fun t S S' => ?_, fun t S => ?_⟩, hU⟩
  · have hp := (f _ S).2.directSumSubmodules (f _ S').2
    show (f _ _).1 = ((f _ S).1).directSum (f _ S').1
    refine IsPure.sIdentity_3 (f _ _).2 hp.1 ?_ (by rw [hp.2, hrk, hrk, hrk, FiniteMassSubmoduleSystem.rank_directSum])
    rw [directSumSubmodulesEqComap (f _ S).1]
    refine le_inf (hMatrixSub _ _ _ ?_) (hMatrixSub _ _ _ ?_) <;> rw [selIdentity_2, comapSubmoduleIff, directSumSubmodulesEqComap]
    exacts [inf_le_left, inf_le_right]
  · have hX := (f _ S).2
    have hY := (f _ S').2
    show (f _ _).1 = (f _ S).1 ⊓ ((f _ S').1).comap t
    refine IsPure.sIdentity_3 (f _ _).2 (hX.comapSubmodule_2 t hY) (le_inf (mono inf_le_left) (hMatrixSub _ _ _
        (comapSubmoduleIff.2 inf_le_right))) ?_
    have e1 := inrBoundIdentity_8 (hX.comapSubmodule_2 t hY) t
    rw [inf_assoc, ← SubmoduleSystem.Sub.comapSubmoduleIdentity_3, inf_bot_eq, comapSubmoduleIdentity_2, inrBoundIdentity_4 (T.map_mem_C t _ hX.1)
        (monoIdentityLe t hX.2.1) hY.1 hY.2.1,
      inrBoundEqS hY, hs, ← hi, hrk] at e1
    have e2 := inrBoundIdentity_8 hX t
    rw [hs, hrk, hrk] at e2
    have m1 := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ t) (S ⊓ S'.comap (intMatrixCast ℚ t))
    rw [comapSubmoduleIdentity_2, inf_assoc, ← SubmoduleSystem.Sub.comapSubmoduleIdentity_3, inf_bot_eq] at m1
    have prodEqMul := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ t) S
    rw [hrk]; linarith
  · exact hle t S

namespace ClosedSubPurePureData
variable {M : FiniteMassSubmoduleSystem.{0} ℚ} {T : ClosedSubmoduleSystem} (b : ClosedSubPurePureData M T) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem subIdentity_2 (hm : M.mass = 1) : b.grpOver (⊤ : M.Sub ι) = T.o.pow ι :=
  IsPure.sIdentity_3 (b.pure ⊤).1 cardIdentity_5.1 (b.pure ⊤).1.2.1 (by rw [(b.pure ⊤).2, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, hm,
      mul_one, cardIdentity_5.2])
theorem subEqBot : b.grpOver (⊥ : M.Sub ι) = ⊥ :=
  (IsPure.sIdentity_3 subEqZero_3.1 (b.pure ⊥).1 bot_le (by rw [(b.pure ⊥).2, FiniteMassSubmoduleSystem.rank_bot,
      subEqZero_3.2])).symm
theorem comapMatrixEq (S S' : M.Sub ι) : b.grpOver (S ⊓ S') = b.grpOver S ⊓ b.grpOver S' := by
  classical
  simpa [matrixEqOne_10] using b.comap (1 : Matrix ι ι ℤ) S S'
theorem inrBoundIdentity_11 (S S' : M.Sub ι) : b.grpOver (S ⊔ S') = T.inrBound (b.grpOver S ⊔ b.grpOver S') := by
  have hX := (b.pure S).1
  have hY := (b.pure S').1
  have hC := (T.C ι).sup_mem hX.1 hY.1
  have e := inrBoundIdentity_3 hX.1 hX.2.1 hY.1 hY.2.1
  rw [inrBoundEqS hX, inrBoundEqS hY, inrBoundEqS (hX.degreeOfLeN hY), ← b.comapMatrixEq, (b.pure (S ⊓ S')).2, (b.pure S).2,
      (b.pure S').2] at e
  refine (IsPure.sIdentity_3 (inrBoundBound hC (sup_le hX.2.1 hY.2.1)).1 (b.pure _).1
    (inrBoundBound_2 hC (b.pure _).1 (sup_le (b.grpOver.mono le_sup_left) (b.grpOver.mono le_sup_right))) ?_).symm
  rw [(b.pure _).2]; linarith [FiniteMassSubmoduleSystem.rank_sup_add_rank_inf S S']
theorem relLeENNReal_2 (S S' : M.Sub ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (b.grpOver S) (T.subInProof φ (b.grpOver S')) ≤ ENNReal.ofReal φ * M.rel S S' := by
  have h := (b.pure S).1.relLeENNReal_2 (b.pure S').1 hφ
  rw [← b.comapMatrixEq, (b.pure S).2, (b.pure (S ⊓ S')).2] at h
  refine h.trans_eq ?_
  rw [FiniteMassSubmoduleSystem.relEqENNReal_2, ← ENNReal.ofReal_mul hφ]; rfl
private theorem toLinearMapIdentity (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    b.grpOver (S.map (intMatrixCast ℚ t)) = T.inrBound ((b.grpOver S).map t) := by
  have hX := (b.pure S).1
  have hC := T.map_mem_C t _ hX.1
  refine (IsPure.sIdentity_3 (inrBoundBound hC (monoIdentityLe t hX.2.1)).1 (b.pure _).1 (inrBoundBound_2 hC (b.pure _).1
      (b.map t S)) ?_).symm
  have e := inrBoundIdentity_8 hX t
  have k := b.comap t S ⊥
  rw [b.subEqBot] at k
  rw [← k, (b.pure S).2, (b.pure _).2] at e
  have m := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ t) S
  rw [(b.pure _).2]; linarith

section Action
variable {Γ : Type} [Group Γ] (a : SubmoduleSystem.Action Γ M.toSubmoduleSystem) (a' : T.Action Γ) (g : Γ)
private theorem appIdentity_54 (hm : M.mass = 1) {𝒰 : Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, a'.app g (b.grpOver U) = b.grpOver ((a.hom g).app Unit U)) {S : M.Sub ι} (hS : SubmoduleSystem.GeneratedBy 𝒰 ι S) :
    a'.app g (b.grpOver S) = b.grpOver ((a.hom g).app ι S) := by
  have hMatrixSub_3 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub κ),
      b.grpOver (X.comap (intMatrixCast ℚ t)) = T.o.pow ι ⊓ (b.grpOver X).comap t := fun t X => by
    have := b.comap t ⊤ X; rwa [top_inf_eq, b.subIdentity_2 hm] at this
  induction hS with
  | gen hU => exact h _ hU
  | bot => rw [b.subEqBot, a'.numberFieldEqOne, SubmoduleSystem.Hom.appEqBot, b.subEqBot]
  | @inf ι _ A B _ _ hIhy ihBImpl =>
    rw [b.comapMatrixEq, a'.degreeOfLeN g (b.pure A).1.1 (b.pure B).1.1, hIhy, ihBImpl, SubmoduleSystem.Hom.appIdentity, b.comapMatrixEq]
  | @sup ι _ A B _ _ hIhy ihBImpl =>
    have hX := (b.pure A).1
    have hY := (b.pure B).1
    rw [b.inrBoundIdentity_11, a'.inrBound g ((T.C ι).sup_mem hX.1 hY.1) (sup_le hX.2.1 hY.2.1), a'.sup g _
        hX.1 _ hY.1, hIhy, ihBImpl,
      SubmoduleSystem.Hom.appIdentity_3, b.inrBoundIdentity_11]
  | @map ι κ _ _ t A _ ih =>
    obtain ⟨c, t', hc, rfl⟩ := isUnitIdentity_4 t
    have hX := (b.pure A).1
    rw [(a.hom g).app_map, (comapSubmoduleIdentity_101 hc _ _ ⊥).1, (comapSubmoduleIdentity_101 hc _ _ ⊥).1, b.toLinearMapIdentity, b.toLinearMapIdentity,
      a'.inrBound g (T.map_mem_C _ _ hX.1) (monoIdentityLe _ hX.2.1), a'.map g _ _ hX.1, ih]
  | @comap ι κ _ _ t B _ ih =>
    obtain ⟨c, t', hc, rfl⟩ := isUnitIdentity_4 t
    rw [(a.hom g).app_comap, (comapSubmoduleIdentity_101 hc _ ⊥ _).2, (comapSubmoduleIdentity_101 hc _ ⊥ _).2, hMatrixSub_3, hMatrixSub_3,
      a'.inf_comap g _ _ hSSIdentityMem _ (b.pure B).1.1, a'.o, ih]
end Action

theorem actIdentity_2 (hm : M.mass = 1) {Γ : Type} [Group Γ] (a : SubmoduleSystem.Action Γ M.toSubmoduleSystem)
    (ha : ∀ g ι [Fintype ι] (S : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := M) ((a.hom g).app ι S) = FiniteMassSubmoduleSystem.rank S) (a' : T.Action Γ)
    {𝒰 : Set (M.Sub Unit)} (gen : ∀ (ι : Type) [Fintype ι], M.genClosure 𝒰 ι = Set.univ)
    (h : ∀ g, ∀ U ∈ 𝒰, a'.app g (b.grpOver U) = b.grpOver ((a.hom g).app Unit U)) (g : Γ) (S : M.Sub ι) :
    a'.app g (b.grpOver S) = b.grpOver ((a.hom g).app ι S) := by
  let P := fun F : M.Sub ι → T.Sub ι => (∀ S, F S ∈ T.C ι) ∧
    ∀ S S' (φ : ℕ), T.rel (F S) (T.subInProof φ (F S')) ≤ ENNReal.ofReal φ * M.rel S S'
  have key : ∀ F G, P F → P G → (∀ B, SubmoduleSystem.GeneratedBy 𝒰 ι B → F B = G B) → ∀ S, F S ≤ G S := by
    rintro F G ⟨hF, lF⟩ ⟨hG, hPowLeG⟩ e S
    refine sBound (hF S) (hG S) fun φ => T.strict (le_antisymm (ENNReal.le_of_forall_pos_le_add
        fun ε hε _ => ?_) bot_le)
    obtain ⟨δ, hValueNonneg, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ φ * δ ≤ ε := ⟨ε / (φ + 1), by positivity, by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [ε.coe_nonneg]⟩
    obtain ⟨B, hB, hd⟩ := (gen ι ▸ Set.mem_univ S : S ∈ M.genClosure 𝒰 ι) δ hValueNonneg
    have w : T.rel (T.subInProof φ (G B)) (T.subInProof φ (G S)) ≤ T.rel (G B) (T.subInProof φ (G S)) := by
      simpa [ClosedSubmoduleSystem.subInProof, sup_assoc] using MeasuredSubmoduleSystem.relLeENNReal _ (G B) (T.subInProof φ (G S)) (T.scale φ
          (T.o.pow ι))
    calc T.rel (F S) (T.subInProof φ (G S)) ≤ T.rel (F S) (T.subInProof φ (G B)) + T.rel (T.subInProof φ (G B)) (T.subInProof φ
        (G S)) :=
          MeasuredSubmoduleSystem.relBound_2 _ _ _ _
      _ ≤ ENNReal.ofReal φ * M.rel S B + ENNReal.ofReal φ * M.rel B S :=
          add_le_add (e B hB ▸ lF S B φ) (w.trans (hPowLeG B S φ))
      _ ≤ 0 + ε := by
          rw [← mul_add, FiniteMassSubmoduleSystem.relEqENNReal_2, FiniteMassSubmoduleSystem.relEqENNReal_2, ← ENNReal.ofReal_add
            (RealValuedLattice.relNonneg _ _) (RealValuedLattice.relNonneg _ _), ← RealValuedLattice.relIdentity_2,
            ← ENNReal.ofReal_mul (by positivity), zero_add, ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hd.le (by positivity)).trans hδ)
  have morGt_2 : P fun S => a'.app g (b.grpOver S) := ⟨fun S => a'.mem g _ (b.pure S).1.1, fun S S' φ => by
    dsimp only
    have hw := (T.C ι).sup_mem (b.pure S').1.1 (T.scale_mem_C φ _ hSSIdentityMem)
    rw [ClosedSubmoduleSystem.subInProof, ← a'.appIdentity_8 g φ, ← a'.sup g _ (b.pure S').1.1 _ (T.scale_mem_C _ _ hSSIdentityMem), a'.rel g
        _ (b.pure S).1.1 _ hw]
    exact b.relLeENNReal_2 S S' (Nat.cast_nonneg φ)⟩
  have morMvPolynomialGt : P fun S => b.grpOver ((a.hom g).app ι S) := ⟨fun S => (b.pure _).1.1, fun S S' φ =>
    (b.relLeENNReal_2 _ _ (Nat.cast_nonneg φ)).trans_eq (by rw [FiniteMassSubmoduleSystem.SubAppCondition.rel (ha g)])⟩
  have e := fun B (hB : SubmoduleSystem.GeneratedBy 𝒰 ι B) => appIdentity_54 b a a' g hm (h g) hB
  exact le_antisymm (key _ _ morGt_2 morMvPolynomialGt e S) (key _ _ morMvPolynomialGt morGt_2 (fun B hB => (e B hB).symm) S)
end ClosedSubPurePureData

end ArithmeticProofFramework
