module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.AevalElim
import P.Framework.GaussianModels.StepRankIntegrals.ClosedSubmoduleSystemAction
import P.Framework.GaussianModels.StepRankIntegrals.RangeGtRel

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ZeroFreeHalfPlane.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O}

variable {Γ : Type} [Group Γ]

theorem PairConditionAboveSubOrderIsoData.subEqApp {B : PairCondition 𝔽 O M P 𝔓} (l : PairConditionAboveSubOrderIsoData B) (a : B.T.Action Γ)
    (hopImpl : ∀ (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
      ∀ S ∈ B.T.C κ, a.app g (B.optionEquivLeftEqAeval_3 t S) = B.optionEquivLeftEqAeval_3 t (a.app g S)) :
    ∃ matrixInProof_63 : FiniteMassSubmoduleSystem.ClosedAppSubAppData Γ l.N, ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ),
      l.above ((matrixInProof_63.hom g).app κ X) = a.app g (l.above X) := by
  have hC : ∀ {κ : Type} [Fintype κ] (X : l.N.Sub κ), l.above X ∈ B.T.C κ :=
    fun X => ((l.range _).1 ⟨X, rfl⟩).1
  have hlowImpl : ∀ (g : Γ) {κ : Type} [Fintype κ],
      a.app g (ToOrderEmbeddingOfMapLEIffTheory.low B.T κ) = ToOrderEmbeddingOfMapLEIffTheory.low B.T κ := by
    intro g κ _
    exact a.appIdentity_8 g 1
  have hR : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ), ∃ Y, l.above Y = a.app g (l.above X) := by
    intro g κ _ X
    obtain ⟨hX, hlo, hhi⟩ := (l.range (l.above X)).1 ⟨X, rfl⟩
    refine (l.range _).2 ⟨a.mem g _ hX, ?_, ?_⟩
    · have h := (a.valuationIffComap g ToOrderEmbeddingOfMapLEIffTheory.lowMembership hX).2 hlo
      rwa [hlowImpl] at h
    · have h := (a.valuationIffComap g hX ClosedSubmoduleSystem.hSSIdentityMem).2 hhi
      rwa [a.o g κ] at h
  have hspec : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ),
      l.above (hR g X).choose = a.app g (l.above X) := by
    intro g κ _ X
    exact (hR g X).choose_spec
  have hinv : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ), (hR g⁻¹ (hR g X).choose).choose = X := by
    intro g κ _ X
    apply l.above.injective
    rw [hspec, hspec, a.appEqS g (hC X)]
  have hinv' : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ), (hR g (hR g⁻¹ X).choose).choose = X := by
    intro g κ _ X
    apply l.above.injective
    rw [hspec, hspec, a.appEqS_2 g (hC X)]
  let φ : Γ → ∀ (κ : Type) [Fintype κ], l.N.Sub κ ≃o l.N.Sub κ := fun g κ _ =>
    { toFun := fun X => (hR g X).choose
      invFun := fun X => (hR g⁻¹ X).choose
      left_inv := fun X => hinv g X
      right_inv := fun X => hinv' g X
      map_rel_iff' := by
        intro X Y
        change (hR g X).choose ≤ (hR g Y).choose ↔ X ≤ Y
        rw [← l.above.le_iff_le, hspec, hspec, a.valuationIffComap g (hC X) (hC Y), l.above.le_iff_le] }
  have hφ : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ), l.above (φ g κ X) = a.app g (l.above X) := by
    intro g κ _ X
    exact hspec g X
  have hMem_20 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (Y : B.T.Sub κ)
      (S' : B.T.Sub κ'), Y ≤ B.isRelPrimeBind t S' ↔ B.optionEquivLeftEqAeval_3 t Y ≤ S' := by
    intro κ κ' _ _ t Y S'
    have h1 : Y ≤ B.isRelPrimeBind t S' ↔ (B.iso κ).symm Y ≤ ((B.iso κ').symm S').comap t :=
      (B.iso κ).symm.le_symm_apply
    have h2 : B.optionEquivLeftEqAeval_3 t Y ≤ S' ↔ ((B.iso κ).symm Y).map t ≤ (B.iso κ').symm S' :=
      (B.iso κ').le_symm_apply.symm
    rw [h1, h2]
    exact Submodule.map_le_iff_le_comap.symm
  have boundInProof_9 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S' : B.T.Sub κ'),
      S' ∈ B.T.C κ' → B.isRelPrimeBind t S' ⊓ B.T.o.pow κ ∈ B.T.C κ := by
    intro κ κ' _ _ t S' hS'
    rw [inf_comm]
    exact B.matrixInProof_308 t _ ClosedSubmoduleSystem.hSSIdentityMem S' hS'
  have hkeyImpl : ∀ (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S' : B.T.Sub κ'),
      S' ∈ B.T.C κ' → a.app g (B.isRelPrimeBind t S' ⊓ B.T.o.pow κ) ≤ B.isRelPrimeBind t (a.app g S') ⊓ B.T.o.pow κ := by
    intro g κ κ' _ _ t S' hS'
    have hU := boundInProof_9 t S' hS'
    refine le_inf ?_ ?_
    · rw [hMem_20, ← hopImpl g t _ hU, a.valuationIffComap g (show B.optionEquivLeftEqAeval_3 t _ ∈ B.T.C κ' from B.matrixInProof_159 t _ hU) hS', ← hMem_20]
      exact inf_le_left
    · have h := (a.valuationIffComap g hU ClosedSubmoduleSystem.hSSIdentityMem).2 inf_le_right
      rwa [a.o g κ] at h
  have hcop : ∀ (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S' : B.T.Sub κ'),
      S' ∈ B.T.C κ' → a.app g (B.isRelPrimeBind t S' ⊓ B.T.o.pow κ) = B.isRelPrimeBind t (a.app g S') ⊓ B.T.o.pow κ := by
    intro g κ κ' _ _ t S' hS'
    refine le_antisymm (hkeyImpl g t S' hS') ?_
    have hS'' := a.mem g S' hS'
    have hV := boundInProof_9 t _ hS''
    have h1 := hkeyImpl g⁻¹ t _ hS''
    rw [a.appEqS g hS'] at h1
    rw [← a.appEqS_2 g hV]
    exact (a.valuationIffComap g (a.mem g⁻¹ _ hV) (boundInProof_9 t S' hS')).2 h1
  let hom : Γ → l.N.toSubmoduleSystem.Hom l.N.toSubmoduleSystem := fun g =>
    { app := fun κ _ =>
        { toFun := φ g κ
          map_sup' := fun X Y => SupHomClass.map_sup (φ g κ) X Y
          map_inf' := fun X Y => InfHomClass.map_inf (φ g κ) X Y
          map_top' := TopHomClass.map_top (φ g κ)
          map_bot' := BotHomClass.map_bot (φ g κ) }
      app_map := by
        intro κ κ' _ _ t X
        change φ g κ' (X.map t) = (φ g κ X).map t
        apply l.above.injective
        rw [hφ, l.map, l.map, hφ, a.sup g _ (show B.optionEquivLeftEqAeval_3 t (l.above X) ∈ B.T.C κ' from B.matrixInProof_159 t _ (hC X)) _ ToOrderEmbeddingOfMapLEIffTheory.lowMembership, hopImpl g t _ (hC X),
          hlowImpl]
      app_comap := by
        intro κ κ' _ _ t X
        change φ g κ (X.comap t) = (φ g κ' X).comap t
        apply l.above.injective
        rw [hφ, l.comap, l.comap, hφ, hcop g t _ (hC X)] }
  refine ⟨{ hom := hom, one := ?_, mul := ?_, logLeNatAbs := ?_ }, ?_⟩
  · intro κ _ X
    change φ 1 κ X = X
    apply l.above.injective
    rw [hφ, a.one _ (hC X)]
  · intro g g' κ _ X
    change φ (g * g') κ X = φ g κ (φ g' κ X)
    apply l.above.injective
    rw [hφ, hφ, hφ, a.mul g g' _ (hC X)]
  · intro g κ _ X
    change FiniteMassSubmoduleSystem.rank (φ g κ X) = FiniteMassSubmoduleSystem.rank X
    rw [l.logLeNatAbs, l.logLeNatAbs, hφ]
    have h := a.rel g _ (hC X) _ (ToOrderEmbeddingOfMapLEIffTheory.lowMembership (T := B.T) (ι := κ))
    rw [hlowImpl] at h
    exact congrArg ENNReal.toReal h
  · intro g κ _ X
    exact hφ g X

theorem subEqApp_2 {N : FiniteMassSubmoduleSystem.{0} O} {N' : FiniteMassSubmoduleSystem.{0} (O ⧸ 𝔓)} (e : FiniteMassSubmoduleSystem.AppSubMatrixDistribSMulData N N')
    (matrixInProof_63 : FiniteMassSubmoduleSystem.ClosedAppSubAppData Γ N) :
    ∃ subInProof_190 : FiniteMassSubmoduleSystem.ClosedAppSubAppData Γ N', ∀ (g : Γ) {κ : Type} [Fintype κ] (X : N.Sub κ),
      e.app κ ((matrixInProof_63.hom g).app κ X) = (subInProof_190.hom g).app κ (e.app κ X) := by
  have hlift : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (O ⧸ 𝔓)),
      ∃ t₀ : Matrix κ ι O, t₀.map (algebraMap O (O ⧸ 𝔓)) = t := by
    intro ι κ _ _ t
    refine ⟨fun i j => (Ideal.Quotient.mk_surjective (t i j)).choose, ?_⟩
    ext i j
    simp only [Matrix.map_apply, Ideal.Quotient.algebraMap_eq]
    exact (Ideal.Quotient.mk_surjective (t i j)).choose_spec
  have hsmImpl : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t₀ : Matrix κ ι O) (A : N'.Sub ι),
      (e.app κ).symm (A.map (t₀.map (algebraMap O (O ⧸ 𝔓)))) = ((e.app ι).symm A).map t₀ := by
    intro ι κ _ _ t₀ A
    rw [OrderIso.symm_apply_eq, e.kroneckerMapApplyOneApplyEq, OrderIso.apply_symm_apply]
  have hscImpl : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t₀ : Matrix κ ι O) (B : N'.Sub κ),
      (e.app ι).symm (B.comap (t₀.map (algebraMap O (O ⧸ 𝔓)))) = ((e.app κ).symm B).comap t₀ := by
    intro ι κ _ _ t₀ B
    rw [OrderIso.symm_apply_eq, e.hAppIdentity, OrderIso.apply_symm_apply]
  let h : Γ → N'.toSubmoduleSystem.Hom N'.toSubmoduleSystem := fun g =>
    { app := fun ι _ =>
        { toFun := fun A => e.app ι ((matrixInProof_63.hom g).app ι ((e.app ι).symm A))
          map_sup' := fun A B => by
            change e.app ι ((matrixInProof_63.hom g).app ι ((e.app ι).symm (A ⊔ B))) = _
            rw [SupHomClass.map_sup, SupHomClass.map_sup, SupHomClass.map_sup]
          map_inf' := fun A B => by
            change e.app ι ((matrixInProof_63.hom g).app ι ((e.app ι).symm (A ⊓ B))) = _
            rw [InfHomClass.map_inf, InfHomClass.map_inf, InfHomClass.map_inf]
          map_top' := by
            change e.app ι ((matrixInProof_63.hom g).app ι ((e.app ι).symm ⊤)) = ⊤
            rw [TopHomClass.map_top, TopHomClass.map_top, TopHomClass.map_top]
          map_bot' := by
            change e.app ι ((matrixInProof_63.hom g).app ι ((e.app ι).symm ⊥)) = ⊥
            rw [BotHomClass.map_bot, BotHomClass.map_bot, BotHomClass.map_bot] }
      app_map := by
        intro ι κ _ _ t A
        obtain ⟨t₀, rfl⟩ := hlift t
        show e.app κ ((matrixInProof_63.hom g).app κ ((e.app κ).symm (A.map _))) =
          (e.app ι ((matrixInProof_63.hom g).app ι ((e.app ι).symm A))).map _
        rw [hsmImpl, (matrixInProof_63.hom g).app_map, e.kroneckerMapApplyOneApplyEq]
      app_comap := by
        intro ι κ _ _ t B
        obtain ⟨t₀, rfl⟩ := hlift t
        show e.app ι ((matrixInProof_63.hom g).app ι ((e.app ι).symm (B.comap _))) =
          (e.app κ ((matrixInProof_63.hom g).app κ ((e.app κ).symm B))).comap _
        rw [hscImpl, (matrixInProof_63.hom g).app_comap, e.hAppIdentity] }
  refine ⟨{ hom := h, one := ?_, mul := ?_, logLeNatAbs := ?_ }, ?_⟩
  · intro ι _ A
    show e.app ι ((matrixInProof_63.hom 1).app ι ((e.app ι).symm A)) = A
    rw [matrixInProof_63.one, OrderIso.apply_symm_apply]
  · intro g g' ι _ A
    show e.app ι ((matrixInProof_63.hom (g * g')).app ι ((e.app ι).symm A)) =
      e.app ι ((matrixInProof_63.hom g).app ι ((e.app ι).symm (e.app ι ((matrixInProof_63.hom g').app ι ((e.app ι).symm A)))))
    rw [matrixInProof_63.mul, OrderIso.symm_apply_apply]
  · intro g ι _ A
    show FiniteMassSubmoduleSystem.rank (e.app ι ((matrixInProof_63.hom g).app ι ((e.app ι).symm A))) = FiniteMassSubmoduleSystem.rank A
    rw [e.hSubGt, matrixInProof_63.logLeNatAbs, ← e.hSubGt, OrderIso.apply_symm_apply]
  · intro g κ _ X
    show _ = e.app κ ((matrixInProof_63.hom g).app κ ((e.app κ).symm (e.app κ X)))
    rw [OrderIso.symm_apply_apply]

end ArtinLSeries.PlaceApproximation
