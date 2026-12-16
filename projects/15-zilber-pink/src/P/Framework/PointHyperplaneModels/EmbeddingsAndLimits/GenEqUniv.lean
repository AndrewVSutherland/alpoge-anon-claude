module

public import P.Framework.SubmoduleSystems.FiniteMassSystems.GenClosure
public import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.FiniteMassSubmoduleSystem
open RadialMetricAction
universe u
variable {R : Type} [CommRing R]

section Isometric
variable {M N : FiniteMassSubmoduleSystem.{u} R} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) {ι : Type} [Fintype ι]

theorem appSub (h : ∀ A : M.Sub ι, rank (M := N) (φ.app ι A) = rank A) (A B : M.Sub ι) :
    RealValuedLattice.rankDistance (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = RealValuedLattice.rankDistance A B := by
  unfold RealValuedLattice.rankDistance
  rw [← SupHomClass.map_sup, ← InfHomClass.map_inf, subCardEq, subCardEq, h, h,
    subCardEq, subCardEq]

theorem appInjective (h : ∀ A : M.Sub ι, rank (M := N) (φ.app ι A) = rank A) :
    Function.Injective (φ.app ι) := fun A B e =>
  RealValuedLattice.aEqB_5 (by rw [← appSub φ h, e, RealValuedLattice.valueEqZero_30])

theorem appIdentity_14 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    φ.app ι (⨆ i, A i : M.Sub ι) = (⨆ i, φ.app ι (A i) : N.Sub ι) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup, map_finset_sup]
  rfl

theorem appSub_3 {ψ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem} {𝒰 : Set (M.Sub Unit)} (hgen : M.genClosure 𝒰 ι = Set.univ)
    (hφ : ∀ A : M.Sub ι, rank (M := N) (φ.app ι A) = rank A)
    (hψ : ∀ A : M.Sub ι, rank (M := N) (ψ.app ι A) = rank A)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) (A : M.Sub ι) : φ.app ι A = ψ.app ι A := by
  have hw : ∀ {κ : Type} [Fintype κ] {B : M.Sub κ}, SubmoduleSystem.GeneratedBy 𝒰 κ B → φ.app κ B = ψ.app κ B := by
    intro κ _ B hB
    induction hB with
    | gen hU => exact h _ hU
    | bot => rw [BotHomClass.map_bot, BotHomClass.map_bot]
    | inf _ _ ha hb => rw [InfHomClass.map_inf, InfHomClass.map_inf, ha, hb]
    | sup _ _ ha hb => rw [SupHomClass.map_sup, SupHomClass.map_sup, ha, hb]
    | map t _ ha => rw [φ.app_map, ψ.app_map, ha]
    | comap t _ ha => rw [φ.app_comap, ψ.app_comap, ha]
  have hA : A ∈ M.genClosure 𝒰 ι := hgen ▸ Set.mem_univ A
  refine RealValuedLattice.aEqB_5 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_)
    (RealValuedLattice.valueNonneg_8 _ _))
  obtain ⟨B, hB, hd⟩ := hA (ε / 2) (half_pos hε)
  have t := RealValuedLattice.relBound_4 (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [appSub φ hφ, hw hB, appSub ψ hψ, RealValuedLattice.supCommInfCommEq B A] at t
  linarith

variable (h : ∀ A : M.Sub Unit, rank (M := N) (φ.app Unit A) = rank A)

theorem matrixIdentity_20 (x y : M.F) : conePairing (mapFiltration φ h x) (mapFiltration φ h y) = conePairing x y := matrixIdentity_43 φ h x y

theorem coneIdentity_5 (x : M.F) : (mapFiltration φ h x).firstMoment = x.firstMoment := by
  simp only [L2Filtration.firstMoment, coneIdentity_3]

theorem coneIff {x y : M.F} : L2Filtration.IsOpposite (mapFiltration φ h x) (mapFiltration φ h y) ↔ L2Filtration.IsOpposite x y := by
  unfold L2Filtration.IsOpposite
  rw [← coneIdentity, ← coneEqZero φ h]
  exact (isometryCone φ h).injective.eq_iff

private theorem algebraicIndependent_8 (S : M.Sub Unit) : L2Filtration.ofLatticeElement (φ.app Unit S) = mapFiltration φ h (L2Filtration.ofLatticeElement S) :=
  by unfold mapFiltration; rw [L2Filtration.stepIdentityApplyIteEq]; rfl

theorem coneInProof_4 {n n' x : M.F} (o : L2Filtration.IsOpposite n n') (k : L2Filtration.PairingsCancelOnSteps n n' x) :
    L2Filtration.PairingsCancelOnSteps (mapFiltration φ h n) (mapFiltration φ h n') (mapFiltration φ h x) := by
  intro a
  have isNonarchimedeanFactorial := k a
  unfold L2Filtration.PairingsCancelAt at isNonarchimedeanFactorial ⊢
  rw [coneEqApp, algebraicIndependent_8 φ h, matrixIdentity_20, matrixIdentity_20]
  exact isNonarchimedeanFactorial

theorem coneEqY {y : N.F} (hy : ∀ a, y.step a ∈ Set.range (φ.app Unit)) :
    ∃ x : M.F, mapFiltration φ h x = y := by
  set e := φ.app Unit
  choose g hg using hy
  have inj : Function.Injective e := appInjective φ h
  have hle : ∀ A B, e A ≤ e B → A ≤ B := fun A B hAB =>
    inf_eq_left.mp (inj (by rw [InfHomClass.map_inf, inf_eq_left.mpr hAB]))
  have hvImpl : ∀ a, val (g a) = val (y.step a) := fun a => by
    rw [← hg a, subCardEq, subCardEq, h]
  have hm : ArithmeticProofFramework.totalRank (M.Sub Unit) = ArithmeticProofFramework.totalRank (N.Sub Unit) := by
    unfold ArithmeticProofFramework.totalRank
    rw [subCardEq, subCardEq, ← h, TopHomClass.map_top]
  have hs : IsL2Filtration g :=
    { anti := fun a b hab => hle _ _ (by rw [hg, hg]; exact y.anti hab)
      left := fun a => le_antisymm
        (le_iInf₂ fun b hb => hle _ _ (by rw [hg, hg]; exact y.anti hb.le))
        (hle _ _ (by
          rw [hg a, y.left a]
          exact le_iInf₂ fun b hb => by rw [← hg b]; exact OrderHomClass.mono e (iInf₂_le b hb)))
      top := eq_top_iff.mpr (hle _ _ (by
        rw [TopHomClass.map_top, ← y.top]
        exact iSup_le fun a => by rw [← hg a]; exact OrderHomClass.mono e (le_iSup g a)))
      bot := eq_bot_iff.mpr (hle _ _ (by
        rw [BotHomClass.map_bot, ← y.bot]
        exact le_iInf fun a => by rw [← hg a]; exact OrderHomClass.mono e (iInf_le g a)))
      integrableOn_Ioi_mul_val := by simp only [hvImpl]; exact y.integrableOn_Ioi_mul_val
      integrableOn_Iio_mul_sub_val := by simp only [hvImpl, hm]; exact y.integrableOn_Iio_mul_sub_val }
  exact ⟨L2Filtration.ofIsL2Filtration g hs, L2Filtration.ext (funext fun a => by rw [coneEqApp]; exact hg a)⟩
end Isometric

section Gen
variable (M : FiniteMassSubmoduleSystem.{u} R) (𝒰 : Set (M.Sub Unit)) {ι : Type} [hι : Fintype ι]

theorem genApp (A : (M.gen 𝒰).Sub ι) : rank (M := M) ((M.genInProof_3 𝒰).app ι A) = rank A := rfl

theorem rangeIff_4 {A : M.Sub ι} :
    A ∈ Set.range ((M.genInProof_3 𝒰).app ι) ↔ A ∈ M.genClosure 𝒰 ι := by
  rw [rangeIdentity_31]

theorem aMembership_11 {A : M.Sub ι} (h : SubmoduleSystem.GeneratedBy 𝒰 ι A) : A ∈ M.genClosure 𝒰 ι := aMembership_7 h

variable {M 𝒰}
theorem submoduleSystemEqB {N : FiniteMassSubmoduleSystem.{u} R} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) {𝒱 : Set (M.Sub Unit)}
    {𝒰 : Set (N.Sub Unit)} (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι}
    (hB : SubmoduleSystem.GeneratedBy 𝒰 ι B) : ∃ A, SubmoduleSystem.GeneratedBy 𝒱 ι A ∧ φ.app ι A = B := by
  induction hB with
  | gen hU =>
    obtain ⟨V, hV, e⟩ := h _ hU
    exact ⟨V, .gen hV, e⟩
  | bot κ => exact ⟨⊥, .bot κ, BotHomClass.map_bot _⟩
  | inf _ _ ha hb =>
    obtain ⟨A, hA, rfl⟩ := ha
    obtain ⟨A', hA', rfl⟩ := hb
    exact ⟨A ⊓ A', .inf hA hA', InfHomClass.map_inf _ _ _⟩
  | sup _ _ ha hb =>
    obtain ⟨A, hA, rfl⟩ := ha
    obtain ⟨A', hA', rfl⟩ := hb
    exact ⟨A ⊔ A', .sup hA hA', SupHomClass.map_sup _ _ _⟩
  | map t _ ha =>
    obtain ⟨A, hA, rfl⟩ := ha
    exact ⟨A.map t, .map t hA, φ.app_map t A⟩
  | comap t _ ha =>
    obtain ⟨A, hA, rfl⟩ := ha
    exact ⟨A.comap t, .comap t hA, φ.app_comap t A⟩

theorem genEqUniv {𝒱 : Set ((M.gen 𝒰).Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, (M.genInProof_3 𝒰).app Unit V = U) :
    (M.gen 𝒰).genClosure 𝒱 ι = Set.univ := by
  refine Set.eq_univ_of_univ_subset ?_
  rw [← genEqUniv_2 (M := M) (𝒰 := 𝒰) (ι := ι)]
  refine genClosure.mono fun W hW => ?_
  obtain ⟨V, hV, e⟩ := h _ hW
  exact (genInProof_4.injectiveAlgebraMap e) ▸ aMembership_7 (.gen hV)
end Gen

end ArithmeticProofFramework.FiniteMassSubmoduleSystem
