module

public import P.Framework.SubmoduleSystems.FiniteMassSystems.FinrankLeMinpoly
public import P.Framework.SubmoduleSystems.FiniteMassSystems.GenClosure
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem Sub.monotoneLLe (f : M.subalgebraEnd) {A B : M.Sub ι} (h : A ≤ B) : A.subInProof_3 f ≤ B.subInProof_3 f :=
  Submodule.map_mono (f := LinearMap.compLeft f.1 ι) h

def Sub.DerivationIntermediateFieldCondition (f : Module.End R M.W) (S : M.Sub ι) : Prop := ∀ x ∈ S.1, (fun i => f (x i)) ∈ S.1

omit [Fintype κ] in
theorem arithmeticActionIdentity_32 (f : Module.End R M.W) (t : Matrix κ ι R) (x : ι → M.W) :
    arithmeticAction M.W t (fun i => f (x i)) = fun k => f (arithmeticAction M.W t x k) := by
  funext k
  simp [arithmeticActionEqSum, map_sum, map_smul]

theorem GeneratedBy.intermediateFieldAlgebraicNumbers {𝒰 : Set (M.Sub Unit)} {f : Module.End R M.W} (h : ∀ U ∈ 𝒰, U.DerivationIntermediateFieldCondition f)
    {S : M.Sub ι} (hS : GeneratedBy 𝒰 ι S) : S.DerivationIntermediateFieldCondition f := by
  induction hS with
  | gen hU => exact h _ hU
  | bot ι => simp_all [Sub.DerivationIntermediateFieldCondition, Submodule.mem_bot, funext_iff]
  | inf _ _ hA hB => exact fun x hx => ⟨hA x hx.1, hB x hx.2⟩
  | sup _ _ hA hB =>
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    simpa [Pi.add_def] using Submodule.add_mem_sup (hA a ha) (hB b hb)
  | map t _ hA => exact fun _ ⟨y, hy, e⟩ => e ▸ ⟨_, hA y hy, arithmeticActionIdentity_32 f t y⟩
  | comap t _ hB => exact fun x hx => by simpa [arithmeticActionIdentity_32] using hB _ hx

theorem Sub.subIff_35 {e : M.subalgebraEnd} (he : e * e = e) (S : M.Sub ι) :
    S = (S ⊓ Sub.subInProof_3 e ⊤) ⊔ (S ⊓ Sub.subInProof_3 (1 - e) ⊤) ↔ S.DerivationIntermediateFieldCondition e.1 := by
  rw [← subIff_10 he S]
  exact ⟨fun h x hx => h ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, hy⟩ => hy ▸ h x hx⟩
end SubmoduleSystem

namespace FiniteMassSubmoduleSystem
open RadialMetricAction SubmoduleSystem
variable {R : Type} [CommRing R] {M N : FiniteMassSubmoduleSystem.{u} R} {ι : Type} [Fintype ι]

theorem subIdentity_128 {f : M.toSubmoduleSystem.subalgebraEnd} (hf : Function.Injective f.1) (S : M.Sub Unit) :
    rank (S.subInProof_3 f : M.Sub Unit) = rank S := by
  have hk : SubmoduleSystem.Sub.subInProof_18 f (⊥ : M.Sub Unit) = ⊥ := by
    ext x
    simp [SubmoduleSystem.Sub.iffIffSub_2, funext_iff, map_eq_zero_iff _ hf, Submodule.mem_bot]
  rw [subIdentity_6 f S, hk, inf_bot_eq, rank_bot, add_zero]

private theorem coneIffStep {f : M.toSubmoduleSystem.subalgebraEnd} {φ : M.toSubmoduleSystem.Hom M.toSubmoduleSystem} (hφ : SubAppCondition φ)
    (happ : ∀ A : M.Sub Unit, φ.app Unit A = A.subInProof_3 f) (y : M.F) :
    mapFiltration φ (hφ Unit) y = y ↔ ∀ a, (y.step a).DerivationIntermediateFieldCondition f.1 := by
  constructor
  · intro hy a x hx
    rw [← hy, coneEqApp, happ]
    exact ⟨x, hx, rfl⟩
  · refine fun H => L2Filtration.xEqY_3 dense_univ fun a _ => ?_
    rw [coneEqApp, happ]
    exact eq_of_le_of_not_lt (fun _ ⟨x, hx, hy⟩ => hy ▸ H a x hx) fun hlt =>
      (strictMono_rank hlt).ne (happ _ ▸ hφ Unit _)

private theorem linearEquivOfBijective_2 {f : M.toSubmoduleSystem.subalgebraEnd} (hf : Function.Bijective f.1) :
    M.toSubmoduleSystem.InrInlCondition_6 (LinearEquiv.ofBijective f.1 hf).symm.toLinearMap := by
  refine ⟨((SubmoduleSystem.evalDistinctEqComapSubmodule f).comap (selImpl R Sum.swap)).1, ((SubmoduleSystem.evalDistinctEqComapSubmodule f).comap (selImpl R Sum.swap)).2,
    fun x => ?_⟩
  change arithmeticAction M.W (selImpl R Sum.swap) x ∈ (SubmoduleSystem.evalDistinctEqComapSubmodule f).1 ↔ _
  rw [SubmoduleSystem.comapSubmoduleIffInr, arithmeticActionIdentity_7]
  simp [LinearEquiv.eq_symm_apply, eq_comm]

private def subalgebraEnd_13 {f : M.toSubmoduleSystem.subalgebraEnd} (hf : Function.Bijective f.1) : M.toSubmoduleSystem.subalgebraEndˣ where
  val := f
  inv := ⟨_, linearEquivOfBijective_2 hf⟩
  val_inv := Subtype.ext (LinearMap.ext (LinearEquiv.ofBijective f.1 hf).apply_symm_apply)
  inv_val := Subtype.ext (LinearMap.ext (LinearEquiv.ofBijective f.1 hf).symm_apply_apply)

theorem isometryIffStep {f : M.toSubmoduleSystem.subalgebraEnd} (hf : Function.Bijective f.1) :
    ∃ φ : M.F → M.F, Isometry φ ∧ ∀ y, φ y = y ↔ ∀ a, (y.step a).DerivationIntermediateFieldCondition f.1 := by
  obtain ⟨φ, hφ, happ⟩ := FiniteMassSubmoduleSystem.appIdentity_12 (subalgebraEnd_13 hf)
  exact ⟨mapFiltration φ (hφ Unit), isometryCone _ _, coneIffStep hφ (happ Unit)⟩

private theorem submoduleSystemApp {𝒰 : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)} {φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem}
    (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒱) {S : M.Sub ι} (hS : GeneratedBy 𝒰 ι S) : GeneratedBy 𝒱 ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact GeneratedBy.gen (h _ hU)
  | bot κ => exact map_bot (φ.app κ) ▸ GeneratedBy.bot κ
  | inf _ _ hA hB => simpa only [InfHomClass.map_inf] using GeneratedBy.inf hA hB
  | sup _ _ hA hB => simpa only [SupHomClass.map_sup] using GeneratedBy.sup hA hB
  | map t _ hA => exact φ.app_map t _ ▸ GeneratedBy.map t hA
  | comap t _ hB => exact φ.app_comap t _ ▸ GeneratedBy.comap t hB

private theorem appEqS_5 {𝒰 : Set (M.Sub Unit)} {φ : M.toSubmoduleSystem.Hom M.toSubmoduleSystem}
    (h : ∀ U ∈ 𝒰, φ.app Unit U = U)
    {S : M.Sub ι} (hS : GeneratedBy 𝒰 ι S) : φ.app ι S = S := by
  induction hS with
  | gen hU => exact h _ hU
  | bot κ => exact (φ.app κ).map_bot'
  | inf _ _ hA hB => simp [hA, hB]
  | sup _ _ hA hB => simp [hA, hB]
  | map t _ hA => exact (φ.app_map t _).trans (congrArg _ hA)
  | comap t _ hB => exact (φ.app_comap t _).trans (congrArg _ hB)

section genClosure
variable {𝒰 𝒰' : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)}

theorem sMembership_3 {S : M.Sub ι} (h : GeneratedBy 𝒰 ι S) : S ∈ M.genClosure 𝒰 ι := aMembership_7 h

theorem sMembership_9 {S : M.Sub ι} (h : ∀ ε > 0, ∃ T ∈ M.genClosure 𝒰 ι, RealValuedLattice.rankDistance S T < ε) : S ∈ M.genClosure 𝒰 ι :=
  genClosure.nontrivialTensorProduct h

theorem impMonoSubset (h : 𝒰 ⊆ 𝒰') : M.genClosure 𝒰 ι ⊆ M.genClosure 𝒰' ι :=
  genClosure.mono fun _ hU => aMembership_7 (GeneratedBy.gen (h hU))

variable {φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem} (hφ : ∀ S : M.Sub ι, rank (M := N) (φ.app ι S) = rank S)
include hφ

theorem subApp (S T : M.Sub ι) :
    RealValuedLattice.rankDistance (L := N.Sub ι) (φ.app ι S) (φ.app ι T) ≤ RealValuedLattice.rankDistance S T := by
  simp only [RealValuedLattice.rankDistance, subCardEq, ← map_sup (φ.app ι), ← map_inf (φ.app ι), hφ, le_refl]

theorem appMembership_2 (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒱) {S : M.Sub ι} (hS : S ∈ M.genClosure 𝒰 ι) :
    φ.app ι S ∈ N.genClosure 𝒱 ι := by
  intro ε hε
  obtain ⟨B, hB, hd⟩ := hS ε hε
  exact ⟨_, submoduleSystemApp h hB, (subApp hφ S B).trans_lt hd⟩
end genClosure

theorem appEqS_3 {𝒰 : Set (M.Sub Unit)} {φ : M.toSubmoduleSystem.Hom M.toSubmoduleSystem}
    (hφ : ∀ S : M.Sub ι, rank (φ.app ι S) = rank S)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = U) {S : M.Sub ι} (hS : S ∈ M.genClosure 𝒰 ι) : φ.app ι S = S := by
  refine RealValuedLattice.aEqB_5
    (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (RealValuedLattice.valueNonneg_8 _ _))
  obtain ⟨B, hB, hd⟩ := hS (ε / 2) (by positivity)
  have h1 := appEqS_5 h hB ▸ subApp hφ S B
  linarith [RealValuedLattice.relBound_4 (φ.app ι S) B S, RealValuedLattice.supCommInfCommEq B S]

private theorem sIdentity_75 {A B S : M.Sub ι}
    (h : ∀ ε > 0, ∃ T : M.Sub ι, T = (T ⊓ A) ⊔ (T ⊓ B) ∧ RealValuedLattice.rankDistance S T < ε) :
    S = (S ⊓ A) ⊔ (S ⊓ B) := by
  refine RealValuedLattice.aEqB_5
    (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (RealValuedLattice.valueNonneg_8 _ _))
  obtain ⟨T, hT, hd⟩ := h (ε / 3) (by positivity)
  have k := hT.symm ▸ RealValuedLattice.addBound_35 (S ⊓ A) (T ⊓ A) (S ⊓ B) (T ⊓ B)
  linarith [RealValuedLattice.valueNonneg_8 (S ⊓ A ⊓ (S ⊓ B)) (T ⊓ A ⊓ (T ⊓ B)), RealValuedLattice.relIdentityAddLeAddLe S T A,
    RealValuedLattice.relIdentityAddLeAddLe S T B, RealValuedLattice.relBound_4 S T ((S ⊓ A) ⊔ (S ⊓ B)),
    RealValuedLattice.supCommInfCommEq T ((S ⊓ A) ⊔ (S ⊓ B))]

section PairingsCancelOnSteps
variable {x x' : M.F} (h : L2Filtration.IsOpposite x x') (hm : x.firstMoment = 0)
include h hm

theorem subIff_33 : ∃ E : Set M.toSubmoduleSystem.subalgebraEnd, (∀ e ∈ E, e * e = e) ∧
    ∀ S : M.Sub Unit, L2Filtration.PairingsCancelAt x x' S ↔ ∀ e ∈ E, S.DerivationIntermediateFieldCondition e.1 := by
  refine ⟨Set.range fun p : {a // x.rankMeasure {a} = 0} => (iccIff h p.1 p.2).choose,
    Set.forall_mem_range.2 fun p => (iccIff h p.1 p.2).choose_spec.1, fun S => ?_⟩
  rw [sEqStep h hm S, Set.forall_mem_range, Subtype.forall]
  refine forall₂_congr fun a ha => ?_
  obtain ⟨he, h1, h2⟩ := (iccIff h a ha).choose_spec
  rw [← SubmoduleSystem.Sub.subIff_35 he, h1, h2]

theorem subIffClosureSubset {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, L2Filtration.PairingsCancelAt x x' U)
    {S : M.Sub Unit} (hS : S ∈ M.genClosure 𝒰 Unit) : L2Filtration.PairingsCancelAt x x' S := by
  rw [sEqStep h hm]
  intro a ha
  refine sIdentity_75 fun ε hε => ?_
  obtain ⟨B, hB, hd⟩ := hS ε hε
  have hk := genXIdentity h h𝒰 hB
  rw [xIdentity_28, xIdentity_28] at hk
  exact ⟨B, (sEqStep h hm B).1 hk a ha, hd⟩
end PairingsCancelOnSteps

private theorem addEqOne_32 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {e : M.toSubmoduleSystem.subalgebraEnd}
    (he : e * e = e) {a b : K} (h : a + b + a * b = 0) : (1 + a • e) * (1 + b • e) = 1 := by
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul, he]
  linear_combination (norm := module) h • e

private def subalgebraEnd_14 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} (e : M.toSubmoduleSystem.subalgebraEnd) (he : e * e = e)
    {α : K} (h₀ : α ≠ 0) : M.toSubmoduleSystem.subalgebraEndˣ where
  val := 1 + (α - 1) • e
  inv := 1 + (α⁻¹ - 1) • e
  val_inv := addEqOne_32 he (by field_simp; ring)
  inv_val := addEqOne_32 he (by field_simp; ring)

private theorem subalgebraEndIff_2 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {e : M.toSubmoduleSystem.subalgebraEnd}
    (he : e * e = e) {α : K} (h₀ : α ≠ 0) (h₁ : α ≠ 1) (S : M.Sub Unit) :
    S.DerivationIntermediateFieldCondition (subalgebraEnd_14 e he h₀).1.1 ↔ S.DerivationIntermediateFieldCondition e.1 := by
  refine forall₂_congr fun x hx => Iff.trans ?_
    ((S.1.add_mem_iff_right hx).trans (S.1.smul_mem_iff (sub_ne_zero.2 h₁)))
  convert Iff.rfl using 2
  ext
  simp [subalgebraEnd_14]

theorem projInProof_3 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {α : K} (h₀ : α ≠ 0) (h₁ : α ≠ 1)
    {n n' m m' y : M.F} (h : L2Filtration.IsOpposite n n') (hn : n.firstMoment = 0) (hm : L2Filtration.IsOpposite m m')
    (km : L2Filtration.PairingsCancelOnSteps n n' m) (idemInProof : L2Filtration.PairingsCancelOnSteps n n' m')
    (grpOverEqSpan : L2Filtration.PairingsCancelOnSteps n n' y) : L2Filtration.PairingsCancelOnSteps n n' (IsCompleteCAT0.proj {z | IdealIndRenameBindData m m' z} y) := by
  obtain ⟨E, hE, naturalInProof_42⟩ := subIff_33 h hn
  have hK := isClosedProjIdentity hm
  refine fun a => (naturalInProof_42 _).2 fun e he => ?_
  obtain ⟨φ, hφ, happ⟩ := FiniteMassSubmoduleSystem.appIdentity_12 (subalgebraEnd_14 e (hE e he) h₀)
  have fix : ∀ z : M.F, L2Filtration.PairingsCancelOnSteps n n' z → mapFiltration φ (hφ Unit) z = z := fun z hz =>
    (coneIffStep hφ (happ Unit) z).2 fun b =>
      (subalgebraEndIff_2 (hE e he) h₀ h₁ _).2 ((naturalInProof_42 _).1 (hz b) e he)
  have ConjData : mapFiltration φ (hφ Unit) (IsCompleteCAT0.proj {z | IdealIndRenameBindData m m' z} y) ∈ {z | IdealIndRenameBindData m m' z} := by
    show conePairing _ m + conePairing _ m' = 0
    rw [← fix m km, ← fix m' idemInProof, matrixIdentity_43, matrixIdentity_43, fix m km, fix m' idemInProof]
    exact IsCompleteCAT0.projMembership hK y
  have d := fix y grpOverEqSpan ▸ (isometryCone φ (hφ Unit)).dist_eq y (IsCompleteCAT0.proj {z | IdealIndRenameBindData m m' z} y)
  exact (subalgebraEndIff_2 (hE e he) h₀ h₁ _).1 <|
    ((coneIffStep hφ (happ Unit)) _).1 (IsCompleteCAT0.pEqProj hK ConjData d.le) a
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
