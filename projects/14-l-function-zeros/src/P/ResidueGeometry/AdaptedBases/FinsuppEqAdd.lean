module
public import P.ResidueGeometry.AdaptedBases.FgSpanSingletonIsCompl
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SubmoduleMatrix

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.IncludeFinTwoArrowEquivTheory
open RadialMetricAction ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] (g : stableGLModPow p m)

abbrev finsuppEqAdd : subringInProof_5 p m := .span _ {ResidueGeometry.column g 0, ResidueGeometry.column g 1}
theorem submoduleIdentityIsCompl : (finsuppEqAdd g).FG := by rw [finsuppEqAdd, submoduleIdentity_29]; exact submoduleFgISup g _
theorem isComplSpan_2 : IsCompl (finsuppEqAdd g) (signIdentity g 2) := by
  rw [finsuppEqAdd, submoduleIdentity_29]; convert isComplGtAdd g 2 using 2; ext i; fin_cases i <;> rfl
theorem botEqAdd : logbToAddSubgroup (finsuppEqAdd g) ⊥ = 2 * m + 2 := by
  rw [finsuppEqAdd, submoduleIdentity_29, botEqSum (by simp [Fin.forall_fin_two])]; simp; ring
omit [Fact p.Prime] in
theorem spanBound_18 (s : ZMod (p ^ (m + 1))) :
    (.span _ {ResidueGeometry.column g 0 + s • ResidueGeometry.column g 1} : subringInProof_5 p m) ≤ finsuppEqAdd g :=
  (Submodule.span_singleton_le_iff_mem _ _).2 <| add_mem (Submodule.subset_span (by simp))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
omit [Fact p.Prime] in
theorem subringBound_14 (s) : subringInProof_63 g s ≤ finsuppEqAdd g := by
  refine Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨?_, Set.singleton_subset_iff.2 ?_⟩)
  · exact (Submodule.span_singleton_le_iff_mem _ _).1 (spanBound_18 g s)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
theorem subringInProof_314 (s) : (subringInProof_63 g s).FG := let ⟨g', _, _, e⟩ := addIdentity_117 g s; e ▸ submoduleFgISup g' _
theorem subringEqAdd_2 (s) : logbToAddSubgroup (subringInProof_63 g s) ⊥ = 2 * m + 1 := by
  obtain ⟨g', -, -, e⟩ := addIdentity_117 g s
  rw [e, botEqSum (by simp [Fin.forall_fin_two])]; simp; ring
theorem isComplSubmodule (s : ZMod (p ^ (m + 1))) :
    IsCompl (.span _ {ResidueGeometry.column g 0 + s • ResidueGeometry.column g 1}) (hyp g 0) := by
  obtain ⟨g', zero, off, -⟩ := addIdentity_117 g s
  have e : hyp g' 0 = hyp g 0 := congrArg (Submodule.span _) (Set.image_congr fun l hl => off l hl)
  rw [← zero, ← e]; exact isComplSpan g' 0
omit [Fact p.Prime] in
theorem signIdentityBound : signIdentity g 2 ≤ hyp g 0 :=
  Submodule.span_mono <| Set.image_mono fun l (hl : 2 ≤ l) =>
    Set.mem_compl_singleton_iff.2 (by omega)
theorem codisjointInProof : Codisjoint (hyp g 0) (finsuppEqAdd g) :=
  (Codisjoint.mono_right (signIdentityBound g) (isComplSpan_2 g).codisjoint).symm
theorem spanEqAevalIdentity : hyp g 0 ⊓ finsuppEqAdd g = .span _ {ResidueGeometry.column g 1} := by
  have le : (.span _ {ResidueGeometry.column g 1} : subringInProof_5 p m) ≤ hyp g 0 :=
    Submodule.span_mono (by rintro _ rfl; exact ⟨1, one_ne_zero, rfl⟩)
  rw [finsuppEqAdd, Submodule.span_insert, sup_comm, inf_comm, sup_inf_assoc_of_le _ le,
    (isComplSpan g 0).inf_eq_bot, sup_bot_eq]

variable {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} {ζ : subringInProof_5 p m → M.F} (h : SubfieldSubringMassModulesData m κ ζ)
include h
theorem subringEqAdd (s) : radius (ζ (finsuppEqAdd g) ⊞₂ ζ (subringInProof_63 g s)) ^ 2 = (8 * m + 5) * κ := by
  rw [powEqMatrix, h.powEqBot (submoduleIdentityIsCompl g), h.powEqBot (subringInProof_314 g s), h.hMatrixEqBot _ _ (submoduleIdentityIsCompl g)
    (subringInProof_314 g s), inf_eq_right.2 (subringBound_14 g s), botEqAdd, subringEqAdd_2]; ring
theorem spanIdentity_100 : ζ (.span _ {ResidueGeometry.column g 1}) = ζ (hyp g 0) ⊞₂ ζ (finsuppEqAdd g) := by
  rw [h.modHNEq_2 (.inr (filterUpwardsEventuallyNeAtTop g 0)) (.inl (submoduleIdentityIsCompl g)) (codisjointInProof g),
    spanEqAevalIdentity]
theorem signIdentity_6 : L2Filtration.IsOpposite (ζ (finsuppEqAdd g)) (ζ (signIdentity g 2)) :=
  h.topInProof (.inl (submoduleIdentityIsCompl g)) (.inr (filterUpwardsEventuallyGeAtTop g 2)) (isComplSpan_2 g)
theorem spanZMod (s : ZMod (p ^ (m + 1))) :
    L2Filtration.IsOpposite (ζ (.span _ {ResidueGeometry.column g 0 + s • ResidueGeometry.column g 1})) (ζ (hyp g 0)) :=
  h.topInProof (.inl (Submodule.fg_span_singleton _)) (.inr (filterUpwardsEventuallyNeAtTop g 0)) (isComplSubmodule g s)
theorem signIdentity_5 {N : subringInProof_5 p m} (le : N ≤ finsuppEqAdd g) :
    L2Filtration.PairingsCancelOnSteps (ζ (finsuppEqAdd g)) (ζ (signIdentity g 2)) (ζ N) :=
  h.comapBoundHA (submoduleIdentityIsCompl g) (filterUpwardsEventuallyGeAtTop g 2) (isComplSpan_2 g) (.inl (leLowIff (submoduleIdentityIsCompl g) le))
    (.inl le)
theorem signIdentity_4 : L2Filtration.PairingsCancelOnSteps (ζ (finsuppEqAdd g)) (ζ (signIdentity g 2)) (ζ (hyp g 0)) :=
  h.comapBoundHA_2 (submoduleIdentityIsCompl g) (filterUpwardsEventuallyGeAtTop g 2) (isComplSpan_2 g) (.inr (filterUpwardsEventuallyNeAtTop g 0))
    (.inr (signIdentityBound g))
theorem submoduleLeAdd_5 :
    radius (submoduleInProof_34 p (onePointZMod_3 p) (onePointZMod_8 (ζ (.span _ {ResidueGeometry.column g 0})) (ζ (subringInProof_63 g 1))
      (ζ (.span _ {ResidueGeometry.column g 1})))) ^ 2 ≤ (8 * m + 5) * κ := by
  rw [spanIdentity_100 g h, ← subringEqAdd g h 1]
  refine pow_le_pow_left₀ (valueNonneg _) (cardBoundSubfieldDistinctLe (signIdentity_6 g h)
    (signIdentity_5 g h (Submodule.span_mono (by simp))) (signIdentity_5 g h (subringBound_14 g 1))
    (signIdentity_4 g h) ?_) 2
  simpa using spanZMod g h 0
theorem submoduleLeAdd_4 :
    radius (submoduleInProof_34 p (onePointZMod_3 p) (onePointZMod_8 (ζ (subringInProof_63 g 0)) (ζ (.span _ {ResidueGeometry.column g 0 + ResidueGeometry.column g 1}))
      (ζ (.span _ {ResidueGeometry.column g 1})))) ^ 2 ≤ (8 * m + 5) * κ := by
  rw [spanIdentity_100 g h, ← subringEqAdd g h 0]
  refine pow_le_pow_left₀ (valueNonneg _) (cardBoundSubfieldDistinctLe_2 (signIdentity_6 g h)
    (signIdentity_5 g h (subringBound_14 g 0)) (signIdentity_5 g h ?_) (signIdentity_4 g h) ?_) 2
  · simpa using spanBound_18 g 1
  · simpa using spanZMod g h 1
end ArithmeticProofFramework.PrimePowerModules.IncludeFinTwoArrowEquivTheory
