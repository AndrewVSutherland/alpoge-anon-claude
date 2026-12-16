module
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.IsAlgebraic
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IoiLeENNReal
public import P.Framework.SubmoduleSystems.L2Filtrations.SSupStep
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegrableMeasurableEquiv

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
open MeasureTheory

namespace ZeroFreeHalfPlane.Field.FinsumEqSumOfFintypeExtTheory.OrderHomIntegralFinsetSumTheory
open ArithmeticProofFramework RadialMetricAction RealValuedLattice CompleteRankLattice

variable {Λ : Type*} [CompleteRankLattice Λ]

theorem ioiDegIdentity_7 {ι : Type*} (s : Finset ι) (f : ι → Λ → ℝ) (h0 : ∀ i, f i ⊥ = 0)
    {x : L2Filtration Λ} (hx : (Set.range x.step).Finite) :
    L2Filtration.integratedDegree (fun S => ∑ i ∈ s, f i S) x = ∑ i ∈ s, L2Filtration.integratedDegree (f i) x := by
  have hRangeEqSumNonneg : (fun S => ∑ i ∈ s, f i S) ⊥ = 0 := by simp [h0]
  rw [ValBotLintegralLiminfLeTheory.degIdentity_2 (ValBotLintegralLiminfLeTheory.integrableGtStep_10 hRangeEqSumNonneg hx),
    Finset.sum_congr rfl fun i _ => ValBotLintegralLiminfLeTheory.degIdentity_2 (ValBotLintegralLiminfLeTheory.integrableGtStep_10 (h0 i) hx),
    ← integral_finset_sum s fun i _ => ValBotLintegralLiminfLeTheory.integrableGtStep_10 (h0 i) hx]
  congr 1
  funext a
  split_ifs <;> simp [Finset.sum_sub_distrib]

theorem ioiDegIdentity_4 {f g : Λ → ℝ} {x : L2Filtration Λ} (hs : ∀ a, f (x.step a) = g (x.step a)) (ht : f ⊤ = g ⊤) :
    L2Filtration.integratedDegree f x = L2Filtration.integratedDegree g x := by
  unfold L2Filtration.integratedDegree
  simp only [hs, ht]

theorem ioiDegIdentity_6 (x : L2Filtration Λ) : L2Filtration.integratedDegree (fun S => val S) x = x.firstMoment := by
  have h := L2Filtration.degIdentityTopIdentityGt x (L2Filtration.ofLatticeElement ⊤)
  simp only [L2Filtration.matrixIdentity_29, inf_top_eq] at h
  rw [← h, matrixIdentity, L2Filtration.topIdentity_3]

end ZeroFreeHalfPlane.Field.FinsumEqSumOfFintypeExtTheory.OrderHomIntegralFinsetSumTheory

namespace ZeroFreeHalfPlane.Field.FinsumEqSumOfFintypeExtTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field RealValuedLattice CompleteRankLattice

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem ioiDegIdentity_8 (f : h.W.M.Sub Unit → ℝ) (σ : L ≃ₐ[ℚ] L) (u : h.W.M.F) :
    L2Filtration.integratedDegree f (h.isAlgebraicInProof_6 σ u) = L2Filtration.integratedDegree (fun T => f (h.overSpec σ Unit T)) u := by
  unfold L2Filtration.integratedDegree Ext.isAlgebraicInProof_6
  simp only [L2Filtration.stepIdentity_2, OrderHom.coe_mk, h.overSpecEqTop σ]
  rfl

theorem overSpecEqZero (σ : L ≃ₐ[ℚ] L) (S : h.W.M.Sub Unit) : val (h.overSpec σ Unit ⊥ ⊓ S) = 0 := by
  refine le_antisymm ((strictMonotoneLe inf_le_left).trans ?_) (padicValRatNonneg _)
  rw [FiniteMassSubmoduleSystem.subCardEq, h.overSpecIdentity, ← FiniteMassSubmoduleSystem.subCardEq, val_bot]

theorem matrixEqCard_6
    (hstar : ∀ (I J : Finset MixedAlphabetIndex), Disjoint I J → ∀ (S T : h.W.M.Sub Unit),
      SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration h.W.F I) Unit S → SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration h.W.F J) Unit T →
      ∑ᶠ σ : L ≃ₐ[ℚ] L, FiniteMassSubmoduleSystem.rank (S ⊓ h.overSpec σ Unit T) = Fintype.card h.D * FiniteMassSubmoduleSystem.rank S * FiniteMassSubmoduleSystem.rank T)
    (I J : Finset MixedAlphabetIndex) (hIJ : Disjoint I J) (y u : h.W.M.F) (hy : h.RangeStepCondition y) (hu : h.RangeStepCondition u)
    (hyI : ∀ a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration h.W.F I) Unit (y.step a))
    (huJ : ∀ a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration h.W.F J) Unit (u.step a)) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, conePairing y (h.isAlgebraicInProof_6 σ u) = Fintype.card h.D * y.firstMoment * u.firstMoment := by
  classical
  haveI : Fintype (L ≃ₐ[ℚ] L) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  obtain ⟨a0, ha0⟩ := LeIInfLeISupTheory.stepEqTop_6 hy.1
  obtain ⟨b0Impl, hb0Impl⟩ := LeIInfLeISupTheory.stepEqTop_6 hu.1
  have hItopImpl : SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration h.W.F I) Unit ⊤ := ha0 ▸ hyI a0
  have hJtop : SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration h.W.F J) Unit ⊤ := hb0Impl ▸ huJ b0Impl
  have hst : ∀ S T, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration h.W.F I) Unit S → SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration h.W.F J) Unit T →
      ∑ σ, val (h.overSpec σ Unit T ⊓ S) = Fintype.card h.D * val S * val T := by
    intro S T hS hT
    rw [Finset.sum_congr rfl fun σ _ => by rw [inf_comm, FiniteMassSubmoduleSystem.subCardEq], ← finsum_eq_sum_of_fintype,
      FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq]
    exact hstar I J hIJ S T hS hT
  have inner : ∀ S, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration h.W.F I) Unit S →
      ∑ σ, L2Filtration.integratedDegree (fun T => val (h.overSpec σ Unit T ⊓ S)) u = Fintype.card h.D * val S * u.firstMoment := by
    intro S hS
    have key := OrderHomIntegralFinsetSumTheory.ioiDegIdentity_7 Finset.univ (fun σ T => val (h.overSpec σ Unit T ⊓ S))
      (fun σ => overSpecEqZero h σ S) hu.1
    beta_reduce at key
    rw [← key, OrderHomIntegralFinsetSumTheory.ioiDegIdentity_4 (g := fun T => (Fintype.card h.D * val S) * val T)
      (fun a => hst S _ hS (huJ a)) (hst S ⊤ hS hJtop), L2Filtration.mulIdentity_135, OrderHomIntegralFinsetSumTheory.ioiDegIdentity_6]
  have hip : ∀ σ S, conePairing (L2Filtration.ofLatticeElement S) (h.isAlgebraicInProof_6 σ u) = L2Filtration.integratedDegree (fun T => val (h.overSpec σ Unit T ⊓ S)) u := by
    intro σ S
    rw [matrixIdentity, L2Filtration.degIdentityTopIdentityGt, ioiDegIdentity_8]
    simp only [L2Filtration.matrixIdentity_29]
  have g0Impl : ∀ σ, L2Filtration.integratedDegree (fun T => val (h.overSpec σ Unit T ⊓ (⊥ : h.W.M.Sub Unit))) u = 0 := by
    intro σ
    simp [L2Filtration.integratedDegree, val_bot]
  rw [Finset.sum_congr rfl fun σ _ => L2Filtration.degIdentityTopIdentityGt y (h.isAlgebraicInProof_6 σ u)]
  simp_rw [hip]
  have key := OrderHomIntegralFinsetSumTheory.ioiDegIdentity_7 Finset.univ
    (fun σ S => L2Filtration.integratedDegree (fun T => val (h.overSpec σ Unit T ⊓ S)) u) g0Impl hy.1
  beta_reduce at key
  rw [← key, OrderHomIntegralFinsetSumTheory.ioiDegIdentity_4 (g := fun S => (Fintype.card h.D * u.firstMoment) * val S)
    (fun a => by rw [inner _ (hyI a)]; ring) (by rw [inner _ hItopImpl]; ring),
    L2Filtration.mulIdentity_135, OrderHomIntegralFinsetSumTheory.ioiDegIdentity_6]
  ring

end ZeroFreeHalfPlane.Field.FinsumEqSumOfFintypeExtTheory
