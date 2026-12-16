import P.AbcPolynomialMethod.NullSpaceVanishing.DepTotalDegree
import P.AbcPolynomialMethod.NullSpaceVanishing.HcongSupIdentity2

noncomputable section
namespace Arithmetic.ConstantTuple.RuleSystem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)

theorem submoduleSubmoduleIff_9 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N} (x₀ : submoduleInProof_6 (IhCases ι V)) (l : List (submoduleInProof_6 (IhCases ι V))) :
    q ∈ submoduleSubmodule_3 p dep N y (submoduleInProof_6.submoduleInProof_45 x₀ l) ↔ q ∈ submoduleSubmodule_3 p dep N y x₀ ∧ ∀ w ∈ l, q ∈ submoduleSubmodule_3 p dep N y w := by
  induction l with
  | nil => exact ⟨fun h => ⟨h, fun _ hw => absurd hw List.not_mem_nil⟩, fun h => h.1⟩
  | cons a l ih =>
    show q ∈ submoduleSubmodule_3 p dep N y a ⊓ submoduleSubmodule_3 p dep N y (submoduleInProof_6.submoduleInProof_45 x₀ l) ↔ _
    rw [Submodule.mem_inf, ih, List.forall_mem_cons]
    tauto

variable [CardNatAbsCondition]

theorem submoduleSubmoduleBound_3 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k p : ℕ} [Fact p.Prime] {N : ℝ}
    {y : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℤ} (i : Fin s) :
    submoduleSubmodule_3 p (subgroupInProof_11 ι κ φ n s) N y (ConstantTuple.singleIdentityLeD κ n i) ≤ submoduleSubmodule_3 p (subgroupInProof_11 ι κ φ n s) N y (singleIdentityLeD κ n i) := by
  intro q hq
  unfold ConstantTuple.singleIdentityLeD at hq
  unfold singleIdentityLeD
  rw [submoduleSubmoduleIff_9] at hq ⊢
  refine ⟨hq.1, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact hq.2 _ (List.mem_map.2 ⟨traceEnd_2 g, by simp, rfl⟩)

theorem sizedSupLeSupRight : CardMvPolynomialCondition_6 := by
  intro h ι κ φ _ _ _ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg z ρ u p _ N y' hρ hy i B A DA h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := SizedImpl.sizedSupLeSupRight h ι κ φ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg z ρ u p N y' hρ hy i B A DA h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (submoduleSubmoduleBound_3 i) _ hA⟩

theorem sizedSupLeSupRight_2 : CardMvPolynomialCondition_7 := by
  intro h ι κ φ _ _ _ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg z ρ u p _ N y' hu hy i f gg E A DA h₀ h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := SizedImpl.sizedSupLeSupRight_2 h ι κ φ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg z ρ u p N y' hu hy i f gg E A DA h₀ h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (submoduleSubmoduleBound_3 i) _ hA⟩

theorem hcongSupIdentity : CardMvPolynomialCondition_8 := by
  intro h ι κ φ _ _ _ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg z ρ u p _ N y' hy i C A ElimCardValuationSubringCondition DA h₀ h₁ h₂ h₃
  obtain ⟨S, hS, hm, hA⟩ := SizedImpl.hcongSupIdentity h ι κ φ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg z ρ u p N y' hy i C A ElimCardValuationSubringCondition DA h₀ h₁ h₂ h₃
  exact ⟨S, hS, hm, submoduleSubmoduleBound_3 i hA⟩

end Arithmetic.ConstantTuple.RuleSystem
