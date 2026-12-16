module
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.UnitsSubalgebraEnd
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SmulTmulCeilIntCast
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.AevalAevalEqEvalEval
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open Polynomial Matrix
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.RatFuncOnePointTheory
open BinaryForms RadialMetricAction
variable {K : Type} [Field K] [IsAlgClosed K] {M : FiniteMassSubmoduleSystem.{0} K} {m k : ℕ} {S : SpecialLinearGroupSubalgebraEndOne M} (hS : S.toSubalgebraEndIdemSupportIdentityData_2.lamInProof_5 m)
  {D D' : Data M k} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}
  (hg : ∀ v, D.g v = toZeroMatrix (b v : OnePoint K)) (hg' : D'.g = D.g) (hy : ∀ v a, S.DerivationIntermediateFieldCondition ((D.z v).step a))
  (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.isWeightedHomogeneousIffFilter (l v) ⊞₂ D.z v)
  {G : ℕ} {g : SpecialLinearGroup (Fin 2) (RatFunc K)} (hc : NullCondition b (fun v => specialLinearGroup_4 (l v)) n G g)
  {t : (RatFunc K)ˣ} {β : RatFunc K} {g₀ : SpecialLinearGroup (Fin 2) K} {s : K}
  (h₀ : ∀ i j, ElimIntDegreeCondition (s : OnePoint K) ((g * (specialLinearGroup_2 t * specialLinearGroup β)) i j) ∧
    g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (specialLinearGroup_2 t * specialLinearGroup β)) i j))
include hS hg hg' hy hz hc h₀

theorem stepMembership_3 {c : ℤ} {x : M.W} (hx : x ∈ analyticAtIdentity ((D.saturatedFiltration.fiber (s, 1)).step c)) (i : ℤ) :
    (S.ρ g₀).1.1 ((S.π i).1 x) ∈ analyticAtIdentity ((D'.saturatedFiltration.fiber (s, 1)).step (c + G * (2 * i + 1) : ℤ)) := by
  obtain ⟨R, hR⟩ := idealBound_2 S hS
  have hπ : ∀ i x, R.π i x = (S.π i).1 x := fun i x => by rw [hR]; rfl
  have hρ : ∀ g x, (R.ρ g).1 x = (S.ρ g).1.1 x := fun g x => by rw [hR]; rfl
  obtain ⟨w, hw, hwx⟩ := appIdentity_2 hg hx
  have hvImpl := R.specialLinearGroupRatFunc s _ g₀ h₀ _ _ (baseChangeRatFunc (R.π i) hwx)
  rw [hρ, hπ] at hvImpl
  refine xMemStep (hg' ▸ hg) (R.mulMemGen hc (fun v a => ?_)
    (fun v a i x hx => ?_) (fun v a i x hx => ?_) t β i hw) hvImpl
  · exact hR ▸ iffSubSubalgebraEnd S hS (hy v a)
  · exact (hπ i x).symm ▸ hALe ((hy v a).1 i) (iffSubalgebraEndIff.2 ⟨x, hx, rfl⟩)
  · rw [hρ, hπ, lab, hz, SpecialLinearGroupSubalgebraEndOne.isWeightedHomogeneousIffFilter]
    convert valuationMembership_3 S (specialLinearGroup_4 (l v)) (n v) (hy v a) i hx using 3
    push_cast
    ring

theorem subgroupIffMatrix (a a' : ℝ) :
    (((2 * G : ℕ) : ℝ≥0) • subalgebraEndStep (S.ρ g₀) S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_2).step a ⊓ (D.saturatedFiltration.fiber (s, 1)).step a' ≤
      (D'.saturatedFiltration.fiber (s, 1)).step (a + a') := by
  have inv : ∀ u, (S.ρ g₀⁻¹).1.1 ((S.ρ g₀).1.1 u) = u := fun u => by
    rw [map_inv]; exact congrArg (fun f : M.toSubmoduleSystem.subalgebraEnd => f.1 u) (Units.inv_mul (S.ρ g₀))
  refine uLeV fun y hy' => ?_
  have h₁ := hALe inf_le_left hy'
  rw [← subalgebraEndMatrixEq, stepIdentity_6] at h₁
  obtain ⟨u, hu, rfl⟩ := iffSubalgebraEndIff.1 h₁
  have hu' : u ∈ analyticAtIdentity ((D.saturatedFiltration.fiber (s, 1)).step (⌈a'⌉ : ℤ)) := by
    have := hALe ((stepDistinct D (S.ρ g₀⁻¹).1 fun v a => S.stabInProof_9 (hy v a) g₀⁻¹).2.2 (s, 1) (by simp) a')
      (iffSubalgebraEndIff.2 ⟨_, hALe inf_le_right hy', rfl⟩)
    rw [inv] at this
    simpa only [D.stepIdentity_4, BinaryForms.Data.sectionCoeffCountAt, Int.ceil_intCast] using this
  rw [← supportEqOne_2 hS u, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h0 : (S.π i).1 u = 0
  · simp [h0]
  refine hALe ((D'.saturatedFiltration.fiber (s, 1)).anti ?_) (stepMembership_3 hS hg hg' hy hz hc h₀ hu' i)
  push_cast
  linarith [aLeAdd hu h0, Int.le_ceil a']

theorem valuationIdentity_73 :
    D'.saturatedFiltration.fiber (s, 1) = ((2 * G : ℕ) : ℝ≥0) • subalgebraEndStep (S.ρ g₀) S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_2 ⊞₂ D.saturatedFiltration.fiber (s, 1) := by
  refine (L2Filtration.zIdentity_6 (subgroupIffMatrix hS hg hg' hy hz hc h₀) ?_).symm
  have hp : ((s, 1) : K × K) ≠ 0 := by simp
  simp [L2Filtration.addIdentity, L2Filtration.mulIdentity_2, coneOnePointEq, ← S.valuationIdentity_37, D.sumIdentity_3 hp, D'.sumIdentity_3 hp, hz, valueEqZero_267]

omit hc h₀ in
theorem onePointIdentity_19 {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : NatDegreeElimVAddCondition n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : NatDegreeElimVAddCondition n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = elimSplit n Finset.univ fun v => (b v : OnePoint K)) {f f' : K[X]} (hf : IsCoprime f f')
    (hparImpl : f * y = f' * x) (s : K) :
    D'.saturatedFiltration.fiber (s, 1) = ((2 * G : ℕ) : ℝ≥0) • S.isWeightedHomogeneousIffFilter (onePoint_4 f f' s) ⊞₂ D.saturatedFiltration.fiber (s, 1) := by
  obtain ⟨g, hc, e₀, e₁⟩ := nullConditionIdentity (injectiveInProof_23 hg) hG h h' hd
  have hcol : mNePolynomial f * g 1 0 = mNePolynomial f' * g 0 0 := by
    rw [e₀, e₁, mul_div_assoc', mul_div_assoc', ← map_mul, ← map_mul, hparImpl]
  obtain ⟨t, β, g₀, f₀, f₁, h₀⟩ := aevalAevalEqEvalEval hf hcol s
  rw [valuationIdentity_73 hS hg hg' hy hz hc h₀, S.valuationEqMatrixIdentity, f₀, f₁]; rfl

end ArithmeticProofFramework.ResidueGeometry.RatFuncOnePointTheory
