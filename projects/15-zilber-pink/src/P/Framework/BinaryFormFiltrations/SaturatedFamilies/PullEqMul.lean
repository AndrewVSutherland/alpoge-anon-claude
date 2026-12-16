module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedFiltration
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.NatAbsInlBound

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

section PadicValIntPureTheory
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 limInProof_3 : SaturatedFamily M) (c c' : SaturatedFiltration M)
theorem distDistIdentityGt (z z' : M.F) (q : ℕ) : subInProof_25 (z ⊞₂ z') q = subInProof_25 z q ⊞₂ subInProof_42 fun _ => z' := by
  rw [subInProof_25, subInProof_25, stepIdentitySumIdentityGt]; simp only [L2Filtration.natAbsIdentity_2]
theorem distIdentity_37 (z z' : M.F) (q : ℕ) : dist (subInProof_25 z q) (subInProof_25 z' q) ^ 2 = q * dist z z' ^ 2 := by
  rw [distIdentity_40, mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
theorem hpStepEq (z z' : M.F) (q : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    subInProof_25 (geodesicPoint z z' t) q = geodesicPoint (subInProof_25 z q) (subInProof_25 z' q) t := by
  rw [subInProof_25, subInProof_25, subInProof_25, subLeSubIffGt _ _ ht]; congr 1; funext i
  exact lipschitzDistEqEq (L2Filtration.isometryGtNatAbs ((i : ℕ) : ℝ)) z z' ht
theorem SaturatedFiltration.stepHpEq {p p' : K × K} (hp : p ≠ 0) (hp' : p' ≠ 0) : (c.fiber p).rankMeasure = (c.fiber p').rankMeasure := by
  refine L2Filtration.measureExtOfIciEq _ fun a => ?_
  rw [L2Filtration.rankMeasure_Ici_eq_val_step]
  show FiniteMassSubmoduleSystem.rank ((c.step a).fiber p') = FiniteMassSubmoduleSystem.rank ((c.step a).fiber p)
  rw [SaturatedFamily.tendstoNhdsUniqueEq _ hp', SaturatedFamily.tendstoNhdsUniqueEq _ hp]
theorem SaturatedFiltration.valueNonneg_33 : 0 ≤ c.ringHomEqSupport := integral_nonneg fun a => (c.step a).valueNonneg_33
include hg
theorem SaturatedFamily.tendstoGtMatrix_2 (z : M.F) : Tendsto (fun q : ℕ => (conePairing (subInProof_25 z q) (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q)) -
    conePairing (subInProof_25 (0 : M.F) q) (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q))) / q) atTop (𝓝 (𝔟.isIntegralToSubring g z)) := 𝔟.tendstoGtMatrix_3 hg z
theorem SaturatedFiltration.tendstoGtMatrix_2 (z : M.F) : Tendsto (fun q : ℕ => (conePairing (subInProof_25 z q) (c.supportMemIdeal g hg q) -
    conePairing (subInProof_25 (0 : M.F) q) (c.supportMemIdeal g hg q)) / q) atTop (𝓝 (c.isIntegralToSubring g z)) :=
  (c.tendstoGtStep_8 hg z).congr fun q => by rw [integral_div, ← (c.integrableEqStep_2 hg z q).2]
theorem SaturatedFamily.natAbsInlBoundEq {z : M.F} {R : ℕ} (hz : IsIntegerStepWithin z R) : 𝔟.isIntegralToSubring g z = 𝔟.matrixLimUnder g z R := 𝔟.stepIdentityIntervalIntegralEq hg hz
theorem SaturatedFiltration.natAbsInlBoundEq {z : M.F} {R : ℕ} (hz : IsIntegerStepWithin z R) : c.isIntegralToSubring g z = c.matrixLimUnder g z R := by
  unfold SaturatedFiltration.isIntegralToSubring SaturatedFiltration.matrixLimUnder; congr 1; funext a; rw [(c.step a).stepIdentityIntervalIntegralEq hg hz]
theorem SaturatedFamily.natAbsIdentity_8 (z : M.F) :
    𝔟.isIntegralToSubring g z = ∫ θ in (0 : ℝ)..1, 𝔟.isIntegralToSubring g ((z.shift θ).discretize 1 0 one_pos) := 𝔟.integralIdentity_12 hg z
theorem SaturatedFamily.isConstructibleMemAsIdeal : 𝔟.isIntegralToSubring g 0 = 0 := 𝔟.valueEqZero_313 hg
theorem SaturatedFamily.natAbsEqAdd_2 (z : M.F) (a : ℝ) : 𝔟.isIntegralToSubring g (z.shift a) = 𝔟.isIntegralToSubring g z + a * 𝔟.rank :=
  𝔟.addIdentity_260 hg hg (m := a * 𝔟.rank) fun q => by rw [𝔟.matrixIdentity_352 hg]
theorem SaturatedFamily.constEqMatrix_2 (S : M.Sub Unit) (z : M.F) : (SaturatedFamily.const S).isIntegralToSubring g z = conePairing (L2Filtration.ofLatticeElement S) z := by
  simpa [SaturatedFamily.valueEqZero_313 _ hg] using SaturatedFamily.addIdentity_260 (SaturatedFamily.const S) (𝔠 := SaturatedFamily.const S) hg hg (z := 0) (z' := z)
    (m := conePairing (L2Filtration.ofLatticeElement S) z) fun q => by rw [SaturatedFamily.constEqMatrix_3 hg, SaturatedFamily.matrixEqZero_32, zero_add]
theorem SaturatedFamily.stepLeOfTendstoOfTendstoLe {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.isIntegralToSubring g z ≤ 𝔟.isIntegralToSubring g z' := 𝔟.leOfTendstoOfTendstoDivLeDivOfLe hg h
theorem SaturatedFamily.subBound_11 (hConstBound : limInProof_3 ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) :
    𝔟.isIntegralToSubring g z - limInProof_3.isIntegralToSubring g z ≤ 𝔟.isIntegralToSubring g z' - limInProof_3.isIntegralToSubring g z' := by
  have t := fun (𝔞 : SaturatedFamily M) (y : M.F) => 𝔞.tendstoGtMatrix_3 hg y
  refine le_of_tendsto_of_tendsto' ((t 𝔟 z).sub (t limInProof_3 z)) ((t 𝔟 z').sub (t limInProof_3 z')) fun q => ?_
  rw [← sub_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [SaturatedFamily.matrixBound_94 𝔟 limInProof_3 (g := g) hConstBound h q]) q.cast_nonneg
theorem SaturatedFamily.addIdentityHgEq {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K} (h : g' 0 = a • g 0) (z : M.F) :
    𝔟.isIntegralToSubring g' z = 𝔟.isIntegralToSubring g z := by
  simpa using 𝔟.addIdentity_260 hg hg' (m := 0) fun q => by simp [𝔟.matrixIdentity_298 hg hg' h z q]
theorem SaturatedFamily.matrixIdentity_154 {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.isIntegralToSubring g z = conePairing (L2Filtration.ofLatticeElement (𝔟.fiber (onePointMatrix g))) z := by
  have hp : onePointMatrix g ≠ 0 := fun h => hg (by
    simp only [onePointMatrix, Prod.mk_eq_zero, neg_eq_zero] at h; rw [Matrix.det_fin_two, h.1, h.2]; ring)
  obtain ⟨y, rfl⟩ : ∃ y : M.F, z = y.shift a :=
    ⟨z.shift (-a), by rw [L2Filtration.natAbsIdentity, neg_add_cancel, L2Filtration.natAbsEqX]⟩
  simp only [L2Filtration.natAbsEqStep, sub_self] at h₀ h₁
  rw [SaturatedFamily.natAbsEqAdd_2 hg 𝔟, 𝔟.matrixIdentity_317 hg (fun b hb => top_unique (h₀.symm.le.trans (y.anti hb)))
    (fun b hb => by simpa using h₁ (b + a) (by linarith)), L2Filtration.matrixIdentity_26, L2Filtration.matrixIdentityEq]
  show _ = _ + a * FiniteMassSubmoduleSystem.rank (𝔟.fiber (onePointMatrix g)); rw [SaturatedFamily.tendstoNhdsUniqueEq _ hp]
set_option linter.unusedSectionVars false in
theorem SaturatedFamily.algebraMapIdentity_34 (γ : GL (Fin 2) K) (z : M.F) : (𝔟.algebraMapInProof_7 γ).isIntegralToSubring (g * γ) z = 𝔟.isIntegralToSubring g z := by
  simp only [SaturatedFamily.isIntegralToSubring, SaturatedFamily.algebraMapIdentity_41]
theorem SaturatedFamily.monotoneZeroLeOneEq {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (z : M.F) :
    (𝔟.hom φ).isIntegralToSubring g (FiniteMassSubmoduleSystem.mapFiltration φ hφ z) = 𝔟.isIntegralToSubring g z := by
  simpa using 𝔟.addIdentity_260 (𝔠 := 𝔟.hom φ) hg hg (m := 0) fun q => by simp [𝔟.appMatrix_3 φ hφ z q]
omit hg in
theorem SaturatedFamily.pullEqMul (Λ : Frobenius K) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).isIntegralToSubring (toZeroMatrix s) ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.isIntegralToSubring (toZeroMatrix (Λ.up 1 s)) z := by
  have hd : ∀ t : OnePoint K, (toZeroMatrix t).det ≠ 0 := fun t => by rw [matrixEqOne_2]; exact one_ne_zero
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  refine tendsto_nhds_unique (((𝔟.pull Λ).tendstoGtMatrix_3 (hd s) ((Λ.q : ℝ≥0) • z)).comp
    (tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m Λ.q_pos) tendsto_id))
    (((𝔟.tendstoGtMatrix_3 (hd (Λ.up 1 s)) z).const_mul (Λ.q : ℝ)).congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with m hm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  simp only [Function.comp_def, SaturatedFamily.pullEqMatrix]
  push_cast
  field_simp
end PadicValIntPureTheory
end BinaryForms
end ArithmeticProofFramework
