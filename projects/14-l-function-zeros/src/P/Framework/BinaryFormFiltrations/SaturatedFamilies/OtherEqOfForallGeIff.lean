module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedHull
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.FreeAlgebraLePow2
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction
namespace BinaryForms
namespace SubSatTheory
open SubmoduleSystem SubmoduleSystem.Sub
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k k' : ℕ}

def lab (D : Data M k) (v : Fin k) (j : ℕ) : M.Sub Unit := (D.z v).step (D.R v - j)

theorem monotoneLab (D : Data M k) (v : Fin k) : Monotone (lab D v) := fun _ _ hij =>
  (D.z v).anti (by gcongr)

theorem arithmeticActionIff_2 {D : Data M k} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (D.sections e).1 ↔ ∀ v, x ∈ (freeAlgebraLePow (D.g v) (lab D v) e).1 :=
  FiniteMassSubmoduleSystem.iffIInfLeOfFinite (S := fun v => freeAlgebraLePow (D.g v) (lab D v) e)

def dataInProof_4 (D : Data M k) (R : Fin k → ℕ) (h : ∀ v, IsIntegerStepWithin (D.z v) (R v)) :
    Data M k := { D with R := R, int := h }

theorem dIdentity_8 {D D' : Data M k} (hg : D'.g = D.g) (hz : D'.z = D.z) (hR : D'.R = D.R) :
    D' = D := by
  cases D; cases D'; subst hg hz hR; rfl

private theorem topLeIffAnti {N : FiniteMassSubmoduleSystem.{0} K} {z : N.F} {R R' : ℕ} (h : IsIntegerStepWithin z R) (hR : R ≤ R') :
    IsIntegerStepWithin z R' := by
  exact ⟨h.1, top_unique (h.2.1 ▸ z.anti (by gcongr)), le_bot_iff.1 (h.2.2 ▸ z.anti (by gcongr))⟩

theorem existsMaxInt {N : FiniteMassSubmoduleSystem.{0} K} (D : Data M k) (D' : Data N k) :
    ∃ R : Fin k → ℕ, (∀ v, IsIntegerStepWithin (D.z v) (R v)) ∧ ∀ v, IsIntegerStepWithin (D'.z v) (R v) :=
  ⟨fun v => max (D.R v) (D'.R v), fun v => topLeIffAnti (D.int v) (le_max_left _ _),
    fun v => topLeIffAnti (D'.int v) (le_max_right _ _)⟩

theorem addIdentity_442 {D D' : Data M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k} (hvImpl : D'.R v = D.R v + 1)
    (hw : ∀ w ≠ v, D'.R w = D.R w) (e : ℕ) :
    D'.sections (e + 1) = (D.sections e).map (linearMulMatrix (D.g v 0 0) (D.g v 0 1) e) := by
  have hlab : ∀ w ≠ v, lab D' w = lab D w := fun w hw' =>
    funext fun j => by simp only [lab, hz, hw w hw']
  have hv0Impl : lab D' v 0 = ⊥ := by simpa [lab, hz, hvImpl] using (D.int v).2.2
  have hvs : ∀ j, lab D' v (j + 1) = lab D v j := fun j => by simp [lab, hz, hvImpl]
  have hsecImpl := fun w (hw' : w ≠ v) => comapSubmoduleIdentity_41 (D.det w) (D.pairwise_point_ne hw') (monotoneLab D w) e
  have hsvImpl := addIdentity_199 (g := D.g v) hv0Impl hvs e
  ext x
  rw [arithmeticActionIff_2, specIffTop]
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := specIffTop.1 (hsvImpl ▸ hg ▸ hx v)
    refine ⟨y, arithmeticActionIff_2.2 fun w => ?_, rfl⟩
    by_cases hw' : w = v
    · exact hw' ▸ hy
    · rw [← hsecImpl w hw', submoduleSystemIffArithmeticAction]; simpa only [hg, hlab w hw'] using hx w
  · rintro ⟨y, hy, rfl⟩ w
    rw [hg]
    by_cases hw' : w = v
    · subst hw'; rw [hsvImpl]; exact ⟨y, arithmeticActionIff_2.1 hy w, rfl⟩
    · rw [hlab w hw', ← submoduleSystemIffArithmeticAction, hsecImpl w hw']; exact arithmeticActionIff_2.1 hy w

variable [Infinite K]

theorem iffLeRfl {D : Data M k} {e : ℕ} {𝔟 : SaturatedFamily M} : D.saturatedHull e ≤ 𝔟 ↔ D.sections e ≤ 𝔟.b e :=
  ⟨fun h => (D.leRflMonotoneLe le_rfl).trans (SaturatedFamily.iffIffConst.1 h e), D.isSaturatedBound⟩

theorem eqOfForallGeIffEq {D : Data M k} {D' : Data M k'} {e : ℕ} (h : D'.sections e = D.sections e) :
    D'.saturatedHull e = D.saturatedHull e :=
  le_antisymm (iffLeRfl.2 (h ▸ iffLeRfl.1 le_rfl))
    (iffLeRfl.2 (h ▸ iffLeRfl.1 le_rfl))

private theorem stepIdentity_63 {D D' : Data M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k}
    (hvImpl : D'.R v = D.R v + 1) (hw : ∀ w ≠ v, D'.R w = D.R w) (hR : D'.sumR = D.sumR + 1) (a : ℝ) :
    D'.saturatedFiltration.step a = D.saturatedFiltration.step a := by
  show D'.saturatedHull (D'.sectionCoeffCountAt a) = D.saturatedHull (D.sectionCoeffCountAt a)
  have key : D'.sectionCoeffCountAt a = D.sectionCoeffCountAt a + 1 ∨ (D'.sectionCoeffCountAt a = 0 ∧ D.sectionCoeffCountAt a = 0) := by
    simp only [Data.sectionCoeffCountAt, hR]; push_cast; omega
  rcases key with hi | ⟨h0, h0Impl⟩
  · rw [hi]
    have hl : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h0 => D.det v (by simp_all [Matrix.det_fin_two])
    have hG := addIdentity_442 hg hz hvImpl hw (D.sectionCoeffCountAt a)
    refine le_antisymm (iffLeRfl.2 ?_) (iffLeRfl.2 ?_)
    · rw [hG, comapSubmoduleIff, (D.saturatedHull _).sat _ _ _ hl]; exact iffLeRfl.1 le_rfl
    · rw [← (D'.saturatedHull _).sat _ _ _ hl, ← comapSubmoduleIff, ← hG]; exact iffLeRfl.1 le_rfl
  · rw [h0, h0Impl]
    exact SaturatedFamily.ext (funext fun e' => (D'.botIdentity_3 e').trans (D.botIdentity_3 e').symm)

private theorem stepIdentity_73 (a : ℝ) {D D' : Data M k} (hg : D'.g = D.g) (hz : D'.z = D.z)
    (hle : D.R ≤ D'.R) : D'.saturatedFiltration.step a = D.saturatedFiltration.step a := by
  obtain ⟨n, hCardLeR⟩ : ∃ n, D'.sumR = D.sumR + n := Nat.exists_eq_add_of_le (Fintype.sum_mono hle)
  induction n generalizing D with
  | zero =>
    rw [dIdentity_8 hg hz (hle.eq_or_lt.resolve_right fun h =>
      (Fintype.sum_strictMono h).ne hCardLeR.symm).symm]
  | succ n ih =>
    obtain ⟨-, v, hvImpl⟩ := Pi.lt_def.1 <| lt_of_le_of_ne hle fun h => by
      simp only [Data.sumR, h] at hCardLeR; omega
    let D₁ := dataInProof_4 D (D.R + Pi.single v 1) fun w => topLeIffAnti (D.int w) (Nat.le_add_right _ _)
    have e1 : D₁.sumR = D.sumR + 1 := by simp [D₁, dataInProof_4, Data.sumR, Finset.sum_add_distrib]
    have hle₁ : D₁.R ≤ D'.R := fun w => by
      have := hle w
      by_cases h : w = v <;> simp [D₁, dataInProof_4, h] <;> omega
    rw [ih (D := D₁) hg hz hle₁ (by omega)]
    exact stepIdentity_63 (D := D) (D' := D₁) (v := v) rfl rfl (by simp [D₁, dataInProof_4])
      (fun w hw => by simp [D₁, dataInProof_4, hw]) e1 a

theorem dataEqStep (D : Data M k) (R : Fin k → ℕ) (h : ∀ v, IsIntegerStepWithin (D.z v) (R v)) (a : ℝ) :
    (dataInProof_4 D R h).saturatedFiltration.step a = D.saturatedFiltration.step a := by
  let E := dataInProof_4 D (fun v => max (D.R v) (R v)) fun v => topLeIffAnti (D.int v) (le_max_left _ _)
  rw [← stepIdentity_73 a (D := dataInProof_4 D R h) (D' := E) rfl rfl fun v => le_max_right _ _,
    stepIdentity_73 a (D := D) (D' := E) rfl rfl fun v => le_max_left _ _]

theorem dataIdentity_2 (D : Data M k) (R : Fin k → ℕ) (h : ∀ v, IsIntegerStepWithin (D.z v) (R v)) (p : K × K) :
    (dataInProof_4 D R h).saturatedFiltration.fiber p = D.saturatedFiltration.fiber p := by
  unfold Data.saturatedFiltration; congr 2; exact funext (dataEqStep D R h)

end SubSatTheory
end BinaryForms
end ArithmeticProofFramework
