module
public import P.Framework.GaussianModels.StepRankIntegrals.IntegralCongrAeOfForallEq

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace ArithmeticProofFramework.SubmoduleZModCondition_7
universe u

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {A : Type}

private theorem submoduleSystemEqElim (Z : A → Prop) (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    ∃ (v' : Matrix ρ κ ℤ) (a' : κ → Option ({a // ¬Z a} × ℝ)), ∀ (P : FiniteMassSubmoduleSystem.{u} ℚ) (y : A → P.F),
      (∀ a, Z a → y a = 0) → SubmoduleSystem.Sub.isUnitGtElim v (fun k => (a k).elim ⊤ (subInProof_78 y)) =
        columnSpan v' fun k => (a' k).elim ⊤ (subInProof_78 fun a => y a.1) := by
  classical
  obtain ⟨w, hw⟩ := subEqSubmoduleSystem_3.{u} v
  let a' : κ → Option ({a // ¬Z a} × ℝ) := fun k =>
    (a k).bind fun p => if h : Z p.1 then none else some (⟨p.1, h⟩, p.2)
  refine ⟨Matrix.of fun j k => if (a k).elim False fun p => Z p.1 ∧ 0 < p.2 then 0 else w j k,
    a', fun P y hy => ?_⟩
  rw [hw, submoduleSystemIdentity_5]
  unfold SubmoduleSystem.Sub.isUnitGtElim
  refine Finset.sup_congr rfl fun k _ => ?_
  rcases hk : a k with _ | ⟨b, t⟩
  · simp [a', hk, intMatrixCast]
  rcases le_or_gt t 0 with ht | ht <;> by_cases hb : Z b <;>
    simp [a', hk, hb, ht, not_lt.2, not_le.2, subInProof_78, hy b, L2Filtration.stepEqBot, SubmoduleSystem.Sub.columnImage, intMatrixCast,
      show Matrix.of (fun (_ : ρ) (_ : Unit) => (0 : ℚ)) = 0 from rfl]

theorem tendstoGt_22 {I : Type*} (l : Filter I) (M : I → FiniteMassSubmoduleSystem.{u} ℚ) (hM : ∀ i, (M i).mass = 1)
    (y : ∀ i, A → (M i).F) (N : FiniteMassSubmoduleSystem.{u} ℚ) (hN : N.mass = 1) (z : A → N.F) (Z : A → Prop) {a₀ : A} (h₀ : Z a₀)
    (hy : ∀ i a, Z a → y i a = 0) (hz : ∀ a, Z a → z a = 0) (sumLeMul : ∀ a, ¬Z a → ∀ b, (z a).rankMeasure {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A) (β : κ → ℝ),
      GaussianRealCondition v → Tendsto (fun i => jd v (fun k => y i (a k)) β) l (𝓝 (jd v (fun k => z (a k)) β)))
    (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => FiniteMassSubmoduleSystem.rank (M := M i) (SubmoduleSystem.Sub.isUnitGtElim v fun k => (a k).elim ⊤ (subInProof_78 (y i)))) l
      (𝓝 (FiniteMassSubmoduleSystem.rank (M := N) (SubmoduleSystem.Sub.isUnitGtElim v fun k => (a k).elim ⊤ (subInProof_78 z)))) := by
  obtain ⟨v', a', hs⟩ := submoduleSystemEqElim.{u} Z v a
  let y' : ∀ i, {a // ¬Z a} → (M i).F := fun i b => y i b.1
  let z' : {a // ¬Z a} → N.F := fun b => z b.1
  have key : Tendsto (fun i => FiniteMassSubmoduleSystem.rank (columnSpan v' fun k => (a' k).elim ⊤ (subInProof_78 (y' i)))) l
      (𝓝 (FiniteMassSubmoduleSystem.rank (columnSpan v' fun k => (a' k).elim ⊤ (subInProof_78 z')))) := by
    refine tendstoGtElim l M hM y' N hN z' (fun b => sumLeMul b.1 b.2) ?_ v' a'
    intro ρ' κ' _ _ _ w c β hw
    convert h w (fun k => (c k).elim a₀ Subtype.val) β hw using 3 <;>
      funext k <;> cases c k <;> simp [y', z', hy, hz, h₀]
  rw [hs N z hz]
  exact key.congr fun i => by rw [hs (M i) (y i) (hy i)]

theorem integralCongrAeOfForallGt {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{u} K} {φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ)
    (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) :
    jd v (fun k => FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (y k)) β = jd v y β := by
  have e : ∀ U : κ → M.Sub Unit, columnSpan v (fun k => φ.app Unit (U k)) = φ.app ρ (columnSpan v U) := fun U => by
    simp only [columnSpan, hφ.appIdentity_7, SubmoduleSystem.Hom.appIdentity_6]
  simp only [jd, stepCard, FiniteMassSubmoduleSystem.coneEqApp, e, hφ ρ]

end ArithmeticProofFramework.SubmoduleZModCondition_7
