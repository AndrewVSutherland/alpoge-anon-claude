module

public import P.RationalPointApproximation.FamilyOperations.PointsHy
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.RationalPointApproximation.FamilyOperations.DistLeAdd2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

namespace FamilyOperations

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {k : ℕ}

namespace ZsBijectiveTheory

theorem actGt_7 {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d) :
    SubmoduleCondition_3 fun p : Γ × Δ => act p.1 p.2 := by
  classical
  intro c
  have e : {p : Γ × Δ // act p.1 p.2 = c} ≃ Δ :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨(((hb d).2 c).choose, d), ((hb d).2 c).choose_spec⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, h⟩
        have : ((hb d).2 c).choose = a := (hb d).1 (((hb d).2 c).choose_spec.trans h.symm)
        simp [this]
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

theorem actGt_6 {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d) {A : MixedSampleSpace → Γ}
    {X : MixedSampleSpace → Δ} (modInProof : IsUniformLocal fun o => (A o, X o)) : IsUniformLocal fun o => (act (A o) (X o), X o) := by
  have hbij : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    refine ⟨fun p p' hpp => ?_, fun q => ?_⟩
    · simp only [Prod.mk.injEq] at hpp
      obtain ⟨h1, h2⟩ := hpp
      obtain ⟨a, d⟩ := p
      obtain ⟨a', d'⟩ := p'
      simp only at h1 h2
      subst h2
      rw [(hb d).1 h1]
    · obtain ⟨a, ha⟩ := (hb q.2).2 q.1
      exact ⟨(a, q.2), by simp [ha]⟩
  exact comapGt (uniqueApplySymmApply (Equiv.ofBijective _ hbij)) _ modInProof

end ZsBijectiveTheory

theorem actInProof_7 {act : Γ → Δ → Γ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ}
    (hptImpl : GcdCondition ν pt) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} {ξ : Fin k → FamImpl w Γ} {y : Fin k → FamImpl w Δ}
    {δ o : ℝ} (h : ∀ v, Le act (ξ v) (y v) δ) (hξ : ∀ v, CoeffCondition_3 (ξ v) (R / t) o) (hy : ∀ v, CoeffCondition_3 (y v) (R' / t) o) :
    Le act (aevalEqAlgebraMap hν pt t R ξ) (aevalEqAlgebraMap hν pt t R' y) (δ + 20 * o + 100 / t) := by
  classical
  refine ⟨(h ⟨0, hk⟩).1, ?_⟩
  intro A X modInProof
  have hb := (h ⟨0, hk⟩).1
  have hfaImpl := ZsBijectiveTheory.actGt_7 hb
  have hIndepIdentity_94 := ZsBijectiveTheory.actGt_6 hb modInProof
  have hA : IsUniformLocal A := comapGt toFunInvFunMap_2 _ modInProof
  have ho : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := hξ ⟨0, hk⟩ A hA
    exact dist_nonneg.trans hu
  set logDetEqMax : Fin k → FamImpl w (Γ × Δ) := fun v =>
    add (comapSubmodule Prod.fst toFunInvFunMap_2 (ξ v)) (comapSubmodule Prod.snd toFunInvFunMap (y v)) with hzs
  set zs' : Fin k → FamImpl w (Γ × Δ) := fun v =>
    add (comapSubmodule (fun p : Γ × Δ => act p.1 p.2) hfaImpl (ξ v)) (comapSubmodule Prod.snd toFunInvFunMap (y v)) with comapSubmoduleAct
  have hN : ∀ v, CondSuccCondition (logDetEqMax v) (zs' v) δ := fun v W hW => (h v).2 _ _ hW
  have hC := CondSuccCondition.aevalEqAlgebraMap hν hptImpl hk ht (R + R') hN (pairVariables A X) modInProof
  have heq : (aevalEqAlgebraMap hν pt t (R + R') zs').Y (pairVariables A X) =
      (aevalEqAlgebraMap hν pt t (R + R') logDetEqMax).Y (pairVariables (fun o => act (A o) (X o)) X) := rfl
  have h1 := SqrtOneDistLeMulTheory_2.distLeAdd_38 hν hptImpl hk ht hξ hy (B := A) (X := X) modInProof
  have h2 := SqrtOneDistLeMulTheory_2.distLeAdd_38 hν hptImpl hk ht hξ hy (B := fun o => act (A o) (X o)) (X := X) hIndepIdentity_94
  rw [heq] at hC
  have ht0Impl : (0 : ℝ) ≤ 1 / (t : ℝ) := by positivity
  calc _ ≤ dist ((aevalEqAlgebraMap hν pt t R ξ).Y A ⊞₂ (aevalEqAlgebraMap hν pt t R' y).Y X)
          ((aevalEqAlgebraMap hν pt t (R + R') logDetEqMax).Y (pairVariables A X)) +
        dist ((aevalEqAlgebraMap hν pt t (R + R') logDetEqMax).Y (pairVariables A X))
          ((aevalEqAlgebraMap hν pt t (R + R') logDetEqMax).Y (pairVariables (fun o => act (A o) (X o)) X)) +
        dist ((aevalEqAlgebraMap hν pt t (R + R') logDetEqMax).Y (pairVariables (fun o => act (A o) (X o)) X))
          ((aevalEqAlgebraMap hν pt t R ξ).Y (fun o => act (A o) (X o)) ⊞₂ (aevalEqAlgebraMap hν pt t R' y).Y X) :=
        dist_triangle4 _ _ _ _
    _ ≤ (4 * o + 44 / t) + (δ + 2 / t) + (4 * o + 44 / t) := by
        rw [dist_comm] at h2
        gcongr
    _ ≤ δ + 20 * o + 100 / t := by
        have e1 : (44 : ℝ) / t = 44 * (1 / t) := by ring
        have e2 : (2 : ℝ) / t = 2 * (1 / t) := by ring
        have e3Impl : (100 : ℝ) / t = 100 * (1 / t) := by ring
        rw [e1, e2, e3Impl]
        nlinarith

end FamilyOperations

end ArtinLSeries
