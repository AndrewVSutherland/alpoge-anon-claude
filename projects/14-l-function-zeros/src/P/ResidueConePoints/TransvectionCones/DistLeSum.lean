module

public import P.ResidueConePoints.TransvectionCones.FinRangeReverse
public import P.ResidueConePoints.TransvectionCones.ConeIdentity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.LtDefZModTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.GaloisConjugateShifts

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}

theorem distLeSum_9 (S : PrimePowerFiltrationSystem D) {n r : ℕ} {ι Θ : Type} [Fintype ι] [DecidableEq ι] [Fintype Θ]
    (rk : ι → Fin (r + 1)) {A : ι → ℕ → ℝ → ℝ≥0} (hA : ∀ x, ZeroFreeHalfPlane.MeasurableCondition n (A x)) {ϱ : ℝ≥0}
    (hLamBound_3 : ∀ x, ∀ μ ∈ windowRange p, A x 0 μ ≤ ϱ) (B : Fin (r + 1) → FamElimInrDepNilData) {Γ Γ' : Fin (r + 1) → Type}
    [∀ l, Fintype (Γ l)] [∀ l, Fintype (Γ' l)] (G : ∀ l, MixedSampleSpace → Γ l) (hG : ∀ l, (B l).Is (G l))
    (G' : ∀ l, MixedSampleSpace → Γ' l) (η₁ η₂ : Fin (r + 1) → ℝ) (h₁ : ∀ l, dist (entropyFiltration W (G l)) (entropyFiltration W (G' l)) ≤ η₁ l)
    {V : MixedSampleSpace → Θ} {E : MixedSampleSpace → ι → ZMod (p ^ n)} (hEV : IsUniformLocal (pairVariables E V))
    (hlowImpl : ∀ l, IsDeterminedBy (fun ω (x : {x : ι // rk x < l}) => E ω x) (G' l))
    (hU : ∀ l, IsUniformLocal (pairVariables (fun ω (x : {x : ι // l ≤ rk x}) => E ω x) (G' l)))
    (u : ι → (ZMod (p ^ n))ˣ) (φ : ι → Θ → (ι → ZMod (p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ x t (X X' : ι → ZMod (p ^ n)), (∀ x', rk x' < rk x → X x' = X' x') → φ x t X = φ x t X')
    (hV : ∀ l x, rk x ≤ l → IsDeterminedBy (fun ω => φ x (V ω) (E ω)) (G' l))
    (hyBImpl : ∀ l, ∃ y₀ : W.M.F, (B l).subringInProof_3 y₀ ∧
      dist (ZeroFreeHalfPlane.Cone.lNeCard S n (fun x : {x : ι // rk x < l} => A x)
        fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)) y₀ ≤ η₂ l)
    (algebraMapInProof_155 : ∀ l, ∃ z₀ : W.M.F, (B l).subalgebraMvPolynomial W z₀ ∧
      dist (ZeroFreeHalfPlane.Cone.lNeCard S n (fun x : {x : ι // l ≤ rk x} => A x) fun ω x => E ω x) z₀ ≤ η₂ l) :
    dist (finRangeReverse W B ϱ (ZeroFreeHalfPlane.Cone.lNeCard S n A fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)))
      (ZeroFreeHalfPlane.Cone.lNeCard S n A E) ≤ ∑ l, (2 * ϱ * η₁ l + 4 * η₂ l) := by
  classical
  have hDistGtToNNReal : ∀ (l : Fin (r + 1)) (a b : W.M.F),
      dist (toExtLeMatrix W (B l) ϱ a) (toExtLeMatrix W (B l) ϱ b) ≤ dist a b := by
    intro l a b
    unfold toExtLeMatrix
    have h1 := distBound (a ⊞₂ ϱ • (B l).top W) (ϱ • (B l).existsCharZeroIsAlgClosed W) (b ⊞₂ ϱ • (B l).top W) (ϱ • (B l).existsCharZeroIsAlgClosed W)
    have h2 := distBound a (ϱ • (B l).top W) b (ϱ • (B l).top W)
    simp only [dist_self, add_zero] at h1 h2
    exact h1.trans h2
  set M : ℕ → MixedSampleSpace → ι → ZMod (p ^ n) := fun k ω x =>
    if (rk x : ℕ) < k then (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω) else E ω x with hM
  have boundedDegree_139 : ∀ k, IsUniformLocal (M k) := by
    intro k
    have h := FinRangeSuccLastFoldlMapTheory.shiftGt rk hEV (fun x => if (rk x : ℕ) < k then u x else 1)
      (fun x t X => if (rk x : ℕ) < k then φ x t X else 0) (fun x t X X' h => by
        split_ifs
        · exact hφ x t X X' h
        · rfl)
    convert h using 1
    funext ω x
    simp only [hM]
    split_ifs <;> simp
  have hValuationEqOne : IsUniformLocal fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω) :=
    FinRangeSuccLastFoldlMapTheory.shiftGt rk hEV u φ hφ
  set Z : ℕ → W.M.F := fun k => ZeroFreeHalfPlane.Cone.lNeCard S n A (M k) with hZImpl
  have hstepImpl : ∀ l : Fin (r + 1), dist (toExtLeMatrix W (B l) ϱ (Z ((l : ℕ) + 1))) (Z l) ≤ 2 * ϱ * η₁ l + 4 * η₂ l := by
    intro l
    have hPQ : ∀ x, l ≤ rk x ↔ ¬ rk x < l := fun x => not_lt.symm
    have sp := fun k => FinRangeSuccLastFoldlMapTheory.coneIdentity_28 S (fun x => rk x < l) (fun x => l ≤ rk x) hPQ hA (boundedDegree_139 k)
    have hCone_14 : ∀ k, (l : ℕ) ≤ k → (fun ω (x : {x // rk x < l}) => M k ω x) =
        fun ω (x : {x // rk x < l}) => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω) := by
      intro k hk
      funext ω x
      have : ((rk x : Fin (r + 1)) : ℕ) < k := lt_of_lt_of_le (Fin.lt_def.1 x.2) hk
      simp only [hM, if_pos this]
    have hCone_9 : (fun ω (x : {x // l ≤ rk x}) => M l ω x) = fun ω (x : {x // l ≤ rk x}) => E ω x := by
      funext ω x
      have : ¬ ((rk x : Fin (r + 1)) : ℕ) < l := not_lt.2 (Fin.le_def.1 x.2)
      simp only [hM, if_neg this]
    let f : ι → Γ' l → ZMod (p ^ n) := fun x g =>
      if h : ∃ ω, G' l ω = g then φ x (V h.choose) (E h.choose) else 0
    have hf : ∀ x, rk x ≤ l → ∀ ω, f x (G' l ω) = φ x (V ω) (E ω) := by
      intro x hx ω
      have h : ∃ ω', G' l ω' = G' l ω := ⟨ω, rfl⟩
      simp only [f, dif_pos h]
      exact hV l x hx _ _ h.choose_spec
    have hAddIdentity_368 : (fun ω (x : {x // l ≤ rk x}) => M ((l : ℕ) + 1) ω x) =
        fun ω (x : {x // l ≤ rk x}) => ((if rk x = l then u x else 1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * E ω x +
          (if rk x = l then f x (G' l ω) else 0) := by
      funext ω x
      by_cases hx : rk x = l
      · have : ((rk x : Fin (r + 1)) : ℕ) < l + 1 := by rw [hx]; exact Nat.lt_succ_self _
        simp only [hM, if_pos this, if_pos hx, hf x hx.le ω]
      · have : ¬ ((rk x : Fin (r + 1)) : ℕ) < l + 1 := by
          intro h
          exact hx (Fin.ext (le_antisymm (Nat.lt_succ_iff.1 h) (Fin.le_def.1 x.2)))
        simp only [hM, if_neg this, if_neg hx, Units.val_one, one_mul, add_zero]
    have hSubmoduleMatrixEqFix : IsFixedByStabilizer (G' l) (ZeroFreeHalfPlane.Cone.lNeCard S n (fun x : {x // rk x < l} => A x)
        fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)) := by
      refine IsFixedByStabilizer.mono (ZeroFreeHalfPlane.Cone.submoduleMatrix_15 S (fun x => hA x)
        (FinRangeSuccLastFoldlMapTheory.posGt (fun x => rk x < l) hValuationEqOne)) ?_
      intro ω ω' h
      funext x
      have h1 := congrFun (hlowImpl l ω ω' h) x
      have h2 := hV l x (le_of_lt x.2) ω ω' h
      simp only at h1 h2 ⊢
      rw [h1, h2]
    have key := distLeAdd_35 S (σ := {x // l ≤ rk x}) (fun x => hA x) (fun x => hLamBound_3 x) (hG l) (h₁ l)
      (F := fun ω x => E ω x) (hU l) (η₃ := 0) ⟨_, hSubmoduleMatrixEqFix, by rw [dist_self]⟩ (hyBImpl l) (algebraMapInProof_155 l)
      (fun x => if rk x = l then u x else 1) (fun x g => if rk x = l then f x g else 0)
    have e1 : Z ((l : ℕ) + 1) = ZeroFreeHalfPlane.Cone.lNeCard S n (fun x : {x // rk x < l} => A x)
        (fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)) ⊞₂
        ZeroFreeHalfPlane.Cone.lNeCard S n (fun x : {x // l ≤ rk x} => A x) (fun ω x =>
          ((if rk x = l then u x else 1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * E ω x +
            (if rk x = l then f x (G' l ω) else 0)) := by
      simp only [hZImpl]
      rw [sp, hCone_14 _ (Nat.le_succ _), hAddIdentity_368]
    have e0 : Z l = ZeroFreeHalfPlane.Cone.lNeCard S n (fun x : {x // rk x < l} => A x)
        (fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω)) ⊞₂
        ZeroFreeHalfPlane.Cone.lNeCard S n (fun x : {x // l ≤ rk x} => A x) (fun ω x => E ω x) := by
      simp only [hZImpl]
      rw [sp, hCone_14 _ le_rfl, hCone_9]
    rw [e1, e0]
    refine key.trans (le_of_eq ?_)
    ring
  have key := FinRangeSuccLastFoldlMapTheory.distBound_125 (r + 1) (fun l => toExtLeMatrix W (B l) ϱ) hDistGtToNNReal Z
    (fun l => 2 * ϱ * η₁ l + 4 * η₂ l) hstepImpl (Z (r + 1))
  have hInrEqElim : Z (r + 1) = ZeroFreeHalfPlane.Cone.lNeCard S n A fun ω x =>
      (u x : ZMod (p ^ n)) * E ω x + φ x (V ω) (E ω) := by
    simp only [hZImpl, hM]
    congr 1
    funext ω x
    rw [if_pos (rk x).isLt]
  have hZ0 : Z 0 = ZeroFreeHalfPlane.Cone.lNeCard S n A E := by
    simp only [hZImpl, hM, Nat.not_lt_zero, if_false]
  rw [dist_self, zero_add, hInrEqElim, hZ0] at key
  exact key

end ArtinLSeries.GaloisConjugateShifts.LtDefZModTheory
