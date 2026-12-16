module
public import P.VarietiesOverNumberFields.RegularFunctions.ValueIdentity

@[expose] public section
namespace Arithmetic.CompleteVarieties.ArithmeticCondition_33
open Variety Arithmetic.V.SchemeSetting

theorem oneLeBound_2 (hL : NumberFieldPlaceCondition) (hB : NumberFieldAdjoinCondition) {k : Type} [Field k] [NumberField k]
    {V : Variety k} {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht : IdealMvPolynomialAevalEqZeroLinear U t) {n : ℕ}
    (g c : Fin n → V.K) (hg : ∀ a, ∀ y ∈ U.1, RegAt y (g a)) (hc : ∀ a, ∀ y ∈ U.1, RegAt y (c a))
    (hgcImpl : ∑ a, c a * g a = 1) (N : ℕ+) :
    ∃ M : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (w : Place F), P.pt ∈ U.1 →
      (∀ j, w.norm (P.value (t j)) ≤ w.bound N) → ∃ a, 1 ≤ w.bound M * w.norm (P.value (g a)) := by
  classical
  have hreg : ∀ y ∈ U.1, ∀ j, RegAt y (t j) := fun y hy j =>
    (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) y hy
  choose N' hN' using fun a => hB k V (Fin s) t (c a) ((ht (c a)).1 (hc a)) N
  refine ⟨2 ^ n * ∏ a, N' a, ?_⟩
  intro F _ _ _ P w hP hbdImpl
  have hcg : ∀ a, RegAt P.pt (c a * g a) := fun a => (localRingImpl P.pt).mul_mem (hc a _ hP) (hg a _ hP)
  have hsum : ∑ a, P.value (c a) * P.value (g a) = 1 := by
    have h1 : P.value (∑ a, c a * g a) = 1 := by
      rw [hgcImpl, ← map_one (algebraMap k V.K), P.schemeIdentity, map_one]
    rw [valueIdentity_4 P _ hcg] at h1
    simpa only [P.mulDistinct (hc _ _ hP) (hg _ _ hP)] using h1
  obtain ⟨a, ha⟩ := oneLeBound_4 hL w _ hsum
  refine ⟨a, ?_⟩
  obtain ⟨hmul, -, -, -, -⟩ := (hL F).1 w (P.value (c a)) (P.value (g a))
  have hg0 : 0 ≤ w.norm (P.value (g a)) := ((hL F).1 w (P.value (g a)) 0).2.2.1
  have h2 : 1 ≤ w.bound (2 ^ n) := ((hL F).2.1 w (2 ^ n) 1).1
  have hc' : w.norm (P.value (c a)) ≤ w.bound (∏ b, N' b) :=
    ((hN' a F P w (hreg _ hP) hbdImpl).2).trans (boundBound_3 hL w N' a)
  rw [((hL F).2.1 w (2 ^ n) (∏ b, N' b)).2.1, mul_assoc]
  rw [hmul] at ha
  calc 1 ≤ w.bound (2 ^ n) * (w.norm (P.value (c a)) * w.norm (P.value (g a))) := ha
    _ ≤ w.bound (2 ^ n) * (w.bound (∏ b, N' b) * w.norm (P.value (g a))) := by
      gcongr

end Arithmetic.CompleteVarieties.ArithmeticCondition_33
