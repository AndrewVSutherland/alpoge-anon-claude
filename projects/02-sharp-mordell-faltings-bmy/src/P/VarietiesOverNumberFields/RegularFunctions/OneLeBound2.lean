module
public import P.VarietiesOverNumberFields.RegularFunctions.ValueIdentity

@[expose] public section
namespace Arithmetic.CompleteVarieties.ArithmeticCondition_33
open Variety Arithmetic.V.SchemeSetting

private theorem normEqOfFn (hL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (w : Place F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  induction e with
  | zero => rw [pow_zero, pow_zero, normEqOne hL]
  | succ n ih => rw [pow_succ, pow_succ, ((hL F).1 w _ _).1, ih]

theorem oneLeBound_3 (hL : NumberFieldPlaceCondition) (hB : NumberFieldAdjoinCondition) {k : Type} [Field k] [NumberField k]
    {V : Variety k} {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht : IdealMvPolynomialAevalEqZeroLinear U t) {g h : V.K} {e : ℕ}
    (hg : ∀ y ∈ U.1, RegAt y g) (hgh : ∀ y ∈ U.1, RegAt y (g ^ e * h)) (N M : ℕ+) :
    ∃ N' : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (w : Place F), P.pt ∈ U.1 →
      RegAt P.pt h → (∀ j, w.norm (P.value (t j)) ≤ w.bound N) → 1 ≤ w.bound M * w.norm (P.value g) →
        w.norm (P.value h) ≤ w.bound N' := by
  have hAdjoinIdentity_4 : g ^ e * h ∈ Algebra.adjoin k (Set.range t) := (ht _).1 hgh
  obtain ⟨N₁, hN₁⟩ := hB k V (Fin s) t (g ^ e * h) hAdjoinIdentity_4 N
  refine ⟨N₁ * M ^ e, fun F _ _ _ P w hP hh hNormEqLtOfLeOfLt hGLeM => ?_⟩
  have hreg : ∀ j, RegAt P.pt (t j) := fun j =>
    (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt hP
  have hle := (hN₁ F P w hreg hNormEqLtOfLeOfLt).2
  have hgPImpl : RegAt P.pt g := hg _ hP
  rw [P.mulDistinct ((localRingImpl P.pt).pow_mem hgPImpl e) hh, valueIdentity_5 P hgPImpl] at hle
  have hnorm := (hL F).1 w
  have hbound := (hL F).2.1 w
  rw [(hnorm _ _).1, normEqOfFn hL] at hle
  rw [(hbound N₁ (M ^ e)).2.1, boundIdentity hL]
  have hM : 0 ≤ w.bound M := zero_le_one.trans (hbound M 1).1
  have honeImpl : 1 ≤ w.bound M ^ e * w.norm (P.value g) ^ e := by
    rw [← mul_pow]
    exact one_le_pow₀ hGLeM
  calc w.norm (P.value h) ≤ w.bound M ^ e * w.norm (P.value g) ^ e * w.norm (P.value h) :=
        le_mul_of_one_le_left (hnorm _ 0).2.2.1 honeImpl
    _ = w.bound M ^ e * (w.norm (P.value g) ^ e * w.norm (P.value h)) := mul_assoc _ _ _
    _ ≤ w.bound M ^ e * w.bound N₁ := mul_le_mul_of_nonneg_left hle (pow_nonneg hM e)
    _ = w.bound N₁ * w.bound M ^ e := mul_comm _ _

end Arithmetic.CompleteVarieties.ArithmeticCondition_33
