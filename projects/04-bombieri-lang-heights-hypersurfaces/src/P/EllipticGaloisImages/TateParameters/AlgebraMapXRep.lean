module
public import P.EllipticGaloisImages.FrickeFunctions.IsInertiaAt
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma valueNeZero_182 (Λ : PeriodPair) : Λ.ω₂ ≠ 0 := by
  simpa using Λ.indep.ne_zero 1

private lemma periodPairIffLattice {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) {z : ℂ} :
    z ∈ (periodPair_3 τ).lattice ↔ Λ.ω₂ * z ∈ Λ.lattice := by
  have hc := valueNeZero_182 Λ
  simp only [PeriodPair.mem_lattice, periodPair_3, hτ]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨n, m, by field_simp; ring⟩
  · rintro ⟨m, n, h⟩
    refine ⟨n, m, mul_left_cancel₀ hc ?_⟩
    rw [← h]
    field_simp
    ring

private noncomputable def latticePeriodPair_5 {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) :
    Λ.lattice ≃ (periodPair_3 τ).lattice where
  toFun l := ⟨l / Λ.ω₂, (periodPairIffLattice hτ).2 <| by
    rw [mul_div_cancel₀ _ (valueNeZero_182 Λ)]; exact l.2⟩
  invFun l := ⟨Λ.ω₂ * l, (periodPairIffLattice hτ).1 l.2⟩
  left_inv l := Subtype.ext <| mul_div_cancel₀ _ (valueNeZero_182 Λ)
  right_inv l := Subtype.ext <| mul_div_cancel_left₀ _ (valueNeZero_182 Λ)

private lemma periodPairEqPow_2 {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) (n : ℕ) :
    (periodPair_3 τ).G n = Λ.ω₂ ^ n * Λ.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (latticePeriodPair_5 hτ).tsum_eq, ← tsum_mul_left]
  congr with l
  change ((l / Λ.ω₂ : ℂ) ^ n)⁻¹ = Λ.ω₂ ^ n * ((l : ℂ) ^ n)⁻¹
  rw [div_pow, inv_div, div_eq_mul_inv]

private lemma periodPairEqWeierstrassP_3 {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) (z : ℂ) :
    (periodPair_3 τ).weierstrassP z = Λ.ω₂ ^ 2 * Λ.weierstrassP (Λ.ω₂ * z) := by
  have hc := valueNeZero_182 Λ
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (latticePeriodPair_5 hτ).tsum_eq,
    ← tsum_mul_left]
  congr with l
  change 1 / (z - (l : ℂ) / Λ.ω₂) ^ 2 - 1 / ((l : ℂ) / Λ.ω₂) ^ 2 =
    Λ.ω₂ ^ 2 * (1 / (Λ.ω₂ * z - l) ^ 2 - 1 / (l : ℂ) ^ 2)
  rw [show z - (l : ℂ) / Λ.ω₂ = (Λ.ω₂ * z - l) / Λ.ω₂ by
    rw [sub_div, mul_div_cancel_left₀ _ hc]]
  simp only [div_pow, one_div_div]
  ring

noncomputable def algebraMapXRep {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (k : Fin 3) (a : Fin 2 → ZMod p) : L :=
  match k with
  | 0 => algebraMap F L W.c₄ * algebraMap F L W.c₆ * ((e a).xRep 0 + algebraMap F L W.b₂ / 12) /
      algebraMap F L W.Δ
  | 1 => algebraMap F L W.c₄ ^ 2 * ((e a).xRep 0 + algebraMap F L W.b₂ / 12) ^ 2 / algebraMap F L W.Δ
  | 2 => algebraMap F L W.c₆ * ((e a).xRep 0 + algebraMap F L W.b₂ / 12) ^ 3 / algebraMap F L W.Δ

theorem periodPairIdentity {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    {ι : L →+* ℂ} {ζ : L} (P : NumberFieldMvPolynomialCondition F L W p ι ζ) (k : Fin 3) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    ι (algebraMapXRep P.e k a) = periodPair_2 k p a P.τ := by
  obtain ⟨Λ, ⟨hg₂, hg₃⟩, hτ, hx⟩ := P.lattice
  have hc := valueNeZero_182 Λ
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [PeriodPair.g₂, WeierstrassCurve.map_c₄, RingHom.comp_apply] at hg₂
  rw [PeriodPair.g₃, WeierstrassCurve.map_c₆, RingHom.comp_apply] at hg₃
  have hrel := congrArg (fun t => ι (algebraMap F L t)) W.c_relation
  simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
  have hD : ι (algebraMap F L W.Δ) ≠ 0 := (map_ne_zero ι).2 ((map_ne_zero _).2 hΔ)
  have hValueNonneg_45 : periodPair_6 P.τ = Λ.ω₂ ^ 4 * ι (algebraMap F L W.c₄) := by
    rw [periodPair_6, PeriodPair.g₂, periodPairEqPow_2 hτ]
    linear_combination (12 * Λ.ω₂ ^ 4) * hg₂
  have hValueNonneg_59 : periodPair_8 P.τ = Λ.ω₂ ^ 6 * ι (algebraMap F L W.c₆) := by
    rw [periodPair_8, PeriodPair.g₃, periodPairEqPow_2 hτ]
    linear_combination (216 * Λ.ω₂ ^ 6) * hg₃
  have hValueNeZero_15 : periodPair_5 P.τ = Λ.ω₂ ^ 12 * ι (algebraMap F L W.Δ) := by
    rw [periodPair_5, hValueNonneg_45, hValueNonneg_59]
    linear_combination (-Λ.ω₂ ^ 12 / 1728) * hrel
  have hX : periodPairWeierstrassP p a P.τ =
      Λ.ω₂ ^ 2 * (ι ((P.e a).xRep 0) + ι (algebraMap F L W.b₂) / 12) := by
    rw [periodPairWeierstrassP, periodPairEqWeierstrassP_3 hτ, hx a ha, elimCexp]
    congr 2
    rw [sub_add_cancel]
    congr 1
    rw [hτ]
    field_simp
  fin_cases k <;>
    simp only [algebraMapXRep, periodPair_2, map_div₀, map_mul, map_add, map_pow, map_ofNat, hValueNonneg_45,
      hValueNonneg_59, hValueNeZero_15, hX] <;>
    field_simp

end Corollaries
