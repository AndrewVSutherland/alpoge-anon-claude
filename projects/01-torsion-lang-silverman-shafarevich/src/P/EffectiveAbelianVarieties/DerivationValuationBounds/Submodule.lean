module
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Tangent2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm
open Neron SmoothPlaces NumberField
open scoped nonZeroDivisors

namespace MemSingletonMulHboundsTheory

variable {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

theorem regularOn_3 (O : Set K) : RegularOn L O (0 : ⋀[K]^g Ω[K⁄L]) :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

theorem regularOn_2 {O : Set K} {ω₁ ω₂ : ⋀[K]^g Ω[K⁄L]} (h₁ : RegularOn L O ω₁)
    (h₂ : RegularOn L O ω₂) : RegularOn L O (ω₁ + ω₂) := by
  obtain ⟨n₁, a₁, f₁, hm₁, rfl⟩ := h₁
  obtain ⟨n₂, a₂, f₂, hm₂, rfl⟩ := h₂
  refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append f₁ f₂, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using hm₁ i
    · simpa using hm₂ i
  · rw [Fin.sum_univ_add]
    simp

theorem regularOn {O : Set K} (hO : ∀ x ∈ O, ∀ y ∈ O, x * y ∈ O) {t : K} (ht : t ∈ O)
    {ω : ⋀[K]^g Ω[K⁄L]} (h : RegularOn L O ω) : RegularOn L O (t • ω) := by
  obtain ⟨n, a, f, hm, rfl⟩ := h
  refine ⟨n, fun j => t * a j, f, fun j => ⟨hO _ ht _ (hm j).1, (hm j).2⟩, ?_⟩
  rw [Finset.smul_sum]
  simp only [smul_smul]

variable [NumberField L]

def submoduleInProof_331 (ω : ⋀[K]^g Ω[K⁄L]) : Submodule (𝓞 L) L where
  carrier := smoothMultipliers L (𝓞 L) ω
  zero_mem' := fun O _ _ => by
    rw [map_zero, zero_smul]
    exact regularOn_3 _
  add_mem' := fun {c₁ c₂} h₁ h₂ O hO hR => by
    rw [map_add, add_smul]
    exact regularOn_2 (h₁ O hO hR) (h₂ O hO hR)
  smul_mem' := fun r {c} h O hO hR => by
    rw [Algebra.smul_def, map_mul, mul_smul]
    exact regularOn (fun x hx y hy => O.mul_mem hx hy) (hR r) (h O hO hR)

end MemSingletonMulHboundsTheory

open MemSingletonMulHboundsTheory in
public theorem hstabCastNeZeroMap : DualDualConditionExpansionData → TopFormModelCoeffCondition_4 := by
  intro k L K F _ _ _ _ _ _ a ψ hclImpl g m n H H' hn hcov hloc hstab hH
  have hltImpl : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn
  set N := (submoduleInProof_331 (L := L) (K := K) (m.algebraMapCoeff L K)).map (LinearMap.mulLeft (𝓞 L) (n : L))
  have bMembership_4 : ∀ y, y ∈ N ↔ ∃ c ∈ smoothMultipliers L (𝓞 L) (m.algebraMapCoeff L K), (n : L) * c = y := fun y =>
    Submodule.mem_map
  obtain ⟨c₀, hc₀, hPowerSeriesDistinct_2⟩ := k.hgenCoeff L K F a ψ hclImpl g m hcov
  have inlInr : N ≠ ⊥ := fun h => by
    have : (n : L) * c₀ ∈ N := (bMembership_4 _).mpr ⟨c₀, hc₀, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact mul_ne_zero hltImpl hPowerSeriesDistinct_2 this
  have hbounds : PosMatrixSubData a (N : Set L) (ψ m.coeff) (fun j => ψ (m.coord j)) := by
    rintro _ hy s
    obtain ⟨c, hc, rfl⟩ := (bMembership_4 _).mp hy
    simpa [map_mul, map_natCast] using hloc c hc s
  obtain ⟨I, hI0, hIN, hdegImpl⟩ := k.submoduleCarrier L K F a ψ hclImpl g m N H inlInr hbounds hstab
  have hnorm : FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 L)⁰ (n : L)⁻¹ * I) =
      ((n : ℚ) ^ Module.finrank ℚ L)⁻¹ * FractionalIdeal.absNorm I := by
    rw [map_mul, FractionalIdeal.absNorm_span_singleton,
      show (n : L)⁻¹ = algebraMap ℚ L (n : ℚ)⁻¹ by simp, Algebra.norm_algebraMap, abs_of_nonneg (by positivity),
      inv_pow]
  have hIdealEqPosOfNeZero_3 : 0 < FractionalIdeal.absNorm I :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr hI0))
  have hnpos : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  refine ⟨FractionalIdeal.spanSingleton _ (n : L)⁻¹ * I, ?_, ?_, ?_⟩
  · intro h
    have h' := hnorm
    rw [h, map_zero] at h'
    have : (0 : ℚ) < ((n : ℚ) ^ Module.finrank ℚ L)⁻¹ * FractionalIdeal.absNorm I := by positivity
    linarith
  · ext y
    rw [SetLike.mem_coe, FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨c, hc, rfl⟩ := (bMembership_4 z).mp (hIN ▸ hz : z ∈ (N : Set L))
      rwa [inv_mul_cancel_left₀ hltImpl]
    · intro hy
      refine ⟨(n : L) * y, ?_, (inv_mul_cancel_left₀ hltImpl y).symm⟩
      rw [← SetLike.mem_coe, hIN]
      exact (bMembership_4 _).mpr ⟨y, hy, rfl⟩
  · have hd : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
    rw [hnorm, Rat.cast_mul, Real.log_mul (by positivity) (by exact_mod_cast hIdealEqPosOfNeZero_3.ne'), Rat.cast_inv, Rat.cast_pow,
      Real.log_inv, Real.log_pow, Rat.cast_natCast, add_div, neg_div, mul_div_cancel_left₀ _ hd.ne'] at *
    linarith

end Arithmetic.AbelianHeights.RelativeForm
