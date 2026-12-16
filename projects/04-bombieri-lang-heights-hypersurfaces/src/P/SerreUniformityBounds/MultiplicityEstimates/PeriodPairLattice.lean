module

public import P.SerreUniformityBounds.MultiplicityEstimates.CorollariesCondition
import Mathlib.NumberTheory.Modular

public section

namespace Corollaries.EllipticTranscendence.ToAffinePointTheory

open UpperHalfPlane ModularGroup

private theorem linearIndependentInProof_33 {x y : ℂ} (hx : x ≠ 0) (h : (y / x).im ≠ 0) :
    LinearIndependent ℝ ![x, y] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  simp only [Complex.real_smul] at hst
  have ht : t = 0 := by
    by_contra ht
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    apply h
    have hq : y / x = ((-(s / t) : ℝ) : ℂ) := by
      rw [div_eq_iff hx]
      push_cast
      field_simp
      linear_combination hst
    rw [hq, Complex.ofReal_im]
  subst ht
  simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_eq_zero, Complex.ofReal_eq_zero] at hst
  exact ⟨hst.resolve_right hx, rfl⟩

private theorem valueNeZero_284 (L : PeriodPair) : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro h0
  have hx : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0
  have hq : ((L.ω₂ / L.ω₁).re : ℂ) = L.ω₂ / L.ω₁ := Complex.ext (by simp) (by simp [h0])
  have := LinearIndependent.pair_iff.mp L.indep (L.ω₂ / L.ω₁).re (-1) (by
    simp only [Complex.real_smul, hq]
    field_simp
    push_cast
    ring)
  norm_num at this

private theorem submoduleIdentity_29 {x y : ℂ} (a b c d : ℤ) (h : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    Submodule.span ℤ {(c : ℂ) * y + d * x, (a : ℂ) * y + b * x} = Submodule.span ℤ {x, y} := by
  have he : ((a : ℂ) * d - b * c) ^ 2 = 1 := by
    rcases h with h | h <;>
    · have h' := congrArg (Int.cast (R := ℂ)) h
      push_cast at h'
      rw [h']
      norm_num
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro z (rfl | rfl)
    · exact Submodule.mem_span_pair.mpr ⟨d, c, by simp only [zsmul_eq_mul]; ring⟩
    · exact Submodule.mem_span_pair.mpr ⟨b, a, by simp only [zsmul_eq_mul]; ring⟩
  · rw [Submodule.span_le]
    rintro z (rfl | rfl)
    · refine Submodule.mem_span_pair.mpr ⟨(a * d - b * c) * a, -((a * d - b * c) * c), ?_⟩
      simp only [zsmul_eq_mul]
      push_cast
      linear_combination z * he
    · refine Submodule.mem_span_pair.mpr ⟨-((a * d - b * c) * b), (a * d - b * c) * d, ?_⟩
      simp only [zsmul_eq_mul]
      push_cast
      linear_combination z * he

private theorem sNeFractionalIdeal {x y : ℂ} (hx : x ≠ 0) (hy : 0 < (y / x).im) :
    ∃ a b c d : ℤ, a * d - b * c = 1 ∧ (c * y + d * x : ℂ) ≠ 0 ∧
      ‖(c * y + d * x : ℂ)‖ ≤ ‖(a : ℂ) * y + b * x‖ ∧
      |(((a : ℂ) * y + b * x) / (c * y + d * x)).re| ≤ 1 / 2 ∧
      0 < (((a : ℂ) * y + b * x) / (c * y + d * x)).im := by
  obtain ⟨g, hg⟩ := exists_smul_mem_fd (UpperHalfPlane.mk (y / x) hy)
  have hdetImpl : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.2
    rwa [Matrix.det_fin_two] at this
  have hden : (g 1 0 : ℂ) * (y / x) + g 1 1 ≠ 0 := by
    intro h0
    have himImpl := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      add_zero, Complex.zero_im] at himImpl
    have hc : g 1 0 = 0 := by
      rcases mul_eq_zero.mp himImpl with h | h
      · exact_mod_cast h
      · exact absurd h hy.ne'
    rw [hc] at h0 hdetImpl
    have hd : g 1 1 = 0 := by simpa using h0
    rw [hd] at hdetImpl
    simp at hdetImpl
  have hNeInProof : (g 1 0 : ℂ) * y + g 1 1 * x ≠ 0 := by
    have : (g 1 0 : ℂ) * y + g 1 1 * x = x * ((g 1 0 : ℂ) * (y / x) + g 1 1) := by
      field_simp
    rw [this]
    exact mul_ne_zero hx hden
  have key : ((g 0 0 : ℂ) * y + g 0 1 * x) / ((g 1 0 : ℂ) * y + g 1 1 * x) =
      ((g • UpperHalfPlane.mk (y / x) hy : ℍ) : ℂ) := by
    rw [coe_specialLinearGroup_apply, coe_mk]
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    rw [div_eq_div_iff hNeInProof hden]
    field_simp
  obtain ⟨hnorm, hreImpl⟩ := hg
  refine ⟨g 0 0, g 0 1, g 1 0, g 1 1, hdetImpl, hNeInProof, ?_, ?_, ?_⟩
  · have hq : (g 0 0 : ℂ) * y + g 0 1 * x =
        ((g • UpperHalfPlane.mk (y / x) hy : ℍ) : ℂ) * ((g 1 0 : ℂ) * y + g 1 1 * x) := by
      rw [← key, div_mul_cancel₀ _ hNeInProof]
    rw [hq, norm_mul]
    have h1 : 1 ≤ ‖((g • UpperHalfPlane.mk (y / x) hy : ℍ) : ℂ)‖ := by
      rw [Complex.normSq_eq_norm_sq] at hnorm
      nlinarith [norm_nonneg ((g • UpperHalfPlane.mk (y / x) hy : ℍ) : ℂ)]
    nlinarith [norm_nonneg ((g 1 0 : ℂ) * y + g 1 1 * x)]
  · rw [key]
    exact hreImpl
  · rw [key]
    exact (g • UpperHalfPlane.mk (y / x) hy).im_pos

private theorem latticeIdentity_10 (L : PeriodPair) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hy : 0 < ((ε : ℂ) * L.ω₂ / L.ω₁).im) :
    ∃ Λ : PeriodPair, SubmoduleInfinitePlaceLamNormLeData Λ ∧ Λ.lattice = L.lattice := by
  have hx : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0
  obtain ⟨a, b, c, d, hdetImpl, hNeInProof, hnorm, hreImpl, himImpl⟩ := sNeFractionalIdeal hx hy
  refine ⟨⟨c * (ε * L.ω₂) + d * L.ω₁, a * (ε * L.ω₂) + b * L.ω₁,
    linearIndependentInProof_33 hNeInProof himImpl.ne'⟩, ⟨hnorm, hreImpl⟩, ?_⟩
  have hdet' : a * ε * d - b * (c * ε) = 1 ∨ a * ε * d - b * (c * ε) = -1 := by
    have : a * ε * d - b * (c * ε) = ε := by linear_combination ε * hdetImpl
    rw [this]
    exact hε
  have hspanImpl := submoduleIdentity_29 (x := L.ω₁) (y := L.ω₂) (a * ε) b (c * ε) d hdet'
  show Submodule.span ℤ {(c : ℂ) * (ε * L.ω₂) + d * L.ω₁, (a : ℂ) * (ε * L.ω₂) + b * L.ω₁} = _
  rw [show (c : ℂ) * (ε * L.ω₂) + d * L.ω₁ = ((c * ε : ℤ) : ℂ) * L.ω₂ + d * L.ω₁ by push_cast; ring,
    show (a : ℂ) * (ε * L.ω₂) + b * L.ω₁ = ((a * ε : ℤ) : ℂ) * L.ω₂ + b * L.ω₁ by push_cast; ring]
  exact hspanImpl

private theorem sumIdentity_565 {S T : Submodule ℤ ℂ} (h : S = T) (f : ℂ → ℂ) :
    ∑' l : S, f l = ∑' l : T, f l := by
  subst h
  rfl

theorem periodPairLattice : PeriodPairLatticeCondition_19 := by
  intro L
  obtain ⟨Λ, hred, submoduleSpanInProof_52⟩ : ∃ Λ : PeriodPair, SubmoduleInfinitePlaceLamNormLeData Λ ∧ Λ.lattice = L.lattice := by
    rcases (valueNeZero_284 L).lt_or_gt with hneg | hpos
    · refine latticeIdentity_10 L (-1) (Or.inr rfl) ?_
      simpa [neg_div] using hneg
    · refine latticeIdentity_10 L 1 (Or.inl rfl) ?_
      simpa using hpos
  refine ⟨Λ, hred, submoduleSpanInProof_52, fun z => ?_, fun z => ?_, ?_, ?_⟩
  · exact sumIdentity_565 submoduleSpanInProof_52 (fun l => 1 / (z - l) ^ 2 - 1 / l ^ 2)
  · simp only [PeriodPair.derivWeierstrassP]
    rw [sumIdentity_565 submoduleSpanInProof_52 (fun l => 2 / (z - l) ^ 3)]
  · simp only [PeriodPair.g₂, PeriodPair.G]
    rw [sumIdentity_565 submoduleSpanInProof_52 (fun l => (l ^ 4)⁻¹)]
  · simp only [PeriodPair.g₃, PeriodPair.G]
    rw [sumIdentity_565 submoduleSpanInProof_52 (fun l => (l ^ 6)⁻¹)]

end Corollaries.EllipticTranscendence.ToAffinePointTheory
