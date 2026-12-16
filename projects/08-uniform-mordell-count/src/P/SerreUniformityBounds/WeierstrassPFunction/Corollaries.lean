module
public import P.SerreUniformityBounds.WeierstrassPFunction.CorollariesCondition3

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

private lemma linearIndependentInProof_12 (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0) :
    LinearIndependent ℝ ![2 * π / μ * (τ : ℂ), 2 * π / μ] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hlam : (2 * π / μ : ℂ) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hμ
  have h1 : (2 * π / μ : ℂ) * ((s : ℂ) * τ + t) = 0 := by
    rw [← hst]; simp only [Complex.real_smul]; ring
  have h2 : (s : ℂ) * τ + t = 0 := (mul_eq_zero.mp h1).resolve_left hlam
  have himImpl := congrArg Complex.im h2
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.zero_im] at himImpl
  have hs : s = 0 := by
    rcases mul_eq_zero.mp himImpl with h | h
    · exact h
    · exact absurd h τ.im_pos.ne'
  refine ⟨hs, ?_⟩
  have hreImpl := congrArg Complex.re h2
  simpa [hs] using hreImpl

private noncomputable def periodPair_28 (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0) : PeriodPair :=
  ⟨2 * π / μ * τ, 2 * π / μ, linearIndependentInProof_12 τ μ hμ⟩

private lemma twoCubicIdentity_7 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (W : WeierstrassCurve R) (x : R) : φ (twoCubic W x) = twoCubic (W.map φ) (φ x) := by
  simp [twoCubic, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
    map_ofNat]

private lemma valueNeZero_342 {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) (ha : a ≠ 0) (k : ℕ)
    (hk : k ∈ Finset.Ico 1 p) : k • a ≠ 0 := by
  intro h
  apply ha
  have hk0Impl : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    rintro ⟨c, rfl⟩
    simp only [Finset.mem_Ico] at hk
    rcases c with _ | c
    · omega
    · nlinarith
  funext i
  have := congrFun h i
  simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
  exact this.resolve_left hk0Impl

theorem periodPairBaseChange : CorollariesCondition_446 := by
  intro hA hR F _ _ W p n s k _ κ ρ ι τ μ hΔ hp hT hS hW hM
  obtain ⟨e, f, ζ, he, hf, hζ, hσ, hx⟩ := hA F W p n s k κ ρ ι τ μ hΔ hp hT hS hW hM
  refine ⟨e, f, ζ, he, hf, hζ, hσ, fun a ha => ?_⟩
  set L := periodPair_28 τ μ hM.1 with hL
  set StdElimCondition := (W.baseChange (AlgebraicClosure F)).map ι with hWC
  have hMC : ModularFormCondition StdElimCondition.c₄ StdElimCondition.c₆ τ μ := by
    simpa [hWC, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆] using hM
  have hp3 : 3 ≤ p := by omega
  have key := hR StdElimCondition p τ μ L a (fun k => ι ((k • e a).xRep 0)) hp3 hMC rfl rfl ha (by
    intro k hk
    have hka := valueNeZero_342 a ha k hk
    have h := hx L rfl rfl (k • a) hka
    rw [map_nsmul] at h
    simpa [hWC, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂] using h)
  rw [← key]
  simp only [icoTwoCubic, map_div₀, map_pow, map_prod, twoCubicIdentity_7, hWC, WeierstrassCurve.map_Δ]

theorem corollariesInProof_388 : CorollariesCondition_332 := by
  intro hA F _ _ W p n s k _ κ ρ ι τ μ hΔ hp hT hS hW hM
  obtain ⟨e, f, ζ, he, hf, hζ, hσ, -⟩ := hA F W p n s k κ ρ ι τ μ hΔ hp hT hS hW hM
  exact ⟨e, f, ζ, he, hf, hζ, hσ⟩

theorem corollariesInProof_253 : CorollariesCondition_279 := by
  intro hA hIcoMembership_2 hML hRA hC hT symplecticGroupInProof_18 pointInProof_17 hTB hD
  exact hRA (hA hC hT symplecticGroupInProof_18 pointInProof_17 hTB) (hIcoMembership_2 hD hML)

end Corollaries
