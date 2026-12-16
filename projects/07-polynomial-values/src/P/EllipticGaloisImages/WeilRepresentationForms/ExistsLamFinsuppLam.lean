module
public import P.EllipticGaloisImages.WeilRepresentationForms.ExistsMatrixZMod
public import P.EllipticGaloisImages.WeilRepresentationForms.PeriodicOfComplex

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

open scoped Manifold Topology in
private theorem analyticAtEventuallyEqZeroOrEq {D f g : ℍ → ℂ} (hD : MDiff D) (hD0 : ∃ τ, D τ ≠ 0)
    (hf : MDiff f) (hg : MDiff g) (hfg : ∀ τ, D τ ≠ 0 → f τ = g τ) : f = g := by
  obtain ⟨τ₀, isSymmInProof_32⟩ := hD0
  have logHeightLeFinrank : ∀ᶠ z in 𝓝 τ₀, (f - g) z = 0 :=
    (hD.continuous.continuousAt.eventually_ne isSymmInProof_32).mono fun z hz =>
      sub_eq_zero.2 (hfg z hz)
  have h0 := UpperHalfPlane.eq_zero_of_frequently (hf.sub hg)
    (logHeightLeFinrank.filter_mono nhdsWithin_le_nhds).frequently
  exact sub_eq_zero.1 h0

open scoped Manifold in
private theorem mDiffGt {f : ℍ → ℂ} (hf : MDiff f) (γ : SL(2, ℤ)) :
    MDiff fun τ => f (γ • τ) := by
  have h := hf.slash 0 (γ : GL (Fin 2) ℝ)
  rw [← ModularForm.SL_slash, ModularForm.SL_slash_def] at h
  simpa using h
theorem existsLamFinsuppLam (hL : PrimeMatrixCondition_3) (hW : PrimeZModCondition_2) (hE : PrimeZModCondition) (hG : PrimeZModCondition_5) (hS : PrimeZModCondition_3) (hJImpl : PeriodPairCondition) (hR : PrimeZModCondition_4) (withTopInProof_7 : CorollariesCondition) (hO : AnalyticOrderAtOfComplexCondition) (hp : 1000 ≤ p) {a : ℕ → ℤ} (ha : SummableExpCondition 1 1 modularFormDiscriminant (fun k => (a k : ℂ))) (ha0 : a 0 = 1) (lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ) (hlam : ∀ P ∈ submoduleMatrix_26 p ⊔ submoduleMatrix_27 p, lam P = 0) :
    ∃ G, ZModDetCondition_3 G (matrixInlIdentity lam) := by
  obtain ⟨D, G, hD, hD0, mDifferentiableAt, hDS, hbalanced, hBallMembership_3, hGT, pairInProof_27, y₀, hy₀⟩ :=
    derivEvalDistinct hL hW hE hG hS hJImpl withTopInProof_7 ha ha0 lam hlam
  obtain ⟨G', hG', hGG'⟩ :=
    existsMatrixZMod_2 hL hW hE hG hS hJImpl hR withTopInProof_7 hO hp hD hD0 mDifferentiableAt hDS hbalanced hBallMembership_3 hGT pairInProof_27
  have hT : ∀ X τ, G' X (ModularGroup.T • τ) = ZMod.stdAddChar X.det * G' X τ := by
    intro X
    refine congrFun (analyticAtEventuallyEqZeroOrEq (f := fun τ => G' X (ModularGroup.T • τ))
      (g := fun τ => ZMod.stdAddChar X.det * G' X τ) hD hD0
      (mDiffGt (hG' X) _) (mdifferentiable_const.mul (hG' X)) fun τ hτ => ?_)
    rw [hGG' X _ ((hbalanced τ).1 hτ), hGG' X τ hτ, hGT X τ hτ]
  have hper : ∀ X (τ : ℍ), G' X ((p : ℝ) +ᵥ τ) = G' X τ := by
    intro X τ
    have hn : ∀ n : ℕ, G' X ((n : ℝ) +ᵥ τ) = ZMod.stdAddChar X.det ^ n * G' X τ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, add_comm, add_vadd, ← UpperHalfPlane.modular_T_smul, hT, ih, pow_succ]
        ring
    rw [hn p, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one, one_mul]
  refine ⟨G', fun X => ?_, fun m X hm => ?_, fun X => ?_⟩
  · refine periodicOfComplex (hG' X) (hper X) (y₀ := y₀) fun τ hτ => ?_
    obtain ⟨hKaehlerDifferentialIdentity, hsum⟩ := hy₀ τ hτ
    rw [hGG' X τ hKaehlerDifferentialIdentity]
    exact hsum X
  · have hmem : Finsupp.single (m, X) (1 : ℚ) ∈ submoduleMatrix_26 p ⊔ submoduleMatrix_27 p :=
      Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨m, X, hm, rfl⟩))
    simp [matrixInlIdentity, hlam _ hmem]
  · open scoped Manifold in
    have hrhs : MDiff fun τ : ℍ => (τ : ℂ) ^ 2 *
        (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-zMod_12 X Y) * G' Y τ) := by
      refine (UpperHalfPlane.mdifferentiable_coe.pow 2).mul (mdifferentiable_const.mul ?_)
      have := MDifferentiable.sum (t := Finset.univ)
        (fun Y _ => mdifferentiable_const.mul (hG' Y) :
          ∀ Y ∈ Finset.univ, MDiff fun τ : ℍ => ZMod.stdAddChar (-zMod_12 X Y) * G' Y τ)
      convert this using 1
      funext τ
      simp
    refine congrFun (analyticAtEventuallyEqZeroOrEq hD hD0 (mDiffGt (hG' X) _) hrhs
      fun τ hτ => ?_)
    rw [hGG' X _ ((hDS τ).1 hτ), hBallMembership_3 X τ hτ]
    congr 2
    exact Finset.sum_congr rfl fun Y _ => by rw [hGG' Y τ hτ]

end Corollaries
