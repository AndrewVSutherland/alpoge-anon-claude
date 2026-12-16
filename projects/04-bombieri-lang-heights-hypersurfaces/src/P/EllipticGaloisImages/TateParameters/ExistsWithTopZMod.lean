module
public import P.EllipticGaloisImages.TateParameters.WithTopAddValuation
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Helpers

private lemma zModEqOne_23 {p : ℕ} (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at h
  exact h.symm

private lemma zModNeZero_7 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, zModEqOne_23, one_smul,
    Matrix.one_mulVec, Matrix.mulVec_zero] at this

private lemma xRepEqOne {K : Type} [Field K] {W' : WeierstrassCurve.Affine K}
    {P : W'.Point} (hP : P ≠ 0) : P.xRep 1 = 1 := by
  cases P with
  | zero => exact absurd rfl hP
  | some h => simp [WeierstrassCurve.Affine.Point.xRep_some]

private lemma pIdentity_25 {K : Type} [Field K] {W' : WeierstrassCurve.Affine K}
    {P Q : W'.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  refine WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep (funext fun i => ?_)
  fin_cases i
  · exact h
  · exact (xRepEqOne hP).trans (xRepEqOne hQ).symm

variable {F : Type} [Field F] [NumberField F]

private lemma vAddIffValuation_7 {v : HeightOneSpectrum (𝓞 F)} (x : F) :
    0 ≤ vAdd v x ↔ v.valuation F x ≤ 1 := by
  unfold vAdd
  by_cases hx : v.valuation F x = 0
  · simp [hx]
  · rw [neg_nonneg, WithZero.log_le_iff_le_exp hx, WithZero.exp_zero]

private lemma jInvVAddNe {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0)
    {v : HeightOneSpectrum (𝓞 F)} (hvImpl : 0 < -vAdd v (jInv W)) : W.c₄ ≠ 0 ∧ W.c₆ ≠ 0 := by
  constructor
  · intro h
    simp [jInv, h, vAdd] at hvImpl
  · intro h
    have hj : jInv W = ((1728 : ℕ) : F) := by
      have hrel := W.c_relation
      rw [h] at hrel
      rw [jInv, div_eq_iff hΔ]
      push_cast
      linear_combination -hrel
    have h0 := (vAddIffValuation_7 (v := v) ((1728 : ℕ) : F)).2
      (by have h1 := v.valuation_le_one (K := F) ((1728 : ℕ) : 𝓞 F); exact_mod_cast h1)
    rw [hj] at hvImpl
    omega

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem existsWithTopZMod (withTopInProof_5 : PrimeZModCondition)
    (hgateInProof : PrimeMatrixCondition_2) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (P : NumberFieldMvPolynomialCondition F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hValuationEqOne_2 : vAdd v (6 * p : F) = 0) (hvImpl : 0 < -vAdd v (jInv W)) {Ω : Type} [Field Ω]
    [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((vAdd w y : ℝ) : WithTop ℝ))
    (κ : subringInProof_6 p →+* L) (l : ℝ) :
    ∃ Λ : ℝ, ∀ (x : Ω) (g h : SL(2, ℤ)), ν x = ((l : ℝ) : WithTop ℝ) →
      ZModSubringCondition P.e ν κ x g Λ → ZModSubringCondition P.e ν κ x h Λ →
      ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧
        h.1.map ((↑) : ℤ → ZMod p) = ε • g.1.map ((↑) : ℤ → ZMod p) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  obtain ⟨d, hd⟩ : ∃ d : (Fin 2 → ZMod p) → (Fin 2 → ZMod p) → L, ∀ a b, d a b =
      (corollariesInProof_2 0 p : L) * algebraMapXRep P.e 0 a -
        (corollariesInProof_2 0 p : L) * algebraMapXRep P.e 0 b := ⟨_, fun _ _ => rfl⟩
  refine ⟨p * l + 1 + ∑ differentiableOnIdentity : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), |(vAdd w (d differentiableOnIdentity.1 differentiableOnIdentity.2) : ℝ)|,
    fun x g h hx lamBinEntropy heightLeExp => ?_⟩
  set G := g.1.map ((↑) : ℤ → ZMod p) with hG
  set H := h.1.map ((↑) : ℤ → ZMod p) with hH
  have hIdealIdentityNotMem : IsUnit G.det := by rw [hG, zModEqOne_23]; exact isUnit_one
  have hBaseMembership : ∀ a, G.mulVec (G⁻¹.mulVec (H.mulVec a)) = H.mulVec a := fun a => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hIdealIdentityNotMem, Matrix.one_mulVec]
  have hb0Impl : ∀ a, a ≠ 0 → G⁻¹.mulVec (H.mulVec a) ≠ 0 := fun a ha h0 =>
    zModNeZero_7 h ha (by rw [← hBaseMembership a, h0, Matrix.mulVec_zero])
  have hvalImpl : ∀ a, a ≠ 0 →
      algebraMapXRep P.e 0 a = algebraMapXRep P.e 0 (G⁻¹.mulVec (H.mulVec a)) := by
    intro a ha
    have hAnalyticOnNhdEqIsOpenBall : H.mulVec a ≠ 0 := zModNeZero_7 h ha
    obtain ⟨β, hByIdentity_28, hβ⟩ := withTopInProof_5 0 p (H.mulVec a) hAnalyticOnNhdEqIsOpenBall
    obtain ⟨D₁, hPowBound_73⟩ := heightLeExp 0 a (fun n => ⟨β n, hByIdentity_28 n⟩) ha hβ
    obtain ⟨D₂, hPowBound_75⟩ := lamBinEntropy 0 (G⁻¹.mulVec (H.mulVec a)) (fun n => ⟨β n, hByIdentity_28 n⟩) (hb0Impl a ha)
      (by rw [hBaseMembership a]; exact hβ)
    have hle := le_trans (le_min (hPowBound_73 (max D₁ D₂) (le_max_left _ _))
      (hPowBound_75 (max D₁ D₂) (le_max_right _ _))) (ν.map_sub _ _)
    rw [sub_sub_sub_cancel_right, ← sub_mul, ← map_sub, ← hd] at hle
    by_contra hNeInProof
    have hd0Impl : d a (G⁻¹.mulVec (H.mulVec a)) ≠ 0 := by
      intro h0
      apply hNeInProof
      have hm : (corollariesInProof_2 0 p : L) ≠ 0 :=
        Nat.cast_ne_zero.2 (pow_ne_zero _ (mul_ne_zero (by norm_num) hp0))
      rw [hd] at h0
      exact mul_left_cancel₀ hm (sub_eq_zero.1 h0)
    rw [ν.map_mul, ν.map_pow, hν _ hd0Impl, hx, ← WithTop.coe_nsmul, ← WithTop.coe_add,
      WithTop.coe_le_coe, nsmul_eq_mul] at hle
    have hs := Finset.single_le_sum
      (f := fun differentiableOnIdentity : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) => |(vAdd w (d differentiableOnIdentity.1 differentiableOnIdentity.2) : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (a, G⁻¹.mulVec (H.mulVec a)))
    have habs := le_abs_self (vAdd w (d a (G⁻¹.mulVec (H.mulVec a))) : ℝ)
    simp only at hs
    linarith
  obtain ⟨hc₄, hValueNeZero_19⟩ := jInvVAddNe hΔ hvImpl
  have hLtInProof_10 : ∀ a, a ≠ 0 →
      G⁻¹.mulVec (H.mulVec a) = a ∨ G⁻¹.mulVec (H.mulVec a) = -a := by
    intro a ha
    have heq := hvalImpl a ha
    simp only [algebraMapXRep] at heq
    have hBaseChangeEqAlgebraMap : algebraMap F L W.Δ ≠ 0 := (map_ne_zero _).2 hΔ
    have hcc : algebraMap F L W.c₄ * algebraMap F L W.c₆ ≠ 0 :=
      mul_ne_zero ((map_ne_zero _).2 hc₄) ((map_ne_zero _).2 hValueNeZero_19)
    have hx0 := add_right_cancel (mul_left_cancel₀ hcc ((div_left_inj' hBaseChangeEqAlgebraMap).1 heq))
    have hNeInProof : ∀ c, c ≠ 0 → P.e c ≠ 0 := fun c hc h0 =>
      hc (P.injectiveInProof_7 (h0.trans (map_zero P.e).symm))
    rcases pIdentity_25 (hNeInProof a ha) (hNeInProof _ (hb0Impl a ha)) hx0 with h1 | h1
    · exact Or.inl (P.injectiveInProof_7 h1).symm
    · rw [← map_neg] at h1
      have h2 := P.injectiveInProof_7 h1
      exact Or.inr (neg_eq_iff_eq_neg.2 h2).symm
  have hptImpl : ∀ a, ∃ U ∈ ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
      H.mulVec a = U.mulVec (G.mulVec a) := by
    intro a
    by_cases ha : a = 0
    · exact ⟨1, by simp, by simp [ha]⟩
    rcases hLtInProof_10 a ha with hb | hb
    · exact ⟨1, by simp, (hBaseMembership a).symm.trans (by rw [hb, Matrix.one_mulVec])⟩
    · exact ⟨-1, by simp, (hBaseMembership a).symm.trans
        (by rw [hb, Matrix.mulVec_neg, Matrix.neg_mulVec, Matrix.one_mulVec])⟩
  obtain ⟨U, hU, hHUImpl⟩ := hgateInProof p _ H G (by omega) (Finset.card_le_two.trans (by norm_num)) hptImpl
  rcases Finset.mem_insert.1 hU with rfl | hU
  · exact ⟨1, Or.inl rfl, by rw [hHUImpl, one_mul, one_smul]⟩
  · rw [Finset.mem_singleton.1 hU] at hHUImpl
    exact ⟨-1, Or.inr rfl, by rw [hHUImpl, neg_one_mul, neg_one_smul]⟩

end Corollaries
