module
public import P.EllipticGaloisImages.FrobeniusAtPrimes.IsIntegral

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups


private lemma zModNeZero_7 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have hdetImpl : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hdetImpl, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private lemma zModMulVec_7 {p : ℕ} (g h : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b) := by
  rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
  exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private def equivPerm_41 (p : ℕ) (g : SL(2, ℤ)) : Equiv.Perm {b : Fin 2 → ZMod p // b ≠ 0} where
  toFun b := ⟨(g.1.map ((↑) : ℤ → ZMod p)).mulVec b.1, zModNeZero_7 g b.2⟩
  invFun b := ⟨(g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec b.1, zModNeZero_7 g⁻¹ b.2⟩
  left_inv b := Subtype.ext (by simp only [← zModMulVec_7, inv_mul_cancel]; simp)
  right_inv b := Subtype.ext (by simp only [← zModMulVec_7, mul_inv_cancel]; simp)

theorem isIntegralPeriodPair (hT : KroneckerSymmetricSeparationData) (k : Fin 3) (p : ℕ) [Fact p.Prime]
    {τ₀ : ℍ} (hj : IsIntegral ℤ (modularFormDiscriminant τ₀)) {v : Fin 2 → ZMod p} (hvImpl : v ≠ 0) :
    IsIntegral ℤ ((corollariesInProof_2 k p : ℂ) * periodPair_2 k p v τ₀) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  classical
  let F : {b : Fin 2 → ZMod p // b ≠ 0} → ℍ → ℂ :=
    fun b τ => (corollariesInProof_2 k p : ℂ) * periodPair_2 k p b.1 τ
  have hE := fun b : {b : Fin 2 → ZMod p // b ≠ 0} => hT.symmetricInProof_2 k p b.1 b.2
  have permInProof_11 : ∀ γ : SL(2, ℤ), ∃ e : Equiv.Perm {b : Fin 2 → ZMod p // b ≠ 0},
      ∀ i τ, F i (γ • τ) = F (e i) τ := by
    intro γ
    refine ⟨(equivPerm_41 p γ).symm, fun i τ => ?_⟩
    have hi : (γ.1.map ((↑) : ℤ → ZMod p)).mulVec (((equivPerm_41 p γ).symm i).1) = i.1 :=
      congrArg Subtype.val ((equivPerm_41 p γ).apply_symm_apply i)
    simp only [F]
    rw [← hT.symmetricInProof k p γ ((equivPerm_41 p γ).symm i).1 τ, hi]
  exact isIntegralInProof_21 hT.symmetricInProof_5 F p (fun b => (hE b).choose) permInProof_11
    (fun b => (hE b).choose_spec.1) (fun b => (hE b).choose_spec.2) hj ⟨v, hvImpl⟩

theorem valuationLeOne_13 (hT : KroneckerSymmetricSeparationData) {M : Type} [Field M] [NumberField M]
    (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (w' : HeightOneSpectrum (𝓞 M)) {l : ℕ} (hl : l.Prime)
    (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = l) (hArithmeticActionMemA : NullCondition A τ₀ τ₀) (k : Fin 3)
    (v : Fin 2 → ZMod p) (hvImpl : v ≠ 0) (x : M) (hx : ιM x = corollariesInProof_2 k p * periodPair_2 k p v τ₀) :
    w'.valuation M x ≤ 1 := by
  have hC : IsIntegral ℤ (ιM.toIntAlgHom x) := by
    rw [RingHom.toIntAlgHom_apply, hx]
    exact isIntegralPeriodPair hT k p (isIntegralInProof_23 hT hl hA hArithmeticActionMemA) hvImpl
  have hxi : IsIntegral ℤ x := (isIntegral_algHom_iff _ ιM.injective).1 hC
  exact w'.valuation_le_one (K := M) (⟨x, hxi⟩ : 𝓞 M)

end Corollaries
