module
public import P.EllipticGaloisImages.FrobeniusAtPrimes.IsIntegral

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma subGt_26 {p A B : ℕ} {f : ℍ → ℂ} {β : ℕ → ℂ} (h : SummableExpCondition p A f β)
    (hAB : A ≤ B) : SummableExpCondition p B f (fun n => if n < B - A then 0 else β (n - (B - A))) := by
  refine ⟨h.1, fun τ => ?_⟩
  set q := Function.Periodic.qParam p τ
  set d := B - A
  have hB : B = d + A := by omega
  have h2 := (h.2 τ).mul_left (q ^ d)
  refine (hasSum_nat_add_iff' d).mp ?_
  have hz : ∑ i ∈ Finset.range d, (if i < d then 0 else β (i - d)) * q ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [Finset.mem_range.1 hi]
  rw [hz, sub_zero, hB, pow_add, mul_assoc]
  convert h2 using 1
  funext n
  simp only [show ¬ n + d < d by omega, ite_false, Nat.add_sub_cancel, pow_add]
  ring

private lemma injectiveZMod_6 {p : ℕ} (γ : SL(2, ℤ)) :
    Function.Injective (γ.1.map ((↑) : ℤ → ZMod p)).mulVec := by
  intro v w hvw
  have h := congrArg ((γ⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec hvw
  have h1 : (γ⁻¹).1.map ((↑) : ℤ → ZMod p) * γ.1.map ((↑) : ℤ → ZMod p) = 1 := by
    have := (Matrix.map_mul (L := (γ⁻¹).1) (M := γ.1) (f := Int.castRingHom (ZMod p))).symm
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.map_one _ (map_zero _) (map_one _)] at this
    simpa only [Int.coe_castRingHom] using this
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec, Matrix.one_mulVec] at h
theorem isIntegralCoeff (hT : KroneckerSymmetricSeparationData) (k : Fin 3) (p l : ℕ) [Fact p.Prime]
    (hl : l.Prime) (hOneBound_36 : ¬ l ∣ 6 * p) {τ₀ : ℍ} (hj : IsIntegral ℤ (modularFormDiscriminant τ₀))
    (m : Option (Fin 2 → ZMod p) →₀ ℕ) : IsIntegral ℤ ((mvPolynomialZMod_2 k p l τ₀).coeff m / l) := by
  classical
  obtain ⟨hPowEqMatrix, hexpImpl⟩ := hT.kronecker k p l hl hOneBound_36
  have hAlgebraMapNeZero : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have hinj : ∀ γ : SL(2, ℤ), Function.Injective
      (Option.map ((γ.1.map ((↑) : ℤ → ZMod p)).mulVec ·)) := fun γ =>
    Option.map_injective (injectiveZMod_6 γ)
  let e : SL(2, ℤ) → Equiv.Perm (Option (Fin 2 → ZMod p)) := fun γ =>
    Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (hinj γ))
  let F : Equiv.Perm (Option (Fin 2 → ZMod p)) → ℍ → ℂ := fun σ τ =>
    (mvPolynomialZMod_2 k p l τ).coeff (m.mapDomain σ) / l
  have permInProof_11 : ∀ γ : SL(2, ℤ), ∃ e' : Equiv.Perm (Equiv.Perm (Option (Fin 2 → ZMod p))),
      ∀ σ τ, F σ (γ • τ) = F (e' σ) τ := by
    intro γ
    refine ⟨Equiv.mulLeft (e γ)⁻¹, fun σ τ => ?_⟩
    have hm : m.mapDomain σ = (m.mapDomain ⇑((e γ)⁻¹ * σ)).mapDomain (e γ) := by
      rw [← Finsupp.mapDomain_comp]
      congr 1
      funext x
      simp
    simp only [F, hPowEqMatrix, Equiv.coe_mulLeft]
    rw [hm]
    exact congrArg (· / (l : ℂ)) (MvPolynomial.coeff_rename_mapDomain _ (hinj γ) _ _)
  choose A β hβ hA using fun σ : Equiv.Perm (Option (Fin 2 → ZMod p)) => hexpImpl (m.mapDomain σ) 1
  choose c hcR hCStrictBound using hβ
  set b := Finset.univ.sup A
  have hRingOfIntegersIdentity : ∀ σ, SummableExpCondition p (A σ) (F σ) (c σ) := by
    intro σ
    obtain ⟨hd, hs⟩ := hA σ
    simp only [one_smul] at hd hs
    refine ⟨?_, fun τ => ?_⟩
    · convert hd.const_smul ((l : ℂ)⁻¹) using 1
      funext τ
      simp [F, div_eq_inv_mul]
    convert (hs τ).div_const (l : ℂ) using 1
    · funext n
      rw [hCStrictBound]
      field_simp
    · simp only [F]
      ring
  have := isIntegralInProof_21 hT.symmetricInProof_5 F b
    (fun σ n => if n < b - A σ then 0 else c σ (n - (b - A σ))) permInProof_11
    (fun σ n => by split_ifs; exacts [zero_mem _, hcR σ _])
    (fun σ => subGt_26 (hRingOfIntegersIdentity σ) (Finset.le_sup (Finset.mem_univ σ))) hj 1
  simpa [F, Finsupp.mapDomain_id] using this

end Corollaries
