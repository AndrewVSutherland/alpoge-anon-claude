import P.AbcPolynomialMethod.ExplicitFieldCounting.BirationalData
import P.AbcPolynomialMethod.ExplicitFieldCounting.LiftCondition

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory Arithmetic.V.PadicNormVectorTheory.AbsoluteValueDualNumberTheory

namespace ExplicitBoundsCountingFieldsBounds_3

theorem mvPolynomialEqLam_3 {d : ℕ} {A : Type} [CommRing A] (y : Fin d → A) (lam : Fin d → ℤ) :
    MvPolynomial.aeval y (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = ∑ a,
        (lam a : A) * y a := by
  simp [map_sum]

theorem filterIdentity_57 {σ A : Type} [Fintype σ] [CommRing A] (e v : σ → A) (k : ℤ)
    (f : MvPolynomial σ ℤ) :
    filterInProof_3 e v (MvPolynomial.C k * f) = (k : A) * filterInProof_3 e v f := by
  unfold filterInProof_3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.aeval_C, algebraMap_int_eq, eq_intCast]
  ring

theorem filterEqLam {d : ℕ} {A : Type} [CommRing A] (y v : Fin d → A) (lam : Fin d → ℤ) :
    filterInProof_3 y v (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = ∑ a, (lam a : A) * v a := by
  rw [CountingFieldsBounds.AbsoluteValueDualNumberTheory.LiftCondition_172.filterIdentity_14]
  simp only [filterIdentity_57, CountingFieldsBounds.AbsoluteValueDualNumberTheory.LiftCondition_172.filterIdentity_6]

theorem sumEqFilter_2 {ι κ A : Type} [Fintype κ] [DecidableEq κ] [CommRing A] (s : Finset ι)
    (g : ι → κ)
    (f : κ → A) : ∑ b ∈ s, f (g b) = ∑ a, (((s.filter fun b => g b = a).card : ℤ) : A) * f a := by
  rw [← Finset.sum_fiberwise s g (fun b => f (g b))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun b hb => by
      rw [(Finset.mem_filter.1 hb).2], Finset.sum_const, nsmul_eq_mul]
  push_cast
  rfl

theorem sumIdentity_448 {d : ℕ} {A : Type} [CommRing A] (a : Fin d) (y : Fin d → A) :
    ∑ b, ((if b = a then (1 : ℤ) else 0 : ℤ) : A) * y b = y a := by
  simp

end ExplicitBoundsCountingFieldsBounds_3

open ExplicitBoundsCountingFieldsBounds_3 in
theorem minpolyFactorial : ExplicitBoundsCountingFieldsBounds_3 := by
  intro powDvdIdeal algebraMapPolynomial minpolyHPdef minpolyHPdef_2 B c d n m Φ π z ξ hnB hc hdetImpl hz hd v hvImpl
  set P := minpoly ℚ (z 0) with hP
  set K := (B * B).factorial with hK
  have hToRealEqENNReal_2 : 0 < B := by omega
  have hCoefficientNormEqMulPos : 0 < K := Nat.factorial_pos _
  have hc₁ : 1 < c := lt_of_le_of_lt (Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero hCoefficientNormEqMulPos.ne' (pow_ne_zero _ hToRealEqENNReal_2.ne'))) hc
  have hcR : (1 : ℝ) < c := by exact_mod_cast hc₁
  have hint : IsIntegral ℤ (z 0) := hz.integral
  have hIsIntegralGt : IsIntegral ℚ (z 0) := hint.tower_top
  obtain ⟨F, _, _, τ, subringInProof_18, hinj, hsplit⟩ := minpolyHPdef (z 0) d hIsIntegralGt hd
  obtain ⟨zc, hzcImpl⟩ : ∃ zc : Fin d → ℂ, zc = fun a => τ (subringInProof_18 a) := ⟨_, rfl⟩
  have hSubringIdentity_28 : ∀ a, zc a = τ (subringInProof_18 a) := fun a => by rw [hzcImpl]
  have hAlgebraMapEqPolynomial_2 : P.map (algebraMap ℚ ℂ) = ∏ a, (Polynomial.X - Polynomial.C (zc a)) := by
    have hAlgebraMapIdentity_16 : τ.comp (algebraMap ℚ F) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    rw [← hAlgebraMapIdentity_16, ← Polynomial.map_map, hsplit, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hSubringIdentity_28]
  have hPolynomialIdentity_17 : ∀ a, Polynomial.aeval (zc a) P = 0 := fun a => by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hAlgebraMapEqPolynomial_2]
    exact CountingFieldsBounds.AbsoluteValueDualNumberTheory.LiftCondition_172.polynomialEqZero_6 zc a
  have hZModEqSpan : ∀ b, ∃ a, zc a = z b := fun b => by
    apply CountingFieldsBounds.AbsoluteValueDualNumberTheory.LiftCondition_172.xIdentity_94
    rw [← hAlgebraMapEqPolynomial_2, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (hz.conjugate (z b)).mpr ⟨b, rfl⟩
  choose io inlInProof_59 using hZModEqSpan
  have hcz : ∀ a, ∃ b, z b = zc a := fun a => (hz.conjugate (zc a)).mp (hPolynomialIdentity_17 a)
  choose finValuation hjb using hcz
  have hInjectiveIdentity_8 : Function.Injective zc := by rw [hzcImpl]; exact τ.injective.comp hinj
  have hdn : d ≤ n + 1 := by
    have : Function.Injective finValuation := fun a a' h => hInjectiveIdentity_8 (by rw [← hjb, ← hjb, h])
    simpa using Fintype.card_le_of_injective finValuation this
  have hdB : d ≤ B := by omega
  have hsep : P.Separable := (minpoly.irreducible hIsIntegralGt).separable
  obtain ⟨R, hR⟩ := algebraMapPolynomial d P v hsep
  obtain ⟨β, hβ⟩ : ∃ β : Fin d → ℂ, β = fun a => Polynomial.aeval (zc a) R := ⟨_, rfl⟩
  have hPolynomialUnivIdentity : polynomialUniv zc β = fun i => (v i : ℂ) := by rw [hβ]; exact hR ℂ zc hAlgebraMapEqPolynomial_2
  have hMatrixEqCoeff : matrixInProof_74 zc = fun i : Fin d => ((P.coeff i : ℚ) : ℂ) := by
    funext i
    simp only [matrixInProof_74]
    rw [← hAlgebraMapEqPolynomial_2, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have hMatrixEqCoeff_2 : matrixInProof_74 subringInProof_18 = fun i : Fin d => ((P.coeff i : ℚ) : F) := by
    funext i
    simp only [matrixInProof_74]
    rw [← hsplit, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have hLatticeEqHL : ∀ b, β (io b) = Polynomial.aeval (z b) R := fun b => by simp only [hβ, inlInProof_59]
  set w := NormedField.toAbsoluteValue ℂ with starInProof_8
  have hw : ∀ x : ℂ, w x = ‖x‖ := fun _ => rfl
  have primeFactorsInProof_6 : lamInProof w B (1 / B) := (powDvdIdeal B hToRealEqENNReal_2).1
  set Λ : ℝ := 1 / c with expInProof_162
  have hΛ : 0 ≤ Λ := by positivity
  have hDivLtOneIdentity : Λ < 1 := by rw [expInProof_162, div_lt_one (by linarith)]; exact hcR
  have hkeyImpl : ∀ i, w (filterInProof_3 (matrixInProof_74 zc) (polynomialUniv zc β) (ξ i)) ≤
      Λ * w (MvPolynomial.aeval (matrixInProof_74 zc) (ξ i)) := by
    intro i
    obtain ⟨h₁, -⟩ := hvImpl i
    have e₁ : filterInProof_3 (fun i : Fin d => ((P.coeff i : ℚ) : ℂ))
        (fun i : Fin d => ((v i : ℚ) : ℂ)) (ξ i) = ((filterInProof_3 (fun i : Fin d => P.coeff i) v (ξ i) :
            ℚ) : ℂ) := CountingFieldsBounds.AbsoluteValueDualNumberTheory.LiftCondition_172.filterIdentity_28 (Rat.castHom ℂ) _ v (ξ i)
    have e₂ : MvPolynomial.aeval (fun i : Fin d => ((P.coeff i : ℚ) : ℂ)) (ξ i) =
        ((MvPolynomial.aeval (fun i : Fin d => P.coeff i) (ξ i) : ℚ) : ℂ) :=
            CountingFieldsBounds.AbsoluteValueDualNumberTheory.LiftCondition_172.aevalIdentity_27 (Rat.castHom ℂ) _ (ξ i)
    rw [hMatrixEqCoeff, hPolynomialUnivIdentity, e₁, e₂, hw, hw, CountingFieldsBounds.AbsoluteValueDualNumberTheory.LiftCondition_172.normIdentity_36,
        CountingFieldsBounds.AbsoluteValueDualNumberTheory.LiftCondition_172.normIdentity_36]
    have h₂ : ((c : ℚ) : ℝ) * |((filterInProof_3 (fun i : Fin d => P.coeff i) v (ξ i) : ℚ) : ℝ)| ≤
        |((MvPolynomial.aeval (fun i : Fin d => P.coeff i) (ξ i) : ℚ) : ℝ)| := by
      rw [← Rat.cast_abs, ← Rat.cast_abs, ← Rat.cast_mul]
      exact_mod_cast h₁
    rw [expInProof_162, one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]
    push_cast at h₂
    linarith
  have hSLeUniv : ∀ a', ∑ b ∈ Finset.univ.filter (fun b => π b = a'), β (io b) = 0 := by
    intro a'
    set S := Finset.univ.filter (fun b => π b = a') with hS
    set lam : Fin d → ℤ := fun a => ((S.filter fun b => io b = a).card : ℤ) with hLamExp
    have hlam : ∀ a, (lam a).natAbs ≤ n + 1 := fun a => by
      simp only [hLamExp, Int.natAbs_natCast]
      exact ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans (by simp)
    have hvalImpl : MvPolynomial.aeval zc (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = 0 := by
      rw [mvPolynomialEqLam_3, hLamExp, ← sumEqFilter_2 S io zc]
      simp only [inlInProof_59]
      exact hz.fibre a'
    have halImpl : filterInProof_3 zc β (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a) = ∑ b ∈ S, β (io b) := by
      rw [filterEqLam, hLamExp, ← sumEqFilter_2 S io β]
    by_contra hNeInProof
    rw [← halImpl] at hNeInProof
    have h₁ := hdetImpl.2 lam hlam ℂ w (1 / B) Λ zc β ((B : ℂ) ^ B / filterInProof_3 zc β
      (∑ a, MvPolynomial.C (lam a) * MvPolynomial.X a)) primeFactorsInProof_6 hInjectiveIdentity_8 hΛ hkeyImpl
      (by rw [hvalImpl, mul_zero, map_zero]; exact zero_le_one)
    rw [div_mul_cancel₀ _ hNeInProof, hw, norm_pow, Complex.norm_natCast, ← mul_pow, one_div,
      inv_mul_cancel₀ (by exact_mod_cast hToRealEqENNReal_2.ne'), one_pow] at h₁
    linarith
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr fun h => hz.ne (by simpa using congrFun h 0)
  have hspImpl : ∀ a, ‖β a‖ ≤ (B : ℝ) ^ B * ‖z‖ * Λ := by
    intro a
    have hlam : ∀ b, (if b = a then (1 : ℤ) else 0).natAbs ≤ n + 1 := fun b => by
      split_ifs <;> simp
    have hle : w ((‖z‖ : ℂ)⁻¹ * MvPolynomial.aeval zc
        (∑ b, MvPolynomial.C ((if b = a then (1 : ℤ) else 0)) * MvPolynomial.X b)) ≤ 1 := by
      rw [mvPolynomialEqLam_3, sumIdentity_448, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_norm, ← hjb a, inv_mul_le_iff₀ hnz, mul_one]
      exact norm_le_pi_norm z (finValuation a)
    have h₁ := hdetImpl.2 (fun b => if b = a then (1 : ℤ) else 0) hlam ℂ w
        (1 / B) Λ zc β _ primeFactorsInProof_6 hInjectiveIdentity_8 hΛ hkeyImpl hle
    rw [filterEqLam, sumIdentity_448, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_norm, one_div, inv_pow] at h₁
    have hc : (0 : ℝ) < (B : ℝ) ^ B := by positivity
    calc ‖β a‖ = ((B : ℝ) ^ B * ‖z‖) * (((B : ℝ) ^ B)⁻¹ * (‖z‖⁻¹ * ‖β a‖)) := by field_simp
      _ ≤ ((B : ℝ) ^ B * ‖z‖) * Λ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  obtain ⟨a₀, ha₀⟩ : ∃ a, zc a = z 0 := ⟨io 0, inlInProof_59 0⟩
  have hIsIntegralEqBy_15 : ∀ b, IsIntegral ℤ (subringInProof_18 b) := by
    intro b
    have hZImpl := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
    refine ⟨minpoly ℤ (z 0), minpoly.monic hint, ?_⟩
    have h₀ : Polynomial.eval (subringInProof_18 b) (P.map (algebraMap ℚ F)) = 0 := by
      rw [hsplit]; exact CountingFieldsBounds.AbsoluteValueDualNumberTheory.LiftCondition_172.polynomialEqZero_6 subringInProof_18 b
    rw [hP, hZImpl, Polynomial.map_map, Polynomial.eval_map] at h₀
    rwa [show (algebraMap ℚ F).comp (algebraMap ℤ ℚ) =
        algebraMap ℤ F from RingHom.ext_int _ _] at h₀
  have hradImpl : CycleTypeRingOfIntegersTheory.PrimeIsIntegralCondition m (τ (subringInProof_18 a₀)) := by rw [← hSubringIdentity_28, ha₀]; exact hz.radical
  have schemeAt_5 : LamNatAbsCondition B 1 ξ := ⟨hdetImpl.1, fun lam hl => hdetImpl.2 lam fun a =>
      (hl a).trans (by omega)⟩
  have hI := minpolyHPdef_2 B d m F Φ τ subringInProof_18 R
      (fun i : Fin d => P.coeff i) v a₀ ξ hdB schemeAt_5 hinj hIsIntegralEqBy_15 hradImpl hMatrixEqCoeff_2
    (hR F subringInProof_18 hsplit) fun i => (hvImpl i).2
  have subfieldInvFun : ∀ x : ℂ, Polynomial.aeval x (Polynomial.C (K : ℚ) * R) =
      (K : ℂ) * Polynomial.aeval x R := fun x => by simp
  have hfinComp : IsIntegral ℤ (Polynomial.aeval (z 0) (Polynomial.C (K : ℚ) * R)) := by
    have := hI.map τ.toIntAlgHom
    rw [subfieldInvFun, ← ha₀, hSubringIdentity_28]
    convert this using 1
    show _ = τ (_ * _)
    rw [map_mul, map_natCast, CountingFieldsBounds.AbsoluteValueDualNumberTheory.LiftCondition_172.powerSeriesEqMvPolynomial_4]
  have hPolynomialGt : CycleTypeRingOfIntegersTheory.UnivFilterCondition_3 π
      fun b => Polynomial.aeval (z b) (Polynomial.C (K : ℚ) * R) := by
    intro a'
    simp only [subfieldInvFun, ← Finset.mul_sum, ← hLatticeEqHL, hSLeUniv a', mul_zero]
  have hPolynomialEqBy : ‖fun b => Polynomial.aeval (z b) (Polynomial.C (K : ℚ) * R)‖ < ‖z‖ := by
    have realInProof_40 : (K : ℝ) * (B : ℝ) ^ B < c := by exact_mod_cast hc
    refine (pi_norm_lt_iff hnz).mpr fun b => ?_
    calc ‖Polynomial.aeval (z b) (Polynomial.C (K : ℚ) * R)‖ = (K : ℝ) * ‖β (io b)‖ := by
          rw [subfieldInvFun, norm_mul, Complex.norm_natCast, hLatticeEqHL]
      _ ≤ (K : ℝ) * ((B : ℝ) ^ B * ‖z‖ * Λ) := mul_le_mul_of_nonneg_left (hspImpl _) (by positivity)
      _ = ((K : ℝ) * (B : ℝ) ^ B / c) * ‖z‖ := by rw [expInProof_162]; ring
      _ < 1 * ‖z‖ := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr realInProof_40) hnz
      _ = ‖z‖ := one_mul _
  have h₀ := hz.least _ hfinComp hPolynomialGt hPolynomialEqBy
  rw [subfieldInvFun, mul_eq_zero] at h₀
  have hR₀ : Polynomial.aeval (z 0) R = 0 :=
    h₀.resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hdvd : minpoly ℚ (z 0) ∣ R := minpoly.dvd ℚ (z 0) hR₀
  have hβ₀ : β = 0 := by
    funext a
    simp only [hβ, Pi.zero_apply]
    exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (hPolynomialIdentity_17 a)
  funext i
  have := congrFun hPolynomialUnivIdentity i
  rw [hβ₀, CountingFieldsBounds.AbsoluteValueDualNumberTheory.LiftCondition_172.polynomialUnivEqZero, Pi.zero_apply] at this
  exact_mod_cast this.symm

end ExplicitBounds.CountingFieldsBounds.TowerConstants
