import P.AbcPolynomialMethod.ExplicitFieldCounting.BirationalData2
import P.AbcPolynomialMethod.ExplicitFieldCounting.ComputableIterate

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory
namespace AbsoluteValueDualNumberTheory
open Arithmetic.V.PadicNormVectorTheory.AbsoluteValueDualNumberTheory
open Arithmetic.V.EffectiveForm

namespace LiftCondition_172

theorem aevalIdentity_27 {σ A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (e : σ → A)
    (f : MvPolynomial σ ℤ) : MvPolynomial.aeval (φ ∘ e) f = φ (MvPolynomial.aeval e f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem filterIdentity_28 {σ A A' : Type} [Fintype σ] [CommRing A] [CommRing A']
    (φ : A →+* A') (e v : σ → A)
    (f : MvPolynomial σ ℤ) : filterInProof_3 (φ ∘ e) (φ ∘ v) f = φ (filterInProof_3 e v f) := by
  simp only [filterInProof_3, map_sum, map_mul, aevalIdentity_27, Function.comp_apply]

theorem filterIdentity_6 {σ A : Type} [Fintype σ] [DecidableEq σ] [CommRing A] (e v : σ → A) (j : σ) :
    filterInProof_3 e v (MvPolynomial.X j) = v j := by
  unfold filterInProof_3
  rw [Finset.sum_eq_single j]
  · simp [MvPolynomial.pderiv_X]
  · intro i _ hi
    simp [MvPolynomial.pderiv_X, Pi.single_apply, Ne.symm hi]
  · simp

theorem filterIdentity_14 {σ ι A : Type} [Fintype σ] [CommRing A] (e v : σ → A) (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) : filterInProof_3 e v (∑ i ∈ s, f i) = ∑ i ∈ s, filterInProof_3 e v (f i) := by
  simp only [filterInProof_3, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem padicNormMvPolynomial {σ : Type} [Fintype σ] {M M' : ℕ} {e v : σ → ℚ} {f : MvPolynomial σ ℤ}
    (h : PrimePadicNormCondition M e v f) (hM : M' ∣ M) : PrimePadicNormCondition M' e v f := by
  intro q hq
  have h₁ := h q hq
  have hn : 0 ≤ padicNorm q (MvPolynomial.aeval e f) := padicNorm.nonneg _
  have hq₁ : (1 : ℚ) ≤ q := by exact_mod_cast hq.one_lt.le
  by_cases hc : q ∣ M' ∨ padicNorm q (MvPolynomial.aeval e f) = 1
  · have hc' : q ∣ M ∨ padicNorm q (MvPolynomial.aeval e f) = 1 := hc.imp_left fun h' => h'.trans hM
    rw [if_pos hc]
    rwa [if_pos hc'] at h₁
  · rw [if_neg hc]
    split_ifs at h₁ <;> (try simp only [Nat.cast_one, mul_one] at h₁) <;> nlinarith

theorem addLeFactorial_6 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    G (g + 2) ≤ G' g ∧ (G (g + 2)).factorial * G (g + 2) ^ G (g + 2) < G' g := by
  have h := hG.1
  have h₁ : G (g + 2) ≤ G^[2] g := h.powBoundInProof_4 (i := 1) (show g + 2 ≤ G^[1] g from h.addBound_4 g)
  have h₂ : (G (g + 2)).factorial * G (g + 2) ^ G (g + 2) ≤ G^[4] g :=
    h.mulLeMax (h.factorialLeExp h₁) (h.derivIdealSheafIterate_pow_le h₁ h₁)
  have h₃ : G^[4] g < G^[4 + 1] g := by
    have := h.valuationStrictBound_2 (G^[4] g)
    rwa [← Function.iterate_succ_apply' G 4 g] at this
  have h₄ := hG.le (Nat.succ_le_of_lt h₃) (by norm_num)
  exact ⟨hG.le h₁ (by norm_num), by omega⟩

theorem xIdentity_94 {d : ℕ} {K : Type} [Field K] (c : Fin d → K) (x : K)
    (h : (∏ a, (Polynomial.X - Polynomial.C (c a))).eval x = 0) : ∃ a, c a = x := by
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨a, -, ha⟩ := h
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at ha
  exact ⟨a, ha.symm⟩

theorem polynomialEqZero_6 {d : ℕ} {K : Type} [Field K] (c : Fin d → K) (a : Fin d) :
    (∏ b, (Polynomial.X - Polynomial.C (c b))).eval (c a) = 0 := by
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)

theorem powerSeriesEqMvPolynomial_4 {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    (τ : K →+* L) (x : K)
    (R : Polynomial ℚ) : τ (Polynomial.aeval x R) = Polynomial.aeval (τ x) R := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1
  exact Subsingleton.elim _ _

theorem normIdentity_36 (q : ℚ) : ‖(q : ℂ)‖ = |(q : ℝ)| := by
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

theorem polynomialUnivEqZero {d : ℕ} {A : Type} [CommRing A] (z : Fin d → A) : AbsoluteValueDualNumberTheory.polynomialUniv z 0 = 0 := by
  funext i
  simp [AbsoluteValueDualNumberTheory.polynomialUniv]

end LiftCondition_172

open LiftCondition_172 in
theorem liftCondition_130 : AbsoluteValueDualNumberTheory.LiftCondition_172 := by
  intro bGt powDvdIdeal algebraMapPolynomial minpolyHPdef G G' hG bGtMinpolyHPdef minpolyHPdef_2 g n m π z hn hz
  set P := minpoly ℚ (z 0) with hP
  set d := P.natDegree with hd
  intro v hvImpl
  set B := G (g + 2) with hB
  obtain ⟨hBle, hNatDegreeIdentity_8⟩ := addLeFactorial_6 hG g
  have hToRealEqENNReal_2 : 0 < B := lt_of_lt_of_le (by omega) (hG.1.addBound_4 (g + 2))
  have hByIdentity_385 : (1 : ℝ) < G' g := by
    have : 1 < G' g := lt_of_lt_of_le (by have := hG.1.addBound_4 (g + 2); omega) hBle
    exact_mod_cast this
  have hint : IsIntegral ℤ (z 0) := hz.integral
  have hIsIntegralGt : IsIntegral ℚ (z 0) := hint.tower_top
  obtain ⟨F, _, _, τ, subringInProof_18, hinj, hsplit⟩ := minpolyHPdef (z 0) d hIsIntegralGt rfl
  obtain ⟨zc, hzcImpl⟩ : ∃ zc : Fin d → ℂ, zc = fun a => τ (subringInProof_18 a) := ⟨_, rfl⟩
  have hSubringIdentity_28 : ∀ a, zc a = τ (subringInProof_18 a) := fun a => by rw [hzcImpl]
  have hAlgebraMapEqPolynomial_2 : P.map (algebraMap ℚ ℂ) = ∏ a, (Polynomial.X - Polynomial.C (zc a)) := by
    have hAlgebraMapIdentity_16 : τ.comp (algebraMap ℚ F) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    rw [← hAlgebraMapIdentity_16, ← Polynomial.map_map, hsplit, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hSubringIdentity_28]
  have hPolynomialIdentity_17 : ∀ a, Polynomial.aeval (zc a) P = 0 := fun a => by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hAlgebraMapEqPolynomial_2]
    exact polynomialEqZero_6 zc a
  have hZModEqSpan : ∀ b, ∃ a, zc a = z b := fun b => by
    apply xIdentity_94
    rw [← hAlgebraMapEqPolynomial_2, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (hz.conjugate (z b)).mpr ⟨b, rfl⟩
  choose io inlInProof_59 using hZModEqSpan
  have hcz : ∀ a, ∃ b, z b = zc a := fun a => (hz.conjugate (zc a)).mp (hPolynomialIdentity_17 a)
  choose finValuation hjb using hcz
  have hInjectiveIdentity_8 : Function.Injective zc := by rw [hzcImpl]; exact τ.injective.comp hinj
  have hdn : d ≤ n + 1 := by
    have : Function.Injective finValuation := fun a a' h => hInjectiveIdentity_8 (by rw [← hjb, ← hjb, h])
    simpa using Fintype.card_le_of_injective finValuation this
  have torsionPoints : d ≤ g + 2 := by omega
  have hsep : P.Separable := (minpoly.irreducible hIsIntegralGt).separable
  obtain ⟨R, hR⟩ := algebraMapPolynomial d P v hsep
  obtain ⟨β, hβ⟩ : ∃ β : Fin d → ℂ, β = fun a => Polynomial.aeval (zc a) R := ⟨_, rfl⟩
  have hPolynomialUnivIdentity : AbsoluteValueDualNumberTheory.polynomialUniv zc β = fun i => (v i : ℂ) := by rw [hβ]; exact hR ℂ zc hAlgebraMapEqPolynomial_2
  have hMatrixEqCoeff : AbsoluteValueDualNumberTheory.matrixInProof_74 zc = fun i : Fin d => ((P.coeff i : ℚ) : ℂ) := by
    funext i
    simp only [AbsoluteValueDualNumberTheory.matrixInProof_74]
    rw [← hAlgebraMapEqPolynomial_2, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have hMatrixEqCoeff_2 : AbsoluteValueDualNumberTheory.matrixInProof_74 subringInProof_18 = fun i : Fin d => ((P.coeff i : ℚ) : F) := by
    funext i
    simp only [AbsoluteValueDualNumberTheory.matrixInProof_74]
    rw [← hsplit, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have hLatticeEqHL : ∀ b, β (io b) = Polynomial.aeval (z b) R := fun b => by simp only [hβ, inlInProof_59]
  set w := NormedField.toAbsoluteValue ℂ with starInProof_8
  have hw : ∀ x : ℂ, w x = ‖x‖ := fun _ => rfl
  have primeFactorsInProof_6 : AbsoluteValueDualNumberTheory.lamInProof w B (1 / B) := (powDvdIdeal B hToRealEqENNReal_2).1
  set Λ : ℝ := 1 / G' g with expInProof_162
  have hΛ : 0 ≤ Λ := by positivity
  have hDivLtOneIdentity : Λ < 1 := by rw [expInProof_162, div_lt_one (by linarith)]; exact hByIdentity_385
  have hkeyImpl : ∀ f, Bounded B f →
      w (filterInProof_3 (AbsoluteValueDualNumberTheory.matrixInProof_74 zc) (AbsoluteValueDualNumberTheory.polynomialUniv zc β) f) ≤ Λ * w
          (MvPolynomial.aeval (AbsoluteValueDualNumberTheory.matrixInProof_74 zc) f) := by
    intro f hf
    have hf' : Bounded (G' g) f := (bGt (Fin d) (Fin d) B (G' g) f 0).1 hBle hf
    obtain ⟨h₁, -⟩ := hvImpl f hf'
    have e₁ : filterInProof_3 (fun i : Fin d => ((P.coeff i : ℚ) : ℂ)) (fun i : Fin d => ((v i : ℚ) : ℂ)) f =
        ((filterInProof_3 (fun i : Fin d => P.coeff i) v f : ℚ) : ℂ) := filterIdentity_28 (Rat.castHom ℂ) _ v f
    have e₂ : MvPolynomial.aeval (fun i : Fin d => ((P.coeff i : ℚ) : ℂ)) f =
        ((MvPolynomial.aeval (fun i : Fin d => P.coeff i) f : ℚ) : ℂ) :=
            aevalIdentity_27 (Rat.castHom ℂ) _ f
    rw [hMatrixEqCoeff, hPolynomialUnivIdentity, e₁, e₂, hw, hw, normIdentity_36, normIdentity_36]
    have h₂ : ((G' g : ℚ) : ℝ) * |((filterInProof_3 (fun i : Fin d => P.coeff i) v f : ℚ) : ℝ)| ≤
        |((MvPolynomial.aeval (fun i : Fin d => P.coeff i) f : ℚ) : ℝ)| := by
      rw [← Rat.cast_abs, ← Rat.cast_abs, ← Rat.cast_mul]
      exact_mod_cast h₁
    rw [expInProof_162, one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]
    push_cast at h₂
    linarith
  have hSLeUniv : ∀ a', ∑ b ∈ Finset.univ.filter (fun b => π b = a'), β (io b) = 0 := by
    intro a'
    have hs : (Finset.univ.filter (fun b => π b = a')).card ≤ n + 1 :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hx₁ := ((bGt (Fin d) (Fin (n + 1)) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      (Finset.univ.filter (fun b => π b = a')) (fun b => MvPolynomial.X (io b))
      (fun b _ => (bGt (Fin d) (Fin (n + 1)) 1 1 0 0).2.2.1 (io b))).1
    have hx : Bounded (g + 2) (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X
        (R := ℤ) (io b)) :=
      (bGt (Fin d) (Fin d) _ _ _ 0).1 (by omega) hx₁
    have hvalImpl : MvPolynomial.aeval zc
        (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X (R := ℤ) (io b)) = 0 := by
      simp only [map_sum, MvPolynomial.aeval_X, inlInProof_59]
      exact hz.fibre a'
    have halImpl : filterInProof_3 zc β (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X
        (R := ℤ) (io b)) =
        ∑ b ∈ Finset.univ.filter (fun b => π b = a'), β (io b) := by
      simp only [filterIdentity_14, filterIdentity_6]
    by_contra hNeInProof
    rw [← halImpl] at hNeInProof
    have h₁ := bGtMinpolyHPdef (g + 2) d ℂ w (1 / B) Λ zc β _ ((B : ℂ) ^ B / filterInProof_3 zc β
      (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X (R := ℤ) (io b))) torsionPoints hx
          primeFactorsInProof_6 hInjectiveIdentity_8 hΛ hkeyImpl
      (by rw [hvalImpl, mul_zero, map_zero]; exact zero_le_one)
    rw [div_mul_cancel₀ _ hNeInProof, hw, norm_pow, Complex.norm_natCast, ← mul_pow, one_div,
      inv_mul_cancel₀ (by exact_mod_cast hToRealEqENNReal_2.ne'), one_pow] at h₁
    linarith
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr fun h => hz.ne (by simpa using congrFun h 0)
  have hspImpl : ∀ a, ‖β a‖ ≤ (B : ℝ) ^ B * ‖z‖ * Λ := by
    intro a
    have hX : Bounded (g + 2) (MvPolynomial.X a : MvPolynomial (Fin d) ℤ) :=
      (bGt (Fin d) (Fin d) 1 (g + 2) (MvPolynomial.X a) 0).1 (by omega)
          ((bGt (Fin d) (Fin d) 1 1 0 0).2.2.1 a)
    have hle : w ((‖z‖ : ℂ)⁻¹ * MvPolynomial.aeval zc (MvPolynomial.X (R := ℤ) a)) ≤ 1 := by
      rw [MvPolynomial.aeval_X, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_norm, ← hjb a,
        inv_mul_le_iff₀ hnz, mul_one]
      exact norm_le_pi_norm z (finValuation a)
    have h₁ := bGtMinpolyHPdef (g + 2) d ℂ w (1 / B) Λ zc β _ _ torsionPoints hX primeFactorsInProof_6 hInjectiveIdentity_8 hΛ hkeyImpl hle
    rw [filterIdentity_6, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm, one_div,
        inv_pow] at h₁
    have hc : (0 : ℝ) < (B : ℝ) ^ B := by positivity
    calc ‖β a‖ = ((B : ℝ) ^ B * ‖z‖) * (((B : ℝ) ^ B)⁻¹ * (‖z‖⁻¹ * ‖β a‖)) := by field_simp
      _ ≤ ((B : ℝ) ^ B * ‖z‖) * Λ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  obtain ⟨a₀, ha₀⟩ : ∃ a, zc a = z 0 := ⟨io 0, inlInProof_59 0⟩
  have hIsIntegralEqBy_15 : ∀ b, IsIntegral ℤ (subringInProof_18 b) := by
    intro b
    have hZImpl := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
    refine ⟨minpoly ℤ (z 0), minpoly.monic hint, ?_⟩
    have h₀ : Polynomial.eval (subringInProof_18 b) (P.map (algebraMap ℚ F)) = 0 := by
      rw [hsplit]; exact polynomialEqZero_6 subringInProof_18 b
    rw [hP, hZImpl, Polynomial.map_map, Polynomial.eval_map] at h₀
    rwa [show (algebraMap ℚ F).comp
        (algebraMap ℤ ℚ) = algebraMap ℤ F from RingHom.ext_int _ _] at h₀
  have hradImpl : CycleTypeRingOfIntegersTheory.PrimeIsIntegralCondition m (τ (subringInProof_18 a₀)) := by rw [← hSubringIdentity_28, ha₀]; exact hz.radical
  have hVolumeIdentity_2 : ∀ f, Bounded B f → PrimePadicNormCondition (m * B.factorial)
      (fun i : Fin d => P.coeff i) v f := fun f hf =>
    padicNormMvPolynomial (hvImpl f ((bGt (Fin d) (Fin d) _ _ f 0).1 hBle hf)).2
      (mul_dvd_mul_left m (Nat.factorial_dvd_factorial hBle))
  have hI := minpolyHPdef_2 (g + 2) d m F τ subringInProof_18 R
      (fun i : Fin d => P.coeff i) v a₀ torsionPoints hinj hIsIntegralEqBy_15 hradImpl hMatrixEqCoeff_2
    (hR F subringInProof_18 hsplit) hVolumeIdentity_2
  have subfieldInvFun : ∀ x : ℂ, Polynomial.aeval x (Polynomial.C (B.factorial : ℚ) * R) =
      (B.factorial : ℂ) * Polynomial.aeval x R := fun x => by simp
  have hfinComp : IsIntegral ℤ (Polynomial.aeval (z 0) (Polynomial.C (B.factorial : ℚ) * R)) := by
    have := hI.map τ.toIntAlgHom
    rw [subfieldInvFun, ← ha₀, hSubringIdentity_28]
    convert this using 1
    show _ = τ (_ * _)
    rw [map_mul, map_natCast, powerSeriesEqMvPolynomial_4]
  have hPolynomialGt : CycleTypeRingOfIntegersTheory.UnivFilterCondition_3 π fun b => Polynomial.aeval (z b)
      (Polynomial.C (B.factorial : ℚ) * R) := by
    intro a'
    simp only [subfieldInvFun, ← Finset.mul_sum, ← hLatticeEqHL, hSLeUniv a', mul_zero]
  have hPolynomialEqBy : ‖fun b => Polynomial.aeval (z b) (Polynomial.C (B.factorial : ℚ) * R)‖ < ‖z‖ := by
    have realInProof_40 : (B.factorial : ℝ) * (B : ℝ) ^ B < G' g := by exact_mod_cast hNatDegreeIdentity_8
    refine (pi_norm_lt_iff hnz).mpr fun b => ?_
    calc ‖Polynomial.aeval (z b) (Polynomial.C (B.factorial : ℚ) * R)‖ =
          (B.factorial : ℝ) * ‖β (io b)‖ := by
          rw [subfieldInvFun, norm_mul, Complex.norm_natCast, hLatticeEqHL]
      _ ≤ (B.factorial : ℝ) * ((B : ℝ) ^ B * ‖z‖ * Λ) :=
          mul_le_mul_of_nonneg_left (hspImpl _) (by positivity)
      _ = ((B.factorial : ℝ) * (B : ℝ) ^ B / G' g) * ‖z‖ := by rw [expInProof_162]; ring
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
  rw [hβ₀, polynomialUnivEqZero, Pi.zero_apply] at this
  exact_mod_cast this.symm

end ExplicitBounds.CountingFieldsBounds.AbsoluteValueDualNumberTheory
