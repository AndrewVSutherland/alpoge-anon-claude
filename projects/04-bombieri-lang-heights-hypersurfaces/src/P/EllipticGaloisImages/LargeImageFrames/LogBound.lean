module
public import P.EllipticGaloisImages.LargeImageFrames.Frame
public import P.EllipticGaloisImages.LargeImageFrames.RangeNatDegree
public import P.EllipticGaloisImages.LargeImageFrames.Subring
public import P.EllipticGaloisImages.LargeImageFrames.NormLeNatDegree
import P.EllipticGaloisImages.FrickeFunctions.SubringIdentity
import P.EllipticGaloisImages.TorsionQExpansions.Surjective

@[expose] public section

namespace Corollaries.LargeModPImage


open Polynomial UpperHalfPlane Real
open scoped MatrixGroups

private theorem prodLeMultiset {ι : Type*} (S : Finset ι) (g : ι → ℂ) {M : ℝ}
    (hM : 0 ≤ M) (hg : ∀ ψ ∈ S, ‖g ψ‖ ≤ M) (i : ℕ) :
    ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff i‖ ≤ (S.card.choose i : ℝ) * M ^ (S.card - i) := by
  classical
  induction S using Finset.induction_on generalizing i with
  | empty =>
    rcases i with _ | j
    · simp
    · simp [coeff_one]
  | insert a S ha ih =>
    have hS : ∀ ψ ∈ S, ‖g ψ‖ ≤ M := fun ψ h => hg ψ (Finset.mem_insert_of_mem h)
    have ha' : ‖g a‖ ≤ M := hg a (Finset.mem_insert_self a S)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, mul_comm]
    rcases i with _ | j
    · have h0 := ih hS 0
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at h0 ⊢
      rw [mul_coeff_zero]
      calc ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff 0 * (X - C (g a)).coeff 0‖
          = ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff 0‖ * ‖g a‖ := by simp
        _ ≤ M ^ S.card * M := mul_le_mul h0 ha' (norm_nonneg _) (pow_nonneg hM _)
        _ = M ^ (S.card + 1) := (pow_succ M _).symm
    · rw [coeff_mul_X_sub_C, Nat.choose_succ_succ, Nat.add_sub_add_right]
      have h1 := ih hS j
      have h2 := ih hS (j + 1)
      have h3 : (S.card.choose (j + 1) : ℝ) * M ^ (S.card - (j + 1)) * M ≤
          (S.card.choose (j + 1) : ℝ) * M ^ (S.card - j) := by
        by_cases hj : j + 1 ≤ S.card
        · rw [mul_assoc, ← pow_succ, Nat.sub_add_eq, Nat.sub_add_cancel (by omega)]
        · rw [Nat.choose_eq_zero_of_lt (by omega)]
          simp
      calc ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff j - (∏ ψ ∈ S, (X - C (g ψ))).coeff (j + 1) * g a‖
          ≤ ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff j‖ +
              ‖(∏ ψ ∈ S, (X - C (g ψ))).coeff (j + 1)‖ * ‖g a‖ := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul]
        _ ≤ (S.card.choose j : ℝ) * M ^ (S.card - j) +
              (S.card.choose (j + 1) : ℝ) * M ^ (S.card - (j + 1)) * M := by
            gcongr
        _ ≤ ((S.card.choose j + S.card.choose (j + 1) : ℕ) : ℝ) * M ^ (S.card - j) := by
            push_cast
            linarith

theorem logBound_312 {p : ℕ} [Fact p.Prime] (hp : 10 ^ 40 ≤ p)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → subringInProof_6 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → subringInProof_6 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : RedAlgebraMapMapAlgebraMapOnFunData t N A r b β n m R)
    (Q : Polynomial (MvPolynomial (Fin 2) (subringInProof_6 p))) (hQ : Q.Monic)
    (hφ : ∀ σ : subringInProof_6 p ≃+* subringInProof_6 p,
      ∃ φ : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p),
        (∀ ψ, ψ.det = t → (φ ψ).det = t) ∧
        ∀ z₁ z₂ : ℍ, Q.map (MvPolynomial.eval₂Hom ((subringInProof_6 p).subtype.comp σ.toRingHom)
            ![modularFormDiscriminant z₁, modularFormDiscriminant z₂]) =
          ∏ ψ ∈ Finset.univ.filter (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t),
            (X - C (R (φ ψ) z₁ z₂)))
    (E : Subfield ℂ) (hE : ∀ x ∈ subringInProof_6 p, x ∈ E) (x₀ x₁ y : E) (e : ℕ)
    (hdivImpl : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣
      (mvPolynomialEval_9 (subringInProof_121 p E hE) Q x₀).coeff i)
    (hy : (rangeNatDegree_5 (mvPolynomialEval_9 (subringInProof_121 p E hE) Q x₀) x₁ e).IsRoot y) (s : E →+* ℂ) :
    log ‖s y‖ ≤ 10 ^ 30 * ((2 * N : ℕ) : ℝ) * (log⁺ ‖s x₀‖ + log⁺ ‖s x₁‖ + log p ^ 3) := by
  classical
  obtain ⟨σ, hσ⟩ := subringIdentity_6 E hE s
  obtain ⟨φ, esymmInProof_3, hRangeMembership⟩ := hφ σ
  set S := Finset.univ.filter (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t) with hSdef
  set P := mvPolynomialEval_9 (subringInProof_121 p E hE) Q x₀ with hPdef
  have hSubringGtMvPolynomial : P.Monic := hQ.map _
  have hPdeg : P.natDegree = Q.natDegree := hQ.natDegree_map _
  set P' := P.map (mapRingHom s) with hCoeffInProof_26
  have hMonicIdentity : P'.Monic := hSubringGtMvPolynomial.map _
  have hNatDegreeIdentity_10 : P'.natDegree = Q.natDegree := by rw [hSubringGtMvPolynomial.natDegree_map, hPdeg]
  have hy' : (rangeNatDegree_5 P' (s x₁) e).IsRoot (s y) := by
    have := hy.map (f := s)
    rwa [mapRingHomIdentity_7] at this
  have logHeightLeFinrank : ∀ u : ℂ, (Polynomial.evalRingHom u).comp ((mapRingHom s).comp
      (MvPolynomial.eval₂Hom (Polynomial.C.comp (subringInProof_121 p E hE))
        ![Polynomial.C x₀, Polynomial.X])) =
      MvPolynomial.eval₂Hom ((subringInProof_6 p).subtype.comp σ.toRingHom) ![s x₀, u] := by
    intro u
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa [subringInProof_121] using hσ a.1 a.2
    · intro i
      fin_cases i <;> simp
  have hcoeff : ∀ i (z₀ z : ℍ), modularFormDiscriminant z₀ = s x₀ →
      (P'.coeff i).eval (modularFormDiscriminant z) = (∏ ψ ∈ S, (X - C (R (φ ψ) z₀ z))).coeff i := by
    intro i z₀ z h0
    rw [← hRangeMembership z₀ z, coeff_map, h0, ← logHeightLeFinrank (modularFormDiscriminant z)]
    rw [coeff_map, hPdef, mvPolynomialEval_9, coeff_map]
    rfl
  obtain ⟨z₀, hz₀⟩ := surjectiveInProof.1 (s x₀)
  have hAddLeS : Q.natDegree = S.card := by
    have h := congrArg Polynomial.natDegree (hRangeMembership z₀ z₀)
    rwa [hQ.natDegree_map, natDegree_finsetProd_X_sub_C_eq_card] at h
  have hSp : (S.card : ℝ) ≤ (p : ℝ) ^ 4 := by
    have : S.card ≤ p ^ 4 := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_univ]
      change Fintype.card (Fin 2 → Fin 2 → ZMod p) ≤ p ^ 4
      simp [ZMod.card, ← pow_mul]
    exact_mod_cast this
  set L := log⁺ ‖s x₀‖ + log⁺ ‖s x₁‖ + log 2 + log p ^ 3 with hLdef
  set M := exp (10 ^ 30 * N * L) with hMdefImpl
  have hM0Impl : 0 ≤ M := (exp_pos _).le
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have primeCondition_23 : ∀ z : ℍ, ‖modularFormDiscriminant z - s x₁‖ = 1 → ∀ ψ ∈ S, ‖R (φ ψ) z₀ z‖ ≤ M := by
    intro z hz ψ hψ
    have hdetImpl : (φ ψ).det = t := esymmInProof_3 ψ (Finset.mem_filter.1 hψ).2
    have heightLeFinrank := hR.size (φ ψ) z₀ z hdetImpl
    have hu : log⁺ ‖modularFormDiscriminant z‖ ≤ log⁺ ‖s x₁‖ + log 2 := by
      have hle : ‖modularFormDiscriminant z‖ ≤ ‖s x₁‖ + 1 := by
        calc ‖modularFormDiscriminant z‖ = ‖(modularFormDiscriminant z - s x₁) + s x₁‖ := by rw [sub_add_cancel]
          _ ≤ ‖modularFormDiscriminant z - s x₁‖ + ‖s x₁‖ := norm_add_le _    _
          _ = ‖s x₁‖ + 1 := by rw [hz, add_comm]
      calc log⁺ ‖modularFormDiscriminant z‖ ≤ log⁺ (‖s x₁‖ + 1) :=
            posLog_le_posLog (by linarith [norm_nonneg (modularFormDiscriminant z)]) hle
        _ ≤ log 2 + log⁺ ‖s x₁‖ + log⁺ 1 := posLog_add
        _ = log⁺ ‖s x₁‖ + log 2 := by rw [posLog_one]; ring
    by_cases h0 : R (φ ψ) z₀ z = 0
    · rw [h0, norm_zero]
      exact hM0Impl
    · rw [← exp_log (norm_pos_iff.2 h0), hMdefImpl]
      apply exp_le_exp.2
      rw [hz₀] at heightLeFinrank
      refine heightLeFinrank.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [hLdef]
      linarith
  have blowupInProof : ∀ i, (X - C (s x₁)) ^ ((P'.natDegree - i) * e) ∣ P'.coeff i := by
    intro i
    rw [hNatDegreeIdentity_10, hCoeffInProof_26, coeff_map, coe_mapRingHom]
    simpa [Polynomial.map_pow, Polynomial.map_sub] using Polynomial.map_dvd s (hdivImpl i)
  have encardEuclideanGeometry : ∀ i (u : ℂ), ‖u - s x₁‖ = 1 →
      ‖(P'.coeff i).eval u‖ ≤ (P'.natDegree.choose i : ℝ) * M ^ (P'.natDegree - i) := by
    intro i u hu
    obtain ⟨z, rfl⟩ := surjectiveInProof.1 u
    rw [hcoeff i z₀ z hz₀, hNatDegreeIdentity_10, hAddLeS]
    exact prodLeMultiset S _ hM0Impl (primeCondition_23 z hu) i
  have hbound := normLeNatDegree hMonicIdentity (s x₁) e M hM0Impl blowupInProof encardEuclideanGeometry (s y) hy'
  rw [hNatDegreeIdentity_10, hAddLeS] at hbound
  have hPBound_5 : (8 : ℝ) ≤ p := by
    have : 8 ≤ p := le_trans (by norm_num) hp
    exact_mod_cast this
  have hLogEqLogNonneg_2 : 2 ≤ log p := by
    have h8Impl : log 8 = 3 * log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
    have := log_le_log (by norm_num) hPBound_5
    linarith [log_two_gt_d9]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hR.pos.1
  have hA : 0 ≤ log⁺ ‖s x₀‖ := posLog_nonneg
  have hB : 0 ≤ log⁺ ‖s x₁‖ := posLog_nonneg
  have hl2Impl : log 2 < 1 := by linarith [log_two_lt_d9]
  have hLogEqLogNonneg : 0 < log 2 := by linarith [log_two_gt_d9]
  have hRHSImpl : 0 ≤ 10 ^ 30 * ((2 * N : ℕ) : ℝ) * (log⁺ ‖s x₀‖ + log⁺ ‖s x₁‖ + log p ^ 3) := by
    positivity
  by_cases hsy : s y = 0
  · rw [hsy, norm_zero, log_zero]
    exact hRHSImpl
  have hpos : 0 < ‖s y‖ := norm_pos_iff.2 hsy
  have hp0 : (0 : ℝ) < p := by linarith
  calc log ‖s y‖ ≤ log (2 * (p : ℝ) ^ 4 * M) := by
        refine log_le_log hpos (hbound.trans ?_)
        gcongr
    _ = log 2 + 4 * log p + 10 ^ 30 * N * L := by
        rw [log_mul (by positivity) (exp_pos _).ne', log_mul (by norm_num) (by positivity),
          log_pow, log_exp]
        push_cast
        ring
    _ ≤ 10 ^ 30 * ((2 * N : ℕ) : ℝ) * (log⁺ ‖s x₀‖ + log⁺ ‖s x₁‖ + log p ^ 3) := by
        rw [hLdef]
        push_cast
        have hsq : 4 ≤ log p ^ 2 := by nlinarith
        have hp3 : 4 * log p ≤ log p ^ 3 := by
          have := mul_le_mul_of_nonneg_right hsq (by linarith : (0 : ℝ) ≤ log p)
          linarith [show log p ^ 3 = log p ^ 2 * log p by ring]
        have hLogIdentity_292 : 8 ≤ log p ^ 3 := by linarith
        have hK : (2 : ℝ) ≤ 10 ^ 30 * N := by nlinarith
        have hK0 : (0 : ℝ) ≤ 10 ^ 30 * N := by linarith
        have f1 := mul_le_mul_of_nonneg_left hp3 hK0
        have f2 := mul_le_mul_of_nonneg_left hLogIdentity_292 hK0
        have f3Impl := mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ log p)
        have f4 := mul_le_mul_of_nonneg_left hl2Impl.le hK0
        have f5 : 0 ≤ 10 ^ 30 * (N : ℝ) * (log⁺ ‖s x₀‖ + log⁺ ‖s x₁‖) := by positivity
        nlinarith

end Corollaries.LargeModPImage
