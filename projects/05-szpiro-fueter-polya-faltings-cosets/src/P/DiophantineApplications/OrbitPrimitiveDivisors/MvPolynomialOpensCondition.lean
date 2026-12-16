module
public import P.DiophantineApplications.OrbitPrimitiveDivisors.FinrankConditionCondition
public import P.DiophantineApplications.OrbitPrimitiveDivisors.FormHomogeneous
public import P.DiophantineApplications.OrbitPrimitiveDivisors.MvPolynomialSucc

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open NumberField IsDedekindDomain Polynomial AbcStatement Arithmetic.V.EffectiveForm FormMvPolynomialHomogeneousFormData

variable {F : Type} [Field F] [NumberField F]

private lemma valuationLeOne_10 {v : HeightOneSpectrum (𝓞 F)} {p : F[X]} {a : F}
    (hp : ∀ k, v.valuation F (p.coeff k) ≤ 1) (ha : v.valuation F a ≤ 1) :
    v.valuation F (p.eval a) ≤ 1 := by
  rw [Polynomial.eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun k _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hp k) (pow_le_one' ha k)

private lemma valuationEqOne_99 {v : HeightOneSpectrum (𝓞 F)} {A B u w : F[X]} {a : F}
    (hrootsInProof_8 : u * A + w * B = 1) (hu : ∀ k, v.valuation F (u.coeff k) ≤ 1)
    (hw : ∀ k, v.valuation F (w.coeff k) ≤ 1) (hB : ∀ k, v.valuation F (B.coeff k) ≤ 1)
    (ha : v.valuation F a ≤ 1) (hA : v.valuation F (A.eval a) < 1) :
    v.valuation F (B.eval a) = 1 := by
  have h₁ : u.eval a * A.eval a + w.eval a * B.eval a = 1 := by
    simpa using congrArg (Polynomial.eval a) hrootsInProof_8
  have hlt : v.valuation F (u.eval a * A.eval a) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' (valuationLeOne_10 hu ha)).trans_lt hA
  have h₂ : v.valuation F (w.eval a * B.eval a) = 1 := by
    rw [← Valuation.map_one_sub_of_lt _ hlt, ← h₁, add_sub_cancel_left]
  rw [map_mul] at h₂
  exact le_antisymm (valuationLeOne_10 hB ha)
    (h₂.symm.le.trans (mul_le_of_le_one_left' (valuationLeOne_10 hw ha)))

private lemma powBoundInProof_614 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    2 * (6 * (G^[4] g + 1)) * G^[4] g ≤ G' g := by
  have hG := hL.1
  have h₆ : 6 ≤ G^[4] g := hG.up (le_trans (by norm_num) (hG.powBoundInProof_7 g)) (by norm_num)
  have h₁ : G^[4] g + 1 ≤ G^[5] g := hG.add_memInProof le_rfl (by omega)
  have h₂ : 6 * (G^[4] g + 1) ≤ G^[6] g := hG.mulLeMax (hG.up h₆ (by norm_num)) h₁
  have h₃ : 2 * (6 * (G^[4] g + 1)) ≤ G^[7] g :=
    hG.mulLeMax (hG.up (show 2 ≤ G^[4] g by omega) (by norm_num)) h₂
  exact hL.le (hG.mulLeMax h₃ (hG.up le_rfl (by norm_num))) (by norm_num)

theorem mvPolynomialOpensCondition : LiftCondition_173 := by
  classical
  intro G G' hL hBad hNe originInProof hDiv hDerivativeIdentity_7 evenIffTwoDvd g F _ _ d f β i P Q hd hf hβ hi hSubringGtMvPolynomial hPQ hcop
  have hG := hL.1
  set T := pNeTotalDegree (f.mvPolynomialInProof_110 β i) with hSubmatrixSucc
  set B := pNeTotalDegree (f.mvPolynomialInProof_90 i 1) with maxInProof_117
  obtain ⟨hEqInProof_35, hBBound_6⟩ := originInProof g F d f β i hf hβ hi
  have hPb : OpensCondition (G (G g)) P := hDiv (G g) F T P (hNe F d f β i hd) hEqInProof_35 hSubringGtMvPolynomial ⟨Q, hPQ⟩
  have hQb : OpensCondition (G (G (G g))) Q :=
    evenIffTwoDvd (G (G g)) F P Q hSubringGtMvPolynomial.ne_zero hPb (hPQ ▸ hEqInProof_35.mono (hG.bLePow 1 (G g)))
  obtain ⟨u₁, w₁, hu₁, hw₁, hb₁⟩ :=
    hDerivativeIdentity_7 (G (G (G g))) F P Q (hPb.mono (hG.bLePow 1 _)) hQb hcop
  obtain ⟨lamSubmodule, w₂, hu₂, hw₂, hb₂⟩ := hDerivativeIdentity_7 (G g) F T B hEqInProof_35 hBBound_6 (isCoprimeMvPolynomial f β i)
  set K := G^[4] g with hK
  have hle (j : ℕ) (hj : j ≤ 4) : G^[j] g ≤ K := hG.powLeSize hj le_rfl
  let p : Fin 6 → F[X] := ![Q, B, u₁, w₁, lamSubmodule, w₂]
  have hp : ∀ j, OpensCondition K (p j) := by
    intro j
    fin_cases j
    · exact hQb.mono (hle 3 (by norm_num))
    · exact hBBound_6.mono (hle 1 (by norm_num))
    · exact hu₁
    · exact hw₁
    · exact hu₂.mono (hle 2 (by norm_num))
    · exact hw₂.mono (hle 2 (by norm_num))
  let Y : Finset F := (Finset.univ ×ˢ Finset.range (K + 1)).image fun matrixIdentityEqToP => (p matrixIdentityEqToP.1).coeff matrixIdentityEqToP.2
  have hCardEqBy_33 : Y.card ≤ 6 * (K + 1) :=
    Finset.card_image_le.trans (by simp [Finset.card_product])
  have hByIdentity_65 : ∀ y ∈ Y, ht y ≤ (K : ℝ) := by
    intro y hy
    obtain ⟨⟨j, k⟩, -, rfl⟩ := Finset.mem_image.1 hy
    exact (hp j).2 k
  obtain ⟨S, hS, hInfInProof_3⟩ := hBad F Y K hByIdentity_65
  refine ⟨S, ?_, fun v hvImpl a ha hPa hValuation_17 => ?_⟩
  · calc logIdeal_2 S ≤ 2 * Y.card * (K : ℝ) := hS
      _ ≤ 2 * ((6 * (K + 1) : ℕ) : ℝ) * K := by gcongr
      _ = ((2 * (6 * (K + 1)) * K : ℕ) : ℝ) := by push_cast; ring
      _ ≤ G' g := by exact_mod_cast powBoundInProof_614 hL g
  have hint (j : Fin 6) (k : ℕ) : v.valuation F ((p j).coeff k) ≤ 1 := by
    by_cases h0 : (p j).coeff k = 0
    · simp [h0]
    refine (hInfInProof_3 v hvImpl _ (Finset.mem_image.2 ⟨(j, k), ?_, rfl⟩) h0).le
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2
      (Nat.lt_succ_of_le ((le_natDegree_of_ne_zero h0).trans (hp j).1))⟩
  have hQa : v.valuation F (Q.eval a) = 1 :=
    valuationEqOne_99 hb₁ (hint 2) (hint 3) (hint 0) ha hPa
  have hEqInProof_37 : v.valuation F (T.eval a) = v.valuation F (P.eval a) := by
    rw [hPQ, eval_mul, map_mul, hQa, mul_one]
  have hOneLePow : v.valuation F (B.eval a) = 1 :=
    valuationEqOne_99 hb₂ (hint 4) (hint 5) (hint 1) ha (hEqInProof_37 ▸ hPa)
  have hx := mvPolynomialSucc_2 F d f i ![a, 1]
  have h₁ : (f.apply^[i] ![a, 1]) 1 = B.eval a := by
    rw [hx, maxInProof_117, evalIdentity_155]
  have h₀ : (f.apply^[i] ![a, 1]) 0 - β * (f.apply^[i] ![a, 1]) 1 = T.eval a := by
    rw [hx, hSubmatrixSucc, evalIdentity_155]
    simp [mvPolynomialInProof_110]
  have hx₁ : (f.apply^[i] ![a, 1]) 1 ≠ 0 := fun h => by simp [h₁ ▸ h] at hOneLePow
  refine ⟨by rw [SupportedCondition, h₀, h₁, hOneLePow, hEqInProof_37]; exact hPa, fun y hy => ?_⟩
  rw [← mul_div_cancel_right₀ β hx₁, ← sub_div, map_div₀, h₀, h₁, hOneLePow, div_one, hEqInProof_37]
  exact hValuation_17 y hy

end Corollaries.EffectiveNumberFieldBounds
