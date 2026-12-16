module
public import P.ThetaNullHeights.SiegelMatrices.MvPolynomialMatrixCondition
public import P.EffectiveHeightBounds.DiscriminantHeightBounds.LogBoundCard
public import P.ThetaNullHeights.SiegelMatrices.ConeEqn
public import P.ThetaNullHeights.SiegelMatrices.MatrixSiegelCondition
public import P.EffectiveHeightBounds.WittVectorHeights.HeightEqFinrank
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftPositivityCondition_2
open MvPolynomial Arithmetic.V.EffectiveForm NumberField Height Module Matrix

theorem mvPolynomialIdentity_7 {σ A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (z : σ → A)
    (P : MvPolynomial σ ℤ) : φ (aeval z P) = aeval (φ ∘ z) P := by
  change φ (eval₂ (algebraMap ℤ A) z P) = eval₂ (algebraMap ℤ B) (φ ∘ z) P
  rw [eval₂_comp_left, Subsingleton.elim (φ.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

theorem finrankLeProd {K E ι : Type*} [Field K] [Field E] [Algebra K E] (v : ι → E) (d : ι → ℕ)
    (h : ∀ j, ∃ p : Polynomial K, p.Monic ∧ p.natDegree ≤ d j ∧ Polynomial.aeval (v j) p = 0)
    (s : Finset ι) : finrank K (IntermediateField.adjoin K (v '' s)) ≤ ∏ j ∈ s, d j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty,
      IntermediateField.finrank_bot, Finset.prod_empty]
  | insert j s hj ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, IntermediateField.adjoin_union,
      Finset.prod_insert hj]
    refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ ih)
    obtain ⟨p, hp, hpd, hpx⟩ := h j
    rw [IntermediateField.adjoin.finrank ⟨p, hp, by rwa [Polynomial.aeval_def] at hpx⟩]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min K (v j) hp hpx)).trans hpd

theorem updateIdentity_20 {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (E₀ : Fin g → CharZeroDerivationRankGermData g M)
    (h : matrixDet_5 M τ E₀ ≠ 0) (t : ℂ) (ht : t ≠ 0) : ∃ Λ : Matrix (Fin g) (Fin g) ℂ, ∀ e,
      (fun j => prodCexp {j} M τ 0 e) =
        (fun j => t * matrixDet_5 M τ (Function.update E₀ j e)) ᵥ* Λ := by
  classical
  set A : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i j => prodCexp {j} M τ 0 (E₀ i) with hA
  have hdetImpl : A.det ≠ 0 := h
  refine ⟨(t * A.det)⁻¹ • A, fun e => ?_⟩
  set u : Fin g → ℂ := fun j => prodCexp {j} M τ 0 e with hu
  have mulLeAdd : ∀ j, matrixDet_5 M τ (Function.update E₀ j e) = (A.updateRow j u).det := by
    intro j
    unfold matrixDet_5
    congr 1
    ext a b
    by_cases hab : a = j
    · subst hab; simp [A, u]
    · simp [A, u, Function.update_of_ne hab, Matrix.updateRow_ne hab]
  have hc : (fun j => t * matrixDet_5 M τ (Function.update E₀ j e)) = t • Aᵀ.cramer u := by
    funext j
    rw [mulLeAdd, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, Matrix.updateCol_transpose,
      Matrix.det_transpose]
  rw [hc, Matrix.vecMul_smul, Matrix.smul_vecMul, ← Matrix.mulVec_transpose, Matrix.mulVec_cramer,
    Matrix.det_transpose, smul_smul, smul_smul]
  have : (t * A.det)⁻¹ * (t * A.det) = 1 := inv_mul_cancel₀ (mul_ne_zero ht hdetImpl)
  rw [mul_assoc, this, one_smul]

theorem arithmeticAbelianHeights_196 {E F : Type} [Fintype E] [Field F] [NumberField F] {g : ℕ} {H : E → Fin g → F} {D : ℕ}
    {A A' : ℝ} (h : MvPolynomialIsHomogeneousCondition_10 H D A') (hA : A ≤ A') : MvPolynomialIsHomogeneousCondition_10 H D A :=
  fun Ψ hΨ hD => hA.trans (h Ψ hΨ hD)

theorem hstInProof {𝒞 : Cone} {N N' : ℕ} (h : 𝒞.CardEqnCondition N) (hN : N ≤ N') : 𝒞.CardEqnCondition N' := by
  obtain ⟨rangeEqTop, q, hspanImpl, hcard, submoduleSpanInProof_54, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, hConeMemRange⟩ := h
  have hN' : ((N : ℤ)) ≤ N' := by exact_mod_cast hN
  exact ⟨rangeEqTop, q, hspanImpl, hcard.trans hN, fun G hG => ⟨(submoduleSpanInProof_54 G hG).1.trans hN, fun a => ((submoduleSpanInProof_54 G hG).2 a).trans hN'⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hN, fun k => ⟨((hq y).2.2.2 k).1.trans hN,
      fun a => (((hq y).2.2.2 k).2 a).trans hN'⟩⟩, hθ.trans hN, hη.trans hN, hΦ.trans hN, hA.trans hN,
    fun y => (hwt y).trans hN, hk.trans hN, fun f => ⟨(hW f).1.trans hN, fun a => ((hW f).2 a).trans hN'⟩,
    fun α => ⟨(hΔ α).1.trans hN, fun a => ((hΔ α).2 a).trans hN'⟩,
    fun α i => ⟨(hConeMemRange α i).1.trans hN, fun a => ((hConeMemRange α i).2 a).trans hN'⟩⟩

theorem addLeFactorial {G G' : ℕ → ℕ} (hG : Lift G G') (s n d : ℕ) (hd : 1 ≤ d) :
    G (s + n) ≤ G' (s + n + d) ∧ (s + 1) ^ s * d ≤ G' (s + n + d) ∧
      arithmeticAbelianHeights_26 (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) * d ≤ G' (s + n + d) := by
  set b := s + n + d
  have h := hG.1
  have U : ∀ {x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij => h.up hx hij
  have hb : ∀ i, b ≤ G^[i] b := fun i => h.bLePow i b
  have h1 : ∀ i, 1 ≤ G^[i] b := fun i => (by omega : 1 ≤ b).trans (hb i)
  have h2 : ∀ i, 2 ≤ G^[i + 1] b := fun i => (by omega : 2 ≤ b + (i + 1)).trans (h.addLeMax (i + 1) b)
  have hs : ∀ i, s ≤ G^[i] b := fun i => (by omega : s ≤ b).trans (hb i)
  have hs1 : ∀ i, s + 1 ≤ G^[i] b := fun i => (by omega : s + 1 ≤ b).trans (hb i)
  have hd' : ∀ i, d ≤ G^[i] b := fun i => (by omega : d ≤ b).trans (hb i)
  have hs2Impl : s + 2 ≤ G^[1] b := (by omega : s + 2 ≤ b + 1).trans (h.addLeMax 1 b)
  refine ⟨?_, ?_, ?_⟩
  · exact hG.le (i := 1) (by simpa using h.1 (by omega : s + n ≤ b)) (by norm_num)
  · exact hG.le (i := 2) (h.mulLeMax (h.derivIdealSheafIterate_pow_le (hs1 0) (hs 0)) (U (hd' 0) (by norm_num))) (by norm_num)
  · set X := 2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d
    have hsq : (s + 2) ^ 2 ≤ G^[2] b := h.derivIdealSheafIterate_pow_le hs2Impl (h2 0)
    have hX : X ≤ G^[5] b := h.add_memInProof (h.powLeExp (h.add_memInProof (hs 2) hsq))
      (U (h.mulLeMax (h.derivIdealSheafIterate_pow_le (hs1 0) (hs 0)) (U (hd' 0) (by norm_num))) (by norm_num))
    have hX1 : X + 1 ≤ G^[6] b := h.add_memInProof hX (h1 5)
    have hUnderIdentity : (X + 1) ^ X ≤ G^[7] b := h.derivIdealSheafIterate_pow_le hX1 (U hX (by norm_num))
    have hX2 : X ^ 2 ≤ G^[6] b := h.derivIdealSheafIterate_pow_le hX (U (h2 3) (by norm_num))
    have hgen : arithmeticAbelianHeights_62 X ≤ G^[9] b :=
      h.add_memInProof (h1 8) (h.mulLeMax (U hX2 (by norm_num)) hUnderIdentity |>.trans (h.powLeSize (by norm_num) le_rfl))
    have varsX : X ^ 3 ≤ G^[6] b := h.derivIdealSheafIterate_pow_le hX (U (h.add_memInProof (h1 2) (h2 1)) (by norm_num))
    have hprim : arithmeticAbelianHeights_58 X ≤ G^[11] b :=
      h.add_memInProof (h1 10) (h.mulLeMax (U varsX (by norm_num)) (U hgen (by norm_num)))
    have hPowEqAddMem_6 : X ^ 2 + 1 ≤ G^[7] b := h.add_memInProof hX2 (h1 6)
    have ecInProof_2 : X * (X ^ 2 + 1) ≤ G^[8] b := h.mulLeMax (U hX (by norm_num)) hPowEqAddMem_6
    have hinImpl : 1 + arithmeticAbelianHeights_58 X + X * (X ^ 2 + 1) ≤ G^[13] b :=
      h.add_memInProof (h.add_memInProof (h1 11) hprim) (U ecInProof_2 (by norm_num))
    have hZModEqLinearCombination : 2 * X ^ 2 ≤ G^[7] b := h.mulLeMax (U (h2 0) (by norm_num)) hX2
    have hcd : arithmeticAbelianHeights_26 X ≤ G^[14] b := h.mulLeMax (U hZModEqLinearCombination (by norm_num)) hinImpl
    exact hG.le (i := 15) (h.mulLeMax hcd (hd' 14)) (by norm_num)

theorem powBoundInProof_379 {g s : ℕ} (h : g ≤ s) : arithmeticAbelianHeights_2 g ≤ (s + 2) ^ 2 := by
  unfold arithmeticAbelianHeights_2
  have h1 : g * (g + 1) / 2 ≤ g * (g + 1) := Nat.div_le_self _ _
  have h2 : g * (g + 1) ≤ s * (s + 1) := Nat.mul_le_mul h (by omega)
  nlinarith

theorem aevalIdentity_110 {σ τ A : Type*} [CommRing A] (x : τ → A) (F : σ → MvPolynomial τ ℤ)
    (P : MvPolynomial σ ℤ) : aeval x (aeval F P) = aeval (fun o => aeval x (F o)) P :=
  MvPolynomial.aeval_bind₁ x F P

theorem powEqExp {M : ℕ} (hM : 0 < M) : expInProof_7 M ^ (8 * M ^ 2) = 1 := by
  unfold expInProof_7
  rw [← Complex.exp_nat_mul]
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (8 * M ^ 2)) = 2 * Real.pi * Complex.I := by
    push_cast
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftPositivityCondition_2
