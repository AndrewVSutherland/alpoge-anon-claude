module
public import P.ResidueBoxFamilies.ParameterRegimes.Update
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FilterExpCondition
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

variable {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {f : Λ → ℤ → ℕ}
  {θ : ℝ≥0} {Hn J hToNNRealEqCoeToNNReal_2 hToNNRealEqCoeToNNReal lo U intermediateFieldMvPolynomial_5 ceilInProof_4 ceilInProof_2 ceilInProof_3 intermediateFieldInProof_6 mvPolynomialInProof_23 onePoint_31 intermediateFieldMvPolynomial_4 sqrtBoundCard hFieldSimp intermediateFieldMvPolynomial_8 intermediateFieldMvPolynomial_12 intermediateFieldMvPolynomial_10 intermediateFieldMvPolynomial_11 intermediateFieldMvPolynomial_7 intermediateFieldMvPolynomial_6 intermediateFieldMvPolynomial_3 intermediateFieldMvPolynomial_9 : ℝ}

theorem foldlBound_3 (L : List ℕ) (e : ℕ → ℕ) (s : ℕ) : e s ≤ L.foldl depInProof_6 e s := by
  induction L generalizing e with
  | nil => exact le_rfl
  | cons S L ih =>
    refine le_trans ?_ (ih (depInProof_6 e S))
    simp only [depInProof_6, Function.update_apply]
    split_ifs with hs
    · subst hs; omega
    · exact le_rfl

omit [DecidableEq Λ] in
theorem valueNonneg_175 (hη : 0 ≤ η) (s : ℕ) : 0 ≤ elimInrDep_3 η m f s := by
  unfold elimInrDep_3 MatrixInProof.wt
  refine Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_
  refine mul_nonneg (by positivity) (sub_nonneg.2 (Real.exp_le_exp.2 ?_))
  nlinarith

omit [DecidableEq Λ] in
theorem unfoldMatrixLe_4 (hη : 0 ≤ η) {s s' : ℕ} (hs : s ≤ s') : elimInrDep_3 η m f s ≤ elimInrDep_3 η m f s' := by
  unfold elimInrDep_3 MatrixInProof.wt
  refine Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith)))
  unfold MatrixInProof.matrixInProof_42
  dsimp only
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact (h2 (by omega)).elim
  · simp
  · exact le_rfl

theorem existsStMatrix {e₀ e e' : ℕ → ℕ} {A₀ A A' : ℝ≥0} {D₀ R₀ finiteIndexInProof_14 ε₀ D R o ε D' R' o' ε' Uc U U' : ℝ}
    {g g' : ℝ → ℝ} (st : MvPolynomialMatrixCarrier_3 w sc h η m f e₀ A₀ D₀ R₀ finiteIndexInProof_14 ε₀)
    (H : ∃ st' : MvPolynomialMatrixCarrier_3 w sc h η m f e A D R o ε, ∀ δ : ℝ,
      ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_119 A₀ (matrixInProof_106 m f))) st.y lo Uc δ →
        ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_119 A (matrixInProof_106 m f))) st'.y lo U (g δ))
    (he : e = e') (hA : A = A') (hD : D ≤ D') (hR : R = R') (ho : o = o') (hε : ε = ε') (hU : U' ≤ U)
    (hg : ∀ δ, g δ = g' δ) :
    ∃ st' : MvPolynomialMatrixCarrier_3 w sc h η m f e' A' D' R' o' ε', ∀ δ : ℝ,
      ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_119 A₀ (matrixInProof_106 m f))) st.y lo Uc δ →
        ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_119 A' (matrixInProof_106 m f))) st'.y lo U' (g' δ) := by
  subst he hA hR ho hε
  obtain ⟨st', hst'⟩ := H
  refine ⟨{ st' with rat := rationalPoint st'.rat le_rfl hD le_rfl }, fun δ hδ => ?_⟩
  rw [← hg δ]
  intro Q _ hQ differentiableOnEqExp J
  exact hst' δ hδ Q hQ (fun α => ⟨(differentiableOnEqExp α).1, (differentiableOnEqExp α).2.trans hU⟩) J

theorem existsStFoldl (zetaInProof_5 : LogIntermediateFieldCondition w sc h η m f θ Hn J hToNNRealEqCoeToNNReal_2 hToNNRealEqCoeToNNReal lo U intermediateFieldMvPolynomial_5 ceilInProof_4 ceilInProof_2 ceilInProof_3 intermediateFieldInProof_6 mvPolynomialInProof_23 onePoint_31 intermediateFieldMvPolynomial_4 sqrtBoundCard hFieldSimp intermediateFieldMvPolynomial_3)
    (stInProof : IntermediateFieldMvPolynomial w sc h η m f hToNNRealEqCoeToNNReal_2 hToNNRealEqCoeToNNReal lo U intermediateFieldMvPolynomial_5 ceilInProof_4 ceilInProof_2 intermediateFieldMvPolynomial_8 intermediateFieldMvPolynomial_12 intermediateFieldMvPolynomial_10 intermediateFieldMvPolynomial_11 intermediateFieldMvPolynomial_7 intermediateFieldMvPolynomial_6 intermediateFieldMvPolynomial_9)
    (hh : 0 ≤ h) (hη : 0 < η) {G : ℕ} (hG : 2 * Hn * J ≤ (2 : ℝ) ^ G) {e : ℕ → ℕ} (he0 : 1 ≤ e 0) {L : List ℕ} (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m)
    (hV : depInProof_79 G e L)
    (hAddLeFoldl : ∀ α ≤ m, hToNNRealEqCoeToNNReal_2 + 1 ≤ e α ∧ ((L.foldl depInProof_6 e α : ℕ) : ℝ) + 2 ≤ hToNNRealEqCoeToNNReal) {A : ℝ≥0}
    (hA : 1 / 2 + 2 * L.sum * (θ : ℝ) ≤ A) (hA1 : A ≤ 1) {D R o ε Uc : ℝ} (hD0 : 0 ≤ D)
    (hD : D + h * Real.log 2 * (∑ s ∈ Finset.range (m + 1), elimInrDep_3 η m f s * ((L.foldl depInProof_6 e s : ℕ) - e s : ℝ) +
        elimInrDep_3 η m f m) + L.sum * intermediateFieldInProof_6 + L.length * intermediateFieldMvPolynomial_8 ≤ intermediateFieldMvPolynomial_5)
    (hR : R + L.sum * mvPolynomialInProof_23 + L.length * intermediateFieldMvPolynomial_12 ≤ ceilInProof_4) (hONonneg_2 : 0 ≤ o) (ho : o + L.sum * onePoint_31 + L.length * intermediateFieldMvPolynomial_10 ≤ ceilInProof_2)
    (hε0 : 0 ≤ ε) (hε : ε + L.sum * intermediateFieldMvPolynomial_4 + L.length * intermediateFieldMvPolynomial_11 ≤ ceilInProof_3) (hIntermediateFieldNonneg : 0 ≤ intermediateFieldInProof_6) (hValueNonneg_138 : 0 ≤ intermediateFieldMvPolynomial_8)
    (depInProof_136 : 0 ≤ onePoint_31) (hValueNonneg_98 : 0 ≤ intermediateFieldMvPolynomial_10) (hValueNonneg_77 : 0 ≤ intermediateFieldMvPolynomial_4) (hValueNonneg_161 : 0 ≤ intermediateFieldMvPolynomial_11) (hKr : 0 ≤ mvPolynomialInProof_23) (hValueNonneg_133 : 0 ≤ intermediateFieldMvPolynomial_12)
    (hUc : Uc ≤ U) (hU : hToNNRealEqCoeToNNReal * Real.log 2 + intermediateFieldMvPolynomial_3 + intermediateFieldMvPolynomial_9 + (L.sum * sqrtBoundCard + L.length * intermediateFieldMvPolynomial_7) ≤ Uc) (hKu : 0 ≤ sqrtBoundCard)
    (hValueNonneg_141 : 0 ≤ intermediateFieldMvPolynomial_7) (hValueNonneg_149 : 0 ≤ intermediateFieldMvPolynomial_3) (hValueNonneg_134 : 0 ≤ intermediateFieldMvPolynomial_9) (st : MvPolynomialMatrixCarrier_3 w sc h η m f e A D R o ε) :
    ∃ st' : MvPolynomialMatrixCarrier_3 w sc h η m f (L.foldl depInProof_6 e) (A - 2 * L.sum * θ)
        (D + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), elimInrDep_3 η m f s * ((L.foldl depInProof_6 e s : ℕ) - e s : ℝ) +
          L.sum * intermediateFieldInProof_6 + L.length * intermediateFieldMvPolynomial_8)
        (R + L.sum * mvPolynomialInProof_23 + L.length * intermediateFieldMvPolynomial_12) (o + L.sum * onePoint_31 + L.length * intermediateFieldMvPolynomial_10) (ε + L.sum * intermediateFieldMvPolynomial_4 + L.length * intermediateFieldMvPolynomial_11),
      ∀ δ : ℝ, ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_119 A (matrixInProof_106 m f))) st.y lo Uc δ →
        ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_119 (A - 2 * L.sum * θ) (matrixInProof_106 m f))) st'.y lo
          (Uc - (L.sum * sqrtBoundCard + L.length * intermediateFieldMvPolynomial_7)) (δ + L.sum * hFieldSimp + L.length * intermediateFieldMvPolynomial_6) := by
  have differentiableOnEqExp : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hW : ∀ s, 0 ≤ h * elimInrDep_3 η m f s := fun s => mul_nonneg hh (valueNonneg_175 hη.le s)
  induction L generalizing e A D R o ε Uc with
  | nil =>
    refine existsStMatrix (g := fun δ => δ) st ⟨st, fun δ hδ => hδ⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · intro δ; simp
  | cons S L ih =>
    have hS := hL S List.mem_cons_self
    have hBlockTriangularEqBy : ∀ S' ∈ L, 1 ≤ S' ∧ S' ≤ m := fun S' hS' => hL S' (List.mem_cons_of_mem S hS')
    obtain ⟨hg, hV'⟩ := hV
    have hsum : (((S :: L).sum : ℕ) : ℝ) = S + L.sum := by simp
    have hlen : (((S :: L).length : ℕ) : ℝ) = L.length + 1 := by simp
    have hc : ∑ s ∈ Finset.range (m + 1), elimInrDep_3 η m f s * ((depInProof_6 e S s : ℕ) - e s : ℝ) = elimInrDep_3 η m f S := by
      rw [Finset.sum_eq_single S]
      · simp [depInProof_6]
      · intro b _ hb
        simp [depInProof_6, Function.update_of_ne hb]
      · intro hmem
        exact absurd (Finset.mem_range.2 (by omega)) hmem
    have hsplit : ∑ s ∈ Finset.range (m + 1), elimInrDep_3 η m f s * (((S :: L).foldl depInProof_6 e s : ℕ) - e s : ℝ) =
        elimInrDep_3 η m f S + ∑ s ∈ Finset.range (m + 1),
          elimInrDep_3 η m f s * ((L.foldl depInProof_6 (depInProof_6 e S) s : ℕ) - depInProof_6 e S s : ℝ) := by
      rw [List.foldl_cons, ← hc, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    have hT : 0 ≤ ∑ s ∈ Finset.range (m + 1),
        elimInrDep_3 η m f s * ((L.foldl depInProof_6 (depInProof_6 e S) s : ℕ) - depInProof_6 e S s : ℝ) := by
      refine Finset.sum_nonneg fun s _ => mul_nonneg (valueNonneg_175 hη.le s) (sub_nonneg.2 ?_)
      exact_mod_cast foldlBound_3 L (depInProof_6 e S) s
    have hT2Impl := mul_nonneg (mul_nonneg hh differentiableOnEqExp) hT
    have hmono : h * elimInrDep_3 η m f S * Real.log 2 ≤ h * elimInrDep_3 η m f m * Real.log 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (unfoldMatrixLe_4 hη.le hS.2) hh) differentiableOnEqExp
    have intermediateFieldInProof_131 := mul_nonneg (mul_nonneg hh differentiableOnEqExp) (add_nonneg hT (valueNonneg_175 (m := m) (f := f) hη.le m))
    rw [hsplit] at hD
    rw [hsum, hlen] at hD hR ho hε hU
    rw [hsum] at hA
    have hBaseChangeIdentity_2 : (0 : ℝ) ≤ L.sum := by positivity
    have hLLeLam : (0 : ℝ) ≤ L.length := by positivity
    have hS0 : (0 : ℝ) ≤ S := by positivity
    have hθ : (0 : ℝ) ≤ θ := θ.2
    have h1 := mul_nonneg hBaseChangeIdentity_2 hIntermediateFieldNonneg
    have h2 := mul_nonneg hLLeLam hValueNonneg_138
    have h3 := mul_nonneg hBaseChangeIdentity_2 hKr
    have h4 := mul_nonneg hLLeLam hValueNonneg_133
    have h5 := mul_nonneg hBaseChangeIdentity_2 depInProof_136
    have h6Impl := mul_nonneg hLLeLam hValueNonneg_98
    have h7 := mul_nonneg hBaseChangeIdentity_2 hValueNonneg_77
    have h8Impl := mul_nonneg hLLeLam hValueNonneg_161
    have h9Impl := mul_nonneg hS0 hIntermediateFieldNonneg
    have h10Impl := mul_nonneg hS0 depInProof_136
    have depInProof_132 := mul_nonneg hBaseChangeIdentity_2 hKu
    have memComplSingletonIff_4 := mul_nonneg hLLeLam hValueNonneg_141
    have h13 := mul_nonneg (mul_nonneg hBaseChangeIdentity_2 hθ) zero_le_two
    have depCondition_6 := mul_nonneg hS0 hKr
    have depInProof_131 := mul_nonneg hS0 hValueNonneg_77
    have expInProof_148 := mul_nonneg hS0 hKu
    have hBallMembership_2 := hW S
    have hMulNonnegIdentity_27 := mul_nonneg hBallMembership_2 differentiableOnEqExp
    have hASImpl := mul_nonneg (mul_nonneg A.coe_nonneg hBallMembership_2) differentiableOnEqExp
    have hAle : (A : ℝ) * (h * elimInrDep_3 η m f S * Real.log 2) ≤ 1 * (h * elimInrDep_3 η m f S * Real.log 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hA1) hMulNonnegIdentity_27
    have hMatrixBound : ∀ s < S, Hn * J * 2 ^ (e s + 1) ≤ (2 : ℝ) ^ e (s + 1) := by
      intro s hs
      calc Hn * J * (2 : ℝ) ^ (e s + 1) = 2 * Hn * J * 2 ^ e s := by rw [pow_succ]; ring
        _ ≤ 2 ^ G * 2 ^ e s := mul_le_mul_of_nonneg_right hG (by positivity)
        _ = 2 ^ (G + e s) := by rw [pow_add]
        _ ≤ 2 ^ e (s + 1) := pow_le_pow_right₀ (by norm_num) (by have := hg s hs; omega)
    have hAddEqBy_197 : ∀ α ≤ m, hToNNRealEqCoeToNNReal_2 + 1 ≤ e α ∧ (e α : ℝ) + 2 ≤ hToNNRealEqCoeToNNReal := by
      intro α hα
      refine ⟨(hAddLeFoldl α hα).1, le_trans ?_ (hAddLeFoldl α hα).2⟩
      have : e α ≤ (S :: L).foldl depInProof_6 e α := foldlBound_3 _ e α
      have : (e α : ℝ) ≤ ((S :: L).foldl depInProof_6 e α : ℕ) := by exact_mod_cast this
      linarith
    have hAC : 1 / 2 + 2 * S * (θ : ℝ) ≤ A := by linarith
    obtain ⟨intermediateFieldEqSubmodule, hPrimesGt⟩ := existsStDep zetaInProof_5 stInProof hh hη.le he0 hS.1 hS.2 hMatrixBound hAddEqBy_197 hAC hA1 hD0 (by linarith)
      (by linarith) hONonneg_2 (by linarith) hε0 (by linarith) depInProof_136 hValueNonneg_77 hIntermediateFieldNonneg hValueNonneg_138 hKr hValueNonneg_133 hValueNonneg_98 hUc (by linarith) hKu hValueNonneg_141 hValueNonneg_149 hValueNonneg_134 st
    have hle : (2 * S * θ : ℝ≥0) ≤ A := by
      rw [← NNReal.coe_le_coe]; push_cast; linarith
    have hA1' : (((A - 2 * S * θ : ℝ≥0)) : ℝ) = A - 2 * S * θ := by
      rw [NNReal.coe_sub hle]; push_cast; ring
    obtain ⟨leSupLeftLeRflMem, hCardEqBy_10⟩ := ih (e := depInProof_6 e S) (A := A - 2 * S * θ) (Uc := Uc - S * sqrtBoundCard - intermediateFieldMvPolynomial_7) (he0 := le_trans he0 (by exact_mod_cast foldlBound_3 [S] e 0)) (hL := hBlockTriangularEqBy) (hV := hV')
      (hAddLeFoldl := fun α hα => ⟨le_trans (hAddEqBy_197 α hα).1 (by exact_mod_cast foldlBound_3 [S] e α),
        (hAddLeFoldl α hα).2⟩)
      (hA := by rw [hA1']; linarith) (hA1 := tsub_le_self.trans hA1) (hD0 := by linarith)
      (hD := by linarith) (hR := by linarith) (hONonneg_2 := by linarith) (ho := by linarith)
      (hε0 := by linarith) (hε := by linarith) (hUc := by linarith) (hU := by linarith) (st := intermediateFieldEqSubmodule)
    refine existsStMatrix (g := fun δ => δ + S * hFieldSimp + intermediateFieldMvPolynomial_6 + L.sum * hFieldSimp + L.length * intermediateFieldMvPolynomial_6) st
      ⟨leSupLeftLeRflMem, fun δ hδ => hCardEqBy_10 (δ + S * hFieldSimp + intermediateFieldMvPolynomial_6) (hPrimesGt δ hδ)⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [tsub_tsub]
      congr 1
      push_cast [List.sum_cons]
      ring
    · rw [hsplit, hsum, hlen]; linarith
    · rw [hsum, hlen]; ring
    · rw [hsum, hlen]; ring
    · rw [hsum, hlen]; ring
    · rw [hsum, hlen]; linarith
    · intro δ; rw [hsum, hlen]; ring



end ArtinLSeries.FilterExpCondition
