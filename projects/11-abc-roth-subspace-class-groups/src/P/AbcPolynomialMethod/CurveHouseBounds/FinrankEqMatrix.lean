import Mathlib
import P.AbcPolynomialMethod.CurveHouseBounds.SupportHouse
import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep

noncomputable section

namespace ExplicitBounds

open Polynomial _root_.NumberField Module

section

theorem injectiveNeZero_5 {K : Type} [Field K] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) K) :
    ∃ (a : Fin B.rank → Fin m) (c : Fin B.rank → Fin n),
      Function.Injective a ∧ (B.submatrix a c).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspImpl, hli⟩ := exists_linearIndependent' K B.row
  have : Fintype κ := Fintype.ofInjective a ha
  have hk : Fintype.card κ = B.rank := by
    rw [Matrix.rank_eq_finrank_span_row, ← hspImpl, finrank_span_eq_card hli]
  set T : Matrix (Fin n) κ K := (B.submatrix a id).transpose
  have ncardInProof_5 : T.rank = Fintype.card κ := by
    rw [Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row, ← finrank_span_eq_card hli]
    rfl
  obtain ⟨κ', c, hc, hspImpl_2, linearIndependentInProof_54⟩ := exists_linearIndependent' K T.row
  have : Fintype κ' := Fintype.ofInjective c hc
  have hk' : Fintype.card κ' = Fintype.card κ := by
    rw [← ncardInProof_5, Matrix.rank_eq_finrank_span_row, ← hspImpl_2, finrank_span_eq_card linearIndependentInProof_54]
  let e : κ ≃ κ' := Fintype.equivOfCardEq hk'.symm
  have hS : (B.submatrix a (c ∘ e)).det ≠ 0 := by
    rw [← Matrix.det_transpose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp (linearIndependentInProof_54.comp e e.injective))).ne_zero
  let f : Fin B.rank ≃ κ := (Fintype.equivFinOfCardEq hk).symm
  refine ⟨a ∘ f, c ∘ e ∘ f, ha.comp f.injective, ?_⟩
  exact (Matrix.det_submatrix_equiv_self f (B.submatrix a (c ∘ e))).trans_ne hS

theorem cardLeRank_3 {K : Type} [Field K] {m n κ : Type} [Fintype m]
    [Fintype n] [Fintype κ] [DecidableEq κ] (D : Matrix m n K) (a : κ → m) (c : κ → n)
    (h : (D.submatrix a c).det ≠ 0) :
    Fintype.card κ ≤ D.rank :=
  (Matrix.rank_of_det_ne_zero h).symm.le.trans (D.rank_submatrix_le a c)

theorem detLeCard_12 {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℂ)
    (c : ℝ) (h : ∀ i j, ‖M i j‖ ≤ c) :
    ‖M.det‖ ≤ (Fintype.card κ).factorial * c ^ Fintype.card κ := by
  simpa [nsmul_eq_mul] using
    Matrix.det_le (A := M) (abv := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)) (x := c) h

end

private theorem normHouse_3 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ finrank ℚ F := by
  have hcoe : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have habs : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← hcoe]
    simp
  rw [habs, Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F), norm_prod, ← AlgHom.card ℚ F ℂ,
    ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_embedding_le_house _ σ.toRingHom

theorem finrankEqMatrix :
    ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) (𝓞 F)) (l : ℝ), 0 ≤ l →
      (∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l) →
      ∃ E : ℤ, E ≠ 0 ∧ Arithmetic.intLogHeight E ≤ (d : ℝ) * (m + n) * (l + Real.log (m + n + 1)) ∧
        ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), (E : K) ≠ 0 →
          (A.map (algebraMap (𝓞 F) F)).rank ≤ (A.map φ).rank := by
  intro d F _ _ hd m n A l hl hA
  classical
  subst hd
  set B := A.map (algebraMap (𝓞 F) F)
  set r := B.rank
  obtain ⟨a, c, ha, hdetImpl⟩ := injectiveNeZero_5 B
  set δ : 𝓞 F := (A.submatrix a c).det
  have hValueNonneg : δ ≠ 0 := by
    rintro h0
    apply hdetImpl
    rw [show B.submatrix a c = (algebraMap (𝓞 F) F).mapMatrix (A.submatrix a c) from rfl,
      ← RingHom.map_det]
    exact (congrArg _ h0).trans (map_zero _)
  refine ⟨Algebra.norm ℤ δ, Algebra.norm_ne_zero_iff.mpr hValueNonneg, ?_, fun K _ φ hE => ?_⟩
  · have hr : r ≤ m := by simpa using Fintype.card_le_of_injective a ha
    set Y : ℝ := (m + n + 1 : ℕ) * Real.exp l
    have hHahnSeriesIdentity : 1 ≤ Y :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.le_add_left 1 (m + n))
        (Real.one_le_exp hl)
    have hNormLeX : ∀ i j, house (((A.submatrix a c) i j : 𝓞 F) : F) ≤ Real.exp l :=
      fun i j => xLeExp_3 (hA (a i) (c j))
    have hfac : (r.factorial : ℝ) ≤ ((m + n + 1 : ℕ) : ℝ) ^ r := by
      exact_mod_cast (Nat.factorial_le_pow r).trans (Nat.pow_le_pow_left (by omega) _)
    have hh : house (δ : F) ≤ Y ^ (m + n) :=
      calc house (δ : F) ≤ r.factorial * Real.exp l ^ r := by
            simpa using houseLeCard _ _ (Real.exp_pos l).le hNormLeX
        _ ≤ ((m + n + 1 : ℕ) : ℝ) ^ r * Real.exp l ^ r := by gcongr
        _ = Y ^ r := (mul_pow _ _ _).symm
        _ ≤ Y ^ (m + n) := pow_le_pow_right₀ hHahnSeriesIdentity (by omega)
    have hE : max 1 |((Algebra.norm ℤ δ : ℤ) : ℝ)| ≤ (Y ^ (m + n)) ^ finrank ℚ F :=
      max_le (one_le_pow₀ (one_le_pow₀ hHahnSeriesIdentity))
        ((normHouse_3 δ).trans (pow_le_pow_left₀ (house_nonneg _) hh _))
    calc Arithmetic.intLogHeight (Algebra.norm ℤ δ) ≤ Real.log ((Y ^ (m + n)) ^ finrank ℚ F) :=
          Real.log_le_log (by positivity) hE
      _ = (finrank ℚ F : ℝ) * (m + n) * (l + Real.log (m + n + 1)) := by
          rw [Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos l).ne',
            Real.log_exp]
          push_cast
          ring
  · have hMvPolynomialNeRightNeZeroOfMul : φ δ ≠ 0 := by
      obtain ⟨t, ht⟩ := xDvdNorm δ
      intro h0
      apply hE
      rw [← map_intCast φ, ht, map_mul, h0, zero_mul]
    have hMapMatrixNeMatrix : ((A.map φ).submatrix a c).det ≠ 0 := by
      rwa [show (A.map φ).submatrix a c = φ.mapMatrix (A.submatrix a c) from rfl,
        ← RingHom.map_det]
    simpa using cardLeRank_3 _ a c hMapMatrixNeMatrix

end ExplicitBounds
