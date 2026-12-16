import P.AbcPolynomialMethod.FinalStage.LinearOrderArchPlaceData

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.SymbolBound
open NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

private theorem valuationIdentityPos_2 {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hw : SharpInequalityReduction.AlgebraMapDefsCondition w q)
    :
    0 < SharpInequalityReduction.sInfMatrixGt w (q : L) := by
  have h1 : w.valuation L (q : L) < 1 := by
    have := (w.valuation_lt_one_iff_mem (K := L) (q : 𝓞 L)).2 hw.2
    simpa using this
  have h0 : w.valuation L (q : L) ≠ 0 := by simp [hw.1.ne_zero]
  have h2 : WithZero.log (w.valuation L (q : L)) < 0 := by
    rw [WithZero.log_lt_iff_lt_exp h0]; simpa using h1
  simp only [SharpInequalityReduction.sInfMatrixGt]
  omega

private theorem valuationIdentityBound_8 {w : HeightOneSpectrum (𝓞 L)} {y z : L} (hy : y ≠ 0)
    (hz : z ≠ 0) (h : w.valuation L y ≤ w.valuation L z) : SharpInequalityReduction.sInfMatrixGt w z ≤
        SharpInequalityReduction.sInfMatrixGt w y := by
  have hy' : w.valuation L y ≠ 0 := by simpa using hy
  have hz' : w.valuation L z ≠ 0 := by simpa using hz
  simp only [SharpInequalityReduction.sInfMatrixGt, neg_le_neg_iff]
  exact (WithZero.log_le_log hy' hz').2 h

private theorem orderIdentity_2 {w : HeightOneSpectrum (𝓞 L)} {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    SharpInequalityReduction.sInfMatrixGt w (y * z) = SharpInequalityReduction.sInfMatrixGt w y + SharpInequalityReduction.sInfMatrixGt w z := by
  have hy' : w.valuation L y ≠ 0 := by simpa using hy
  have hz' : w.valuation L z ≠ 0 := by simpa using hz
  simp only [SharpInequalityReduction.sInfMatrixGt, map_mul, WithZero.log_mul hy' hz']
  ring

private theorem cardGt_6 {w : HeightOneSpectrum (𝓞 L)} {ι : Type} (t : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ t, f i ≠ 0) : SharpInequalityReduction.sInfMatrixGt w (∏ i ∈ t, f i) = ∑ i ∈ t, SharpInequalityReduction.sInfMatrixGt
        w (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [SharpInequalityReduction.sInfMatrixGt]
  | insert a t ha ih =>
    have hrestImpl : ∀ i ∈ t, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      orderIdentity_2 (hf a (Finset.mem_insert_self a t)) (Finset.prod_ne_zero_iff.2 hrestImpl), ih hrestImpl]

private theorem valuationIdentityIdentity_67 {w : HeightOneSpectrum (𝓞 L)} (u : ℤˣ) (y : L) :
    SharpInequalityReduction.sInfMatrixGt w (u • y) = SharpInequalityReduction.sInfMatrixGt w y := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h, SharpInequalityReduction.sInfMatrixGt, Units.smul_def]

theorem valuationIdentityEquiv : NumberFieldHeightOneSpectrum_25 := by
  intro L _ _ w q s N β ℓ hw hℓ hN hdetImpl
  classical
  have hc : (0 : ℝ) < (SharpInequalityReduction.sInfMatrixGt w (q : L) : ℝ) := by exact_mod_cast valuationIdentityPos_2 hw
  set t : Equiv.Perm (Fin s) → L := fun σ => Equiv.Perm.sign σ • ∏ i, N (σ i) i with adicAbvAddLeMax_2
  obtain ⟨σ, -, hσ⟩ := Finset.exists_max_image Finset.univ (fun σ => w.valuation L (t σ))
    Finset.univ_nonempty
  have hle : w.valuation L N.det ≤ w.valuation L (t σ) := by
    rw [Matrix.det_apply]
    exact Valuation.map_sum_le _ fun τ _ => hσ τ (Finset.mem_univ τ)
  have ht : t σ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hle
    exact hdetImpl ((Valuation.zero_iff _).1 (le_antisymm hle zero_le))
  have hentry : ∀ i, N (σ i) i ≠ 0 := by
    have hprodImpl : ∏ i, N (σ i) i ≠ 0 := fun h => ht (by simp [adicAbvAddLeMax_2, h])
    exact fun i => Finset.prod_ne_zero_iff.1 hprodImpl i (Finset.mem_univ i)
  have hordImpl : SharpInequalityReduction.sInfMatrixGt w (t σ) = ∑ i, SharpInequalityReduction.sInfMatrixGt w (N (σ i) i) := by
    rw [adicAbvAddLeMax_2, valuationIdentityIdentity_67, cardGt_6 _ _ fun i _ => hentry i]
  have h1 : SharpInequalityReduction.clsInProof_2 w q (t σ) ≤ SharpInequalityReduction.clsInProof_2 w q N.det := by
    have := valuationIdentityBound_8 hdetImpl ht hle
    unfold SharpInequalityReduction.clsInProof_2
    gcongr
  have h2 : SharpInequalityReduction.clsInProof_2 w q (t σ) = ∑ i, SharpInequalityReduction.clsInProof_2 w q (N (σ i) i) :=
      by
    simp only [SharpInequalityReduction.clsInProof_2, hordImpl, Int.cast_sum, Finset.sum_div]
  have h3 : ∑ i, (β i - ℓ (σ i) i) ≤ ∑ i, SharpInequalityReduction.clsInProof_2 w q (N (σ i) i) :=
    Finset.sum_le_sum fun i _ => hN _ _ (hentry i)
  have h4 : ∑ i, ℓ (σ i) i ≤ ∑ a, ∑ a', ℓ a a' := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun a => ℓ a i) (fun a _ => hℓ a i) (Finset.mem_univ _)
  rw [Finset.sum_sub_distrib] at h3
  linarith

end ExplicitBounds.NumberFieldAbc.SymbolBound
