module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField
open Filter

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem SubalgebraGamPrimitiveElementData.subalgebraEqIic_2 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B}
    {K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ} (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl) (f : ℕ → ℝ) :
    ∑ p ∈ R.natDegreeLtOfLeOfLt, subalgebraInProof.w.logCard p * f (p.1.P : ℕ) =
      ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P * f P := by
  classical
  have hmaps : ∀ q ∈ R.natDegreeLtOfLeOfLt,
      (q.1.P : ℕ) ∈ (Finset.Iic (R.q₀ ^ 2)).filter (fun P => P.Prime ∧ K₀ < P) := by
    intro q hq
    rw [SubalgebraGamPrimitiveElementData.natDegreeLtOfLeOfLt, Finset.mem_filter] at hq
    rcases (R.mem_supp q).1 hq.1 with h | h
    · exact Finset.mem_filter.2 ⟨Finset.mem_Iic.2 h.2, q.1.P.2, hq.2⟩
    · exact absurd hq.2 (by rw [h]; exact not_lt.2 R.hQBound)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun P hP => ?_
  obtain ⟨hPle, hPprime, hKP⟩ : P ≤ R.q₀ ^ 2 ∧ P.Prime ∧ K₀ < P := by
    rw [Finset.mem_filter, Finset.mem_Iic] at hP; exact ⟨hP.1, hP.2⟩
  have : Fact P.Prime := ⟨hPprime⟩
  have hgood : ¬ (P : ℤ) ∣ NumberField.discr L := by
    intro hdvd
    have hNeInProof : NumberField.discr L ≠ 0 := NumberField.discr_ne_zero L
    have h1 : (P : ℤ) ≤ |NumberField.discr L| :=
      Int.le_of_dvd (abs_pos.2 hNeInProof) ((dvd_abs _ _).2 hdvd)
    have h2 := R.logLeFinrank_3
    omega
  have : Finite (𝓞 L →+* AlgebraicClosure (ZMod P)) := Nat.finite_of_card_ne_zero (by
    rw [cardEqFinrank_2 (L := L) P hgood]; exact Module.finrank_pos.ne')
  have : Fintype (𝓞 L →+* AlgebraicClosure (ZMod P)) := Fintype.ofFinite _
  have hB : ∑ q ∈ R.natDegreeLtOfLeOfLt with (q.1.P : ℕ) = P, subalgebraInProof.w.logCard q * f (q.1.P : ℕ) =
      ∑ _ι : 𝓞 L →+* AlgebraicClosure (ZMod P), Real.log P / Fintype.card subalgebraInProof.w.D * f P := by
    symm
    refine Finset.sum_bij (fun ι _ => (⟨⟨⟨P, hPprime⟩, ι⟩, hgood⟩ : valuationSubringInProof L)) ?_ ?_ ?_ ?_
    · intro ι _
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(R.mem_supp _).2 (Or.inl ⟨hKP, hPle⟩), hKP⟩, rfl⟩
    · intro a _ b _ h
      injection h with h1
      injection h1
    · intro q hq
      obtain ⟨⟨P', ι'⟩, hg'⟩ := q
      have hP' : P' = ⟨P, hPprime⟩ := Subtype.ext (Finset.mem_filter.1 hq).2
      subst hP'
      exact ⟨ι', Finset.mem_univ _, rfl⟩
    · intro ι _
      rfl
  rw [hB, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    cardEqFinrank_2 (L := L) P hgood, Module.finrank_eq_card_basis subalgebraInProof.w.b]
  have hd0Impl : (Fintype.card subalgebraInProof.w.D : ℝ) ≠ 0 := by
    have : 0 < Fintype.card subalgebraInProof.w.D := by
      rw [← Module.finrank_eq_card_basis subalgebraInProof.w.b]; exact Module.finrank_pos
    exact_mod_cast this.ne'
  field_simp

theorem iicLtLog (N K₀ : ℕ) (hN : 1 ≤ N) :
    ∑ P ∈ Finset.Iic N with P.Prime ∧ K₀ < P, Real.log P / P ≤ Real.log N * (1 + Real.log N) := by
  have hGLeLamIdentity : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hH : ∑ d ∈ Finset.Icc 1 N, ((d : ℕ) : ℝ)⁻¹ ≤ 1 + Real.log N := by
    have := harmonic_le_one_add_log N
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using this
  calc ∑ P ∈ Finset.Iic N with P.Prime ∧ K₀ < P, Real.log P / P
      ≤ ∑ P ∈ Finset.Iic N with P.Prime ∧ K₀ < P, Real.log N * ((P : ℕ) : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun P hP => ?_
        obtain ⟨hPle, hPp, -⟩ : P ≤ N ∧ P.Prime ∧ K₀ < P := by
          rw [Finset.mem_filter, Finset.mem_Iic] at hP; exact ⟨hP.1, hP.2⟩
        have hP0 : (0 : ℝ) < P := by exact_mod_cast hPp.pos
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (Real.log_le_log hP0 (by exact_mod_cast hPle))
          (inv_nonneg.2 hP0.le)
    _ ≤ ∑ P ∈ Finset.Icc 1 N, Real.log N * ((P : ℕ) : ℝ)⁻¹ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => ?_
        · intro P hP
          obtain ⟨hPle, hPp, -⟩ : P ≤ N ∧ P.Prime ∧ K₀ < P := by
            rw [Finset.mem_filter, Finset.mem_Iic] at hP; exact ⟨hP.1, hP.2⟩
          exact Finset.mem_Icc.2 ⟨hPp.one_lt.le, hPle⟩
        · exact mul_nonneg hGLeLamIdentity (inv_nonneg.2 (Nat.cast_nonneg _))
    _ = Real.log N * ∑ P ∈ Finset.Icc 1 N, ((P : ℕ) : ℝ)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ Real.log N * (1 + Real.log N) := mul_le_mul_of_nonneg_left hH hGLeLamIdentity

theorem expGe (K : ℝ) :
    ∃ x₁ : ℝ, ∀ x ≥ x₁, Real.exp 1 ≤ x ∧ K * Real.log x ^ 4 ≤ x := by
  have hc : (0 : ℝ) < 1 / (|K| + 1) := by positivity
  have h1 := (Real.isLittleO_pow_log_id_atTop (n := 4)).bound hc
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1 (h1.and (eventually_ge_atTop (Real.exp 1)))
  refine ⟨x₁, fun x hx => ?_⟩
  obtain ⟨hb, he⟩ := hx₁ x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) he
  refine ⟨he, ?_⟩
  simp only [Real.norm_eq_abs, id] at hb
  rw [abs_of_nonneg (by positivity), abs_of_pos hx0] at hb
  have hK1 : 0 < |K| + 1 := by positivity
  calc K * Real.log x ^ 4 ≤ (|K| + 1) * Real.log x ^ 4 :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (by positivity)
    _ ≤ (|K| + 1) * (1 / (|K| + 1) * x) := mul_le_mul_of_nonneg_left hb hK1.le
    _ = x := by field_simp

end ArtinLSeries
