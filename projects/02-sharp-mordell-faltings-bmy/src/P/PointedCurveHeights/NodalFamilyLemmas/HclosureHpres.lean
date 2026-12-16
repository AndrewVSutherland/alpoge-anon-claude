import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



namespace hclosureHpres
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain

theorem ringHomIffBind {F : Type} [Field F] [NumberField F] (l : HeightOneSpectrum (𝓞 F)) (a : F) :
    a ∈ (l.valuation F).valuationSubring ↔ FinitePlace.mk l a ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def]
  rw [NNReal.coe_le_one, WithZeroMulInt.toNNReal_le_one_iff]
  exact HeightOneSpectrum.one_lt_absNorm_nnreal l

theorem pairInProof_23 (G : PowersChainRestrictData) {F : Type} [Field F] [NumberField F] (C : SmoothCurve F)
    (x : C.Point) {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : C.PrimeIsDedekindDomainCondition S) :
    (⟨C, x, ∅, by simp, by simp⟩ : Pair F).PrimeIsDedekindDomainCondition S := fun l hl => by
  have := ((G.ratFunc_32 F C x (FinitePlace.mk l) _ (ringHomIffBind l)).1).mp (hS l hl)
  simpa [Pair.SpaceDetIdentityCondition] using this

theorem logNonneg_84 {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) ∧ 0 ≤ Real.log |(discr F : ℝ)| := by
  refine ⟨Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _, ?_⟩
  rw [← Int.cast_abs]
  exact Real.log_intCast_nonneg _

theorem valueNonneg_369 {E : Type} [Field E] [NumberField E] (G : MvPolynomial (Fin 2) E) :
    0 ≤ supportLogHeight G :=
  Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _

theorem instConjActToConjAct {D X Y AddSubmonoidAevalCondition q e f d A constantZeroImpl c c' δ m k ε : ℝ} (hm : 0 < m) (hk : 1 ≤ k) (hε : 0 < ε)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (he : 0 ≤ e) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (rEqZero : 0 ≤ f)
    (hfd : f ≤ d) (hq : q = e * f) (hPG : AddSubmonoidAevalCondition ≤ A * X + A * Y + A)
    (traceInProof_6 : δ * c * max A 0 ≤ ε * m / 2)
    (key : m * D ≤ k * (m * e * ((1 + ε / 2) * X + (1 + ε / 2) * Y + constantZeroImpl)) +
      δ * (c * (e * AddSubmonoidAevalCondition + q)) + c' * q) :
    D ≤ k * e * ((1 + ε) * X + (1 + ε) * Y +
      (|constantZeroImpl| + (δ * c * max A 0 + δ * c * d + |c'| * d) / m)) := by
  set A' := max A 0 with hA'
  set R := δ * c * A' + δ * c * d + |c'| * d with hR
  have hA0Impl : 0 ≤ A' := le_max_right _ _
  have hIntegrableGtMul_2 : A ≤ A' := le_max_left _ _
  have hd0Impl : 0 ≤ d := rEqZero.trans hfd
  have hR0Impl : 0 ≤ R := by positivity
  have hMultiplicityEqBy : m * (R / m) = R := mul_div_cancel₀ R hm.ne'
  have hMvPolynomialIdentity_60 : AddSubmonoidAevalCondition ≤ A' * X + A' * Y + A' := by
    have h1 : A * X ≤ A' * X := mul_le_mul_of_nonneg_right hIntegrableGtMul_2 hX
    have h2 : A * Y ≤ A' * Y := mul_le_mul_of_nonneg_right hIntegrableGtMul_2 hY
    linarith
  have hMulIdentity_529 : 0 ≤ δ * c * e := by positivity
  have hcoordEach : δ * c * e * AddSubmonoidAevalCondition ≤ δ * c * e * (A' * X + A' * Y + A') :=
    mul_le_mul_of_nonneg_left hMvPolynomialIdentity_60 hMulIdentity_529
  have hNatDegreeStrictBound : q ≤ e * d := hq ▸ mul_le_mul_of_nonneg_left hfd he
  have hq0Impl : 0 ≤ q := hq ▸ mul_nonneg he rEqZero
  have NumberFieldLamCondition : δ * c * q ≤ δ * c * (e * d) := mul_le_mul_of_nonneg_left hNatDegreeStrictBound (by positivity)
  have hscalarImpl : c' * q ≤ |c'| * (e * d) :=
    (mul_le_mul_of_nonneg_right (le_abs_self c') hq0Impl).trans
      (mul_le_mul_of_nonneg_left hNatDegreeStrictBound (abs_nonneg _))
  have FrameCondition_2 : k * m * e * constantZeroImpl ≤ k * m * e * |constantZeroImpl| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  have hexy : 0 ≤ e * (X + Y) := by positivity
  have CardMvPolynomialCondition_2 : δ * c * A' * (e * (X + Y)) ≤ ε * m / 2 * (e * (X + Y)) :=
    mul_le_mul_of_nonneg_right traceInProof_6 hexy
  have hPowEqPowPos_5 : 0 ≤ ε * m / 2 * (e * (X + Y)) := by positivity
  have ClosedConditionSubmoduleCondition : ε * m / 2 * (e * (X + Y)) ≤ k * (ε * m / 2 * (e * (X + Y))) :=
    le_mul_of_one_le_left hPowEqPowPos_5 hk
  have euclideanSpace : e * R ≤ k * (e * R) := le_mul_of_one_le_left (by positivity) hk
  refine le_of_mul_le_mul_left ?_ hm
  have hgoal : m * (k * e * ((1 + ε) * X + (1 + ε) * Y + (|constantZeroImpl| + R / m))) =
      k * m * e * ((1 + ε) * X + (1 + ε) * Y) + k * m * e * |constantZeroImpl| + k * e * (m * (R / m)) := by
    ring
  rw [hgoal, hMultiplicityEqBy]
  nlinarith [key, hcoordEach, NumberFieldLamCondition, hscalarImpl, FrameCondition_2, CardMvPolynomialCondition_2, ClosedConditionSubmoduleCondition, euclideanSpace]

end hclosureHpres

theorem hclosureHpres : ArithmeticSmoothCurveCondition_43 := by
  intro hG scaleInProof_5 hCB hclosureImpl g hCLeH_2 hSP Φ ν ν' s r k hgen hfin hk hpres d ε hε
  obtain ⟨n, A, hA⟩ := hSP d
  obtain ⟨m, hm, M, c, N, hdescInProof_4⟩ := hclosureImpl Φ ν ν' s r k n hgen hfin hpres
  set δ : ℝ := ε * m / (2 * (c * max A 0 + 1)) with hAddIdentity_8
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hden : 0 < 2 * ((c : ℝ) * max A 0 + 1) := by positivity
  have hMultiplicityEqBy : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hδ : 0 < δ := div_pos (mul_pos hε hMultiplicityEqBy) hden
  have traceInProof_6 : δ * c * max A 0 ≤ ε * m / 2 := by
    have h1 : δ * (2 * ((c : ℝ) * max A 0 + 1)) = ε * m := div_mul_cancel₀ _ hden.ne'
    nlinarith [h1, hδ.le]
  obtain ⟨c', hc'⟩ := hCB m k M N δ hm hδ
  obtain ⟨constantZeroImpl, hB0⟩ := hCLeH_2 d (ε / 2) (by positivity)
  refine ⟨|constantZeroImpl| + (δ * c * max A 0 + δ * c * d + |c'| * d) / m, ?_⟩
  intro F E _ _ _ _ _ C x C' p x' S t i a b hd hg hS hbc hx hpb ha hb
  obtain ⟨z, G, hzG, hPG⟩ := hA F C S hd hg hS
  obtain ⟨z', G', hHpres_10, hMvPolynomialIdentity_60⟩ := scaleInProof_5 F E C C' p n z G hbc hzG
  let φ : Φ.ModelValuationSubringFieldAdjoinData E := ⟨C', t, i, hpb⟩
  have hcell := hdescInProof_4 E φ x' z' G' a b hHpres_10 ha hb
  have hcan := hB0 F E ⟨C, x, ∅, by simp, by simp⟩ C' p x' S hd hg rfl
    (by simp [Pair.degree]) hbc hx (hclosureHpres.pairInProof_23 hG C x hS) m hm
  have hT : p ⁻¹' (((∅ : Finset C.X)) : Set C.X) = ∅ := by simp
  rw [hT] at hcan
  have hH : 0 ≤ (c : ℝ) * (supportLogHeight G' + Module.finrank ℚ E) :=
    mul_nonneg hc0 (add_nonneg (hclosureHpres.valueNonneg_369 G') (Nat.cast_nonneg _))
  have key := hc' E C' x' ν ν' a b _ _ ha.1 hb.1 hH hcell hcan
  obtain ⟨hX, hY⟩ := hclosureHpres.logNonneg_84 S
  have htower : (Module.finrank ℚ E : ℝ) = Module.finrank F E * Module.finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  rw [hMvPolynomialIdentity_60, htower] at key
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold bound at hPG key ⊢
  exact hclosureHpres.instConjActToConjAct (q := Module.finrank F E * Module.finrank ℚ F) hMultiplicityEqBy hk1Impl hε hX hY
    (Nat.cast_nonneg _) hc0 hδ.le (Nat.cast_nonneg _) (by exact_mod_cast hd) rfl hPG traceInProof_6
    key

end Arithmetic.SmoothCurve.NodalFamilyLemmas
