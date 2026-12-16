module
public import P.FaltingsHeightBounds.GaussValuationResidues.ValuationFinrankCondition

noncomputable section
namespace Arithmetic.AbelianHeights.Dual.Lift
open Module
open scoped NNReal

private theorem matrixIdentity_1269 {F : Type} [Field F] {g : ℕ} (i : Fin g) (r : Fin g → F) :
    ((1 : Matrix (Fin g) (Fin g) F).updateRow i r).det = r i := by
  have h := Matrix.det_updateRow_sum (1 : Matrix (Fin g) (Fin g) F) i r
  rw [Matrix.det_one, smul_eq_mul, mul_one] at h
  rw [← h]
  congr 2
  ext j
  simp [Matrix.one_apply, Finset.sum_apply]

private theorem unfoldNegSmulEq {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ} (φ : F) (x : Fin g → F) :
    natDegreeIdentity L (-φ) x = -natDegreeIdentity L φ x := by
  simp [natDegreeIdentity, neg_smul]

private theorem mulIdentity_1023 (hB : CharZeroMatrixCondition) {L F : Type} [Field L] [Field F] [Algebra L F] [CharZero L] {g : ℕ}
    (T T' : Fin g → F) (i : Fin g) (r : Fin g → F) (ψ : F) (hk : ∀ k, k ≠ i → T k = T' k)
    (hi : KaehlerDifferential.D L F (T i) = ∑ j, r j • KaehlerDifferential.D L F (T' j)) :
    natDegreeIdentity L ψ T = natDegreeIdentity L (ψ * r i) T' := by
  have h := (hB L F g T').1 ψ T ((1 : Matrix (Fin g) (Fin g) F).updateRow i r) ?_
  · rwa [matrixIdentity_1269] at h
  intro k
  by_cases h : k = i
  · subst h
    simpa [Matrix.updateRow_self] using hi
  · rw [Matrix.updateRow_ne h, hk k h]
    simp [Matrix.one_apply, ite_smul]

public theorem hformPrime : UpdateConditionValuationCondition := by
  intro hB hM hC hV pderivInProof_11 hP hW E F _ _ _ _ _ _ s g v T x φ ψ f u σ z ζ c hp hT hform hζ hc hc1 hu hres hf hfu hz hσ
  classical
  have hp0 : s.p ≠ 0 := s.prime.ne_zero
  haveI : FiniteDimensional E F := Module.finite_of_finrank_pos (by rw [hp]; exact s.prime.pos)
  obtain ⟨w, hw⟩ := hV E F v
  have hcomap : w.comap (algebraMap E F) = v := by
    ext y
    rw [Valuation.comap_apply, hw]
  obtain ⟨i, hi⟩ := hP E s v g T u hT hu hres
  set T' := Function.update T i u with updateInProof_23
  have hwc : ∀ a : AlgebraicClosureCarrier, w (algebraMap AlgebraicClosureCarrier F a) = s.v a := by
    intro a
    rw [IsScalarTower.algebraMap_apply AlgebraicClosureCarrier E F, hw]
    exact hT.place.const a
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hwz : w z = 1 := by
    have h1 : w z ^ s.p = 1 := by rw [← map_pow, hz, hw, hf]
    exact (pow_eq_one_iff_of_nonneg zero_le hp0).1 h1
  set subringMvPolynomial_2 := algebraMap AlgebraicClosureCarrier F c
  have hPowEqPolynomial_2 : z ^ s.p = 1 + subringMvPolynomial_2 ^ s.p * algebraMap E F (T' i) := by
    rw [updateInProof_23, Function.update_self, hz, hfu]
    simp [subringMvPolynomial_2, IsScalarTower.algebraMap_apply AlgebraicClosureCarrier E F]
  obtain ⟨hplImpl, hfr, hMapZeroDistinct⟩ := hW E F s w g T' i z ζ c σ hp (by rw [hcomap]; exact hT.place)
    (by rw [hcomap]; exact hi) (fun t => by rw [hw]; simpa [T'] using hres t) hζ hc hc1 hwz hPowEqPolynomial_2 hσ
  obtain ⟨a, ha, hDa⟩ := hi.span (T i) (hT.frame.mem i)
  have hE : natDegreeIdentity AlgebraicClosureCarrier ψ T = natDegreeIdentity AlgebraicClosureCarrier (ψ * a i) T' :=
    mulIdentity_1023 hB T T' i a ψ (fun k hk => (Function.update_of_ne hk u T).symm) hDa
  have hnorm : ArithmeticConditionCondition s v (natDegreeIdentity AlgebraicClosureCarrier ψ T) (v ψ) := ⟨hT.place, T, ψ, hT.frame, rfl, rfl⟩
  have hle : v ψ ≤ v (ψ * a i) := ((pderivInProof_11 E s v g).2 _ _ hnorm).2 T' (ψ * a i) hi.mem hE
  have hva : v (ψ * a i) = v ψ :=
    le_antisymm (by rw [map_mul]; exact mul_le_of_le_one_right zero_le (ha i)) hle
  have hF : natDegreeIdentity AlgebraicClosureCarrier (algebraMap E F φ) (algebraMap E F ∘ x) =
      natDegreeIdentity AlgebraicClosureCarrier (algebraMap E F (ψ * a i)) (algebraMap E F ∘ T') := by
    have h0 : ∑ j : Fin 2, natDegreeIdentity AlgebraicClosureCarrier (![φ, -(ψ * a i)] j) (![x, T'] j) = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [unfoldNegSmulEq, hform, hE, add_neg_cancel]
    have h1 := (hM AlgebraicClosureCarrier E AlgebraicClosureCarrier F (RingHom.id AlgebraicClosureCarrier) (algebraMap E F) g 2 _ _
      (by rw [RingHom.comp_id, ← IsScalarTower.algebraMap_eq])).1 h0
    rw [Fin.sum_univ_two] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg] at h1
    rw [unfoldNegSmulEq] at h1
    exact add_neg_eq_zero.1 h1
  set y := (z - 1) / subringMvPolynomial_2 with hydef
  have hValueNonneg_105 : subringMvPolynomial_2 ≠ 0 := by simp [subringMvPolynomial_2, hc0]
  have hzy : subringMvPolynomial_2 * y = z - 1 := by
    rw [hydef]
    field_simp
  set D := KaehlerDifferential.D AlgebraicClosureCarrier F
  have hDerivationIdentity_13 : D subringMvPolynomial_2 = 0 := Derivation.map_algebraMap _ _
  have hDz : D z = subringMvPolynomial_2 • D y := by
    have : z = 1 + subringMvPolynomial_2 * y := by rw [hzy]; ring
    conv_lhs => rw [this]
    rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz, hDerivationIdentity_13, smul_zero, add_zero]
  have hu' : subringMvPolynomial_2 ^ s.p * algebraMap E F u = z ^ s.p - 1 := by
    rw [hz, hfu]
    simp [subringMvPolynomial_2, IsScalarTower.algebraMap_apply AlgebraicClosureCarrier E F]
  set m : F := (subringMvPolynomial_2 ^ s.p)⁻¹ * ((s.p : F) * z ^ (s.p - 1) * subringMvPolynomial_2) with hMEqAdd
  have hValuationEqOne : D (algebraMap E F u) = m • D y := by
    have h1 := congrArg D hu'
    rw [Derivation.leibniz, Derivation.leibniz_pow, hDerivationIdentity_13] at h1
    simp only [smul_zero, add_zero] at h1
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow, hDz, ← Nat.cast_smul_eq_nsmul F,
      smul_smul, smul_smul] at h1
    rw [hMEqAdd, ← smul_smul, ← h1, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hValueNonneg_105), one_smul]
  set T'' := Function.update (algebraMap E F ∘ T') i y with tUpdate
  have hMap_2 : natDegreeIdentity AlgebraicClosureCarrier (algebraMap E F (ψ * a i)) (algebraMap E F ∘ T') =
      natDegreeIdentity AlgebraicClosureCarrier (algebraMap E F (ψ * a i) * (Pi.single i m : Fin g → F) i) T'' := by
    refine mulIdentity_1023 hB (algebraMap E F ∘ T') T'' i (Pi.single i m : Fin g → F) _
      (fun k hk => (Function.update_of_ne hk _ _).symm) ?_
    simp only [Function.comp_apply, T', T'', Function.update_self, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact hValuationEqOne
  have hwp : w (s.p : F) = s.v (s.p : AlgebraicClosureCarrier) := by rw [← map_natCast (algebraMap AlgebraicClosureCarrier F), hwc]
  have hwmImpl : w m = (s.v (ζ - 1) / s.v c) ^ (s.p - 1) := by
    have hcvImpl : s.v c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hc)
    rw [hMEqAdd, map_mul, map_inv₀, map_pow, map_mul, map_mul, map_pow, hwz, one_pow, mul_one, hwp, hwc,
      ← ((hC s).2.2.2 s.p ζ s.prime hζ).1]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp0
    rw [hk, Nat.succ_sub_one, div_pow, pow_succ]
    field_simp
  refine ⟨w, ⟨hplImpl, T'', _, hfr, hF.trans hMap_2, ?_⟩, hMapZeroDistinct⟩
  rw [Pi.single_eq_same, map_mul, hw, hva, hwmImpl]

end Arithmetic.AbelianHeights.Dual.Lift
