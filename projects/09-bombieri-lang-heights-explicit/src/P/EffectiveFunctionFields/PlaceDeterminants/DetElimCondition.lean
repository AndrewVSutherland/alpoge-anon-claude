module
public import P.EffectiveFunctionFields.PlaceDeterminants.Bound
public import P.EffectiveFunctionFields.PlaceDeterminants.PadicNormDen

@[expose] public section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.SubmoduleCondition_12
open Module AbcStatement Filter Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.NatLtOneIffEqOneOfDvdTheory

section Local
variable {ι : Type} [Fintype ι] {r : ℕ}
open Matrix

theorem mulLeOne_20 {a b : ℚ} (ha : a ≤ 1) (hb0Impl : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul ha hb hb0Impl zero_le_one).trans_eq (one_mul 1)


theorem updateRowIdentity_9 (N : Matrix (Fin r) (Fin r) ℚ) (u : Fin r → ℚ) (k : Fin r) :
    (u ᵥ* N⁻¹) k = (N.updateRow k u).det / N.det := by
  rw [Matrix.inv_def, Matrix.vecMul_smul, ← Matrix.mulVec_transpose, Matrix.adjugate_transpose,
    ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, Matrix.updateCol_transpose,
    Matrix.det_transpose, Ring.inverse_eq_inv', div_eq_inv_mul]

theorem sumIdentity_751 (w : AbsoluteValue ℚ ℝ) (A : ι → Fin r → ℚ) (hA : 0 < addLeCard w A) :
    ∃ g : Fin r → ι, (Matrix.of fun b a => A (g b) a).det ≠ 0 ∧
      ∀ f, ∃ c : Fin r → ℚ, (∀ k, w (c k) ≤ 1) ∧ ∀ a, A f a = ∑ k, c k * A (g k) a := by
  classical
  have hNeInProof : Nonempty (Fin r → ι) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [addLeCard] at hA
  obtain ⟨g, hg⟩ := exists_eq_ciSup_of_finite (f := fun g : Fin r → ι => w (Matrix.of fun b a => A (g b) a).det)
  set N : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun b a => A (g b) a with hN
  have hvol : w N.det = addLeCard w A := hg
  have hdetImpl : N.det ≠ 0 := by
    intro h
    rw [h, map_zero] at hvol
    linarith
  refine ⟨g, hdetImpl, fun f => ⟨A f ᵥ* N⁻¹, fun k => ?_, fun a => ?_⟩⟩
  · rw [updateRowIdentity_9, map_div₀, div_le_one (w.pos hdetImpl), hvol]
    have e : N.updateRow k (A f) = Matrix.of fun b a => A (Function.update g k f b) a := by
      ext b a
      by_cases hb : b = k
      · subst hb; simp
      · simp [Matrix.updateRow_apply, hb, hN]
    rw [e]
    exact le_ciSup (f := fun g : Fin r → ι => w (Matrix.of fun b a => A (g b) a).det) (Finite.bddAbove_range _)
      (Function.update g k f)
  · have e : (A f ᵥ* N⁻¹) ᵥ* N = A f := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul N (isUnit_iff_ne_zero.mpr hdetImpl), Matrix.vecMul_one]
    conv_lhs => rw [← e]
    simp [Matrix.vecMul, dotProduct, hN]

theorem detLeCard_5 {B : Matrix (Fin r) (Fin r) ℚ} {m : ℝ} (h : ∀ i j, |(B i j : ℝ)| ≤ m) :
    |(B.det : ℝ)| ≤ r.factorial * m ^ r := by
  have e : (B.map (Rat.castHom ℝ)).det = (B.det : ℝ) := ((Rat.castHom ℝ).map_det B).symm
  have := Matrix.det_le (A := B.map (Rat.castHom ℝ)) (abv := AbsoluteValue.abs) (x := m)
    (fun i j => by simpa using h i j)
  rw [e] at this
  simpa [Fintype.card_fin, nsmul_eq_mul] using this

def MatrixDetCondition_25 (R : Option Nat.Primes → ι → Fin r → ℚ) (ρ : ℝ) (D : ℕ) (M : ℝ) (θ : Fin r → ℚ) :
    Prop :=
  θ ≠ 0 ∧ (∀ w, ∃ (g : Fin r → ι) (c : Fin r → ℚ), (Matrix.of fun b a => R w (g b) a).det ≠ 0 ∧
      (∀ k, elimPadicNorm w (c k) ≤ w.elim ρ fun _ => 1) ∧ ∀ a, θ a = ∑ k, c k * R w (g k) a) ∧
    ∀ a, ((D : ℚ) * θ a).den = 1 ∧ |(θ a : ℝ)| ≤ r * ρ * M

def DetElimCondition (R : Option Nat.Primes → ι → Fin r → ℚ) (ρ : ℝ) (D : ℕ) (M : ℝ)
    (e : Matrix (Fin r) (Fin r) ℚ) (P : ℕ) : Prop :=
  e.det ≠ 0 ∧ (∀ w f a, elimPadicNorm w (∑ b, R w f b * e b a) ≤ w.elim (r * 3 ^ r / ρ) fun _ => 1) ∧ 0 < P ∧
    (P : ℝ) ≤ (r.factorial * (D * M) ^ r) ^ Fintype.card (Fin r → ι) ∧
    ∀ b a, ((P : ℚ) * e b a).den = 1 ∧ |(e b a : ℝ)| ≤ r * (r.factorial * (D * M) ^ r) * (D * (3 ^ r / ρ))

theorem sumIdentityAbsurd (maximalIdealEqLog : NumberFieldPlaceCondition) (short : PrimesMatrixCondition_4) (x : ι → Fin r → ℚ)
    (R : Option Nat.Primes → ι → Fin r → ℚ) (castAddInProof_7 : ∀ w f, R w f = x f ∨ R w f = 0)
    (hR : ∀ w, 0 < addLeCard (surjectiveIffValuation w) (R w)) {ρ : ℝ} (hρ : 0 < ρ) {D : ℕ} (hD0 : 0 < D)
    (hD : ∀ f a, ((D : ℚ) * x f a).den = 1) {M : ℝ} (hM1 : 1 ≤ M) (hM : ∀ f a, |(x f a : ℝ)| ≤ M) :
    (∃ θ, MatrixDetCondition_25 R ρ D M θ) ∨ ∃ e P, DetElimCondition R ρ D M e P := by
  classical
  choose g hg hc using fun w => sumIdentity_751 (surjectiveIffValuation w) (R w) (hR w)
  have hgx : ∀ w b, R w (g w b) = x (g w b) := by
    intro w b
    rcases castAddInProof_7 w (g w b) with h | h
    · exact h
    · exact absurd (Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [h]) (hg w)
  set N : Option Nat.Primes → Matrix (Fin r) (Fin r) ℚ := fun w => Matrix.of fun b a => R w (g w b) a with hN
  have isIntegralInProof_183 : ∀ w, N w = Matrix.of fun b a => x (g w b) a := fun w => by ext b a; simp [hN, hgx]
  have hfin : (Set.range fun q : Nat.Primes => N (some q)).Finite :=
    (Set.finite_range fun h : Fin r → ι => Matrix.of fun b a => x (h b) a).subset (by
      rintro _ ⟨q, rfl⟩
      exact ⟨g (some q), (isIntegralInProof_183 _).symm⟩)
  have hplImpl : ∀ w (z : ℚ), surjectiveIffValuation w z = elimPadicNorm w z := maximalIdealEqLog.1
  have hint : ∀ (q : Nat.Primes) (z : ℚ), z.den = 1 → padicNorm q z ≤ 1 := fun q z hz => by
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    rw [← Rat.coe_int_num_of_den_eq_one hz]
    exact padicNorm.of_int _
  have hc1 : ∀ (q : Nat.Primes) (z : ℚ), surjectiveIffValuation (some q) z ≤ 1 → padicNorm q z ≤ 1 := fun q z hz => by
    rw [hplImpl] at hz
    simp only [elimPadicNorm, Option.elim] at hz
    exact_mod_cast hz
  rcases short (Fin r) (fun q => N (some q)) (N none) ρ hfin (fun q => hg (some q)) (hg none) hρ with
    ⟨θ, hValuePos_26, torsionPoints_35, hToNNRealEqNNReal⟩ | ⟨e, he0, heq, torsionPoints_2⟩
  · left
    have hsum : ∀ w a, θ a = ∑ k, (θ ᵥ* (N w)⁻¹) k * R w (g w k) a := fun w a => by
      have e : (θ ᵥ* (N w)⁻¹) ᵥ* N w = θ := by
        rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hg w)), Matrix.vecMul_one]
      conv_lhs => rw [← e]
      simp [Matrix.vecMul, dotProduct, hN]
    refine ⟨θ, hValuePos_26, fun w => ⟨g w, θ ᵥ* (N w)⁻¹, hg w, fun k => ?_, hsum w⟩, fun a => ⟨?_, ?_⟩⟩
    · rcases w with _ | q
      · simpa [elimPadicNorm] using hToNNRealEqNNReal k
      · have h1 : padicNorm q ((θ ᵥ* (N (some q))⁻¹) k) ≤ 1 := torsionPoints_35 q k
        simp only [elimPadicNorm, Option.elim]
        exact_mod_cast h1
    · apply denEqOne_2
      intro q
      have : Fact (q : ℕ).Prime := ⟨q.2⟩
      rw [hsum (some q) a, Finset.mul_sum]
      refine padicNorm.sum_le' (fun k _ => ?_) zero_le_one
      rw [mul_left_comm, padicNorm.mul]
      refine mulLeOne_20 (torsionPoints_35 q k) (padicNorm.nonneg _) ?_
      rw [hgx]
      exact hint q _ (hD _ _)
    · rw [hsum none a]
      push_cast
      calc |∑ k, ((θ ᵥ* (N none)⁻¹) k : ℝ) * (R none (g none k) a : ℝ)| ≤ ∑ _k : Fin r, ρ * M := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [abs_mul]
            exact mul_le_mul (hToNNRealEqNNReal k) (by rw [hgx]; exact hM _ _) (abs_nonneg _) hρ.le
        _ = r * ρ * M := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  · right
    set A : (Fin r → ι) → Matrix (Fin r) (Fin r) ℚ := fun h => Matrix.of fun b a => (D : ℚ) * x (h b) a with hA
    set matrixInProof_985 : (Fin r → ι) → Matrix (Fin r) (Fin r) ℤ :=
      fun h => Matrix.of fun b a => ((D : ℚ) * x (h b) a).num with matrixNum
    have hmapImpl : ∀ h, (Int.castRingHom ℚ).mapMatrix (matrixInProof_985 h) = A h := fun h => by
      ext b a
      simp [hA, matrixNum, Rat.coe_int_num_of_den_eq_one (hD _ _)]
    have hdetA : ∀ h, (((matrixInProof_985 h).det : ℤ) : ℚ) = (A h).det := fun h => by
      rw [← hmapImpl h, ← RingHom.map_det]
      rfl
    have hadj : ∀ h b k, ∃ z : ℤ, (A h).adjugate b k = z := fun h b k =>
      ⟨(matrixInProof_985 h).adjugate b k, by rw [← hmapImpl h, ← RingHom.map_adjugate]; rfl⟩
    have hAN : ∀ w, A (g w) = (D : ℚ) • N w := fun w => by
      ext b a
      simp [hA, isIntegralInProof_183]
    have hΔ : ∀ w, (matrixInProof_985 (g w)).det ≠ 0 := fun w h0 => by
      have e := hdetA (g w)
      rw [h0, hAN, Matrix.det_smul, Int.cast_zero] at e
      exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hD0.ne')) (hg w) e.symm
    have hkeyImpl : ∀ h, (A h).det • e = (A h).adjugate * (A h * e) := fun h => by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    set S := Finset.univ.filter fun h : Fin r → ι => (matrixInProof_985 h).det ≠ 0 with hS
    set P : ℕ := ∏ h ∈ S, ((matrixInProof_985 h).det).natAbs with hP
    have hmem : ∀ w, g w ∈ S := fun w => by simp [hS, hΔ w]
    have hPEqDet : ∀ w, P = ((matrixInProof_985 (g w)).det).natAbs * ∏ h ∈ S.erase (g w), ((matrixInProof_985 h).det).natAbs := fun w =>
      (Finset.mul_prod_erase S _ (hmem w)).symm
    have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD0
    have hclosedInProof_2 : (1 : ℝ) ≤ D * M := by nlinarith
    have hAb : ∀ h b a, |((A h b a : ℚ) : ℝ)| ≤ D * M := fun h b a => by
      simp only [hA, Matrix.of_apply]
      push_cast
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
      exact mul_le_mul_of_nonneg_left (hM _ _) (Nat.cast_nonneg _)
    have hStarRingEndIdentity_4 : ∀ h, |((matrixInProof_985 h).det : ℝ)| ≤ r.factorial * (D * M) ^ r := fun h => by
      have := detLeCard_5 (hAb h)
      rw [← hdetA] at this
      simpa using this
    have hIntermediateFieldAdjoin : ∀ h b k, |(((A h).adjugate b k : ℚ) : ℝ)| ≤ r.factorial * (D * M) ^ r := fun h b k => by
      rw [Matrix.adjugate_apply]
      refine detLeCard_5 fun i j => ?_
      by_cases hi : i = k
      · subst hi
        rw [Matrix.updateRow_self, Pi.single_apply]
        split_ifs <;> simp <;> linarith
      · rw [Matrix.updateRow_ne hi]
        exact hAb h i j
    have hF1Impl : (1 : ℝ) ≤ r.factorial * (D * M) ^ r :=
      one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (Nat.factorial_pos r)) (one_le_pow₀ hclosedInProof_2)
    refine ⟨e, P, he0, fun w f a => ?_, Finset.prod_pos fun h hh => Int.natAbs_pos.mpr (Finset.mem_filter.mp hh).2,
      ?_, fun b a => ⟨?_, ?_⟩⟩
    · obtain ⟨c, hcb, hcf⟩ := hc w f
      have e1 : ∑ b, R w f b * e b a = ∑ k, c k * (N w * e) k a := by
        simp only [hcf, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, hN, Matrix.of_apply, mul_assoc]
        exact Finset.sum_comm
      rw [e1]
      rcases w with _ | q
      · simp only [elimPadicNorm, Option.elim]
        push_cast
        calc |∑ k, (c k : ℝ) * ((N none * e) k a : ℝ)| ≤ ∑ _k : Fin r, 1 * (3 ^ r / ρ) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
              rw [abs_mul]
              refine mul_le_mul ?_ ?_ (abs_nonneg _) zero_le_one
              · have := hcb k
                rw [hplImpl] at this
                simpa [elimPadicNorm] using this
              · simpa using torsionPoints_2 k a
          _ = r * 3 ^ r / ρ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      · have : Fact (q : ℕ).Prime := ⟨q.2⟩
        have h2 : padicNorm q (∑ k, c k * (N (some q) * e) k a) ≤ 1 := by
          refine padicNorm.sum_le' (fun k _ => ?_) zero_le_one
          rw [padicNorm.mul]
          exact mulLeOne_20 (hc1 q _ (hcb k)) (padicNorm.nonneg _) (heq q k a)
        simp only [elimPadicNorm, Option.elim]
        exact_mod_cast h2
    · rw [hP, Nat.cast_prod]
      calc ∏ h ∈ S, (((matrixInProof_985 h).det.natAbs : ℕ) : ℝ) ≤ ∏ _h ∈ S, ((r.factorial : ℝ) * (D * M) ^ r) :=
            Finset.prod_le_prod₀ (fun h _ => Nat.cast_nonneg _) fun h _ => by
              rw [Nat.cast_natAbs, Int.cast_abs]
              exact hStarRingEndIdentity_4 h
        _ ≤ _ := by
            rw [Finset.prod_const]
            exact pow_le_pow_right₀ hF1Impl (Finset.card_le_univ _)
    · apply denEqOne_2
      intro q
      have : Fact (q : ℕ).Prime := ⟨q.2⟩
      have h1 : padicNorm q (((matrixInProof_985 (g (some q))).det : ℚ) * e b a) ≤ 1 := by
        have h3 := congrFun (congrFun (hkeyImpl (g (some q))) b) a
        rw [Matrix.smul_apply, smul_eq_mul, ← hdetA] at h3
        rw [h3, Matrix.mul_apply]
        refine padicNorm.sum_le' (fun k _ => ?_) zero_le_one
        rw [padicNorm.mul]
        obtain ⟨z, hz⟩ := hadj (g (some q)) b k
        refine mulLeOne_20 (by rw [hz]; exact padicNorm.of_int z) (padicNorm.nonneg _) ?_
        rw [hAN, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, padicNorm.mul]
        exact mulLeOne_20 (padicNorm.of_nat _) (padicNorm.nonneg _) (heq q k a)
      have habs : padicNorm q ((((matrixInProof_985 (g (some q))).det.natAbs : ℕ) : ℚ)) =
          padicNorm q ((matrixInProof_985 (g (some q))).det : ℚ) := by
        rw [Nat.cast_natAbs, Int.cast_abs]
        rcases abs_choice ((matrixInProof_985 (g (some q))).det : ℚ) with h | h <;> rw [h]
        exact padicNorm.neg _
      have e2 : (P : ℚ) * e b a = ((∏ h ∈ S.erase (g (some q)), ((matrixInProof_985 h).det).natAbs : ℕ) : ℚ) *
          ((((matrixInProof_985 (g (some q))).det.natAbs : ℕ) : ℚ) * e b a) := by
        rw [hPEqDet (some q), Nat.cast_mul]
        ring
      rw [e2, padicNorm.mul, padicNorm.mul, habs, ← padicNorm.mul]
      exact mulLeOne_20 (padicNorm.of_nat _) (padicNorm.nonneg _) h1
    · have hz : (1 : ℝ) ≤ |(((matrixInProof_985 (g none)).det : ℚ) : ℝ)| := by
        have h4 : (1 : ℝ) ≤ |((matrixInProof_985 (g none)).det : ℝ)| := by exact_mod_cast Int.one_le_abs (hΔ none)
        simpa using h4
      have h1 := congrFun (congrFun (hkeyImpl (g none)) b) a
      rw [Matrix.smul_apply, smul_eq_mul, ← hdetA, Matrix.mul_apply] at h1
      have h2 : |(e b a : ℝ)| ≤ |(((matrixInProof_985 (g none)).det : ℚ) : ℝ) * (e b a : ℝ)| := by
        rw [abs_mul]
        exact le_mul_of_one_le_left (abs_nonneg _) hz
      refine h2.trans ?_
      rw [← Rat.cast_mul, h1]
      push_cast
      calc |∑ k, (((A (g none)).adjugate b k : ℚ) : ℝ) * (((A (g none) * e) k a : ℚ) : ℝ)|
          ≤ ∑ _k : Fin r, ((r.factorial : ℝ) * (D * M) ^ r) * (D * (3 ^ r / ρ)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [abs_mul]
            refine mul_le_mul (hIntermediateFieldAdjoin _ b k) ?_ (abs_nonneg _) (by linarith)
            rw [hAN, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
            push_cast
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
            exact mul_le_mul_of_nonneg_left (by simpa using torsionPoints_2 k a) (Nat.cast_nonneg _)
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring

end Local

end Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.SubmoduleCondition_12

namespace Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants
open Module AbcStatement Filter Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.SubmoduleCondition_12
  Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.NatLtOneIffEqOneOfDvdTheory Matrix

theorem shortPrimes : LiftBoundConditionCondition := by
  intro values rootInProof maximalIdealEqLog limit short 𝒮 X Φ r v μ hΦ hvImpl ε hε
  classical
  obtain ⟨subIffIdeal, -, -, -, -, sumLeCard_20, -, valuationLeProd⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  set y : Φ → Fin r → 𝒮.𝔸.L := fun f a => arithmeticInProof_54 X v f a with hy
  set xs : ℕ → Φ → Fin r → ℚ := fun i f a => 𝒮.𝔸.val i (y f a) with hxs
  set submoduleInProof_30 : ℕ → Option Nat.Primes → Φ → Fin r → ℚ := fun i w => mvPolynomialIffEval X Φ (arithmeticInProof_54 X v) i w with sqrtCard_3
  set ρ : ℕ → ℝ := fun i => Real.exp (-μ * 𝒮.J i) with hρ
  set MvPolynomialIsHomogeneousCondition_2 : ℕ → ℕ := fun i => ∏ p : Φ × Fin r, (xs i p.1 p.2).den with hDn
  set PrimrecConstCondition : ℕ → ℝ := fun i => 1 + ∑ p : Φ × Fin r, |(xs i p.1 p.2 : ℝ)| with hAevalEqZero
  have hM0Impl : ∀ i, 0 ≤ PrimrecConstCondition i := fun i => by simp only [hAevalEqZero]; positivity
  have kInProof : ∀ i, 0 < ρ i := fun i => Real.exp_pos _
  have hD0 : ∀ i, 0 < MvPolynomialIsHomogeneousCondition_2 i := fun i => Finset.prod_pos fun p _ => (xs i p.1 p.2).den_pos
  have hFinrankIdentity : ∀ p : Φ × Fin r, ∃ C : ℝ, ∀ᶠ i in 𝒮.U, ht (xs i p.1 p.2) ≤ C * 𝒮.J i :=
    fun p => 𝒮.𝔸.bounded (y p.1 p.2)
  have explicitBounds_8 : lamInProof 𝒮 fun i => (MvPolynomialIsHomogeneousCondition_2 i : ℝ) := by
    simp only [hDn, Nat.cast_prod]
    exact lamGtProd _ fun p _ => (lamGtDen (hFinrankIdentity p)).1
  have lamGt_4 : lamInProof 𝒮 PrimrecConstCondition := (lamGtC 1).add (lamGtSum _ fun p _ => (lamGtDen (hFinrankIdentity p)).2)
  have hLamIdentity_20 : lamInProof 𝒮 ρ := lamGtExp (-μ)
  have hLamEqBy_31 : lamInProof 𝒮 fun i => (3 : ℝ) ^ r / ρ i := by
    have e : (fun i => (3 : ℝ) ^ r / ρ i) = fun i => 3 ^ r * Real.exp (μ * 𝒮.J i) := by
      funext i
      simp only [hρ]
      rw [div_eq_mul_inv, ← Real.exp_neg]
      ring_nf
    rw [e]
    exact (lamGtC _).mul (lamGtExp μ)
  have hvol : ∀ᶠ i in 𝒮.U, ∀ w, 0 < addLeCard (surjectiveIffValuation w) (submoduleInProof_30 i w) :=
    (limit 𝒮 X Φ (Fin r) v r v hΦ hvImpl hvImpl rfl).1.mono fun i hi => hi.1
  have hloc : ∀ᶠ i in 𝒮.U, (∃ θ, MatrixDetCondition_25 (submoduleInProof_30 i) (ρ i) (MvPolynomialIsHomogeneousCondition_2 i) (PrimrecConstCondition i) θ) ∨
      ∃ e P, DetElimCondition (submoduleInProof_30 i) (ρ i) (MvPolynomialIsHomogeneousCondition_2 i) (PrimrecConstCondition i) e P := by
    refine hvol.mono fun i hi => sumIdentityAbsurd maximalIdealEqLog short (xs i) (submoduleInProof_30 i) (fun w f => ?_) hi (kInProof i) (hD0 i)
      (fun f a => denEqOne_3 (Finset.dvd_prod_of_mem (fun p : Φ × Fin r => (xs i p.1 p.2).den)
        (Finset.mem_univ (f, a))))
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      (fun f a => le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
        (f := fun p : Φ × Fin r => |(xs i p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (f, a))))
    by_cases h : X.CharZeroCondition_4 i w f
    · left
      funext a
      simp [sqrtCard_3, mvPolynomialIffEval, h, hxs, hy]
    · right
      funext a
      simp [sqrtCard_3, mvPolynomialIffEval, h]
  have hjacImpl : ∀ᶠ i in 𝒮.U, ∀ g : Fin r → Φ, (Matrix.of fun b a => xs i (g b) a).det ≠ 0 →
      matrixDet_2 v (fun k => (g k : X.K)) ≠ 0 := by
    refine ((Filter.eventually_all.2 fun g : Fin r → Φ => valuationLeProd (Fin r) (Matrix.of fun b a => y (g b) a)).and
      (subIffIdeal 0)).mono ?_
    rintro i ⟨hd, hz⟩ g hg hj
    apply hg
    have e1 : (Matrix.of fun b a => y (g b) a).det = X.ι (matrixDet_2 v fun k => (g k : X.K)) := by
      rw [matrixDet_2, RingHom.map_det, ← Matrix.det_transpose (X.ι.mapMatrix _)]
      rfl
    rw [hj, map_zero] at e1
    have e2 := hd g
    rw [e1] at e2
    have e3Impl : (Matrix.of fun b a => xs i (g b) a) = (Matrix.of fun b a => y (g b) a).map (𝒮.𝔸.val i) := by
      ext b a
      rfl
    rw [e3Impl, ← e2]
    simpa using hz
  by_cases hA : ∀ᶠ i in 𝒮.U, ∃ θ, MatrixDetCondition_25 (submoduleInProof_30 i) (ρ i) (MvPolynomialIsHomogeneousCondition_2 i) (PrimrecConstCondition i) θ
  · left
    set θs : ℕ → Fin r → ℚ := fun i =>
      if h : ∃ θ, MatrixDetCondition_25 (submoduleInProof_30 i) (ρ i) (MvPolynomialIsHomogeneousCondition_2 i) (PrimrecConstCondition i) θ then h.choose else 0 with hθs
    have hspec : ∀ᶠ i in 𝒮.U, MatrixDetCondition_25 (submoduleInProof_30 i) (ρ i) (MvPolynomialIsHomogeneousCondition_2 i) (PrimrecConstCondition i) (θs i) :=
      hA.mono fun i hi => by simp only [hθs, hi, ↓reduceDIte]; exact hi.choose_spec
    have hC : ∀ a, ∃ C : ℝ, ∀ᶠ i in 𝒮.U, ht (θs i a) ≤ C * 𝒮.J i := fun a =>
      mulBoundInProof_202 (P := MvPolynomialIsHomogeneousCondition_2) (B := fun i => r * ρ i * PrimrecConstCondition i)
        (explicitBounds_8.mul ((lamGtC 1).add (((lamGtC r).mul hLamIdentity_20).mul lamGt_4)))
        (hspec.mono fun i hi => ⟨hD0 i, (hi.2.2 a).1, (hi.2.2 a).2⟩)
    choose C hC using hC
    choose Θ hΘ using fun a => 𝒮.𝔸.complete (fun i => θs i a) (C a) (hC a)
    refine ⟨Θ, fun h0 => ?_, ?_⟩
    · obtain ⟨i, hi, hIsIntegralIdentity_15, hzi⟩ := (hspec.and ((Filter.eventually_all.2 hΘ).and (subIffIdeal 0))).exists
      apply hi.1
      funext a
      rw [← hIsIntegralIdentity_15 a, h0]
      simpa using hzi
    · filter_upwards [hspec, hjacImpl, Filter.eventually_all.2 hΘ] with i hi hj hIsIntegralIdentity_15
      intro w
      obtain ⟨g, c, hdetImpl, hcb, hsum⟩ := hi.2.1 w
      have hallImpl : ∀ k, X.CharZeroCondition_4 i w (g k) := fun k => by
        by_contra hk
        exact hdetImpl (Matrix.det_eq_zero_of_row_eq_zero k fun a => by simp [sqrtCard_3, mvPolynomialIffEval, hk])
      have mulLeAdd : ∀ k a, submoduleInProof_30 i w (g k) a = xs i (g k) a := fun k a => by simp [sqrtCard_3, mvPolynomialIffEval, hallImpl k, hxs, hy]
      have hmat : (Matrix.of fun b a => submoduleInProof_30 i w (g b) a) = Matrix.of fun b a => xs i (g b) a := by
        ext b a
        exact mulLeAdd b a
      refine ⟨fun k => g k, c, fun k => ⟨(g k).2, hallImpl k, hcb k⟩, hj g (hmat ▸ hdetImpl), fun a => ?_⟩
      rw [hIsIntegralIdentity_15 a, hsum a]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mulLeAdd]
      rfl
  · right
    have hB : ∀ᶠ i in 𝒮.U, ∃ e P, DetElimCondition (submoduleInProof_30 i) (ρ i) (MvPolynomialIsHomogeneousCondition_2 i) (PrimrecConstCondition i) e P :=
      (hloc.and (Ultrafilter.eventually_not.2 hA)).mono fun i hi => hi.1.resolve_left hi.2
    set mvPolynomialSubring : ℕ → Matrix (Fin r) (Fin r) ℚ := fun i =>
      if h : ∃ e P, DetElimCondition (submoduleInProof_30 i) (ρ i) (MvPolynomialIsHomogeneousCondition_2 i) (PrimrecConstCondition i) e P then h.choose else 0 with uniformPoints
    set Ps : ℕ → ℕ := fun i =>
      if h : ∃ e P, DetElimCondition (submoduleInProof_30 i) (ρ i) (MvPolynomialIsHomogeneousCondition_2 i) (PrimrecConstCondition i) e P then h.choose_spec.choose else 0 with hPs
    have hspec : ∀ᶠ i in 𝒮.U, DetElimCondition (submoduleInProof_30 i) (ρ i) (MvPolynomialIsHomogeneousCondition_2 i) (PrimrecConstCondition i) (mvPolynomialSubring i) (Ps i) :=
      hB.mono fun i hi => by simp only [uniformPoints, hPs, hi, ↓reduceDIte]; exact hi.choose_spec.choose_spec
    have tFImpl : lamInProof 𝒮 fun i => (r.factorial : ℝ) * (MvPolynomialIsHomogeneousCondition_2 i * PrimrecConstCondition i) ^ r := (lamGtC _).mul ((explicitBounds_8.mul lamGt_4).pow r)
    have hLamFactorial : lamInProof 𝒮 fun i => ((r.factorial : ℝ) * (MvPolynomialIsHomogeneousCondition_2 i * PrimrecConstCondition i) ^ r) ^ Fintype.card (Fin r → Φ) := tFImpl.pow _
    have hLamIdentity_61 : lamInProof 𝒮 fun i => (r : ℝ) * ((r.factorial : ℝ) * (MvPolynomialIsHomogeneousCondition_2 i * PrimrecConstCondition i) ^ r) * (MvPolynomialIsHomogeneousCondition_2 i * (3 ^ r / ρ i)) :=
      ((lamGtC _).mul tFImpl).mul (explicitBounds_8.mul hLamEqBy_31)
    have hC : ∀ b a, ∃ C : ℝ, ∀ᶠ i in 𝒮.U, ht (mvPolynomialSubring i b a) ≤ C * 𝒮.J i := fun b a =>
      mulBoundInProof_202 (P := Ps)
        (B := fun i => (r : ℝ) * ((r.factorial : ℝ) * (MvPolynomialIsHomogeneousCondition_2 i * PrimrecConstCondition i) ^ r) * (MvPolynomialIsHomogeneousCondition_2 i * (3 ^ r / ρ i)))
        ((hLamFactorial.mul ((lamGtC 1).add hLamIdentity_61)).mono (hspec.mono fun i hi => by
          have h0 := hM0Impl i
          have h1 := kInProof i
          have h2 : 0 ≤ (r : ℝ) * ((r.factorial : ℝ) * (MvPolynomialIsHomogeneousCondition_2 i * PrimrecConstCondition i) ^ r) * (MvPolynomialIsHomogeneousCondition_2 i * (3 ^ r / ρ i)) := by
            positivity
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right hi.2.2.2.1 (by linarith)))
        (hspec.mono fun i hi => ⟨hi.2.2.1, (hi.2.2.2.2 b a).1, (hi.2.2.2.2 b a).2⟩)
    choose C hC using hC
    choose E hE using fun b a => 𝒮.𝔸.complete (fun i => mvPolynomialSubring i b a) (C b a) (hC b a)
    set eL : Matrix (Fin r) (Fin r) 𝒮.𝔸.L := Matrix.of fun a b => E b a with hELeL
    have hEi : ∀ᶠ i in 𝒮.U, ∀ b a, 𝒮.𝔸.val i (E b a) = mvPolynomialSubring i b a :=
      Filter.eventually_all.2 fun b => Filter.eventually_all.2 fun a => hE b a
    refine ⟨eL, fun h0 => ?_, fun a => ?_⟩
    · obtain ⟨i, hi, hIndepIdentity_71, hd, hz⟩ := (hspec.and (hEi.and ((valuationLeProd (Fin r) eL).and (subIffIdeal 0)))).exists
      apply hi.1
      have e1 : eL.map (𝒮.𝔸.val i) = (mvPolynomialSubring i)ᵀ := by
        ext a b
        simp [hELeL, hIndepIdentity_71]
      rw [h0, e1, Matrix.det_transpose] at hd
      rw [← hd]
      simpa using hz
    · have hbig : ∀ᶠ i in 𝒮.U, (r : ℝ) * 3 ^ r ≤ Real.exp (ε * 𝒮.J i) :=
        (Real.tendsto_exp_atTop.comp (𝒮.tendsto.const_mul_atTop hε)).eventually (eventually_ge_atTop _)
      have hlinImpl : ∀ᶠ i in 𝒮.U, ∀ f : Φ,
          𝒮.𝔸.val i ((eL *ᵥ X.coeffIdentity_2 v f) a) = ∑ b, 𝒮.𝔸.val i (E b a) * xs i f b := by
        refine (Filter.eventually_all.2 fun f : Φ => (sumLeCard_20 (Fin r) Finset.univ fun b => eL a b * X.coeffIdentity_2 v f b).and
          (Filter.eventually_all.2 fun b => 𝒮.𝔸.val_mul (eL a b) (X.coeffIdentity_2 v f b))).mono fun i hi f => ?_
        simp only [Matrix.mulVec, dotProduct]
        rw [(hi f).1.1]
        exact Finset.sum_congr rfl fun b _ => (hi f).2 b
      filter_upwards [hspec, hEi, hbig, hlinImpl] with i hi hIndepIdentity_71 hCardEqBy_7 hSupportCard
      intro w f hf halImpl
      rw [hSupportCard ⟨f, hf⟩]
      have e1 : ∑ b, 𝒮.𝔸.val i (E b a) * xs i ⟨f, hf⟩ b = ∑ b, submoduleInProof_30 i w ⟨f, hf⟩ b * mvPolynomialSubring i b a := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hIndepIdentity_71, mul_comm]
        congr 1
        simp [sqrtCard_3, mvPolynomialIffEval, halImpl, hxs, hy]
      rw [e1]
      refine (hi.2.1 w ⟨f, hf⟩ a).trans ?_
      rcases w with _ | q
      · have e2 : (r : ℝ) * 3 ^ r / ρ i = r * 3 ^ r * Real.exp (μ * 𝒮.J i) := by
          simp only [hρ]
          rw [div_eq_mul_inv, ← Real.exp_neg]
          ring_nf
        simp only [Option.elim]
        rw [e2, add_mul, Real.exp_add, mul_comm (Real.exp (μ * 𝒮.J i))]
        exact mul_le_mul_of_nonneg_right hCardEqBy_7 (Real.exp_pos _).le
      · exact le_rfl

end Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants
