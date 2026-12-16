module
public import P.ArithmeticVariants.GrowthSteps.Regular
public import P.VojtaSharpForm.TangentSpaceHeights.TraceIdentity

@[expose] public section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open MvPolynomial NumberField AbcStatement Arithmetic.V.EffectiveForm Module
open Arithmetic.V.UltrafilterLogDerivatives (elimPadicNorm)
open Fintype (card)
open scoped Pointwise

variable {γ σ : Type} {s r : ℕ}

private theorem polynomialHomEvalEq {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (c : γ → S)
    (x : Fin s → S) (Θ : S) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    φ (evalDerivation c x Θ W) = evalDerivation (φ ∘ c) (φ ∘ x) (φ Θ) W := by
  rw [evalDerivation, evalDerivation, Polynomial.hom_eval₂]
  congr 1
  ext i
  · simp [derivationInProof_2]
  · cases i <;> simp [derivationInProof_2]

private theorem valuationIdentityIdentity_30 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.valuationIdentity_5 c t ϑ z f = ∑ k, z k * 𝒮.valuationIdentity_5 c t ϑ (Pi.single k 1) f := by
  classical
  simp only [FieldCharZeroCharZeroData.valuationIdentity_5, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem valuationIdentityEqElim [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationIdentity_9 c t ϑ z l = ∑ k, z k * 𝒮.valuationIdentity_9 c t ϑ (Pi.single k 1) l := by
  simp only [FieldCharZeroCharZeroData.valuationIdentity_9, valuationIdentityIdentity_30 𝒮 c t ϑ z, Finset.sum_div, mul_sub, Finset.sum_sub_distrib, mul_div_assoc]

private theorem valuationIdentityIdentity_23 [Fintype γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    φ (𝒮.valuationIdentity_9 c t ϑ z l) = 𝒮.valuationIdentity_9 (φ ∘ c) (φ ∘ t) (φ ϑ) (φ ∘ z) l := by
  simp [FieldCharZeroCharZeroData.valuationIdentity_9, FieldCharZeroCharZeroData.valuationIdentity_5, map_div₀, map_sub, map_mul, map_sum, polynomialHomEvalEq]

private theorem coordIdentity_17 {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) :
    φ (𝒮.coordImpl c t ϑ l) = 𝒮.coordImpl (φ ∘ c) (φ ∘ t) (φ ϑ) l := by
  simp [FieldCharZeroCharZeroData.coordImpl, map_div₀, polynomialHomEvalEq]

private theorem kaehlerDifferentialMembership_2 {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (h : 𝒮.RegularImpl c t ϑ) : 𝒮.RegularImpl (φ ∘ c) (φ ∘ t) (φ ϑ) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun l => ?_⟩
  · rw [← polynomialHomEvalEq, h1, map_zero]
  · rw [← polynomialHomEvalEq]; exact (map_ne_zero φ).2 h2
  · rw [← coordIdentity_17]; exact (map_ne_zero φ).2 (h3 l)


private theorem singleIdentity_79 [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (k : γ ⊕ Fin s) :
    φ ∘ (Pi.single k 1 : γ ⊕ Fin s → S) = Pi.single k 1 := by
  funext x
  by_cases hx : x = k
  · subst hx; simp
  · simp [hx]

private theorem valuationIdentityIdentity_13 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (u : γ → S) (v : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationIdentity_9 c t ϑ (Sum.elim u v) l = ∑ k, u k * 𝒮.valuationIdentity_9 c t ϑ (Pi.single (.inl k) 1) l +
      ∑ j, v j * 𝒮.valuationIdentity_9 c t ϑ (Pi.single (.inr j) 1) l := by
  rw [valuationIdentityEqElim, Fintype.sum_sum_type]
  rfl

private theorem evalIdentity_15 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (I : Fin s → σ ⊕ Fin r) :
    𝒮.adjugateEqPerm c t ϑ I = (Matrix.of fun j i => 𝒮.valuationIdentity_9 c t ϑ (Pi.single (.inr j) 1) (I i)).det := by
  unfold FieldCharZeroCharZeroData.adjugateEqPerm
  congr 1
  ext j i
  rw [Matrix.of_apply, Matrix.of_apply, valuationIdentityIdentity_13]
  simp [Pi.single_apply]

private theorem valuationIdentityIdentity_68 [Fintype γ] [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (k : γ ⊕ Fin s) (l : σ ⊕ Fin r) :
    𝒮.valuationIdentity_9 (φ ∘ c) (φ ∘ t) (φ ϑ) (Pi.single k 1) l = φ (𝒮.valuationIdentity_9 c t ϑ (Pi.single k 1) l) := by
  rw [valuationIdentityIdentity_23, singleIdentity_79]

private theorem mvPolynomialIdentity_7 {ι S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (f : ι → S)
    (P : MvPolynomial ι ℤ) : φ (aeval f P) = aeval (φ ∘ f) P := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private theorem valuationIdentityEqTrace [Fintype γ] [DecidableEq γ] {E : Type} [Field E] [NumberField E] (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → ℚ)
    (t : Fin s → ℚ) (ϑ : ℚ) (K : ℕ) (ω : E) (x : γ ⊕ Fin s → E) (l : σ ⊕ Fin r) :
    𝒮.valuationIdentity_9 c t ϑ (fun k => K * Algebra.trace ℚ E (ω * x k)) l = K * Algebra.trace ℚ E
      (ω * 𝒮.valuationIdentity_9 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) x l) := by
  rw [valuationIdentityEqElim, valuationIdentityEqElim (z := x)]
  simp_rw [valuationIdentityIdentity_68]
  rw [NumberFieldIsIntegralCondition.traceIdentity_45, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem traceGt_3 [Fintype γ] [DecidableEq γ] [Fintype σ] [DecidableEq σ] {E : Type} [Field E] [NumberField E] (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r))
    (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (t : Fin s → ℚ) (ϑ : ℚ) (K : ℕ) (ω : E) (u : γ → E)
    (h : 𝒮.AevalCoordCondition ρ (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) u) :
    𝒮.AevalCoordCondition ρ c t ϑ (fun k => K * Algebra.trace ℚ E (ω * u k)) := by
  intro i
  have e1 : ∀ l, 𝒮.valuationIdentity_9 c t ϑ (Sum.elim (fun k => K * Algebra.trace ℚ E (ω * u k)) 0) l = K *
      Algebra.trace ℚ E (ω * 𝒮.valuationIdentity_9 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ)
        (Sum.elim u 0) l) := by
    intro l
    rw [← valuationIdentityEqTrace]
    congr 1
    funext k
    cases k <;> simp
  simp_rw [e1]
  rw [← mul_zero (K : ℚ), ← map_zero (Algebra.trace ℚ E), ← mul_zero ω, ← h i, Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc : 𝒮.coordImpl (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) = algebraMap ℚ E ∘ 𝒮.coordImpl c t ϑ :=
    funext fun l => (coordIdentity_17 _ _ _ _ _ l).symm
  rw [hc, ← mvPolynomialIdentity_7, Function.comp_apply,
    show ω * (algebraMap ℚ E (aeval (𝒮.coordImpl c t ϑ) (pderiv l (ρ i))) * (algebraMap ℚ E (𝒮.coordImpl c t ϑ l) *
      𝒮.valuationIdentity_9 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) (Sum.elim u 0) l)) =
      (aeval (𝒮.coordImpl c t ϑ) (pderiv l (ρ i)) * 𝒮.coordImpl c t ϑ l) • (ω *
      𝒮.valuationIdentity_9 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) (Sum.elim u 0) l) by
      rw [Algebra.smul_def, map_mul]; ring, map_smul, smul_eq_mul]
  ring

private theorem submatrixIdentity_13 [Fintype γ] [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) :
    𝒮.adjugateEqPerm (φ ∘ c) (φ ∘ t) (φ ϑ) I = φ (𝒮.adjugateEqPerm c t ϑ I) := by
  rw [evalIdentity_15, evalIdentity_15, RingHom.map_det]
  congr 1
  ext j i
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, valuationIdentityIdentity_68]

private theorem isIntegralInProof_159 {E : Type} [Field E] (m : ℕ) : IsIntegral ℤ (m : E) := by
  have : IsIntegral ℤ (algebraMap ℤ E (m : ℤ)) := isIntegral_algebraMap
  simpa using this

private theorem logBound_220 (m : ℤ) {B : ℝ} (hB1 : 1 ≤ B) (hm : |(m : ℝ)| ≤ B) : ht (m : ℚ) ≤ Real.log B := by
  rw [ht, Module.finrank_self, Nat.cast_one, div_one, Height.logHeight₁_eq_log_mulHeight₁, Rat.mulHeight₁_eq_max]
  apply Real.log_le_log (by simp)
  rw [Rat.num_intCast, Rat.den_intCast]
  rcases le_total m.natAbs 1 with h | h
  · rw [max_eq_right h]; simpa using hB1
  · rw [max_eq_left h, Nat.cast_natAbs, Int.cast_abs]; exact hm

theorem finrankFinrankPos_30 : NumberFieldCardCondition_21 := by
  intro γ σ E _ _ _ _ _ s r n N 𝒮 ρ c h y z q t₀ germInProof_16 hW hd hy hN h1 hyh hz hq
  classical
  have hd1Impl : 1 ≤ finrank ℚ E := Module.finrank_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hd1Impl.trans hd
  set R : ℝ := Real.exp (N * h) with hSubmoduleConditionEqMaxSubmodule
  have hHDvdAlgebraMap : (N : ℝ) ≤ N * h := by nlinarith
  have hR2Impl : 2 ≤ R := by have := Real.add_one_le_exp (N * h); linarith
  have hR1 : 1 ≤ R := by linarith
  have realInProof_33 : (N : ℝ) ≤ R := by have := Real.add_one_le_exp (N * h); linarith
  have hmul : ∀ x ∈ y, Height.mulHeight₁ x ≤ R := by
    intro x hx
    rw [← Real.exp_log (Height.mulHeight₁_pos x), ← Height.logHeight₁_eq_log_mulHeight₁]
    apply Real.exp_le_exp.2
    have hx' := hyh x hx
    rw [ht, div_le_iff₀ (by exact_mod_cast Module.finrank_pos)] at hx'
    have : (finrank ℚ E : ℝ) * h ≤ N * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by linarith)
    linarith
  have hconj : ∀ x ∈ y, ∀ τ : E →+* ℂ, ‖τ x‖ ≤ R := fun x hx τ =>
    (NumberFieldIsIntegralCondition.normLeHeight_4 x τ).trans (hmul x hx)
  choose casesZero hCasesZeroNonneg casesZeroNumberField casesZeroNumberField_2 using fun x : E => NumberField.exists_nat_le_mulHeight₁ x
  set D₀ : ℕ := ∏ x ∈ y, casesZero x with detInProof_24
  have hIsIntegralEqBy_28 : ∀ x ∈ y, IsIntegral ℤ ((D₀ : E) * x) := by
    intro x hx
    rw [detInProof_24, ← Finset.mul_prod_erase y casesZero hx, Nat.cast_mul, mul_comm (casesZero x : E), mul_assoc]
    exact (isIntegralInProof_159 _).mul (casesZeroNumberField_2 x)
  have hPowEqBy_166 : (D₀ : ℝ) ≤ R ^ N := by
    rw [detInProof_24, Nat.cast_prod]
    calc ∏ x ∈ y, (casesZero x : ℝ) ≤ ∏ _x ∈ y, R :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun x hx => (casesZeroNumberField x).trans (hmul x hx)
      _ = R ^ y.card := Finset.prod_const R
      _ ≤ R ^ N := pow_le_pow_right₀ hR1 hy
  set Y : Set E := (y : Set E)
  set M : Submodule ℚ E := Submodule.span ℚ (insert 1 Y)
  obtain ⟨j, hjd, hj⟩ := NumberFieldIsIntegralCondition.powIdentity_192 M (Submodule.subset_span (Set.mem_insert _ _))
  have hAddLeN : j ≤ N := hjd.trans hd
  set F := M ^ j with hArgIdentity
  have hFLeM_2 : F * M ≤ F := by rw [hArgIdentity, ← pow_succ, hj]
  have logHeightInProof_9 : ∀ a ∈ F, ∀ b ∈ F, a * b ∈ F := fun a ha b hb =>
    NumberFieldIsIntegralCondition.powLeF hFLeM_2 j (Submodule.mul_mem_mul ha hb)
  have hHouseEqHouseIntCast : (1 : E) ∈ F := by
    simpa using Submodule.pow_mem_pow M (Submodule.subset_span (Set.mem_insert 1 Y)) j
  have nonnegativeGt : ∀ x ∈ y, x ∈ F := fun x hx => by
    simpa using hFLeM_2 (Submodule.mul_mem_mul hHouseEqHouseIntCast (Submodule.subset_span (Set.mem_insert_of_mem _ hx)))
  have hinv : ∀ x ∈ F, x⁻¹ ∈ F := fun x hx => by
    let A : Subalgebra ℚ E :=
      { carrier := F
        mul_mem' := fun ha hb => logHeightInProof_9 _ ha _ hb
        one_mem' := hHouseEqHouseIntCast
        add_mem' := F.add_mem
        zero_mem' := F.zero_mem
        algebraMap_mem' := fun a => by rw [Algebra.algebraMap_eq_smul_one]; exact F.smul_mem a hHouseEqHouseIntCast }
    exact A.inv_mem_of_algebraic (x := ⟨x, hx⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨ι, _, ω, β, hLogHeightAeval, hrec⟩ := NumberFieldIsIntegralCondition.algebraMapIdentity_154 F _ (Submodule.span_pow _ j).symm hinv
  have hIsIntegralEqBy_9 : ∀ i, (∀ τ : E →+* ℂ, ‖τ (ω i)‖ ≤ R ^ N) ∧ IsIntegral ℤ ((D₀ : E) ^ N * ω i) := by
    intro i
    obtain ⟨h1Impl, h2'⟩ := NumberFieldIsIntegralCondition.normLeIsIntegral Y D₀ hR1 (fun x hx => ⟨hconj x hx, hIsIntegralEqBy_28 x hx⟩) j (ω i) (hLogHeightAeval i)
    refine ⟨fun τ => (h1Impl τ).trans (pow_le_pow_right₀ hR1 hAddLeN), ?_⟩
    rw [show (D₀ : E) ^ N * ω i = (D₀ : E) ^ (N - j) * ((D₀ : E) ^ j * ω i) by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hAddLeN]]
    exact ((isIntegralInProof_159 D₀).pow _).mul h2'
  set φ : ℚ →+* E := algebraMap ℚ E with hφ
  let U : ι × Fin (card σ) → γ → E := fun p k => φ (Algebra.trace ℚ E (ω p.1 * z p.2 k))
  have hzspan : ∀ b, z b ∈ Submodule.span E (Set.range U) := by
    intro b
    have e : z b = ∑ i, β i • U (i, b) := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, U]
      conv_lhs => rw [hrec _ (nonnegativeGt _ (hz b k))]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, b), rfl⟩)
  let A : Matrix γ σ E := Matrix.of fun k i => 𝒮.valuationIdentity_9 (φ ∘ c) t₀ germInProof_16 (Pi.single (.inl k) 1) (.inl i)
  let T : Matrix (Fin s) σ E := Matrix.of fun j i => 𝒮.valuationIdentity_9 (φ ∘ c) t₀ germInProof_16 (Pi.single (.inr j) 1) (.inl i)
  have hspImpl : ∀ (u : γ → E) (v : Fin s → E) (i : σ),
      𝒮.valuationIdentity_9 (φ ∘ c) t₀ germInProof_16 (Sum.elim u v) (.inl i) = Matrix.vecMul u A i + Matrix.vecMul v T i := by
    intro u v i
    rw [valuationIdentityIdentity_13]
    rfl
  obtain ⟨e, he⟩ := NumberFieldIsIntegralCondition.matrixIdentity_54 A T U z hzspan fun v => by
    obtain ⟨eisensteinSeriesUpperHalfPlane, y', hvImpl⟩ := hW.2.2.1 v
    exact ⟨eisensteinSeriesUpperHalfPlane, y', funext fun i => by rw [hvImpl i, hspImpl, Pi.add_apply]⟩
  let ω' : Fin (card σ) → E := fun b => (e b).elim 0 fun p => ω p.1
  let b' : Fin (card σ) → Fin (card σ) := fun b => (e b).elim b fun p => p.2
  have hUe : ∀ b, (e b).elim 0 U = fun k => φ (Algebra.trace ℚ E (ω' b * z (b' b) k)) := by
    intro b
    simp only [U, ω', b']
    cases e b <;> funext k <;> simp
  have hIsIntegralEqBy_23 : ∀ b, (∀ τ : E →+* ℂ, ‖τ (ω' b)‖ ≤ R ^ N) ∧ IsIntegral ℤ ((D₀ : E) ^ N * ω' b) := by
    intro b
    cases hb : e b with
    | none => simp [ω', hb, isIntegral_zero, pow_nonneg (zero_le_one.trans hR1)]
    | some p => simpa [ω', hb] using hIsIntegralEqBy_9 p.1
  set K : ℕ := D₀ ^ (N + 1) with hK
  have hMulDistinct_2 : (K : ℝ) ≤ R ^ (N * (N + 1)) := by
    rw [hK, Nat.cast_pow, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hPowEqBy_166 _
  have hint : ∀ b k, ∃ m : ℤ, (m : ℚ) = K * Algebra.trace ℚ E (ω' b * z (b' b) k) := by
    intro b k
    obtain ⟨m, hm⟩ := NumberFieldIsIntegralCondition.traceIdentity_28 ((hIsIntegralEqBy_23 b).2.mul (hIsIntegralEqBy_28 _ (hz _ k)))
    refine ⟨m, ?_⟩
    rw [hm, show (D₀ : E) ^ N * ω' b * ((D₀ : E) * z (b' b) k) = ((K : ℕ) : E) * (ω' b * z (b' b) k) by
      rw [hK]; push_cast; ring, NumberFieldIsIntegralCondition.traceIdentity_49]
  choose z' hz' using hint
  have hTranscendentalIdentity_3 : ∀ (a x : E) {A' B' : ℝ}, 0 ≤ A' → 0 ≤ B' → (∀ τ : E →+* ℂ, ‖τ a‖ ≤ A') →
      (∀ τ : E →+* ℂ, ‖τ x‖ ≤ B') → |((Algebra.trace ℚ E (a * x) : ℚ) : ℝ)| ≤ N * (A' * B') := by
    intro a x A' B' hA hB ha hx
    refine (NumberFieldIsIntegralCondition.traceLeFinrank _).trans ?_
    calc ∑ τ : E →ₐ[ℚ] ℂ, ‖τ (a * x)‖ ≤ ∑ sumLeSum : E →ₐ[ℚ] ℂ, A' * B' := Finset.sum_le_sum fun τ _ => by
          rw [map_mul, norm_mul]
          exact mul_le_mul (ha (τ : E →+* ℂ)) (hx (τ : E →+* ℂ)) (norm_nonneg _) hA
      _ = finrank ℚ E * (A' * B') := by rw [Finset.sum_const, Finset.card_univ, AlgHom.card ℚ E ℂ, nsmul_eq_mul]
      _ ≤ N * (A' * B') := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (mul_nonneg hA hB)
  have hIdealEqPosOfNeZero : 0 ≤ R := by linarith
  have hWithZeroIdentity : N * (N + 1) + N + 5 ≤ (N + 2) ^ 5 := by
    have hLogEqDivLeSelf : 1 ≤ N := by exact_mod_cast hN1
    calc N * (N + 1) + N + 5 ≤ (N + 2) ^ 2 := by nlinarith
      _ ≤ (N + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hexpImpl : ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) ≤ (N + 2) ^ 6 * h := by
    have : (N * (N + 1) + N + 5) * N ≤ (N + 2) ^ 6 := by
      calc (N * (N + 1) + N + 5) * N ≤ (N + 2) ^ 5 * (N + 2) := Nat.mul_le_mul hWithZeroIdentity (by omega)
        _ = (N + 2) ^ 6 := by ring
    have h' : ((N * (N + 1) + N + 5 : ℕ) : ℝ) * N ≤ (N + 2) ^ 6 := by exact_mod_cast this
    calc ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) = ((N * (N + 1) + N + 5 : ℕ) : ℝ) * N * h := by ring
      _ ≤ (N + 2) ^ 6 * h := mul_le_mul_of_nonneg_right h' (by linarith)
  have hLogLePow_15 : ∀ a : ℕ, Real.log (R ^ a) = a * (N * h) := fun a => by rw [Real.log_pow, hSubmoduleConditionEqMaxSubmodule, Real.log_exp]
  set m₁ : ℕ := ⌈R ^ (N * (N + 1) + N + 4)⌉₊ with hm₁
  have hCeilPosIdentity_4 : 0 < m₁ := Nat.ceil_pos.2 (pow_pos (by linarith) _)
  have hPowEqBy_727 : (m₁ : ℝ) ≤ R ^ (N * (N + 1) + N + 5) := by
    have h1Impl : 1 ≤ R ^ (N * (N + 1) + N + 4) := one_le_pow₀ hR1
    calc (m₁ : ℝ) ≤ R ^ (N * (N + 1) + N + 4) + 1 := (Nat.ceil_lt_add_one (by linarith)).le
      _ ≤ R ^ (N * (N + 1) + N + 4) * R := by nlinarith
      _ = R ^ (N * (N + 1) + N + 5) := by rw [← pow_succ]
  refine ⟨z', 1, m₁, one_pos, hCeilPosIdentity_4, ?_, ?_, ?_, ?_⟩
  · simp only [Nat.cast_one, one_mul]
    calc Real.log m₁ ≤ Real.log (R ^ (N * (N + 1) + N + 5)) := Real.log_le_log (by exact_mod_cast hCeilPosIdentity_4) hPowEqBy_727
      _ = ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) := hLogLePow_15 _
      _ ≤ _ := hexpImpl
  · intro b k
    have hb : |((z' b k : ℤ) : ℝ)| ≤ R ^ (N * (N + 1) + N + 2) := by
      have e1 : ((z' b k : ℤ) : ℝ) = (K : ℝ) * ((Algebra.trace ℚ E (ω' b * z (b' b) k) : ℚ) : ℝ) := by
        have := congrArg (fun x : ℚ => (x : ℝ)) (hz' b k)
        push_cast at this ⊢
        exact this
      rw [e1, abs_mul, Nat.abs_cast]
      have htrImpl := hTranscendentalIdentity_3 (ω' b) (z (b' b) k) (pow_nonneg hIdealEqPosOfNeZero N) hIdealEqPosOfNeZero (hIsIntegralEqBy_23 b).1 (hconj _ (hz _ k))
      calc (K : ℝ) * |((Algebra.trace ℚ E (ω' b * z (b' b) k) : ℚ) : ℝ)| ≤ R ^ (N * (N + 1)) * (N * (R ^ N * R)) :=
            mul_le_mul hMulDistinct_2 htrImpl (abs_nonneg _) (pow_nonneg hIdealEqPosOfNeZero _)
        _ ≤ R ^ (N * (N + 1)) * (R * (R ^ N * R)) := by gcongr
        _ = R ^ (N * (N + 1) + N + 2) := by ring
    calc ht ((z' b k : ℤ) : ℚ) ≤ Real.log (R ^ (N * (N + 1) + N + 2)) := logBound_220 _ (one_le_pow₀ hR1) hb
      _ = ((N * (N + 1) + N + 2 : ℕ) : ℝ) * (N * h) := hLogLePow_15 _
      _ ≤ ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) := by
          apply mul_le_mul_of_nonneg_right _ (by nlinarith)
          exact_mod_cast (by omega : N * (N + 1) + N + 2 ≤ N * (N + 1) + N + 5)
      _ ≤ _ := hexpImpl
  · intro v
    obtain ⟨eisensteinSeriesUpperHalfPlane, y', hvImpl⟩ := he v
    have hProdPosIdentity_4 : 0 < D₀ := Finset.prod_pos fun x _ => Nat.pos_of_ne_zero (hCasesZeroNonneg x)
    have hK0 : (K : E) ≠ 0 := by rw [hK]; exact_mod_cast (pow_pos hProdPosIdentity_4 _).ne'
    refine ⟨eisensteinSeriesUpperHalfPlane, fun b => y' b / K, fun i => ?_⟩
    rw [hspImpl, congrFun hvImpl i, Pi.add_apply]
    congr 2
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hUe]
    funext k
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← map_intCast φ, hz' b k, φ.map_mul, map_natCast]
    field_simp
  · intro t ϑ hreg b
    have hAlgebraMapIdentity_94 := kaehlerDifferentialMembership_2 φ 𝒮 c t ϑ hreg
    obtain ⟨hSubmoduleCompletionWitt, hEqImpl⟩ := hW.2.2.2 E (φ ∘ t) (φ ϑ) hAlgebraMapIdentity_94 (b' b)
    refine ⟨?_, ?_⟩
    · have e : (fun k => ((z' b k : ℤ) : ℚ)) = fun k => (K : ℚ) * Algebra.trace ℚ E (ω' b * z (b' b) k) :=
        funext (hz' b)
      rw [e]
      exact traceGt_3 𝒮 ρ c t ϑ K (ω' b) (z (b' b)) hSubmoduleCompletionWitt
    intro w I v hminImpl hmax hvImpl l
    set aQ : γ ⊕ Fin s → σ ⊕ Fin r → ℚ := fun k l => 𝒮.valuationIdentity_9 c t ϑ (Pi.single k 1) l with fixInProof_2
    let MatrixTopCondition : Matrix (Fin s) (Fin s) ℚ := Matrix.of fun j i => aQ (.inr j) (I i)
    have hOnePointNeOneNeZero : MatrixTopCondition.det ≠ 0 := by rw [← evalIdentity_15]; exact hminImpl
    let matrixInr_3 : Matrix (Fin s) (Fin s) E := Matrix.of fun j i => φ (aQ (.inr j) (I i))
    have hMatrixIdentity_45 : matrixInr_3.det ≠ 0 := by
      have : matrixInr_3 = φ.mapMatrix MatrixTopCondition := by ext; rfl
      rw [this, ← RingHom.map_det]
      exact (map_ne_zero φ).2 hOnePointNeOneNeZero
    have hLE : ∀ (u : γ → E) (v : Fin s → E) l, 𝒮.valuationIdentity_9 (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim u v) l =
        ∑ k, u k * φ (aQ (.inl k) l) + ∑ j, v j * φ (aQ (.inr j) l) := by
      intro u v l
      rw [valuationIdentityIdentity_13]
      simp only [valuationIdentityIdentity_68, fixInProof_2]
    let matrixZModEqEval : Fin s → E := fun i => ∑ k, z (b' b) k * φ (aQ (.inl k) (I i))
    let normBoundInProof : Fin s → E := Matrix.vecMul (-matrixZModEqEval) matrixInr_3⁻¹
    have isAlgebraicInProof_148 : Matrix.vecMul normBoundInProof matrixInr_3 = -matrixZModEqEval := by
      simp only [normBoundInProof, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hMatrixIdentity_45), Matrix.vecMul_one]
    have hzeroImpl : ∀ i, 𝒮.valuationIdentity_9 (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim (z (b' b)) normBoundInProof) (I i) = 0 := by
      intro i
      rw [hLE]
      have := congrFun isAlgebraicInProof_148 i
      simp only [Matrix.vecMul, dotProduct, matrixInr_3, Matrix.of_apply, Pi.neg_apply] at this
      rw [this]
      simp [matrixZModEqEval]
    have hPadicNorm_3 : ∀ I', 𝒮.adjugateEqPerm (φ ∘ c) (φ ∘ t) (φ ϑ) I' = φ (𝒮.adjugateEqPerm c t ϑ I') := fun I' =>
      submatrixIdentity_13 φ 𝒮 c t ϑ I'
    have hMapNeZeroDistinct_18 : 𝒮.adjugateEqPerm (φ ∘ c) (φ ∘ t) (φ ϑ) I ≠ 0 := by rw [hPadicNorm_3]; exact (map_ne_zero φ).2 hminImpl
    have hIsAlgebraicEqBy_5 := hEqImpl I normBoundInProof hMapNeZeroDistinct_18 hzeroImpl l
    set padicNormInProof_6 : (Fin s → σ ⊕ Fin r) → ℚ := fun I' => 𝒮.adjugateEqPerm c t ϑ I' / 𝒮.adjugateEqPerm c t ϑ I with hPadicIntEqMul
    have infinitePlaceInProof_41 : (fun I' => 𝒮.adjugateEqPerm (φ ∘ c) (φ ∘ t) (φ ϑ) I' / 𝒮.adjugateEqPerm (φ ∘ c) (φ ∘ t) (φ ϑ) I) =
        fun I' => φ (padicNormInProof_6 I') := by
      funext I'
      rw [hPadicIntEqMul, map_div₀, hPadicNorm_3, hPadicNorm_3]
    simp only [Algebra.algebraMap_self, RingHom.coe_id, Function.id_comp] at hIsAlgebraicEqBy_5
    simp only [infinitePlaceInProof_41] at hIsAlgebraicEqBy_5
    set VojtaEffectiveImpl := 𝒮.valuationIdentity_9 (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim (z (b' b)) normBoundInProof) l with vojtaEffectiveValuationIdentity
    let v' : Fin s → ℚ := fun j => K * Algebra.trace ℚ E (ω' b * normBoundInProof j)
    have hdir : Sum.elim (fun k => ((z' b k : ℤ) : ℚ)) v' =
        fun k => (K : ℚ) * Algebra.trace ℚ E (ω' b * (Sum.elim (z (b' b)) normBoundInProof) k) := by
      funext k
      cases k with
      | inl k => exact hz' b k
      | inr j => rfl
    have hvalImpl : ∀ l', 𝒮.valuationIdentity_9 c t ϑ (Sum.elim (fun k => ((z' b k : ℤ) : ℚ)) v') l' =
        K * Algebra.trace ℚ E (ω' b * 𝒮.valuationIdentity_9 (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim (z (b' b)) normBoundInProof) l') := by
      intro l'
      rw [hdir, valuationIdentityEqTrace]
    have hv' : ∀ i, 𝒮.valuationIdentity_9 c t ϑ (Sum.elim (fun k => ((z' b k : ℤ) : ℚ)) v') (I i) = 0 := by
      intro i
      rw [hvalImpl, hzeroImpl, mul_zero, map_zero, mul_zero]
    have hvv : v = v' := by
      have hdiff : Matrix.vecMul (v - v') MatrixTopCondition = 0 := by
        funext i
        have h1 := hvImpl i
        have h2 := hv' i
        rw [valuationIdentityIdentity_13] at h1 h2
        simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply, MatrixTopCondition,
          Matrix.of_apply, fixInProof_2]
        linarith
      have := congrArg (fun x => Matrix.vecMul x MatrixTopCondition⁻¹) hdiff
      simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hOnePointNeOneNeZero), Matrix.vecMul_one,
        Matrix.zero_vecMul] at this
      exact sub_eq_zero.1 this
    rw [hvv, hvalImpl]
    have hcard : (n : ℝ) * ((n + 1 : ℝ) ^ card (Fin s → σ ⊕ Fin r)) ≤ N := by
      have : n * (n + 1) ^ card (Fin s → σ ⊕ Fin r) ≤ N := by
        rw [show card (Fin s → σ ⊕ Fin r) = (card σ + r) ^ s by simp [Fintype.card_sum]]
        calc n * (n + 1) ^ ((card σ + r) ^ s) ≤ (n + 1) * (n + 1) ^ ((card σ + r) ^ s) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = (n + 1) ^ ((card σ + r) ^ s + 1) := by ring
          _ ≤ N := hN
      exact_mod_cast this
    cases w with
    | none =>
      simp only [elimPadicNorm, Option.elim, Nat.cast_one, one_mul]
      have hρ : ∀ I', |(padicNormInProof_6 I' : ℝ)| ≤ 1 := by
        intro I'
        have := hmax I'
        simp only [elimPadicNorm, Option.elim] at this
        rw [hPadicIntEqMul, Rat.cast_div, abs_div, div_le_one (abs_pos.2 (by exact_mod_cast hminImpl))]
        exact this
      have hzInProof : ∀ τ : E →+* ℂ, ‖τ VojtaEffectiveImpl‖ ≤ R ^ 3 := by
        intro τ
        have heq := congrArg τ hIsAlgebraicEqBy_5
        simp only [map_add, map_sum, map_mul, map_pow, map_zero] at heq
        have hb1 := NumberFieldIsIntegralCondition.normLeSum_4 (τ VojtaEffectiveImpl) _ heq
        have hb2 : ∑ k : Fin n, ‖τ (aeval (fun I' => φ (padicNormInProof_6 I')) (q (b' b) I l k))‖ ≤ N * R := by
          calc ∑ k : Fin n, ‖τ (aeval (fun I' => φ (padicNormInProof_6 I')) (q (b' b) I l k))‖
              ≤ ∑ _k : Fin n, ((n + 1 : ℝ) ^ card (Fin s → σ ⊕ Fin r)) * R := Finset.sum_le_sum fun k _ => by
                have := NumberFieldIsIntegralCondition.aevalLeSupport (q (b' b) I l k) (hW.1 _ _ _ _) Y (hq _ _ _ _) τ hIdealEqPosOfNeZero
                  (fun x hx => hconj x hx τ) padicNormInProof_6 hρ
                exact_mod_cast this
            _ = n * ((n + 1 : ℝ) ^ card (Fin s → σ ⊕ Fin r)) * R := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
            _ ≤ N * R := mul_le_mul_of_nonneg_right hcard hIdealEqPosOfNeZero
        have h3 : (N : ℝ) * R ≤ R * R := mul_le_mul_of_nonneg_right realInProof_33 hIdealEqPosOfNeZero
        have h4 : 1 + R * R ≤ R ^ 3 := by nlinarith
        linarith
      calc |(((K : ℚ) * Algebra.trace ℚ E (ω' b * VojtaEffectiveImpl) : ℚ) : ℝ)|
          = K * |((Algebra.trace ℚ E (ω' b * VojtaEffectiveImpl) : ℚ) : ℝ)| := by push_cast; rw [abs_mul, Nat.abs_cast]
        _ ≤ R ^ (N * (N + 1)) * (N * (R ^ N * R ^ 3)) :=
            mul_le_mul hMulDistinct_2 (hTranscendentalIdentity_3 _ _ (pow_nonneg hIdealEqPosOfNeZero _) (pow_nonneg hIdealEqPosOfNeZero _) (hIsIntegralEqBy_23 b).1 hzInProof) (abs_nonneg _)
              (pow_nonneg hIdealEqPosOfNeZero _)
        _ ≤ R ^ (N * (N + 1)) * (R * (R ^ N * R ^ 3)) := by gcongr
        _ = R ^ (N * (N + 1) + N + 4) := by ring
        _ ≤ m₁ := Nat.le_ceil _
    | some p =>
      have : Fact (p : ℕ).Prime := ⟨p.2⟩
      simp only [elimPadicNorm, Option.elim, Nat.cast_one, one_mul]
      have hUnivMembership : ∀ I', padicNorm p (padicNormInProof_6 I') ≤ 1 := by
        intro I'
        have h' := hmax I'
        simp only [elimPadicNorm, Option.elim] at h'
        have h'' : padicNorm p (𝒮.adjugateEqPerm c t ϑ I') ≤ padicNorm p (𝒮.adjugateEqPerm c t ϑ I) := by exact_mod_cast h'
        rw [hPadicIntEqMul, padicNorm.div, div_le_one (lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero hminImpl).symm)]
        exact h''
      set β : ℕ := ∏ I', (padicNormInProof_6 I').den with hAddIdentity_9
      have hβ : padicNorm p ((β ^ n : ℕ) : ℚ) = 1 := by
        have := (padicNorm.int_eq_one_iff (p := p) ((β ^ n : ℕ) : ℤ)).2 (by
          intro hdvd
          have h1Impl : (p : ℕ) ∣ β ^ n := Int.natCast_dvd_natCast.1 hdvd
          have valuationEval_2 := (Nat.Prime.prime p.2).dvd_of_dvd_pow h1Impl
          obtain ⟨I', -, hI'⟩ := ((Nat.Prime.prime p.2).dvd_finsetProd_iff _).1 valuationEval_2
          have h2' := NumberFieldIsIntegralCondition.padicNormEqOne (hUnivMembership I')
          rw [padicNorm.int_eq_one_iff] at h2'
          exact h2' (Int.natCast_dvd_natCast.2 hI'))
        simpa using this
      set μ : E := ((β : ℕ) : E) ^ n * D₀ with hμ
      have hMulLeJ : ∀ k, IsIntegral ℤ (μ * aeval (fun I' => φ (padicNormInProof_6 I')) (q (b' b) I l k)) := fun k =>
        NumberFieldIsIntegralCondition.isIntegralGtAlgebraMap _ (hW.1 _ _ _ _) Y (hq _ _ _ _) D₀ hIsIntegralEqBy_28 padicNormInProof_6
      have hValuePos_29 : IsIntegral ℤ μ := ((isIntegralInProof_159 _).pow _).mul (isIntegralInProof_159 _)
      have hSubmoduleSpan : IsIntegral ℤ (μ * VojtaEffectiveImpl) := by
        refine NumberFieldIsIntegralCondition.isIntegralInProof_4 (μ * VojtaEffectiveImpl)
          (fun k => μ ^ (n - 1 - k) * (μ * aeval (fun I' => φ (padicNormInProof_6 I')) (q (b' b) I l k)))
          (fun k => (hValuePos_29.pow _).mul (hMulLeJ k)) ?_
        have e : (μ * VojtaEffectiveImpl) ^ n + ∑ k : Fin n, μ ^ (n - 1 - k) * (μ * aeval (fun I' => φ (padicNormInProof_6 I')) (q (b' b) I l k)) *
            (μ * VojtaEffectiveImpl) ^ (k : ℕ) = μ ^ n * (VojtaEffectiveImpl ^ n + ∑ k : Fin n, aeval (fun I' => φ (padicNormInProof_6 I')) (q (b' b) I l k) *
              VojtaEffectiveImpl ^ (k : ℕ)) := by
          rw [mul_add, Finset.mul_sum, mul_pow]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          have hk := k.2
          rw [show μ ^ n = μ ^ (n - 1 - k) * μ * μ ^ (k : ℕ) by
            rw [← pow_succ, ← pow_add]; congr 1; omega]
          ring
        rw [e, hIsAlgebraicEqBy_5, mul_zero]
      obtain ⟨m, hm⟩ := NumberFieldIsIntegralCondition.traceIdentity_28 ((hIsIntegralEqBy_23 b).2.mul hSubmoduleSpan)
      have hX : ((β ^ n : ℕ) : ℚ) * (K * Algebra.trace ℚ E (ω' b * VojtaEffectiveImpl)) = m := by
        rw [hm, show (D₀ : E) ^ N * ω' b * (μ * VojtaEffectiveImpl) = ((β ^ n * K : ℕ) : E) * (ω' b * VojtaEffectiveImpl) by
          rw [hμ, hK]; push_cast; ring, NumberFieldIsIntegralCondition.traceIdentity_49]
        push_cast
        ring
      have hpn : padicNorm p (K * Algebra.trace ℚ E (ω' b * VojtaEffectiveImpl)) ≤ 1 := by
        have := padicNorm.of_int (p := p) m
        rw [← hX, padicNorm.mul, hβ, one_mul] at this
        exact this
      exact_mod_cast hpn

end Arithmetic.V.GrowthSteps
