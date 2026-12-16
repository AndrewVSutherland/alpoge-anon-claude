import P.VojtaSharpForm.TangentSpaceHeights.ArithmeticCondition
import P.VojtaSharpForm.TangentSpaceHeights.TraceIdentity

noncomputable section
namespace Arithmetic.V.SharpForm.NumberFieldCardCondition_30
open MvPolynomial NumberField Module Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm
open Fintype (card)

variable {γ σ : Type} {s r : ℕ}

theorem unfoldDerivationEq {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (c : γ → S)
    (x : Fin s → S) (Θ : S) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    φ (evalDerivation c x Θ W) = evalDerivation (φ ∘ c) (φ ∘ x) (φ Θ) W := by
  rw [evalDerivation, evalDerivation, Polynomial.hom_eval₂]
  congr 1
  ext i
  · simp [derivationInProof_2]
  · cases i <;> simp [derivationInProof_2]

theorem valuationIdentityIdentity_30 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → S)
    (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.valuationIdentity_5 c t ϑ z f = ∑ k, z k * 𝒮.valuationIdentity_5 c t ϑ (Pi.single k 1) f := by
  simp only [FieldCharZeroCharZeroData.valuationIdentity_5, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem valuationIdentityEqElim [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → S)
    (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationIdentity_9 c t ϑ z l = ∑ k, z k * 𝒮.valuationIdentity_9 c t ϑ (Pi.single k 1) l := by
  simp only [FieldCharZeroCharZeroData.valuationIdentity_9, valuationIdentityIdentity_30 𝒮 c t ϑ z, Finset.sum_div, mul_sub, Finset.sum_sub_distrib, mul_div_assoc]

theorem valuationIdentityIdentity_14 [Fintype γ] [DecidableEq γ] {S κ : Type} [Field S] [Fintype κ] (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (a : κ → S) (Z : κ → γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationIdentity_9 c t ϑ (∑ τ, a τ • Z τ) l = ∑ τ, a τ * 𝒮.valuationIdentity_9 c t ϑ (Z τ) l := by
  have e : ∀ τ, 𝒮.valuationIdentity_9 c t ϑ (Z τ) l = ∑ k, Z τ k * 𝒮.valuationIdentity_9 c t ϑ (Pi.single k 1) l := fun τ =>
    valuationIdentityEqElim 𝒮 c t ϑ (Z τ) l
  rw [valuationIdentityEqElim]
  simp only [e, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem valuationIdentityIdentity_23 [Fintype γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    φ (𝒮.valuationIdentity_9 c t ϑ z l) = 𝒮.valuationIdentity_9 (φ ∘ c) (φ ∘ t) (φ ϑ) (φ ∘ z) l := by
  simp [FieldCharZeroCharZeroData.valuationIdentity_9, FieldCharZeroCharZeroData.valuationIdentity_5, map_div₀, map_sub, map_mul, map_sum, unfoldDerivationEq]

theorem coordIdentity_17 {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) :
    φ (𝒮.coordImpl c t ϑ l) = 𝒮.coordImpl (φ ∘ c) (φ ∘ t) (φ ϑ) l := by
  simp [FieldCharZeroCharZeroData.coordImpl, map_div₀, unfoldDerivationEq]

theorem kaehlerDifferentialMembership_2 {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (h : 𝒮.RegularImpl c t ϑ) : 𝒮.RegularImpl (φ ∘ c) (φ ∘ t) (φ ϑ) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun l => ?_⟩
  · rw [← unfoldDerivationEq, h1, map_zero]
  · rw [← unfoldDerivationEq]; exact (map_ne_zero φ).2 h2
  · rw [← coordIdentity_17]; exact (map_ne_zero φ).2 (h3 l)

theorem singleIdentity_79 [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (k : γ ⊕ Fin s) :
    φ ∘ (Pi.single k 1 : γ ⊕ Fin s → S) = Pi.single k 1 := by
  funext x
  by_cases hx : x = k
  · subst hx; simp
  · simp [hx]

theorem valuationIdentityIdentity_13 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → S)
    (t : Fin s → S) (ϑ : S) (u : γ → S) (v : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationIdentity_9 c t ϑ (Sum.elim u v) l = ∑ k, u k * 𝒮.valuationIdentity_9 c t ϑ (Pi.single (.inl k) 1) l +
      ∑ j, v j * 𝒮.valuationIdentity_9 c t ϑ (Pi.single (.inr j) 1) l := by
  rw [valuationIdentityEqElim, Fintype.sum_sum_type]
  rfl

theorem evalIdentity_15 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → S)
    (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) :
    𝒮.adjugateEqPerm c t ϑ I = (Matrix.of fun j i => 𝒮.valuationIdentity_9 c t ϑ (Pi.single (.inr j) 1) (I i)).det := by
  unfold FieldCharZeroCharZeroData.adjugateEqPerm
  congr 1
  ext j i
  rw [Matrix.of_apply, Matrix.of_apply, valuationIdentityIdentity_13]
  simp [Pi.single_apply]

theorem valuationIdentityIdentity_68 [Fintype γ] [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S')
    (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S) (k : γ ⊕ Fin s) (l : σ ⊕ Fin r) :
    𝒮.valuationIdentity_9 (φ ∘ c) (φ ∘ t) (φ ϑ) (Pi.single k 1) l = φ (𝒮.valuationIdentity_9 c t ϑ (Pi.single k 1) l) := by
  rw [valuationIdentityIdentity_23, singleIdentity_79]

theorem mvPolynomialIdentity_7 {ι S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (f : ι → S)
    (P : MvPolynomial ι ℤ) : φ (aeval f P) = aeval (φ ∘ f) P := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem submatrixIdentity_13 [Fintype γ] [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S')
    (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) :
    𝒮.adjugateEqPerm (φ ∘ c) (φ ∘ t) (φ ϑ) I = φ (𝒮.adjugateEqPerm c t ϑ I) := by
  rw [evalIdentity_15, evalIdentity_15, RingHom.map_det]
  congr 1
  ext j i
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, valuationIdentityIdentity_68]

theorem aevalIdentity_30 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → S)
    (t : Fin s → S) (ϑ : S) {I : Fin s → σ ⊕ Fin r} (hI : 𝒮.adjugateEqPerm c t ϑ I ≠ 0) (u : γ → S) :
    ∃ y : Fin s → S, ∀ j, 𝒮.valuationIdentity_9 c t ϑ (Sum.elim u y) (I j) = 0 := by
  set M : Matrix (Fin s) (Fin s) S := Matrix.of fun j i => 𝒮.valuationIdentity_9 c t ϑ (Pi.single (.inr j) 1) (I i) with hM
  have hdetImpl : M.det ≠ 0 := by rw [hM, ← evalIdentity_15]; exact hI
  set g : Fin s → S := fun i => ∑ k, u k * 𝒮.valuationIdentity_9 c t ϑ (Pi.single (.inl k) 1) (I i) with hg
  refine ⟨Matrix.vecMul (-g) M⁻¹, fun j => ?_⟩
  have hy : Matrix.vecMul (Matrix.vecMul (-g) M⁻¹) M = -g := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdetImpl), Matrix.vecMul_one]
  have h2 : ∑ j', Matrix.vecMul (-g) M⁻¹ j' * 𝒮.valuationIdentity_9 c t ϑ (Pi.single (.inr j') 1) (I j) = -g j := by
    exact congrFun hy j
  rw [valuationIdentityIdentity_13, h2, hg]
  exact add_neg_cancel _

theorem matrixValuationIdentityEq [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → S)
    (t : Fin s → S) (ϑ : S) {I : Fin s → σ ⊕ Fin r} (hI : 𝒮.adjugateEqPerm c t ϑ I ≠ 0) {u : γ → S} {y y' : Fin s → S}
    (h : ∀ j, 𝒮.valuationIdentity_9 c t ϑ (Sum.elim u y) (I j) = 𝒮.valuationIdentity_9 c t ϑ (Sum.elim u y') (I j)) : y = y' := by
  set M : Matrix (Fin s) (Fin s) S := Matrix.of fun j i => 𝒮.valuationIdentity_9 c t ϑ (Pi.single (.inr j) 1) (I i) with hM
  have hdetImpl : M.det ≠ 0 := by rw [hM, ← evalIdentity_15]; exact hI
  have hdiff : Matrix.vecMul (y - y') M = 0 := by
    funext i
    have h1 := h i
    rw [valuationIdentityIdentity_13, valuationIdentityIdentity_13] at h1
    simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply, hM,
      Matrix.of_apply]
    linear_combination h1
  have h2 := congrArg (fun x => Matrix.vecMul x M⁻¹) hdiff
  simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetImpl), Matrix.vecMul_one,
    Matrix.zero_vecMul] at h2
  exact sub_eq_zero.1 h2

theorem elimSumApply [Fintype γ] [DecidableEq γ] [Fintype σ] [DecidableEq σ] {S κ : Type} [Field S] [Fintype κ]
    (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (a : κ → S) (u : κ → γ → S) (h : ∀ τ, 𝒮.AevalCoordCondition ρ c t ϑ (u τ)) :
    𝒮.AevalCoordCondition ρ c t ϑ (∑ τ, a τ • u τ) := by
  intro i
  have e : Sum.elim (∑ τ, a τ • u τ) (0 : Fin s → S) = ∑ τ, a τ • Sum.elim (u τ) 0 := by
    funext k
    cases k <;> simp [Finset.sum_apply]
  simp only [e, valuationIdentityIdentity_14, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun τ _ => ?_
  have h' := h τ i
  calc ∑ l, aeval (𝒮.coordImpl c t ϑ) (pderiv l (ρ i)) * (𝒮.coordImpl c t ϑ l * (a τ * 𝒮.valuationIdentity_9 c t ϑ (Sum.elim (u τ) 0) l))
      = a τ * ∑ l, aeval (𝒮.coordImpl c t ϑ) (pderiv l (ρ i)) * (𝒮.coordImpl c t ϑ l *
          𝒮.valuationIdentity_9 c t ϑ (Sum.elim (u τ) 0) l) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [h', mul_zero]

theorem injectiveMapZero [Fintype γ] [Fintype σ] [DecidableEq σ] {S S' : Type} [Field S] [Field S']
    (φ : S →+* S') (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S)
    (t : Fin s → S) (ϑ : S) (u : γ → S) (h : 𝒮.AevalCoordCondition ρ (φ ∘ c) (φ ∘ t) (φ ϑ) (φ ∘ u)) :
    𝒮.AevalCoordCondition ρ c t ϑ u := by
  intro i
  apply φ.injective
  rw [map_zero, ← h i, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc : 𝒮.coordImpl (φ ∘ c) (φ ∘ t) (φ ϑ) = φ ∘ 𝒮.coordImpl c t ϑ := funext fun l => (coordIdentity_17 φ 𝒮 c t ϑ l).symm
  have hz : Sum.elim (φ ∘ u) (0 : Fin s → S') = φ ∘ Sum.elim u 0 := by
    funext k
    cases k <;> simp
  rw [hc, hz, ← valuationIdentityIdentity_23, map_mul, map_mul, mvPolynomialIdentity_7]
  rfl


section NormEmbeddingLeHousePowerBasisTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

omit [NumberField F] in
theorem sumIdentity_542 (φ : F →+* ℂ) {x : E} {m : ℤ} (hm : (m : ℚ) = Algebra.trace ℚ E x) :
    φ (m : F) = ∑ τ : E →ₐ[ℚ] ℂ, τ x := by
  rw [map_intCast, ← trace_eq_sum_embeddings ℂ (K := ℚ) (L := E) (x := x), ← hm, map_intCast]

theorem valuationIdentityEqEval [Fintype γ] [DecidableEq γ] [Fintype σ] [DecidableEq σ]
    (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) {n : ℕ}
    {z : Fin (card σ) → γ → E}
    {q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) E}
    {t₀ : Fin s → E} {germInProof_16 : E} (hW : 𝒮.TotalDegreeRegularCondition ρ (algebraMap ℚ E ∘ c) n z q t₀ germInProof_16) (i : Fin (card σ)) (a : E)
    {z' : γ → ℤ} (hz' : ∀ k, (z' k : ℚ) = Algebra.trace ℚ E (a * z i k)) {t : Fin s → F} {ϑ : F}
    (hreg : 𝒮.RegularImpl (algebraMap ℚ F ∘ c) t ϑ) (φ : F →+* ℂ) :
    𝒮.AevalCoordCondition ρ (algebraMap ℚ F ∘ c) t ϑ (fun k => (z' k : F)) ∧ ∀ (I : Fin s → σ ⊕ Fin r) (v : Fin s → F),
      𝒮.adjugateEqPerm (algebraMap ℚ F ∘ c) t ϑ I ≠ 0 →
      (∀ j, 𝒮.valuationIdentity_9 (algebraMap ℚ F ∘ c) t ϑ (Sum.elim (fun k => (z' k : F)) v) (I j) = 0) → ∀ l,
      ∃ u : (E →ₐ[ℚ] ℂ) → ℂ, φ (𝒮.valuationIdentity_9 (algebraMap ℚ F ∘ c) t ϑ (Sum.elim (fun k => (z' k : F)) v) l) =
        ∑ τ, τ a * u τ ∧ ∀ τ : E →ₐ[ℚ] ℂ, u τ ^ n + ∑ k, eval₂ (τ : E →+* ℂ) (fun I' => φ
          (𝒮.adjugateEqPerm (algebraMap ℚ F ∘ c) t ϑ I' / 𝒮.adjugateEqPerm (algebraMap ℚ F ∘ c) t ϑ I)) (q i I l k) *
            u τ ^ (k : ℕ) = 0 := by
  set cF := algebraMap ℚ F ∘ c with hcF
  have hHelim := kaehlerDifferentialMembership_2 φ 𝒮 cF t ϑ hreg
  have key : ∀ τ : E →+* ℂ, 𝒮.AevalCoordCondition ρ (φ ∘ cF) (φ ∘ t) (φ ϑ) (τ ∘ z i) ∧
      ∀ (I : Fin s → σ ⊕ Fin r) (y : Fin s → ℂ), 𝒮.adjugateEqPerm (φ ∘ cF) (φ ∘ t) (φ ϑ) I ≠ 0 →
      (∀ j, 𝒮.valuationIdentity_9 (φ ∘ cF) (φ ∘ t) (φ ϑ) (Sum.elim (τ ∘ z i) y) (I j) = 0) → ∀ l,
      𝒮.valuationIdentity_9 (φ ∘ cF) (φ ∘ t) (φ ϑ) (Sum.elim (τ ∘ z i) y) l ^ n + ∑ k, eval₂ τ
        (fun I' => 𝒮.adjugateEqPerm (φ ∘ cF) (φ ∘ t) (φ ϑ) I' / 𝒮.adjugateEqPerm (φ ∘ cF) (φ ∘ t) (φ ϑ) I) (q i I l k) *
        𝒮.valuationIdentity_9 (φ ∘ cF) (φ ∘ t) (φ ϑ) (Sum.elim (τ ∘ z i) y) l ^ (k : ℕ) = 0 := by
    intro τ
    let _ : Algebra E ℂ := τ.toAlgebra
    have hc : ⇑τ ∘ (algebraMap ℚ E ∘ c) = φ ∘ cF := by
      funext k
      simp only [Function.comp_apply, hcF, eq_ratCast, map_ratCast]
    have hc' : algebraMap E ℂ ∘ (algebraMap ℚ E ∘ c) = φ ∘ cF := hc
    have h := hW.2.2.2 ℂ (φ ∘ t) (φ ϑ) (by rw [hc']; exact hHelim) i
    simp only [aeval_def, RingHom.algebraMap_toAlgebra, hc] at h
    exact h
  have hSumIdentity_37 : φ ∘ (fun k => (z' k : F)) = ∑ τ : E →ₐ[ℚ] ℂ, τ a • ((τ : E →+* ℂ) ∘ z i) := by
    funext k
    rw [Function.comp_apply, sumIdentity_542 φ (hz' k), Finset.sum_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, map_mul]
    rfl
  refine ⟨injectiveMapZero φ 𝒮 ρ cF t ϑ _ ?_, fun I v hminImpl hvImpl l => ?_⟩
  · rw [hSumIdentity_37]
    exact elimSumApply 𝒮 ρ (φ ∘ cF) (φ ∘ t) (φ ϑ) (fun τ : E →ₐ[ℚ] ℂ => τ a) _ fun τ => (key τ).1
  have hSubmatrixIdentityDistinct : 𝒮.adjugateEqPerm (φ ∘ cF) (φ ∘ t) (φ ϑ) I ≠ 0 := by rw [submatrixIdentity_13]; exact (map_ne_zero φ).2 hminImpl
  choose y hy using fun τ : E →ₐ[ℚ] ℂ => aevalIdentity_30 𝒮 (φ ∘ cF) (φ ∘ t) (φ ϑ) hSubmatrixIdentityDistinct ((τ : E →+* ℂ) ∘ z i)
  have helim : Sum.elim (φ ∘ fun k => (z' k : F)) (∑ τ, τ a • y τ) =
      ∑ τ : E →ₐ[ℚ] ℂ, τ a • Sum.elim ((τ : E →+* ℂ) ∘ z i) (y τ) := by
    rw [hSumIdentity_37]
    funext k
    cases k <;> simp [Finset.sum_apply]
  have hCombIdentity : ∀ l', 𝒮.valuationIdentity_9 (φ ∘ cF) (φ ∘ t) (φ ϑ) (Sum.elim (φ ∘ fun k => (z' k : F)) (∑ τ, τ a • y τ)) l' =
      ∑ τ : E →ₐ[ℚ] ℂ, τ a * 𝒮.valuationIdentity_9 (φ ∘ cF) (φ ∘ t) (φ ϑ) (Sum.elim ((τ : E →+* ℂ) ∘ z i) (y τ)) l' := by
    intro l'
    rw [helim, valuationIdentityIdentity_14]
  have hmapImpl : φ ∘ Sum.elim (fun k => (z' k : F)) v = Sum.elim (φ ∘ fun k => (z' k : F)) (φ ∘ v) := by
    funext k
    cases k <;> rfl
  have incInProof : φ ∘ v = ∑ τ, τ a • y τ := by
    refine matrixValuationIdentityEq 𝒮 (φ ∘ cF) (φ ∘ t) (φ ϑ) hSubmatrixIdentityDistinct (u := φ ∘ fun k => (z' k : F)) fun j => ?_
    rw [hCombIdentity, Finset.sum_eq_zero fun τ _ => by rw [hy τ j, mul_zero], ← hmapImpl, ← valuationIdentityIdentity_23, hvImpl j, map_zero]
  refine ⟨fun τ => 𝒮.valuationIdentity_9 (φ ∘ cF) (φ ∘ t) (φ ϑ) (Sum.elim ((τ : E →+* ℂ) ∘ z i) (y τ)) l, ?_, fun τ => ?_⟩
  · rw [valuationIdentityIdentity_23, hmapImpl, incInProof, hCombIdentity]
  · have h := (key τ).2 I (y τ) hSubmatrixIdentityDistinct (hy τ) l
    simp only [submatrixIdentity_13] at h
    simpa only [map_div₀] using h

end NormEmbeddingLeHousePowerBasisTheory

theorem isIntegralInProof_4 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {n : ℕ} (x : A) (e : Fin n → A)
    (he : ∀ k, IsIntegral R (e k)) (h : x ^ n + ∑ k, e k * x ^ (k : ℕ) = 0) : IsIntegral R x := by
  let B := integralClosure R A
  let f : Fin n → B := fun k => ⟨e k, he k⟩
  have hm : (Polynomial.X ^ n + ∑ k, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).Monic :=
    Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt f)
  refine isIntegral_trans (R := R) (A := B) x ⟨_, hm, ?_⟩
  simpa [Polynomial.eval₂_finsetSum, f] using h

theorem isIntegralInProof_178 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {n : ℕ} {m x : A}
    (e : Fin n → A) (hm : IsIntegral R m) (he : ∀ k, IsIntegral R (m * e k))
    (h : x ^ n + ∑ k, e k * x ^ (k : ℕ) = 0) : IsIntegral R (m * x) := by
  refine isIntegralInProof_4 (m * x) (fun k => m ^ (n - 1 - k) * (m * e k)) (fun k => (hm.pow _).mul (he k)) ?_
  have e' : (m * x) ^ n + ∑ k : Fin n, m ^ (n - 1 - k) * (m * e k) * (m * x) ^ (k : ℕ) =
      m ^ n * (x ^ n + ∑ k : Fin n, e k * x ^ (k : ℕ)) := by
    rw [mul_add, Finset.mul_sum, mul_pow]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := k.2
    rw [show m ^ n = m ^ (n - 1 - k) * m * m ^ (k : ℕ) by rw [← pow_succ, ← pow_add]; congr 1; omega]
    ring
  rw [e', h, mul_zero]

section NormEmbeddingLeHousePowerBasisTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

theorem algebraMapLeOne_3 (w : FinitePlace F) (m : ℤ) : w (m : F) ≤ 1 := by
  refine Int.induction_on m (by simp) (fun k ih => ?_) (fun k ih => ?_)
  · push_cast at ih ⊢
    exact (FinitePlace.add_le w _ _).trans (max_le ih (by simp))
  · push_cast at ih ⊢
    rw [sub_eq_add_neg]
    exact (FinitePlace.add_le w _ _).trans (max_le ih (by simp))

def subalgebraInProof_58 (w : FinitePlace F) : Subalgebra ℤ F where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    change w a ≤ 1 at ha
    change w b ≤ 1 at hb
    change w (a * b) ≤ 1
    rw [map_mul]
    calc w a * w b ≤ 1 * 1 := mul_le_mul ha hb (apply_nonneg w b) zero_le_one
      _ = 1 := one_mul 1
  one_mem' := by simp
  add_mem' {a b} ha hb := (FinitePlace.add_le w a b).trans (max_le ha hb)
  zero_mem' := by simp
  algebraMap_mem' m := by simpa using algebraMapLeOne_3 w m

theorem oneBound_12 (w : FinitePlace F) {x : F} (hx : IsIntegral (subalgebraInProof_58 w) x) : w x ≤ 1 := by
  obtain ⟨p, hp, hpx⟩ := hx
  by_contra h
  push Not at h
  rw [hp.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at hpx
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at hpx
  set n := p.natDegree
  have hsum : w (∑ i ∈ Finset.range n, algebraMap (subalgebraInProof_58 w) F (p.coeff i) * x ^ i) ≤ w x ^ (n - 1) := by
    refine Finset.sum_induction _ (fun y => w y ≤ w x ^ (n - 1))
      (fun a b ha hb => (FinitePlace.add_le w a b).trans (max_le ha hb))
      (by rw [map_zero]; exact pow_nonneg (apply_nonneg w x) _) fun i hi => ?_
    rw [map_mul, map_pow]
    have hc : w (algebraMap (subalgebraInProof_58 w) F (p.coeff i)) ≤ 1 := (p.coeff i).2
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.1 hi; omega
    calc w (algebraMap (subalgebraInProof_58 w) F (p.coeff i)) * w x ^ i ≤ 1 * w x ^ (n - 1) :=
          mul_le_mul hc (pow_le_pow_right₀ h.le hi') (pow_nonneg (apply_nonneg w x) _) zero_le_one
      _ = w x ^ (n - 1) := one_mul _
  have hn : n ≠ 0 := by
    intro h0
    rw [h0] at hpx
    simp at hpx
  have e := eq_neg_of_add_eq_zero_left hpx
  have h1 : w x ^ n ≤ w x ^ (n - 1) := by rw [← map_pow, e, map_neg_eq_map]; exact hsum
  have h2 : w x ^ (n - 1) < w x ^ n := pow_lt_pow_right₀ h (by omega)
  linarith

theorem oneBound_9 (w : FinitePlace F) (φ : F →+* ℂ) {ι : Type} [Fintype ι] (g : ι → F)
    (hg : ∀ j, w (g j) ≤ 1) {n D : ℕ} (P : Fin n → MvPolynomial ι E)
    (hP : ∀ k α, IsIntegral ℤ ((D : E) * (P k).coeff α)) {ω : E} (hω : IsIntegral ℤ ω) (X : F)
    (u : (E →ₐ[ℚ] ℂ) → ℂ) (hX : φ X = ∑ τ, τ (ω * D) * u τ)
    (hu : ∀ τ : E →ₐ[ℚ] ℂ, u τ ^ n + ∑ k, eval₂ (τ : E →+* ℂ) (φ ∘ g) (P k) * u τ ^ (k : ℕ) = 0) : w X ≤ 1 := by
  classical
  let _ : Algebra F ℂ := φ.toAlgebra
  have hZImpl : ∀ {x : ℂ}, IsIntegral ℤ x → IsIntegral (subalgebraInProof_58 w) x := fun hx => hx.tower_top
  have hValuationBound_2 : ∀ j, IsIntegral (subalgebraInProof_58 w) (φ (g j)) := fun j => by
    have := isIntegral_algebraMap (R := subalgebraInProof_58 w) (A := ℂ) (x := ⟨g j, hg j⟩)
    exact this
  have hcoefImpl : ∀ (τ : E →ₐ[ℚ] ℂ) k, IsIntegral (subalgebraInProof_58 w) ((D : ℂ) * eval₂ (τ : E →+* ℂ) (φ ∘ g) (P k)) := by
    intro τ k
    rw [eval₂_eq', Finset.mul_sum]
    refine IsIntegral.sum _ fun α _ => ?_
    rw [← mul_assoc, ← map_natCast (τ : E →+* ℂ) D, ← map_mul]
    exact (hZImpl ((hP k α).map (τ : E →+* ℂ).toIntAlgHom)).mul (IsIntegral.prod _ fun j _ => (hValuationBound_2 j).pow _)
  have hDi : IsIntegral (subalgebraInProof_58 w) (D : ℂ) := by
    have : IsIntegral ℤ (algebraMap ℤ ℂ (D : ℤ)) := isIntegral_algebraMap
    exact hZImpl (by simpa using this)
  have hIsIntegralEqBy_5 : IsIntegral (subalgebraInProof_58 w) (φ X) := by
    rw [hX]
    refine IsIntegral.sum _ fun τ _ => ?_
    rw [map_mul, map_natCast, mul_assoc]
    exact (hZImpl (hω.map (τ : E →+* ℂ).toIntAlgHom)).mul (isIntegralInProof_178 _ hDi (hcoefImpl τ) (hu τ))
  exact oneBound_12 w
    ((isIntegral_algHom_iff (IsScalarTower.toAlgHom (subalgebraInProof_58 w) F ℂ) φ.injective).1 hIsIntegralEqBy_5)

end NormEmbeddingLeHousePowerBasisTheory


section NormEmbeddingLeHousePowerBasisTheory
variable {E : Type} [Field E] [NumberField E]

omit [NumberField E] in
theorem evalLeNatDegree {ι : Type} [Fintype ι] {n : ℕ} (τ : E →+* ℂ) (P : MvPolynomial ι E)
    (hP : P.totalDegree ≤ n) {R : ℝ} (hR0Impl : 0 ≤ R) (hR : ∀ α, ‖τ (P.coeff α)‖ ≤ R) (g : ι → ℂ)
    (hg : ∀ j, ‖g j‖ ≤ 1) : ‖eval₂ τ g P‖ ≤ (n + 1) ^ card ι * R := by
  rw [eval₂_eq']
  calc ‖∑ α ∈ P.support, τ (P.coeff α) * ∏ j, g j ^ α j‖ ≤ ∑ _α ∈ P.support, R := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        rw [norm_mul, norm_prod]
        calc ‖τ (P.coeff α)‖ * ∏ j, ‖g j ^ α j‖ ≤ R * 1 :=
              mul_le_mul (hR α) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => by
                rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hg j))
                (Finset.prod_nonneg fun _ _ => norm_nonneg _) hR0Impl
          _ = R := mul_one R
    _ = P.support.card * R := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n + 1) ^ card ι * R :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast NumberFieldIsIntegralCondition.supportLeTotalDegree P hP) hR0Impl

omit [NumberField E] in
theorem normLeB {ι : Type} [Fintype ι] {n N D : ℕ} {b : ℝ} (τ : E →+* ℂ) (P : Fin n → MvPolynomial ι E)
    (hP : ∀ k, (P k).totalDegree ≤ n) (hPc : ∀ k α, ‖τ ((D : E) * (P k).coeff α)‖ ≤ Real.exp b) (hD : 0 < D)
    (hN : n * (n + 1) ^ card ι ≤ N) (g : ι → ℂ) (hg : ∀ j, ‖g j‖ ≤ 1) (x : ℂ)
    (hx : x ^ n + ∑ k, eval₂ τ g (P k) * x ^ (k : ℕ) = 0) : ‖x‖ ≤ 1 + N * Real.exp b := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hc : ∀ k α, ‖τ ((P k).coeff α)‖ ≤ Real.exp b := by
    intro k α
    have h1 := hPc k α
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at h1
    nlinarith [norm_nonneg (τ ((P k).coeff α))]
  refine (NumberFieldIsIntegralCondition.normLeSum_4 x _ hx).trans ?_
  have hb0Impl : 0 ≤ Real.exp b := (Real.exp_pos b).le
  have hs : ∑ k, ‖eval₂ τ g (P k)‖ ≤ n * (n + 1) ^ card ι * Real.exp b := by
    calc ∑ k, ‖eval₂ τ g (P k)‖ ≤ ∑ _k : Fin n, ((n + 1 : ℝ) ^ card ι * Real.exp b) :=
          Finset.sum_le_sum fun k _ => evalLeNatDegree τ (P k) (hP k) hb0Impl (hc k) g hg
      _ = n * (n + 1) ^ card ι * Real.exp b := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hN' : (n : ℝ) * (n + 1) ^ card ι ≤ N := by exact_mod_cast hN
  nlinarith

theorem sumLeExp_5 {N D : ℕ} {b : ℝ} (hb : 1 ≤ b) (hd : finrank ℚ E ≤ N) (hD : 0 < D) (hDb : Real.log D ≤ b)
    {ω : E} (hω : ∀ τ : E →+* ℂ, ‖τ ω‖ ≤ Real.exp (N * b)) (u : (E →ₐ[ℚ] ℂ) → ℂ)
    (hu : ∀ τ, ‖u τ‖ ≤ 1 + N * Real.exp b) :
    ‖∑ τ : E →ₐ[ℚ] ℂ, τ (ω * D) * u τ‖ ≤ Real.exp ((3 * N + 3) * b) := by
  have hD' : (D : ℝ) ≤ Real.exp b := by
    rw [← Real.exp_log (by exact_mod_cast hD : (0 : ℝ) < D)]
    exact Real.exp_le_exp.2 hDb
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hMulIdentityEqSqrt : (N : ℝ) + 1 ≤ Real.exp (N * b) := by
    have h1 := Real.add_one_le_exp (N * b)
    nlinarith
  have hA0Impl : 0 ≤ Real.exp (N * b) := (Real.exp_pos _).le
  have hB0 : 0 ≤ Real.exp b := (Real.exp_pos _).le
  have hB1 : 1 ≤ Real.exp b := Real.one_le_exp (by linarith)
  have htermImpl : ∀ τ : E →ₐ[ℚ] ℂ, ‖τ (ω * D) * u τ‖ ≤
      Real.exp (N * b) * Real.exp b * (Real.exp (N * b) * Real.exp b) := by
    intro τ
    rw [norm_mul, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    have h1 : ‖u τ‖ ≤ Real.exp (N * b) * Real.exp b :=
      calc ‖u τ‖ ≤ 1 + N * Real.exp b := hu τ
        _ ≤ (N + 1) * Real.exp b := by nlinarith
        _ ≤ Real.exp (N * b) * Real.exp b := mul_le_mul_of_nonneg_right hMulIdentityEqSqrt hB0
    exact mul_le_mul (mul_le_mul (hω (τ : E →+* ℂ)) hD' (Nat.cast_nonneg _) hA0Impl) h1 (norm_nonneg _)
      (mul_nonneg hA0Impl hB0)
  have hDLeN : (finrank ℚ E : ℝ) ≤ Real.exp (N * b) := by
    have : (finrank ℚ E : ℝ) ≤ N := by exact_mod_cast hd
    linarith
  calc ‖∑ τ : E →ₐ[ℚ] ℂ, τ (ω * D) * u τ‖
      ≤ ∑ sumLeSum : E →ₐ[ℚ] ℂ, Real.exp (N * b) * Real.exp b * (Real.exp (N * b) * Real.exp b) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => htermImpl τ)
    _ = finrank ℚ E * (Real.exp (N * b) * Real.exp b * (Real.exp (N * b) * Real.exp b)) := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card ℚ E ℂ, nsmul_eq_mul]
    _ ≤ Real.exp (N * b) * (Real.exp (N * b) * Real.exp b * (Real.exp (N * b) * Real.exp b)) :=
        mul_le_mul_of_nonneg_right hDLeN (by positivity)
    _ = Real.exp (N * b + (N * b + b + (N * b + b))) := by simp only [Real.exp_add]
    _ ≤ Real.exp ((3 * N + 3) * b) := Real.exp_le_exp.2 (by nlinarith)

end NormEmbeddingLeHousePowerBasisTheory

end Arithmetic.V.SharpForm.NumberFieldCardCondition_30

namespace Arithmetic.V.SharpForm
open MvPolynomial NumberField Arithmetic.V.GrowthSteps NumberFieldCardCondition_30
open Fintype (card)

theorem phaseInProof_7 : NumberFieldCardCondition_30 := by
  intro F γ σ E _ _ _ _ _ _ _ s r n N D 𝒮 ρ c z q t₀ germInProof_16 b ω i z' t ϑ hW hd hN hb hD hDb hq hω hz' hreg
  classical
  have complexInProof_12 : ∀ k, (z' k : ℚ) = Algebra.trace ℚ E (ω * D * z i k) := fun k => by rw [hz' k, mul_assoc]
  have hdec := fun φ : F →+* ℂ => valuationIdentityEqEval 𝒮 ρ c hW i (ω * D) complexInProof_12 hreg φ
  obtain ⟨φ₀⟩ := (inferInstance : Nonempty (F →+* ℂ))
  have hcard : n * (n + 1) ^ card (Fin s → σ ⊕ Fin r) ≤ N := by
    rw [show card (Fin s → σ ⊕ Fin r) = (card σ + r) ^ s by simp [Fintype.card_sum]]
    calc n * (n + 1) ^ ((card σ + r) ^ s) ≤ (n + 1) * (n + 1) ^ ((card σ + r) ^ s) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (n + 1) ^ ((card σ + r) ^ s + 1) := by ring
      _ ≤ N := hN
  refine ⟨(hdec φ₀).1, fun I v hminImpl hvImpl l => ⟨fun w hw => ?_, fun w hw => ?_⟩⟩
  · obtain ⟨u, hu, hIsAlgebraicEqBy_5⟩ := (hdec φ₀).2 I v hminImpl hvImpl l
    have hg : ∀ I', w (𝒮.adjugateEqPerm (algebraMap ℚ F ∘ c) t ϑ I' / 𝒮.adjugateEqPerm (algebraMap ℚ F ∘ c) t ϑ I) ≤ 1 :=
      fun I' => by rw [map_div₀]; exact div_le_one_of_le₀ (hw I') (apply_nonneg w _)
    exact oneBound_9 w φ₀ _ hg (q i I l) (fun k α => (hq I l k α).1) hω.1 _ u hu hIsAlgebraicEqBy_5
  · obtain ⟨u, hu, hIsAlgebraicEqBy_5⟩ := (hdec w.embedding).2 I v hminImpl hvImpl l
    have hg : ∀ I', ‖w.embedding (𝒮.adjugateEqPerm (algebraMap ℚ F ∘ c) t ϑ I' /
        𝒮.adjugateEqPerm (algebraMap ℚ F ∘ c) t ϑ I)‖ ≤ 1 := fun I' => by
      rw [InfinitePlace.norm_embedding_eq, map_div₀]; exact div_le_one_of_le₀ (hw I') (apply_nonneg w _)
    rw [← InfinitePlace.norm_embedding_eq, hu]
    exact sumLeExp_5 hb hd hD hDb hω.2 u fun τ => normLeB (τ : E →+* ℂ) (q i I l) (fun k => hW.1 i I l k)
      (fun k α => (hq I l k α).2 τ) hD hcard _ hg _ (hIsAlgebraicEqBy_5 τ)

end Arithmetic.V.SharpForm
