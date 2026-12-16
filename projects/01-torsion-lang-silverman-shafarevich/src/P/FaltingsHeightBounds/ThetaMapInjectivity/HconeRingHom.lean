module
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory Cardinal

private lemma injectiveFinBasisLe (L : Type) [Field L] [NumberField L] : #L ≤ ℵ₀ := by
  have hinj : Function.Injective (Module.finBasis ℚ L).equivFun :=
    (Module.finBasis ℚ L).equivFun.injective
  have : Countable L := hinj.countable
  exact Cardinal.mk_le_aleph0

private lemma existsToAlgebraFaithfulSMul_3 {L K₁ K₂ : Type} [Field L] [Field K₁] [Field K₂]
    [IsAlgClosed K₁] [IsAlgClosed K₂] (hL : #L ≤ ℵ₀) (hK : ℵ₀ < #K₁) (hEqInProof_63 : #K₁ = #K₂)
    (f : L →+* K₁) (g : L →+* K₂) : ∃ φ : K₁ ≃+* K₂, ∀ x, φ (f x) = g x := by
  let : Algebra L K₁ := f.toAlgebra
  let : Algebra L K₂ := g.toAlgebra
  have : FaithfulSMul L K₁ := (faithfulSMul_iff_algebraMap_injective L K₁).mpr f.injective
  have : FaithfulSMul L K₂ := (faithfulSMul_iff_algebraMap_injective L K₂).mpr g.injective
  obtain ⟨t₁, ht₁⟩ := exists_isTranscendenceBasis L K₁
  obtain ⟨t₂, ht₂⟩ := exists_isTranscendenceBasis L K₂
  have c₁ := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht₁ hL hK
  have c₂ := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht₂ hL
    (hEqInProof_63 ▸ hK)
  obtain ⟨e⟩ : Nonempty (t₁ ≃ t₂) := Cardinal.eq.mp (c₁.symm.trans (hEqInProof_63.trans c₂))
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht₁
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht₂
  let E : Algebra.adjoin L (Set.range ((↑) : t₁ → K₁)) ≃ₐ[L]
      Algebra.adjoin L (Set.range ((↑) : t₂ → K₂)) :=
    (ht₁.1.aevalEquiv.symm.trans (MvPolynomial.renameEquiv L e)).trans ht₂.1.aevalEquiv
  refine ⟨IsAlgClosure.equivOfEquiv K₁ K₂ E.toRingEquiv, fun x => ?_⟩
  have h₁ : f x = algebraMap (Algebra.adjoin L (Set.range ((↑) : t₁ → K₁))) K₁
      (algebraMap L _ x) := rfl
  have h₂ : g x = algebraMap (Algebra.adjoin L (Set.range ((↑) : t₂ → K₂))) K₂
      (algebraMap L _ x) := rfl
  rw [h₁, IsAlgClosure.equivOfEquiv_algebraMap, h₂]
  simp

private lemma existsCardinalMkComplex_2 (L : Type) [Field L] [NumberField L]
    (i s : L →+* ℂ) : ∃ φ : ℂ ≃+* ℂ, ∀ x, φ (i x) = s x :=
  existsToAlgebraFaithfulSMul_3 (injectiveFinBasisLe L)
    (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum) rfl i s


private lemma mvPolynomialAlgebraicIndependent {ι : Type} (φ : ℂ ≃+* ℂ) (J : Ideal (MvPolynomial ι ℂ))
    {k : ℕ} (h : ∀ v : Fin k → MvPolynomial ι ℂ ⧸ J, ¬ AlgebraicIndependent ℂ v) :
    ∀ v : Fin k → MvPolynomial ι ℂ ⧸ J.map (MvPolynomial.map (φ : ℂ →+* ℂ)),
      ¬ AlgebraicIndependent ℂ v := by
  intro v hvImpl
  have hcoe : ((MvPolynomial.mapEquiv ι φ : MvPolynomial ι ℂ ≃+* MvPolynomial ι ℂ) :
      MvPolynomial ι ℂ →+* MvPolynomial ι ℂ) = MvPolynomial.map (φ : ℂ →+* ℂ) :=
    RingHom.ext fun _ => rfl
  let Ψ := Ideal.quotientEquiv J (J.map (MvPolynomial.map (φ : ℂ →+* ℂ)))
    (MvPolynomial.mapEquiv ι φ) (by rw [hcoe])
  have hΨ : ∀ p, Ψ (Ideal.Quotient.mk J p) =
      Ideal.Quotient.mk _ (MvPolynomial.map (φ : ℂ →+* ℂ) p) := fun p => by
    simp only [Ψ, Ideal.quotientEquiv_mk]
    rfl
  have key : ∀ p : MvPolynomial (Fin k) ℂ,
      Ψ (aeval (fun n => Ψ.symm (v n)) p) = aeval v (MvPolynomial.map (φ : ℂ →+* ℂ) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, map_C, aeval_C]
      show Ψ (Ideal.Quotient.mk J (C a)) = Ideal.Quotient.mk _ (C (φ a))
      rw [hΨ, map_C]
      rfl
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p n hp => simp only [map_mul, hp, aeval_X, map_X, RingEquiv.apply_symm_apply]
  refine h (fun n => Ψ.symm (v n)) ?_
  rw [algebraicIndependent_iff]
  intro p hp
  have h1 := key p
  rw [hp, map_zero] at h1
  have h2 := (algebraicIndependent_iff.mp hvImpl) _ h1.symm
  exact MvPolynomial.map_injective _ φ.injective (by rw [h2, map_zero])

variable {g M : ℕ}

private lemma mvPolynomialIdentity_197 {L ι : Type} [Field L] (s : L →+* ℂ)
    (f : ι → (Fin g → ℂ) → ℂ) (p : MvPolynomial ι L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) f p z = eval₂ s (fun c => f c z) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Pi.add_apply, hp, hq, eval₂_add]
  | mul_X p n hp => rw [map_mul, Pi.mul_apply, hp, eval₂Hom_X', eval₂_mul, eval₂_X]

private lemma ringHomIffEval {L : Type} [Field L] (s : L →+* ℂ)
    (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) (p : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    p ∈ idealMvPolynomial_7 L s τ' M σ ε ↔ ∀ z, mvPolynomialEval_3 s τ' σ ε p z = 0 := by
  rw [idealMvPolynomial_7, RingHom.mem_ker, funext_iff]
  simp only [mvPolynomialIdentity_197, mvPolynomialEval_3, Pi.zero_apply]

private lemma analyticOnNhdUniv_4 (hA : MatrixSiegelCondition) {L : Type} [Field L]
    (s : L →+* ℂ) {τ' : Matrix (Fin g) (Fin g) ℂ} (hτ' : SiegelImpl τ')
    (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ)
    (p : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    AnalyticOnNhd ℂ (mvPolynomialEval_3 s τ' σ ε p) Set.univ := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    convert (analyticOnNhd_const (v := s a) : AnalyticOnNhd ℂ (fun _ : Fin g → ℂ => s a) _)
      using 1
    funext z
    simp [mvPolynomialEval_3]
  | add p q hp hq =>
    convert hp.add hq using 1
    funext z
    simp [mvPolynomialEval_3]
  | mul_X p n hp =>
    convert hp.mul ((analyticOnNhd_const (v := ε n)).mul (hA g M τ' hτ' (σ n))) using 1
    funext z
    simp [mvPolynomialEval_3]

private lemma existsMvPolynomial_18 {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (A B : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    ∃ PQ : MvPolynomial (CharZeroDerivationRankGermData g M) L × MvPolynomial (CharZeroDerivationRankGermData g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ A / ρ B = ρ PQ.1 / ρ PQ.2 := by
  by_cases hB : ρ B = 0
  · exact ⟨(0, 1), by simp, by simp [hB]⟩
  · exact ⟨(A, B), hB, rfl⟩

private lemma idealBound_2 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) (k : F)
    (hk : k ∈ intermediateFieldInProof_4 hM ρ) :
    ∃ PQ : MvPolynomial (CharZeroDerivationRankGermData g M) L × MvPolynomial (CharZeroDerivationRankGermData g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 := by
  unfold intermediateFieldInProof_4 at hk
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    exact existsMvPolynomial_18 ρ _ _
  | algebraMap x =>
    refine ⟨(C x, 1), by simp, ?_⟩
    rw [map_one, div_one, ← MvPolynomial.algebraMap_eq, ρ.commutes]
  | add x y hx hy ihx ihy =>
    obtain ⟨⟨P, Q⟩, hQ, rfl⟩ := ihx
    obtain ⟨⟨P', Q'⟩, hQ', rfl⟩ := ihy
    dsimp only at hQ hQ' ⊢
    refine ⟨(P * Q' + P' * Q, Q * Q'), by simpa using mul_ne_zero hQ hQ', ?_⟩
    simp only [map_add, map_mul]
    rw [div_add_div _ _ hQ hQ']
    ring
  | inv x hx ih =>
    obtain ⟨⟨P, Q⟩, hQ, rfl⟩ := ih
    rw [inv_div]
    exact existsMvPolynomial_18 ρ _ _
  | mul x y hx hy ihx ihy =>
    obtain ⟨⟨P, Q⟩, hQ, rfl⟩ := ihx
    obtain ⟨⟨P', Q'⟩, hQ', rfl⟩ := ihy
    dsimp only at hQ hQ' ⊢
    refine ⟨(P * P', Q * Q'), by simpa using mul_ne_zero hQ hQ', ?_⟩
    simp only [map_mul]
    rw [div_mul_div_comm]

private def mvPolynomialInProof_771 {K E ι : Type} [Field K] [Field E] [Algebra K E] (π : E →ₗ[K] K)
    (f : MvPolynomial ι E) : MvPolynomial ι K :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange π π.map_zero (AddMonoidAlgebra.coeff f))

private lemma mvPolynomialEqCoeff_46 {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (f : MvPolynomial ι E) (m : ι →₀ ℕ) :
    (mvPolynomialInProof_771 π f).coeff m = π (f.coeff m) :=
  Finsupp.mapRange_apply (hf := π.map_zero) ..

private def mvPolynomialInProof_879 {K E ι : Type} [Field K] [Field E] [Algebra K E] (π : E →ₗ[K] K) :
    MvPolynomial ι E →+ MvPolynomial ι K where
  toFun := mvPolynomialInProof_771 π
  map_zero' := by ext m; simp [mvPolynomialEqCoeff_46]
  map_add' f f' := by ext m; simp [mvPolynomialEqCoeff_46]

private lemma mvPolynomialEqCoeff_35 {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (f : MvPolynomial ι E) (m : ι →₀ ℕ) :
    (mvPolynomialInProof_879 π f).coeff m = π (f.coeff m) :=
  mvPolynomialEqCoeff_46 π f m

private lemma mvPolynomialIdentity_524 {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (f : MvPolynomial ι E) (n : ι) :
    mvPolynomialInProof_879 π (f * X n) = mvPolynomialInProof_879 π f * X n := by
  classical
  ext m
  rw [mvPolynomialEqCoeff_35, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
  split_ifs <;> simp [mvPolynomialEqCoeff_35]

private lemma mvPolynomialIdentity_616 {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (f : MvPolynomial ι E) (p : MvPolynomial ι K) :
    mvPolynomialInProof_879 π (f * MvPolynomial.map (algebraMap K E) p) = mvPolynomialInProof_879 π f * p := by
  induction p using MvPolynomial.induction_on generalizing f with
  | C a =>
    rw [map_C, mul_comm f, mul_comm _ (C a)]
    ext m
    rw [mvPolynomialEqCoeff_35, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
      mvPolynomialEqCoeff_35, ← Algebra.smul_def, map_smul, smul_eq_mul]
  | add p q hp hq =>
    rw [(MvPolynomial.map (algebraMap K E)).map_add, mul_add, (mvPolynomialInProof_879 π).map_add, hp, hq,
      mul_add]
  | mul_X p n hp =>
    rw [show f * MvPolynomial.map (algebraMap K E) (p * X n) =
      (f * X n) * MvPolynomial.map (algebraMap K E) p by simp; ring, hp, mvPolynomialIdentity_524]
    ring

private lemma mvPolynomialEqMul_15 {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (a : E) (p : MvPolynomial ι K) :
    mvPolynomialInProof_879 π (C a * MvPolynomial.map (algebraMap K E) p) = C (π a) * p := by
  classical
  rw [mvPolynomialIdentity_616]
  congr 1
  ext m
  rw [mvPolynomialEqCoeff_35, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp

private lemma mvPolynomialMemP_2 {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (P : Ideal (MvPolynomial ι K)) {G : MvPolynomial ι E}
    (hG : G ∈ P.map (MvPolynomial.map (algebraMap K E))) : mvPolynomialInProof_879 π G ∈ P := by
  have key : ∀ f, mvPolynomialInProof_879 π (f * G) ∈ P := by
    have hG' : G ∈ Ideal.span (MvPolynomial.map (algebraMap K E) '' (P : Set _)) := hG
    clear hG
    induction hG' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, rfl⟩ := hx
      intro f
      rw [mvPolynomialIdentity_616]
      exact P.mul_mem_left _ hp
    | zero => intro f; simp
    | add x y _ _ hx hy =>
      intro f
      rw [mul_add, map_add]
      exact P.add_mem (hx f) (hy f)
    | smul a x _ hx =>
      intro f
      rw [smul_eq_mul, ← mul_assoc]
      exact hx _
  simpa using key 1

private lemma idealEqRingHom_5 (ihxInProof : MatrixSiegelCondition_19)
    (ihxInProof_5 : MatrixSiegelCondition_24) (ihxInProof_3 : NumberFieldIdealCondition_13) (hEqImpl : IdealMvPolynomialCondition_29)
    {g M : ℕ} (hg : 1 ≤ g) (hM2 : 2 ≤ M) (hMDivisibility_3 : 2 ∣ M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ) {L : Type} [Field L] [NumberField L] (i : L →+* ℂ)
    (ihxInProof_2 : IdealMvPolynomialCondition_10 L i τ M) (s : L →+* ℂ) {τ' : Matrix (Fin g) (Fin g) ℂ}
    (hτ' : SiegelImpl τ') (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ε : CharZeroDerivationRankGermData g M → ℂ) (hε : ∀ c, ‖ε c‖ = 1)
    (hEqInProof_38 : idealMvPolynomial_7 L s τ' M σ ε = idealMvPolynomial_3 L i τ M) :
    Ideal.map (MvPolynomial.map s) (idealMvPolynomial_3 L i τ M) =
      idealMvPolynomial_7 ℂ (RingHom.id ℂ) τ' M σ ε := by
  have hPCImpl : idealMvPolynomial_3 ℂ (RingHom.id ℂ) τ M =
      idealMvPolynomial_7 ℂ (RingHom.id ℂ) τ M (Equiv.refl _) 1 := by
    simp [idealMvPolynomial_3, idealMvPolynomial_7]
  have hIdealIdentity_81 : Ideal.map (MvPolynomial.map i) (idealMvPolynomial_3 L i τ M) =
      idealMvPolynomial_3 ℂ (RingHom.id ℂ) τ M := ihxInProof_2
  have hε0 : ∀ c, ε c ≠ 0 := fun c h => by simpa [h] using hε c
  have hPi : (Ideal.map (MvPolynomial.map i) (idealMvPolynomial_3 L i τ M)).IsPrime := by
    rw [hIdealIdentity_81, hPCImpl]
    exact ihxInProof g M τ _ _ hτ
  have hPs := ihxInProof_3 L _ (idealMvPolynomial_3 L i τ M) i s hPi
  have hle : Ideal.map (MvPolynomial.map s) (idealMvPolynomial_3 L i τ M) ≤
      idealMvPolynomial_7 ℂ (RingHom.id ℂ) τ' M σ ε := by
    rw [Ideal.map_le_iff_le_comap, ← hEqInProof_38]
    intro p hp
    rw [Ideal.mem_comap, ringHomIffEval]
    rw [ringHomIffEval] at hp
    intro z
    simpa [mvPolynomialEval_3, eval₂_map] using hp z
  obtain ⟨φ, hφ⟩ := existsCardinalMkComplex_2 L i s
  have hcomp : (MvPolynomial.map (φ : ℂ →+* ℂ)).comp (MvPolynomial.map i) =
      (MvPolynomial.map s : MvPolynomial (CharZeroDerivationRankGermData g M) L →+*
        MvPolynomial (CharZeroDerivationRankGermData g M) ℂ) := by
    have hInjectiveEqMvPolynomial : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext hφ
    refine RingHom.ext fun p => ?_
    rw [RingHom.comp_apply, MvPolynomial.map_map, hInjectiveEqMvPolynomial]
  have hCardEqMulLeMulLeft : Ideal.map (MvPolynomial.map s) (idealMvPolynomial_3 L i τ M) =
      (Ideal.map (MvPolynomial.map i) (idealMvPolynomial_3 L i τ M)).map
        (MvPolynomial.map (φ : ℂ →+* ℂ)) := by
    rw [Ideal.map_map, hcomp]
  have hNo : ∀ v : Fin (g + 1 + 1) → MvPolynomial (CharZeroDerivationRankGermData g M) ℂ ⧸
      Ideal.map (MvPolynomial.map s) (idealMvPolynomial_3 L i τ M), ¬ AlgebraicIndependent ℂ v := by
    rw [hCardEqMulLeMulLeft]
    apply mvPolynomialAlgebraicIndependent
    rw [hIdealIdentity_81, hPCImpl]
    exact (ihxInProof_5 g M τ _ _ hg hM2 hMDivisibility_3 hτ fun _ => one_ne_zero).2
  exact hEqImpl _ _ _ (g + 1) hPs (ihxInProof g M τ' σ ε hτ') hle
    (ihxInProof_5 g M τ' σ ε hg hM2 hMDivisibility_3 hτ' hε0).1 hNo

theorem hconeRingHom : ArithmeticAbelianHeightsCondition_184 := by
  intro hAn reflInProof_12 ihxInProof ihxInProof_5 ihxInProof_3 hEqImpl g M hM hg hM2 hMDivisibility_3 τ hτ L _ _ i y _ ihxInProof_2 F _ _ ρ hcone
    s τ' σ ε hτ' hε hkerImpl n r c hc hae
  classical
  have hRingHomEqHcone : RingHom.ker ρ = idealMvPolynomial_3 L i τ M := hcone
  have hEqInProof_38 : idealMvPolynomial_7 L s τ' M σ ε = idealMvPolynomial_3 L i τ M := hkerImpl.symm.trans hRingHomEqHcone
  have hIhx_2 := idealEqRingHom_5 ihxInProof ihxInProof_5 ihxInProof_3 hEqImpl hg hM2 hMDivisibility_3 hτ i ihxInProof_2 s hτ' σ ε hε hEqInProof_38
  have hrep : ∀ j, ∃ PQ : MvPolynomial (CharZeroDerivationRankGermData g M) L × MvPolynomial (CharZeroDerivationRankGermData g M) L,
      ρ PQ.2 ≠ 0 ∧ ((r j : intermediateFieldInProof_4 hM ρ) : F) = ρ PQ.1 / ρ PQ.2 :=
    fun j => idealBound_2 hM ρ _ (r j).2
  obtain ⟨PQ, hPQ, hPowEqLeTrans_76, hRealEqTrue⟩ : ∃ PQ : Fin n → MvPolynomial (CharZeroDerivationRankGermData g M) L ×
      MvPolynomial (CharZeroDerivationRankGermData g M) L, (∀ j, ρ (PQ j).2 ≠ 0) ∧
      (∀ j, ((r j : intermediateFieldInProof_4 hM ρ) : F) = ρ (PQ j).1 / ρ (PQ j).2) ∧
      ∀ j z, mvPolynomialInProof_34 s τ' σ ε ρ ((r j : intermediateFieldInProof_4 hM ρ) : F) z =
        mvPolynomialEval_3 s τ' σ ε (PQ j).1 z / mvPolynomialEval_3 s τ' σ ε (PQ j).2 z :=
    ⟨fun j => (hrep j).choose, fun j => (hrep j).choose_spec.1, fun j => (hrep j).choose_spec.2,
      fun j z => by rw [mvPolynomialInProof_34, dif_pos (hrep j)]⟩
  have hMulIdentity_159 : ∀ p q z, mvPolynomialEval_3 s τ' σ ε (p * q) z =
      mvPolynomialEval_3 s τ' σ ε p z * mvPolynomialEval_3 s τ' σ ε q z := fun p q z => by
    simp [mvPolynomialEval_3]
  have hMvPolynomial_6 : ∀ (S : Finset (Fin n)) (f : Fin n → MvPolynomial (CharZeroDerivationRankGermData g M) L) z,
      mvPolynomialEval_3 s τ' σ ε (∏ j ∈ S, f j) z = ∏ j ∈ S, mvPolynomialEval_3 s τ' σ ε (f j) z :=
    fun S f z => map_prod (eval₂Hom s fun c => ε c * expInProof_2 M τ' z (σ c)) f S
  obtain ⟨Q, hQEqAdd⟩ : ∃ Q, Q = ∏ j, (PQ j).2 := ⟨_, rfl⟩
  obtain ⟨A, hAEqAdd⟩ : ∃ A : Fin n → MvPolynomial (CharZeroDerivationRankGermData g M) L,
      A = fun j => (PQ j).1 * ∏ k ∈ Finset.univ.erase j, (PQ k).2 := ⟨_, rfl⟩
  have hPadicIntEqMul : ρ Q ≠ 0 := by
    rw [hQEqAdd, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hPQ j
  have hLogLePow_11 : Q ∉ idealMvPolynomial_7 L s τ' M σ ε := by
    rw [← hkerImpl, RingHom.mem_ker]
    exact hPadicIntEqMul
  have hQz : ∃ z, mvPolynomialEval_3 s τ' σ ε Q z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hLogLePow_11 ((ringHomIffEval s τ' σ ε Q).mpr hcon)
  have hIhx : ∀ᵐ z, mvPolynomialEval_3 s τ' σ ε Q z ≠ 0 := by
    have h0 := reflInProof_12 g _ (analyticOnNhdUniv_4 hAn s hτ' σ ε Q) hQz
    rw [ae_iff]
    simpa using h0
  obtain ⟨G, hGdef⟩ : ∃ G : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ,
      G = ∑ j, C (c j) * MvPolynomial.map s (A j) := ⟨_, rfl⟩
  have hG : ∀ z, mvPolynomialEval_3 (RingHom.id ℂ) τ' σ ε G z =
      ∑ j, c j * mvPolynomialEval_3 s τ' σ ε (A j) z := by
    intro z
    simp [hGdef, mvPolynomialEval_3, eval₂_map]
  have hRingHomIdentity_13 : ∀ᵐ z, mvPolynomialEval_3 (RingHom.id ℂ) τ' σ ε G z = 0 := by
    filter_upwards [hIhx, hae] with z hz1Impl hz2
    have hQj : ∀ j, mvPolynomialEval_3 s τ' σ ε (PQ j).2 z ≠ 0 := by
      intro j hj
      apply hz1Impl
      rw [hQEqAdd, hMvPolynomial_6]
      exact Finset.prod_eq_zero (Finset.mem_univ j) hj
    have htermImpl : ∀ j, c j * mvPolynomialEval_3 s τ' σ ε (A j) z =
        mvPolynomialEval_3 s τ' σ ε Q z *
          (c j * mvPolynomialInProof_34 s τ' σ ε ρ ((r j : intermediateFieldInProof_4 hM ρ) : F) z) := by
      intro j
      simp only [hRealEqTrue, hAEqAdd, hQEqAdd, hMulIdentity_159, hMvPolynomial_6]
      rw [← Finset.mul_prod_erase Finset.univ (fun k => mvPolynomialEval_3 s τ' σ ε (PQ k).2 z)
        (Finset.mem_univ j)]
      field_simp [hQj j]
    rw [hG, Finset.sum_congr rfl fun j _ => htermImpl j, ← Finset.mul_sum, hz2, mul_zero]
  have hRingHomIdentity_9 : ∀ z, mvPolynomialEval_3 (RingHom.id ℂ) τ' σ ε G z = 0 := by
    by_contra hcon
    push Not at hcon
    have h0 := reflInProof_12 g _ (analyticOnNhdUniv_4 hAn (RingHom.id ℂ) hτ' σ ε G) hcon
    have hN : ∀ᵐ z, mvPolynomialEval_3 (RingHom.id ℂ) τ' σ ε G z ≠ 0 := by
      rw [ae_iff]
      simpa using h0
    obtain ⟨z, hz1Impl, hz2⟩ := (hRingHomIdentity_13.and hN).exists
    exact hz2 hz1Impl
  have hGT : G ∈ Ideal.map (MvPolynomial.map s) (idealMvPolynomial_3 L i τ M) := by
    rw [hIhx_2]
    exact (ringHomIffEval _ τ' σ ε G).mpr hRingHomIdentity_9
  obtain ⟨j₀, hMulLeAdd⟩ : ∃ j, c j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hc (funext hcon)
  let : Algebra L ℂ := s.toAlgebra
  obtain ⟨π, hπ⟩ : ∃ π : ℂ →ₗ[L] L, π (c j₀) ≠ 0 := by
    let b := Module.Basis.ofVectorSpace L ℂ
    have hb : b.repr (c j₀) ≠ 0 := (LinearEquiv.map_ne_zero_iff b.repr).mpr hMulLeAdd
    obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hb
    exact ⟨b.coord k, by simpa using hk⟩
  have hproj := mvPolynomialMemP_2 π (idealMvPolynomial_3 L i τ M) (G := G) hGT
  have hMvPolynomialEqSum_2 : mvPolynomialInProof_879 π G = ∑ j, C (π (c j)) * A j := by
    rw [hGdef, map_sum]
    exact Finset.sum_congr rfl fun j _ => mvPolynomialEqMul_15 π (c j) (A j)
  rw [hMvPolynomialEqSum_2, ← hRingHomEqHcone, RingHom.mem_ker, map_sum] at hproj
  have hJNotMemA : ∀ j, ρ (A j) = ((r j : intermediateFieldInProof_4 hM ρ) : F) * ρ Q := by
    intro j
    simp only [hAEqAdd, hQEqAdd, map_mul, map_prod]
    rw [hPowEqLeTrans_76 j, ← Finset.mul_prod_erase Finset.univ (fun k => ρ (PQ k).2) (Finset.mem_univ j)]
    field_simp [hPQ j]
  have hF : ∑ j, algebraMap L F (π (c j)) * ((r j : intermediateFieldInProof_4 hM ρ) : F) = 0 := by
    have h1 : ρ Q * ∑ j, algebraMap L F (π (c j)) * ((r j : intermediateFieldInProof_4 hM ρ) : F) = 0 := by
      rw [Finset.mul_sum, ← hproj]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, hJNotMemA, ← MvPolynomial.algebraMap_eq, ρ.commutes]
      ring
    exact (mul_eq_zero.mp h1).resolve_left hPadicIntEqMul
  refine ⟨fun j => algebraMap L (intermediateFieldInProof_4 hM ρ) (π (c j)),
    fun j => isAlgebraic_algebraMap _, ?_, ?_⟩
  · intro h
    exact hπ ((map_eq_zero_iff _ (algebraMap L (intermediateFieldInProof_4 hM ρ)).injective).mp
      (congrFun h j₀))
  · apply Subtype.ext
    simpa using hF

end Arithmetic.AbelianHeights
