module
public import P.FaltingsHeightBounds.ThetaTransformationFormula.FrameCondition

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial Filter Topology WeightedHomogeneousComponentHasSumTheory

private theorem matrixInclusion {g : ℕ} :
    {τ : Matrix (Fin g) (Fin g) ℂ | SiegelImpl τ} ⊆ matrixInProof_141 g := by
  intro τ hτ
  have hT : τᵀ = τ := hτ.1
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [hT, Matrix.map_add _ Complex.add_im]
  exact hτ.2.add hτ.2

private theorem siegelGt_4 (g : ℕ) :
    SiegelImpl (Matrix.diagonal fun _ : Fin g => Complex.I) := by
  refine ⟨Matrix.isSymm_diagonal _, ?_⟩
  rw [Matrix.diagonal_map (by simp)]
  convert (Matrix.PosDef.one : (1 : Matrix (Fin g) (Fin g) ℝ).PosDef) using 1
  simp [Matrix.diagonal_one]

variable {g : ℕ} {σ : Type}

private theorem aevalInProof_70 (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (P : MvPolynomial σ ℚ) (τ : {τ : Matrix (Fin g) (Fin g) ℂ // SiegelImpl τ}) :
    aeval (R := ℚ) (fun s (τ' : {τ : Matrix (Fin g) (Fin g) ℂ // SiegelImpl τ}) => F s τ'.1) P τ =
      aeval (fun s => F s τ.1) P := by
  change (Pi.evalAlgHom ℚ (fun _ => ℂ) τ) (aeval _ P) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  rfl

private theorem aevalEqZero_203 (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (P : MvPolynomial σ ℚ) :
    P ∈ idealMvPolynomial_25 F ↔ ∀ τ, SiegelImpl τ → aeval (fun s => F s τ) P = 0 := by
  unfold idealMvPolynomial_25
  rw [RingHom.mem_ker]
  constructor
  · intro h τ hτ
    have := congrFun h ⟨τ, hτ⟩
    rwa [aevalInProof_70] at this
  · intro h
    funext τ
    rw [aevalInProof_70]
    exact h τ.1 τ.2

private theorem aevalGt_21 (emptyInProof_11 : MatrixContinuousOnCondition)
    {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, MatrixMatrixCondition_6 (F s) ∧ ContinuousOn (F s) (matrixInProof_141 g))
    (P : MvPolynomial σ ℚ) :
    MatrixMatrixCondition_6 (fun τ => aeval (fun s => F s τ) P) ∧
      ContinuousOn (fun τ => aeval (fun s => F s τ) P) (matrixInProof_141 g) := by
  simpa only [aeval_map_algebraMap] using emptyInProof_11 g σ F hF (MvPolynomial.map (algebraMap ℚ ℂ) P)

private theorem pMembership_23 (emptyInProof_11 : MatrixContinuousOnCondition)
    (hSI : MatrixSiegelCondition_76) {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, MatrixMatrixCondition_6 (F s) ∧ ContinuousOn (F s) (matrixInProof_141 g))
    (P : MvPolynomial σ ℚ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (isSymmInProof_32 : SiegelImpl τ₀)
    (h : ∀ᶠ τ in 𝓝[{τ | SiegelImpl τ}] τ₀, aeval (fun s => F s τ) P = 0) :
    P ∈ idealMvPolynomial_25 F :=
  (aevalEqZero_203 F P).2 (hSI g _ (aevalGt_21 emptyInProof_11 hF P).1 τ₀ isSymmInProof_32 h)

private theorem siegelNeZero (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ)
    {P : MvPolynomial σ ℚ} (hP : P ∉ idealMvPolynomial_25 F) :
    ∃ τ, SiegelImpl τ ∧ aeval (fun s => F s τ) P ≠ 0 := by
  by_contra h
  push Not at h
  exact hP ((aevalEqZero_203 F P).2 h)

private theorem valueNeZero_73 (emptyInProof_11 : MatrixContinuousOnCondition)
    {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, MatrixMatrixCondition_6 (F s) ∧ ContinuousOn (F s) (matrixInProof_141 g))
    (P : MvPolynomial σ ℚ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (isSymmInProof_32 : SiegelImpl τ₀)
    (h : aeval (fun s => F s τ₀) P ≠ 0) :
    ∀ᶠ τ in 𝓝[{τ | SiegelImpl τ}] τ₀, aeval (fun s => F s τ) P ≠ 0 :=
  Filter.Tendsto.eventually_ne
    (((aevalGt_21 emptyInProof_11 hF P).2.mono matrixInclusion) τ₀ isSymmInProof_32) h

private theorem isPrimeInProof_20 (emptyInProof_11 : MatrixContinuousOnCondition)
    (hSI : MatrixSiegelCondition_76) {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, MatrixMatrixCondition_6 (F s) ∧ ContinuousOn (F s) (matrixInProof_141 g)) :
    (idealMvPolynomial_25 F).IsPrime := by
  refine ⟨?_, fun {P Q} hPQ => ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial σ ℚ) ∈ idealMvPolynomial_25 F := htop ▸ Submodule.mem_top
    have := (aevalEqZero_203 F 1).1 h1 _ (siegelGt_4 g)
    simp at this
  · by_contra hcon
    push Not at hcon
    obtain ⟨hP, hQ⟩ := hcon
    obtain ⟨τ₀, isSymmInProof_32, inrInProof_38⟩ := siegelNeZero F hQ
    refine hP (pMembership_23 emptyInProof_11 hSI hF P isSymmInProof_32 ?_)
    filter_upwards [valueNeZero_73 emptyInProof_11 hF Q isSymmInProof_32 inrInProof_38, self_mem_nhdsWithin] with τ hτ hSMembership_3
    have := (aevalEqZero_203 F (P * Q)).1 hPQ τ hSMembership_3
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_right hτ

private theorem closureMembership_8 (emptyInProof_11 : MatrixContinuousOnCondition)
    (hSI : MatrixSiegelCondition_76) {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, MatrixMatrixCondition_6 (F s) ∧ ContinuousOn (F s) (matrixInProof_141 g))
    (Q : MvPolynomial σ ℚ) (hQ : Q ∉ idealMvPolynomial_25 F) (τ : Matrix (Fin g) (Fin g) ℂ)
    (hτ : SiegelImpl τ) :
    τ ∈ closure {τ' | SiegelImpl τ' ∧ aeval (fun s => F s τ') Q ≠ 0} := by
  by_contra hclImpl
  rw [mem_closure_iff_nhds] at hclImpl
  push Not at hclImpl
  obtain ⟨t, ht, hempty⟩ := hclImpl
  refine hQ (pMembership_23 emptyInProof_11 hSI hF Q hτ ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ht, self_mem_nhdsWithin] with τ' h1 h2
  by_contra h3
  have : τ' ∈ t ∩ {τ' | SiegelImpl τ' ∧ aeval (fun s => F s τ') Q ≠ 0} := ⟨h1, h2, h3⟩
  rw [hempty] at this
  exact this

private theorem continuousOnEqAeval [Finite σ] (emptyInProof_12 : MatrixContinuousOnCondition_2)
    {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, MatrixMatrixCondition_6 (F s) ∧ ContinuousOn (F s) (matrixInProof_141 g))
    (hprime : (idealMvPolynomial_25 F).IsPrime) (P Q : MvPolynomial σ ℚ)
    (hQ : Q ∉ idealMvPolynomial_25 F)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ idealMvPolynomial_25 F)
      (algebraMap (MvPolynomial σ ℚ ⧸ idealMvPolynomial_25 F)
          (FractionRing (MvPolynomial σ ℚ ⧸ idealMvPolynomial_25 F))
          (Ideal.Quotient.mk _ P) /
        algebraMap (MvPolynomial σ ℚ ⧸ idealMvPolynomial_25 F)
          (FractionRing (MvPolynomial σ ℚ ⧸ idealMvPolynomial_25 F))
          (Ideal.Quotient.mk _ Q))) :
    ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | SiegelImpl τ} ∧ ∀ τ, SiegelImpl τ →
      aeval (fun s => F s τ) Q * v τ = aeval (fun s => F s τ) P := by
  have := hprime
  set I := idealMvPolynomial_25 F
  set K := FractionRing (MvPolynomial σ ℚ ⧸ I)
  set φ : MvPolynomial σ ℚ →+* K :=
    (algebraMap (MvPolynomial σ ℚ ⧸ I) K).comp (Ideal.Quotient.mk I) with hφ
  obtain ⟨p, hpmImpl, hp⟩ := hint
  obtain ⟨p₀, hp₀⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective p
  obtain ⟨lieInProof_7, hmapImpl, -, hmonImpl⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic (Polynomial.mem_lifts p |>.2 ⟨p₀, hp₀⟩) hpmImpl
  have hpL : lieInProof_7.eval₂ φ (φ P / φ Q) = 0 := by
    rw [← hmapImpl, Polynomial.eval₂_map] at hp
    exact hp
  have hkerImpl : ∀ R, φ R = 0 → R ∈ I := fun R hR => by
    rw [hφ, RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff] at hR
    exact Ideal.Quotient.eq_zero_iff_mem.1 hR
  have hCoeffMembership : φ Q ≠ 0 := fun h => hQ (hkerImpl Q h)
  have hrel : (lieInProof_7.scaleRoots Q).eval P ∈ I := by
    apply hkerImpl
    rw [← Polynomial.eval₂_at_apply, ← mul_div_cancel₀ (φ P) hCoeffMembership, Polynomial.scaleRoots_eval₂_mul,
      hpL, mul_zero]
  have oneLeExpExp : ∀ τ, SiegelImpl τ → aeval (fun s => F s τ) Q ≠ 0 →
      lieInProof_7.eval₂ (aeval (fun s => F s τ)).toRingHom
        (aeval (fun s => F s τ) P / aeval (fun s => F s τ) Q) = 0 := by
    intro τ hτ hScEqBy_3
    set ψ : MvPolynomial σ ℚ →+* ℂ := (aeval (fun s => F s τ)).toRingHom with hψ
    have h0 : ψ ((lieInProof_7.scaleRoots Q).eval P) = 0 := (aevalEqZero_203 F _).1 hrel τ hτ
    have hAevalEqEval : ψ Q ≠ 0 := hScEqBy_3
    rw [← Polynomial.eval₂_at_apply, ← mul_div_cancel₀ (ψ P) hAevalEqEval,
      Polynomial.scaleRoots_eval₂_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hAevalEqEval)
  obtain ⟨τ₀, isSymmInProof_32, inrInProof_38⟩ := siegelNeZero F hQ
  obtain ⟨v, hvImpl, hValuationLtOne_3⟩ := emptyInProof_12 g σ F hF (MvPolynomial.map (algebraMap ℚ ℂ) P)
    (MvPolynomial.map (algebraMap ℚ ℂ) Q) (lieInProof_7.map (MvPolynomial.map (algebraMap ℚ ℂ)))
    (hmonImpl.map _) ⟨τ₀, isSymmInProof_32, by rwa [aeval_map_algebraMap]⟩ (fun τ hτ hScEqBy_3 => by
      rw [aeval_map_algebraMap] at hScEqBy_3
      rw [Polynomial.map_map, Polynomial.eval_map, aeval_map_algebraMap, aeval_map_algebraMap]
      convert oneLeExpExp τ hτ hScEqBy_3 using 2
      ext <;> simp)
  refine ⟨v, hvImpl, fun τ hτ => ?_⟩
  simpa only [aeval_map_algebraMap] using hValuationLtOne_3 τ hτ

private theorem weightedHomogeneousComponentEq_4 {α R : Type} [CommSemiring R]
    (w : α → ℕ) (m : ℕ) (d : α →₀ ℕ) (c : R) :
    weightedHomogeneousComponent w m (monomial d c) =
      if Finsupp.weight w d = m then monomial d c else 0 := by
  classical
  ext d'
  rw [coeff_weightedHomogeneousComponent, apply_ite (fun p : MvPolynomial α R => p.coeff d')]
  by_cases hd : d = d' <;> split_ifs <;> simp_all [coeff_monomial]

private theorem finsuppIdentity_6 {α β : Type} (ρ : α → β) (w : β → ℕ) (d : α →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain ρ d) = Finsupp.weight (w ∘ ρ) d := by
  simp only [Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index] <;> simp [add_mul]

private theorem renameEqWeightedHomogeneous_2 {α β : Type} (ρ : α → β) (w : α → ℕ)
    (w' : β → ℕ) (hw : ∀ a, w' (ρ a) = w a) (m : ℕ) (P : MvPolynomial α ℚ) :
    rename ρ (MvPolynomial.map (algebraMap ℚ ℂ) (weightedHomogeneousComponent w m P)) =
      weightedHomogeneousComponent w' m (rename ρ (MvPolynomial.map (algebraMap ℚ ℂ) P)) := by
  have hw' : w' ∘ ρ = w := funext hw
  refine MvPolynomial.induction_on' P (fun d c => ?_) (fun p q hp hq => ?_)
  · by_cases h : Finsupp.weight w d = m
    · simp [weightedHomogeneousComponentEq_4, h, finsuppIdentity_6, hw', rename_monomial,
        map_monomial]
    · simp [weightedHomogeneousComponentEq_4, h, finsuppIdentity_6, hw', rename_monomial,
        map_monomial]
  · simp only [map_add, hp, hq]

variable {M : ℕ}

private theorem elimInl_20 (τ : Matrix (Fin g) (Fin g) ℂ)
    (s : CharZeroDerivationRankGermData g M ⊕ (Frame g M ⊕ Empty)) :
    frameInProof_23 M τ (Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim) s) =
      frameMatrix_2 M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s τ := by
  rcases s with c | f | e
  · rfl
  · rfl
  · exact e.elim

private theorem elimInl_21 (s : CharZeroDerivationRankGermData g M ⊕ (Frame g M ⊕ Empty)) :
    frameInProof_22 g M (Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim) s) =
      frameInProof_49 g M (Empty.elim : Empty → ℕ) s := by
  rcases s with c | f | e
  · rfl
  · rfl
  · exact e.elim

private theorem weightedHomogeneousComponentEmpty (hBallMembership_2 : MvPolynomialFrameCondition_3) (hg : 1 ≤ g)
    (h2 : 2 ∣ M) (hM : 0 < M) (P : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ (Frame g M ⊕ Empty)) ℚ)
    (hP : P ∈ WeightedHomogeneousComponentHasSumTheory.idealMvPolynomial_3 M
      (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ)) (m : ℕ) :
    weightedHomogeneousComponent (frameInProof_49 g M (Empty.elim : Empty → ℕ)) m P ∈
      WeightedHomogeneousComponentHasSumTheory.idealMvPolynomial_3 M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) := by
  have hvalImpl : ∀ τ (G : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ (Frame g M ⊕ Empty)) ℚ),
      aeval (frameInProof_23 M τ) (rename (Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim))
          (MvPolynomial.map (algebraMap ℚ ℂ) G)) =
        aeval (fun s => frameMatrix_2 M
          (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s τ) G := by
    intro τ G
    rw [aeval_rename, aeval_map_algebraMap,
      show frameInProof_23 M τ ∘ Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim) = _ from
        funext (elimInl_20 τ)]
  have hP' := (aevalEqZero_203 _ P).1 hP
  refine (aevalEqZero_203 _ _).2 fun τ hτ => ?_
  rw [← hvalImpl, renameEqWeightedHomogeneous_2 _ _ _ elimInl_21]
  exact hBallMembership_2 g M hg h2 hM _ (fun τ' hτ' => by rw [hvalImpl]; exact hP' τ' hτ') m τ hτ

private theorem emptyElim_8 (emptyInProof_10 : ExpContinuousOnCondition)
    (s : CharZeroDerivationRankGermData g M ⊕ (Frame g M ⊕ Empty)) :
    MatrixMatrixCondition_6 (frameMatrix_2 M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s) ∧
      ContinuousOn (frameMatrix_2 M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s)
        (matrixInProof_141 g) := by
  rcases s with c | f | e
  · exact (emptyInProof_10 g M).1 c
  · exact (emptyInProof_10 g M).2 f
  · exact e.elim

private theorem toRingHomEval_3 {f : Frame g M}
    {q : Polynomial (MvPolynomial (CharZeroDerivationRankGermData g M) ℚ)}
    (hq : ∀ τ, SiegelImpl τ →
      (q.map (aeval (R := ℚ) (expInProof M τ)).toRingHom).eval (genFinsuppMembership M τ f) = 0) :
    q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr (Sum.inl f))) ∈
      WeightedHomogeneousComponentHasSumTheory.idealMvPolynomial_3 M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) := by
  refine (aevalEqZero_203 _ _).2 fun τ hτ => ?_
  have h := hq τ hτ
  rw [Polynomial.eval_map] at h
  change (aeval (fun s => frameMatrix_2 M
    (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s τ)).toRingHom _ = 0
  rw [Polynomial.hom_eval₂]
  convert h using 2
  · ext <;> simp [frameMatrix_2]
  · simp [frameMatrix_2]

public theorem dvdOfMulRightDvdDvdOfMulLeftDvd : FrameCondition_13 := by
  intro matrixInProof_959 hBallMembership_2 hSI emptyInProof_10 emptyInProof_11 emptyInProof_12 g hg
  obtain ⟨M₀, hOneBound_23, hEmpty_4⟩ := matrixInProof_959 g hg
  refine ⟨M₀ * 2, by positivity, fun M hM hdvd => ?_⟩
  have hDvdOfMulRightDvdIdentity : M₀ ∣ M := dvd_of_mul_right_dvd hdvd
  have hDvdTransIdentity_2 : 2 ∣ M := dvd_of_mul_left_dvd hdvd
  have hF := emptyElim_8 (g := g) (M := M) emptyInProof_10
  have hprime := isPrimeInProof_20 emptyInProof_11 hSI hF
  refine ⟨hprime, fun P hP m => weightedHomogeneousComponentEmpty hBallMembership_2 (by omega) hDvdTransIdentity_2 hM P hP m,
    ?_, fun s => (hF s).2.mono matrixInclusion,
    fun Q hQ τ hτ => closureMembership_8 emptyInProof_11 hSI hF Q hQ τ hτ,
    fun P Q hQ hint => continuousOnEqAeval emptyInProof_12 hF hprime P Q hQ hint⟩
  rintro (f | e)
  · obtain ⟨q, hqm, -, hq⟩ := hEmpty_4 M hM hDvdOfMulRightDvdIdentity f
    exact ⟨q, hqm, toRingHomEval_3 hq⟩
  · exact e.elim

end Arithmetic.AbelianHeights
