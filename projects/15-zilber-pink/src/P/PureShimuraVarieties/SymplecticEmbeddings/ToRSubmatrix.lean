import P.PureShimuraVarieties.SymplecticEmbeddings.FderivIdentityTgt

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix Complex SiegelModularVarieties SiegelModularVarieties.ThetaGaloisAction
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  (e : μ ≃ ι × κ)
def matrixIdentity_10 (R : Type) [CommRing R] : Matrix ι ι R →ₐ[R] Matrix μ μ R :=
  AlgHom.ofLinearMap
    { toFun A := (A ⊗ₖ (1 : Matrix κ κ R)).submatrix e e
      map_add' A B := by rw [add_kronecker]; rfl
      map_smul' c A := by rw [smul_kronecker]; rfl }
    (by change ((1 : Matrix ι ι R) ⊗ₖ (1 : Matrix κ κ R)).submatrix e e = 1
        rw [one_kronecker_one, submatrix_one_equiv])
    fun A B => by
      change ((A * B) ⊗ₖ (1 : Matrix κ κ R)).submatrix e e =
        (A ⊗ₖ (1 : Matrix κ κ R)).submatrix e e * (B ⊗ₖ (1 : Matrix κ κ R)).submatrix e e
      rw [submatrix_mul_equiv, ← mul_kronecker_mul, mul_one]
variable {R R' : Type} [CommRing R] [CommRing R']
theorem detIdentity_8 (A : Matrix ι ι R) : matrixIdentity_10 e R A = (A ⊗ₖ (1 : Matrix κ κ R)).submatrix e e := rfl
theorem matrixIdentityIdentity_19 (A : Matrix ι ι R) (i j : μ) : matrixIdentity_10 e R A i j = if (e i).2 = (e j).2 then A (e i).1 (e j).1 else 0 := by
  simp [detIdentity_8, one_apply]
theorem matrixIdentityIdentity_5 (f : R → R') (h : f 0 = 0) (A : Matrix ι ι R) : (matrixIdentity_10 e R A).map f = matrixIdentity_10 e R' (A.map f) := by
  ext i j; simp only [map_apply, matrixIdentityIdentity_19]; split_ifs <;> simp [h]
theorem matrixIdentityIdentity_11 (A : Matrix ι ι R) : (matrixIdentity_10 e R A)ᵀ = matrixIdentity_10 e R Aᵀ := by
  ext i j; simp only [transpose_apply, matrixIdentityIdentity_19, eq_comm]
theorem matrixIdentityEqCard (A : Matrix ι ι R) : (matrixIdentity_10 e R A).trace = Fintype.card κ * A.trace := by
  refine (Equiv.sum_comp e fun p => (A ⊗ₖ (1 : Matrix κ κ R)) p p).trans ((trace_kronecker _ _).trans ?_)
  rw [trace_one, mul_comm]
theorem injectiveMatrixIdentity (k : ι → κ) : Function.Injective (matrixIdentity_10 e R) := fun A B h => by
  ext i j
  simpa [matrixIdentityIdentity_19] using congrFun (congrFun h (e.symm (i, k i))) (e.symm (j, k i))
theorem matrixIdentityIdentity_14 {A : Matrix ι ι R} (h : IsUnit A.det) : (matrixIdentity_10 e R A)⁻¹ = matrixIdentity_10 e R A⁻¹ :=
  inv_eq_right_inv (by rw [← map_mul, mul_nonsing_inv _ h, map_one])
def isAlgClosedIsLocalRing {X : Type} (y : μ → X) (k : κ) : ι → X := fun j => y (e.symm (j, k))
theorem matrixIdentityIdentity_26 (A : Matrix ι ι R) (y : μ → R) (k : κ) : isAlgClosedIsLocalRing e (matrixIdentity_10 e R A *ᵥ y) k = A *ᵥ isAlgClosedIsLocalRing e y k := by
  ext i
  simp only [isAlgClosedIsLocalRing, mulVec, dotProduct]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp [matrixIdentityIdentity_19]
omit [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] in
theorem sumIdentity_352 (x y : μ → R) : x ⬝ᵥ y = ∑ k, isAlgClosedIsLocalRing e x k ⬝ᵥ isAlgClosedIsLocalRing e y k := by
  simp only [isAlgClosedIsLocalRing, dotProduct]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
theorem matrixIdentityPosDef {Y : Matrix ι ι ℝ} (h : Y.PosDef) : (matrixIdentity_10 e ℝ Y).PosDef := (h.kronecker PosDef.one).submatrix e.injective
theorem matrixEqMatrixIdentity (A : Matrix ι ι ℤ) : matrixInProof_8 (matrixIdentity_10 e ℤ A) = matrixIdentity_10 e ℂ (matrixInProof_8 A) := matrixIdentityIdentity_5 e _ (map_zero _) A
theorem matrixIdentityIdentity_30 (A : Matrix ι ι ℝ) : matrixInProof_12 (matrixIdentity_10 e ℝ A) = matrixIdentity_10 e ℂ (matrixInProof_12 A) := matrixIdentityIdentity_5 e _ (map_zero _) A
theorem matrixIdentityEqSum_2 (Ω : Matrix ι ι ℤ) (x y : μ → ℂ) : subringIdentity (matrixIdentity_10 e ℤ Ω) x y = ∑ k, subringIdentity Ω (isAlgClosedIsLocalRing e x k) (isAlgClosedIsLocalRing e y k) := by
  simp only [subringIdentity, matrixEqMatrixIdentity, sumIdentity_352 e, matrixIdentityIdentity_26]
omit [DecidableEq κ] in
theorem hasSumGtFactorial (f : κ → ℂ) : ex (∑ k, f k) = ∏ k, ex (f k) := by simp only [ex, Finset.mul_sum, exp_sum]
theorem expSymMatrixIdentity {N : ℕ} {A B : Matrix ι ι ℤ} (h : expSym N A B) : expSym N (matrixIdentity_10 e ℤ A) (matrixIdentity_10 e ℤ B) := fun i j => by
  rw [← map_sub, matrixIdentityIdentity_19]; split_ifs
  exacts [h _ _, dvd_zero _]

variable {Ω : Matrix ι ι ℤ} {χ : (ι → ℤ) → ℂ} {χ' : (μ → ℤ) → ℂ} {J : Matrix ι ι ℝ} {Θ hOneNeZero : (ι → ℂ) → ℂ}
  {carrierInProof carrierInProof_37 : (μ → ℂ) → ℂ}
theorem cNeProd (D : BaseRedAlgebraMapOnFunData Ω χ J Θ) (D' : BaseRedAlgebraMapOnFunData (matrixIdentity_10 e ℤ Ω) χ' (matrixIdentity_10 e ℝ J) carrierInProof) (h : ∀ m, χ' m = ∏ k, χ (isAlgClosedIsLocalRing e m k)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, Θ (isAlgClosedIsLocalRing e y k) = c * carrierInProof y := by
  suffices H : ∃ c : ℂ, (fun y => ∏ k, Θ (isAlgClosedIsLocalRing e y k)) = c • carrierInProof by
    obtain ⟨c, hc⟩ := H
    obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
    refine ⟨c, ?_, fun y => congrFun hc y⟩
    rintro rfl
    have := congrFun hc fun i => y₀ (e i).1
    rw [zero_smul] at this
    obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 this
    exact hy (Eq.trans (by congr 1; ext j; simp [isAlgClosedIsLocalRing]) hk)
  refine D'.uniq _ ⟨⟨?_, fun p q => ?_⟩, fun v hvImpl y => ?_⟩ fun m => subringIdentityIff.2 fun y => ?_
  · exact continuous_finset_prod _ fun k _ => D.differentiableAtGtTop.1.1.comp (by unfold isAlgClosedIsLocalRing; fun_prop)
  · exact Differentiable.fun_finset_prod fun k _ => D.differentiableAtGtTop.1.2 (isAlgClosedIsLocalRing e p k) (isAlgClosedIsLocalRing e q k)
  · rw [matrixIdentityEqSum_2, ← Finset.sum_neg_distrib, Finset.sum_div, hasSumGtFactorial, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => D.differentiableAtGtTop.2 (isAlgClosedIsLocalRing e v k) ?_ (isAlgClosedIsLocalRing e y k)
    rw [← matrixIdentityIdentity_26, ← matrixIdentityIdentity_30, hvImpl]; rfl
  · rw [matrixIdentityEqSum_2, Finset.sum_div, hasSumGtFactorial, h, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => D.addEqSubringIdentity_2 (isAlgClosedIsLocalRing e m k) (isAlgClosedIsLocalRing e y k)
theorem matrixIdentityGt_4 {σ : ℂ ≃+* ℂ} {u : ℕ → Matrix ι ι ℤ} (h : MatrixExpSymHNData Ω σ Θ hOneNeZero u)
    (h1 : ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, Θ (isAlgClosedIsLocalRing e y k) = c * carrierInProof y) (h2 : ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, hOneNeZero (isAlgClosedIsLocalRing e y k) = c * carrierInProof_37 y) :
    MatrixExpSymHNData (matrixIdentity_10 e ℤ Ω) σ carrierInProof carrierInProof_37 fun N => matrixIdentity_10 e ℤ (u N) := by
  obtain ⟨c, c0, hc⟩ := h1
  obtain ⟨d, d0, hd⟩ := h2
  obtain ⟨a, a0, hvImpl⟩ := h.val
  have s0 : σ c ≠ 0 := by simpa using c0
  refine ⟨fun N N' x y => expSymMatrixIdentity e (h.zModIdentity N N' x y), fun N hN => (h.mul N hN).imp fun k hk => ⟨hk.1, ?_⟩,
    (σ c)⁻¹ * ((∏ _k : κ, a) * d), mul_ne_zero (inv_ne_zero s0) (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => a0) d0),
    fun N N' x y z ⟨m, hm⟩ => ?_⟩
  · rw [matrixIdentityIdentity_11, ← map_mul, ← map_mul, ← map_smul]; exact expSymMatrixIdentity e hk.2
  · rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ s0, ← map_mul, ← hc, map_prod, mul_assoc, ← hd, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [matrixEqMatrixIdentity, matrixIdentityIdentity_26]
    exact hvImpl N N' x y _ ⟨isAlgClosedIsLocalRing e m k, funext fun j => congrFun hm _⟩
end

variable {g G : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (ε : Fin G ≃ Fin g × κ)
def eeImpl : idealMvPowerSeries_2 G ≃ idealMvPowerSeries_2 g × κ := (ε.sumCongr ε).trans (Equiv.sumProdDistrib _ _ _).symm
theorem matrixIdentityEqFromBlocks {R : Type} [CommRing R] (a b c d : Matrix (Fin g) (Fin g) R) :
    matrixIdentity_10 (eeImpl ε) R (fromBlocks a b c d) = fromBlocks (matrixIdentity_10 ε R a) (matrixIdentity_10 ε R b) (matrixIdentity_10 ε R c) (matrixIdentity_10 ε R d) := by
  ext (i | i) (j | j) <;> rfl
theorem matrixIdentityIdentity_10 (R : Type) [CommRing R] : matrixIdentity_10 (eeImpl ε) R (J (Fin g) R) = J (Fin G) R := by
  rw [J, matrixIdentityEqFromBlocks, map_zero, map_neg, map_one, J]
theorem matrixIdentityIdentity_4 {τ : Pt g} (h : τ ∈ pNeEval g) : matrixIdentity_10 ε ℂ τ ∈ pNeEval G ∧ ofRealIdentity (matrixIdentity_10 ε ℂ τ) = matrixIdentity_10 (eeImpl ε) ℝ (ofRealIdentity τ) := by
  refine ⟨⟨by rw [Matrix.IsSymm, matrixIdentityIdentity_11, h.1.eq], by rw [matrixIdentityIdentity_5 ε _ zero_im]; exact matrixIdentityPosDef ε h.2⟩, ?_⟩
  rw [ofRealIdentity, ofRealIdentity, matrixIdentityEqFromBlocks, matrixIdentityIdentity_5 ε _ zero_im, matrixIdentityIdentity_5 ε _ zero_re, matrixIdentityIdentity_14 ε h.2.det_pos.ne'.isUnit]
  simp only [map_mul, map_neg, map_add]
theorem cNeMatrixIdentity_3 (l1 : coefficientNormImpl) {τ : Pt g} (h : τ ∈ pNeEval g) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ∏ k, intermediateFieldInProof_2 τ (isAlgClosedIsLocalRing (eeImpl ε) y k) = c * intermediateFieldInProof_2 (matrixIdentity_10 ε ℂ τ) y := by
  refine cNeProd (eeImpl ε) (χ' := aevalIdentity_3) (subgroupGtArithmeticAction l1 h) ?_ fun m => ?_
  · rw [matrixIdentityIdentity_10, ← (matrixIdentityIdentity_4 ε h).2]; exact subgroupGtArithmeticAction l1 (matrixIdentityIdentity_4 ε h).1
  · rw [aevalIdentity_3, sumIdentity_352 ε, Finset.sum_div, hasSumGtFactorial]; rfl
theorem matrixIdentityGt_3 (l1 : coefficientNormImpl) {σ : ℂ ≃+* ℂ} {τ τ' : Pt g} {u : ℕ → matrixSymplecticGroup g ℤ} (h : SrcTgtCoreConditionToRData σ τ τ' u) :
    SrcTgtCoreConditionToRData σ (matrixIdentity_10 ε ℂ τ) (matrixIdentity_10 ε ℂ τ') fun N => matrixIdentity_10 (eeImpl ε) ℤ (u N) := by
  refine iffPosOfDvdOfPosCastNeZero.2 ⟨(matrixIdentityIdentity_4 ε h.src).1, (matrixIdentityIdentity_4 ε h.tgt).1, ?_⟩
  rw [← matrixIdentityIdentity_10 ε]
  exact matrixIdentityGt_4 (eeImpl ε) (iffPosOfDvdOfPosCastNeZero.1 h).2.2 (cNeMatrixIdentity_3 ε l1 h.src) (cNeMatrixIdentity_3 ε l1 h.tgt)

theorem toREqMatrixIdentity (A : matrixSymplecticGroup g ℚ) : toR (matrixIdentity_10 (eeImpl ε) ℚ A) = matrixIdentity_10 (eeImpl ε) ℝ (toR A) := matrixIdentityIdentity_5 _ _ Rat.cast_zero A
theorem matrixIdentityIdentity_15 (A : matrixSymplecticGroup g ℤ) : derivationInProof (matrixIdentity_10 (eeImpl ε) ℤ A) = matrixIdentity_10 (eeImpl ε) ℚ (derivationInProof A) := matrixIdentityIdentity_5 _ _ Int.cast_zero A
abbrev matrixIdentityToLieHom : matrixSymplecticGroup g ℚ →ₗ⁅ℚ⁆ matrixSymplecticGroup G ℚ := (matrixIdentity_10 (eeImpl ε) ℚ).toLieHom
theorem submoduleIdentity_3 (𝔩 : Lie g) : submoduleInProof_2 (𝔩.map (matrixIdentityToLieHom ε)) = (submoduleInProof_2 𝔩).map (matrixIdentity_10 (eeImpl ε) ℝ).toLinearMap := by
  rw [submoduleInProof_2, submoduleInProof_2, submoduleInProof_81, submoduleInProof_81, Submodule.map_span, Set.image_image]
  congr 1; ext Y
  exact ⟨fun ⟨_, ⟨A, a, b⟩, c⟩ => ⟨A, a, by rw [← c, ← b]; exact (toREqMatrixIdentity ε A).symm⟩,
    fun ⟨A, a, b⟩ => ⟨_, ⟨A, a, rfl⟩, (toREqMatrixIdentity ε A).trans b⟩⟩
theorem yMemSubmodule_19 (logLeMul : ModelSequenceOfBlowupsCondition) (k : idealMvPowerSeries_2 g → κ) (𝔥 : Lie G) {Y : matrixSymplecticGroup g ℝ} (h : matrixIdentity_10 (eeImpl ε) ℝ Y ∈ submoduleInProof_2 𝔥) :
    Y ∈ submoduleInProof_2 (𝔥.comap (matrixIdentityToLieHom ε)) := by
  have t : submoduleInProof_2 (⊤ : Lie g) = ⊤ := by simpa using (logLeMul g).1 ∅
  have i := (logLeMul G).1 {𝔥, (⊤ : Lie g).map (matrixIdentityToLieHom ε)}
  have j : 𝔥 ⊓ (⊤ : Lie g).map (matrixIdentityToLieHom ε) = (𝔥.comap (matrixIdentityToLieHom ε)).map (matrixIdentityToLieHom ε) := by
    ext A
    exact ⟨fun ⟨a, B, _, b⟩ => ⟨B, by subst b; exact a, b⟩, fun ⟨B, a, b⟩ => ⟨by subst b; exact a, B, trivial, b⟩⟩
  rw [sInf_pair, iInf_pair, j, submoduleIdentity_3, submoduleIdentity_3, t] at i
  obtain ⟨Y', a, b⟩ := i.ge ⟨h, Y, trivial, rfl⟩
  rwa [← injectiveMatrixIdentity (eeImpl ε) k b]
theorem matrixIdentityBound_6 (logLeMul : ModelSequenceOfBlowupsCondition) (k : idealMvPowerSeries_2 g → κ) {τ : Pt g} {𝔩 : Lie g} (h : valuationPrimes 𝔩 τ) :
    valuationPrimes (𝔩.map (matrixIdentityToLieHom ε)) (matrixIdentity_10 ε ℂ τ) ∧ (𝔩 ≤ subDep τ → 𝔩.map (matrixIdentityToLieHom ε) ≤ subDep (matrixIdentity_10 ε ℂ τ)) := by
  obtain ⟨p1, p2⟩ := matrixIdentityIdentity_4 ε h.1.1
  refine ⟨⟨⟨p1, ?_, ?_⟩, fun lieInProof_138 b => LieSubalgebra.map_le_iff_le_comap.2 (h.2 _ fun Y y => yMemSubmodule_19 ε logLeMul k _ (b ⟨?_, ?_⟩))⟩,
    fun a => LieSubalgebra.map_le_iff_le_comap.2 (a.trans (((logLeMul g).2.2.2.2 τ h.1.1).2 _ (yMemSubmodule_19 ε logLeMul k _ ?_)))⟩
  · rintro _ ⟨A, a, rfl⟩
    change (matrixIdentity_10 (eeImpl ε) ℚ A)ᵀ * _ + _ * matrixIdentity_10 (eeImpl ε) ℚ A = 0
    rw [matrixIdentityIdentity_11, ← matrixIdentityIdentity_10 ε, ← map_mul, ← map_mul, ← map_add, h.1.2.1 A a, map_zero]
  · rintro _ ⟨A, a, rfl⟩
    change _ * toR (matrixIdentity_10 (eeImpl ε) ℚ A) - toR (matrixIdentity_10 (eeImpl ε) ℚ A) * _ ∈ _
    rw [submoduleIdentity_3, toREqMatrixIdentity, p2, ← map_mul, ← map_mul, ← map_sub]
    exact ⟨_, h.1.2.2 A a, rfl⟩
  · rw [submoduleIdentity_3]; exact ⟨Y, y.1, rfl⟩
  · change ofRealIdentity _ * matrixIdentity_10 (eeImpl ε) ℝ Y + matrixIdentity_10 (eeImpl ε) ℝ Y * ofRealIdentity _ = 0
    rw [p2, ← map_mul, ← map_mul, ← map_add, show ofRealIdentity τ * Y + Y * ofRealIdentity τ = 0 from y.2, map_zero]
  · rw [← p2]; exact ((logLeMul G).2.2.2.2 _ p1).1.2.2

end PureShimura.SymplecticEmbeddings
