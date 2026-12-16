import P.PureShimuraVarieties.HermitianSymmetricDomains.CastMulVecMulVec
import P.PureShimuraVarieties.HermitianSymmetricDomains.ReplicateRowSmulMulVec
import P.PureShimuraVarieties.HermitianSymmetricDomains.ConnectedComponentInSubsetReplace
import P.PureShimuraVarieties.LieLattices.Ext

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.E.TraceCompCommExtIffMulVecTheory
open Matrix Module PureShimura.L PureShimura.Top.U NumberField
variable {F : Type} [Field F] [NumberField F] {n m k : ℕ} {L : LieLattice n} {L' : LieLattice m} {ε : FlipCondition n F}
  {P : Matrix (Fin n) (Fin m) F}

theorem mapMatrixEqMvPolynomial (f : F →+* ℝ) (A : Matrix (Fin m) (Fin k) ℚ) : (mvPolynomialInProof_5 F A).map f = mvPolynomialInProof_5 ℝ A := Matrix.ext fun _ _ => map_ratCast f _
theorem divEqDivIffNeEq (f : F →+* ℝ) (l : SubalgebraMatrixCondition_2 L' L P) : SubalgebraMatrixCondition_2 L' L (P.map f) := fun y => by
  have e : ∀ i, P.map f * matrixInProof_14 L' ℝ (Pi.single i 1) = matrixInProof_14 L ℝ (P.map f *ᵥ Pi.single i 1) * P.map f := fun i => by
    have := congrArg (·.map f) (l (Pi.single i 1))
    simp only [Matrix.map_mul, algebraMapIdentity_2, mapMatrixIdentity] at this
    rwa [show f ∘ Pi.single i 1 = Pi.single i 1 from funext fun a => by by_cases q : a = i <;> simp [Pi.single_apply, q]] at this
  rw [matrixIdentity_13, matrixIdentity_13, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem traceEqSum_2 [IsTotallyReal F] : ∃ ρ : (F →ₐ[ℚ] ℂ) → F →+* ℝ, ∀ x, (Algebra.trace ℚ F x : ℝ) = ∑ τ, ρ τ x :=
  ⟨fun τ => (IsTotallyReal.complexEmbedding_isReal τ.toRingHom).embedding, fun x => Complex.ofReal_injective (by
    simp only [Complex.ofReal_sum, ComplexEmbedding.IsReal.coe_embedding_apply, Complex.ofReal_ratCast]
    exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F) (x := x))⟩
theorem LtImpl.mvPolynomialEqAeval [IsTotallyReal F] (h : LtImpl L ε P) (l : SubalgebraMatrixCondition_2 L' L P) {ι : Matrix (Fin m) (Fin n) ℚ} (e : P * mvPolynomialInProof_5 F ι = ε)
    {y : MatrixMvPolynomialCondition n ℝ} (p : y ∈ pts L) : mvPolynomialInProof_5 ℝ ι *ᵥ y ∈ pts L' := by
  obtain ⟨ρ, hρ⟩ := traceEqSum_2 (F := F)
  have key : ∀ f : F →+* ℝ, P.map f * ad L' ℝ (mvPolynomialInProof_5 ℝ ι *ᵥ y) = ad L ℝ y * P.map f := fun f => by
    have c : ε.map f ∈ TraceCompCommExtIffMulVecTheory.prodGt L ℝ := xMemProdGt fun x => by
      rw [← mapMatrixEqMvPolynomial f, ← Matrix.map_mul, ← Matrix.map_mul, ← mvPolynomialIdentity_24, mvPolynomialIff_2.1 h.cf]
    rw [divEqDivIffNeEq f l, mulVec_mulVec, ← mapMatrixEqMvPolynomial f, ← Matrix.map_mul, e, polynomialEqCastHom c, mvPolynomialIff_2.1 c, Matrix.mul_assoc, ← Matrix.map_mul, h.aevalEqU]
  have finrankEqSubmodule : ∀ (f : F →+* ℝ) (s : ℕ), P.map f * ad L' ℝ (mvPolynomialInProof_5 ℝ ι *ᵥ y) ^ s = ad L ℝ y ^ s * P.map f := fun f s => by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, key, pow_succ, Matrix.mul_assoc]
  have kl : isKillingDistinct L' ℝ = ∑ τ, (P.map (ρ τ))ᵀ * isKillingDistinct L ℝ * P.map (ρ τ) := Matrix.ext fun i j => by
    have := h.algebraMapMemV l (Pi.single i 1) (Pi.single j 1)
    rw [singleIdentity_27, singleIdentity_27, mulVec_single_one, mulVec_single_one, mulVec_single_one, single_one_dotProduct] at this
    rw [Matrix.sum_apply, show isKillingDistinct L' ℝ i j = ((isKillingDistinct L' ℚ).col j i : ℚ) from (Rat.cast_intCast _).symm, this, hρ]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Matrix.mul_assoc]
    simp [mul_apply, mulVec, dotProduct, isKillingDistinct]
  have d : (isKillingDistinct L' ℝ).det ≠ 0 := fun z => h.det l p ((Int.cast_det (isKillingDistinct L' ℤ)).symm.trans
    (Int.cast_eq_zero.2 (Int.cast_eq_zero.1 ((Int.cast_det (R := ℝ) (isKillingDistinct L' ℤ)).trans z))))
  have mulIdentity_23 : ∀ u, (∀ τ, P.map (ρ τ) *ᵥ u = 0) → u = 0 := fun u z => eq_zero_of_mulVec_eq_zero d (by
    rw [kl, sum_mulVec]
    exact Finset.sum_eq_zero fun τ _ => by rw [← mulVec_mulVec, z, mulVec_zero])
  refine ⟨ext_iff_mulVec.2 fun v => sub_eq_zero.1 (mulIdentity_23 _ fun τ => ?_), ?_⟩
  · rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, finrankEqSubmodule, p.1, Matrix.mul_neg, key, Matrix.neg_mul, sub_self]
  have q : -(isKillingDistinct L' ℝ * (1 + (2 : ℝ) • ad L' ℝ (mvPolynomialInProof_5 ℝ ι *ᵥ y) ^ 2)) =
      ∑ τ, (P.map (ρ τ))ᴴ * -(isKillingDistinct L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2)) * P.map (ρ τ) := by
    rw [kl, Matrix.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_add (P.map _),
      Matrix.mul_smul, finrankEqSubmodule, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]
  rw [q]
  refine posDef_iff_dotProduct_mulVec.2 ⟨(posSemidef_sum _ fun τ _ => p.2.posSemidef.conjTranspose_mul_mul_same _).1, fun u u0 => ?_⟩
  obtain ⟨τ, hτ⟩ := not_forall.1 (mt (mulIdentity_23 u) u0)
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_pos' (fun τ _ => (p.2.posSemidef.conjTranspose_mul_mul_same _).dotProduct_mulVec_nonneg u)
    ⟨τ, Finset.mem_univ _, ?_⟩
  have := p.2.dotProduct_mulVec_pos hτ
  rwa [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
theorem LtImpl.subringIdentity (h : LtImpl L ε P) : ∃ ω : F →+* FlipCondition m ℚ, ∀ f, P * mvPolynomialInProof_5 F (ω f) = f • P := by
  choose ω e using fun f : F => h.mvPolynomialEqMul (f • P)
  simp only [Matrix.mul_smul, h.aevalEqU] at e
  exact ⟨⟨⟨⟨ω, h.injectiveMatrixZMod (by rw [e, one_smul, mvPolynomialEqOne, Matrix.mul_one])⟩, fun a b => h.injectiveMatrixZMod (by
      rw [e, mvPolynomialIdentity_15, ← Matrix.mul_assoc, e, Matrix.smul_mul, e, smul_smul])⟩, h.injectiveMatrixZMod (by rw [e, zero_smul, mvPolynomialEqZero_4, Matrix.mul_zero]),
    fun a b => h.injectiveMatrixZMod (by
      rw [e, show mvPolynomialInProof_5 F (ω a + ω b) = mvPolynomialInProof_5 F (ω a) + mvPolynomialInProof_5 F (ω b) from Matrix.ext fun _ _ => Rat.cast_add _ _, Matrix.mul_add, e, e,
        add_smul])⟩, e⟩
theorem memConnectedComponentInMem_2 {D : Dt} (y0Impl : D.y₀ ≠ 0) (c : ∀ a ∈ prodGt D.L ℚ, a ≠ 0 → ∃ b, a * b = 1) : W.IsStarProjectionCondition D := ⟨y0Impl, fun U s => by
  obtain ⟨N, v, p⟩ := existsCastEqZeroSubmoduleMembership (U := U) ⟨mem_connectedComponentIn D.mem, fun x _ => s x, fun x a => toRMemSubmodule.2 fun φ => by
    rw [matrixIdentityMapNegEq]; exact s _ x a⟩
  obtain ⟨inlInr_2, q⟩ := AdelicGaloisAction.matrixIff_13.1 p
  have m : AdelicGaloisAction.isAlgebraicIff v ∈ prodGt D.L ℚ := mvPolynomialIff_2.2 fun z => ext_iff_mulVec.2 fun a => sub_eq_zero.1 (AdelicGaloisAction.matrixLeBot p ⟨?_, ?_⟩)
  rotate_left
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (q _).1 (s z _ (q a).1)
  · have : (AdelicGaloisAction.isAlgebraicIff v * ad D.L ℚ z) *ᵥ a - (ad D.L ℚ z * AdelicGaloisAction.isAlgebraicIff v) *ᵥ a = ad D.L ℚ z *ᵥ ((N : ℚ) • (1 : FlipCondition D.n ℚ) - AdelicGaloisAction.isAlgebraicIff v) *ᵥ a -
        ((N : ℚ) • (1 : FlipCondition D.n ℚ) - AdelicGaloisAction.isAlgebraicIff v) *ᵥ ad D.L ℚ z *ᵥ a := by
      simp only [sub_mulVec, mulVec_sub, smul_mulVec, mulVec_smul, one_mulVec, ← mulVec_mulVec]
      abel
    rw [this]
    refine sub_mem (AdelicGaloisAction.matrixIff_16.2 fun x b => ?_) (q _).2
    rw [AdelicGaloisAction.lamNeZero_2, vecMulTransposeDotProductMulVecEq]
    exact neg_eq_zero.2 (AdelicGaloisAction.matrixIff_16.1 (q a).2 _ (s z x b))
  by_cases z : AdelicGaloisAction.isAlgebraicIff v = 0
  · refine .inl (le_bot_iff.1 fun x a => AdelicGaloisAction.matrixLeBot p ⟨a, ?_⟩)
    have := (q x).2
    rw [z, sub_zero, smul_mulVec, one_mulVec] at this
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 inlInr_2.ne')).1 this
  · obtain ⟨b, e⟩ := c _ m z
    exact .inr (top_le_iff.1 fun x _ => by rw [← one_mulVec x, ← e, ← mulVec_mulVec]; exact (q _).1)⟩

theorem rangeEqIdeal [IsTotallyReal F] {D₀ : Dt} (s : W.IsStarProjectionCondition D₀) (j : FlipCondition D₀.n ℚ → F) (j1Impl : j 1 = 1)
    (aevalIdentity_62 : ∀ a ∈ W.TrdegOverCondition_2 D₀, ∀ b ∈ W.TrdegOverCondition_2 D₀, j (a + b) = j a + j b ∧ j (a * b) = j a * j b) :
    ∃ (D : Dt) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (X : ℕ) (ω : F →+* FlipCondition D.n ℚ), W.IsStarProjectionCondition D ∧ D.n ≤ D₀.n * finrank ℚ F ∧
      W.PrimeMatrixCondition D₀ D ι 1 X ∧ X ≤ ((discr F).natAbs * (isKillingDistinct D₀.L ℤ).det.natAbs) ^ D.n ∧ Set.range ω = W.TrdegOverCondition_2 D ∧
      (∀ a ∈ W.TrdegOverCondition_2 D₀, ι * a = ω (j a) * ι) ∧
      Set.range zeroLocusGt = (Submodule.span ℤ {v | ∃ (b : 𝓞 F) (x : MatrixMvPolynomialCondition D₀.n ℤ), v = ω b *ᵥ ι *ᵥ zeroLocusGt x} : Set (MatrixMvPolynomialCondition D.n ℚ)) := by
  obtain ⟨ε, c, id, ε0, e1, e2⟩ := traceLeCard s j j1Impl fun a u b v => aevalIdentity_62 a (mvPolynomialIff_2.1 u) b (mvPolynomialIff_2.1 v)
  obtain ⟨m, P, hm, h⟩ := weierstrassPIdentity c id
  obtain ⟨L', l⟩ := h.lieSub
  obtain ⟨ω, hω⟩ := h.subringIdentity
  obtain ⟨ι, hι⟩ := h.mvPolynomialEqElimSubmodule (k := D₀.n) 1
  rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one] at hι
  have pt := fun y (p : y ∈ pts D₀.L) => h.mvPolynomialEqAeval l hι p
  have gen : ∀ f x, P *ᵥ subIffIdeal F (ω f *ᵥ isAlgebraicIff ι *ᵥ x) = ε *ᵥ (f • subIffIdeal F x) := fun f x => by
    rw [← mvPolynomialIdentity_22, ← mvPolynomialIdentity_22, mulVec_mulVec, hω, mulVec_mulVec, Matrix.smul_mul, hι, smul_mulVec, mulVec_smul]
  have supportEqUpdate : ∀ x w, P *ᵥ subIffIdeal F x = ε *ᵥ w → x = ∑ i, ω (w i) *ᵥ isAlgebraicIff ι *ᵥ Pi.single i 1 := fun x w q => h.xEqY_12 (by
    rw [show subIffIdeal F (∑ i, ω (w i) *ᵥ isAlgebraicIff ι *ᵥ Pi.single i 1) = ∑ i, subIffIdeal F (ω (w i) *ᵥ isAlgebraicIff ι *ᵥ Pi.single i 1) from
      funext fun a => by simp only [subIffIdeal, Finset.sum_apply, Rat.cast_sum], mulVec_sum, q, congrArg ε.mulVec (pi_eq_sum_univ' w),
      mulVec_sum]
    simp only [gen, singleIdentity_27])
  have dq := fun x => supportEqUpdate x (P *ᵥ subIffIdeal F x) (by rw [mulVec_mulVec, h.aevalEqU])
  have addLtR : ∀ x, P * mvPolynomialInProof_5 F (ad L' ℚ (isAlgebraicIff ι *ᵥ x)) = mvPolynomialInProof_5 F (ad D₀.L ℚ x) * P := fun x => by
    rw [← mvPolynomialIdentity_24, l, ← mvPolynomialIdentity_22, mulVec_mulVec, hι, h.mulIdentity_295, mvPolynomialIdentity_24]
  have varLocalHeight : ∀ x, isAlgebraicIff ι * ad D₀.L ℚ x = ad L' ℚ (isAlgebraicIff ι *ᵥ x) * isAlgebraicIff ι := fun x => h.injectiveMatrixZMod (by
    rw [mvPolynomialIdentity_15, mvPolynomialIdentity_15, ← Matrix.mul_assoc, ← Matrix.mul_assoc, addLtR, Matrix.mul_assoc _ P, hι, ← mvPolynomialIdentity_24, mvPolynomialIff_2.1 c])
  have ker := (s.2 (LinearMap.ker (isAlgebraicIff ι).mulVecLin) fun x y (e : isAlgebraicIff ι *ᵥ y = 0) => show isAlgebraicIff ι *ᵥ _ = 0 by
    rw [mulVec_mulVec, varLocalHeight, ← mulVec_mulVec, e, mulVec_zero]).resolve_right fun t => ε0 (by
      rw [← hι, ext_iff_mulVec.2 fun v => (show isAlgebraicIff ι *ᵥ v = 0 from t.ge (Submodule.mem_top (x := v))).trans (zero_mulVec v).symm,
        mvPolynomialEqZero_4, Matrix.mul_zero])
  have optionEquivLeftEqPolynomial : ∀ f, ω f ∈ prodGt L' ℚ := fun f => mvPolynomialIff_2.2 fun z => h.injectiveMatrixZMod (by
    rw [mvPolynomialIdentity_15, mvPolynomialIdentity_15, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hω, ← mvPolynomialIdentity_24, Matrix.smul_mul, l, Matrix.mul_assoc, hω, Matrix.mul_smul])
  have cenImpl : ∀ ψ ∈ prodGt L' ℚ, ∃ f, ω f = ψ := fun ψ a => by
    have b : P * mvPolynomialInProof_5 F (ψ * isAlgebraicIff ι) ∈ prodGt D₀.L F := xMemProdGt fun x => by
      rw [Matrix.mul_assoc, ← mvPolynomialIdentity_15, Matrix.mul_assoc, varLocalHeight, ← Matrix.mul_assoc ψ, mvPolynomialIff_2.1 a, Matrix.mul_assoc, mvPolynomialIdentity_15,
        ← Matrix.mul_assoc, addLtR, Matrix.mul_assoc]
    obtain ⟨t, q⟩ := e2 _ b
    rw [mulIdentity_40 D₀.mem b c, ← Matrix.mul_assoc, h.aevalEqU, ← hι, ← Matrix.smul_mul, ← hω, Matrix.mul_assoc, ← mvPolynomialIdentity_15] at q
    refine ⟨t, ext_iff_mulVec.2 fun x => ?_⟩
    rw [dq x, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec _ ψ, mulIdentity_40 (pt _ D₀.mem) (optionEquivLeftEqPolynomial t) (optionEquivLeftEqPolynomial _), mulIdentity_40 (pt _ D₀.mem) a (optionEquivLeftEqPolynomial _), ← mulVec_mulVec,
      ← mulVec_mulVec, mulVec_mulVec _ ψ, h.injectiveMatrixZMod q, ← mulVec_mulVec]
  refine ⟨⟨m, L', _, pt _ D₀.mem⟩, isAlgebraicIff ι, (isKillingDistinct L' ℤ).det.natAbs, ω, memConnectedComponentInMem_2 (fun z => s.1 ?_) fun a u z => ?_, hm,
    ⟨⟨1, one_pos, le_rfl, fun i k => (Rat.den_intCast _).dvd⟩, ?_, varLocalHeight, fun y a => hyConnectedComponentInMem pt a, (Int.abs_eq_natAbs _).le,
      fun x _ => ?_⟩, h.bound l D₀.mem, Set.ext fun ψ => ⟨?_, fun a => cenImpl ψ (mvPolynomialIff_2.2 a)⟩, fun a u => h.injectiveMatrixZMod ?_,
    Set.Subset.antisymm ?_ ?_⟩
  · have : D₀.y₀ ∈ submoduleInProof_2 ((⊥ : CoeffConstantZeroCondition m).comap (isAlgebraicIff ι).mulVecLin) := submoduleIffMatrix.2 ((show matrixInProof_4 (isAlgebraicIff ι) *ᵥ D₀.y₀ = 0 from z) ▸ zero_mem _)
    rw [Submodule.comap_bot, ker] at this
    exact (submoduleIff (W := ⊥)).2 (fun x a => by rw [(Submodule.mem_bot ℚ).1 a]; exact funext fun _ => Rat.cast_zero) this
  · obtain ⟨f, rfl⟩ := cenImpl a u
    exact ⟨ω f⁻¹, by rw [← map_mul, mul_inv_cancel₀ fun q => z (by rw [q, map_zero]), map_one]⟩
  · exact (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 ker)).trans (finrank_fin_fun ℚ)
  · rw [dq x]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, _, mvPolynomialIff_2.1 (optionEquivLeftEqPolynomial _), rfl⟩
  · rintro ⟨f, rfl⟩
    exact mvPolynomialIff_2.1 (optionEquivLeftEqPolynomial f)
  · rw [mvPolynomialIdentity_15, mvPolynomialIdentity_15, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hω, Matrix.smul_mul, hι, ← e1 a (mvPolynomialIff_2.2 u),
      mulIdentity_40 D₀.mem c (mvPolynomialMemProdGt (mvPolynomialIff_2.2 u))]
  · rintro _ ⟨x, rfl⟩
    obtain ⟨P₀, q⟩ := h.int
    rw [supportEqUpdate (zeroLocusGt x) (elimSubmodule F ∘ (P₀ *ᵥ fun i => x i)) (by
      rw [mapMatrixIdentity, mulVec_mulVec, ← q]
      exact congrArg _ (funext fun i => (Rat.cast_intCast _).trans (map_intCast (elimSubmodule F) _).symm))]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, Pi.single i 1, by rw [singleIdentity_25]; rfl⟩
  · refine (Submodule.span_le (p := LinearMap.range ((Int.castAddHom ℚ).compLeft (Fin m)).toIntLinearMap)).2 ?_
    rintro _ ⟨b, x, rfl⟩
    obtain ⟨x', q⟩ := h.gEqInl fun i => b * (x i : 𝓞 F)
    refine ⟨x', h.xEqY_12 (q.trans (Eq.trans (congrArg _ (funext fun i => ?_)) (gen b (zeroLocusGt x)).symm))⟩
    simp [subIffIdeal, zeroLocusGt]

theorem cardGtPts : IsAlgClosedCondition_2 := fun D₀ s f => ⟨((isKillingDistinct D₀.L ℤ).det.natAbs + 1) * (D₀.n * f), fun F _ _ j hf j1Impl aevalIdentity_62 => by
  obtain ⟨D, ι, X, ω, a, b, c, d, e⟩ := rangeEqIdeal s j j1Impl aevalIdentity_62
  have b' : D.n ≤ D₀.n * f := b.trans (Nat.mul_le_mul_left _ (by convert hf))
  refine ⟨D, ι, X, ω, a, b'.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)), c, d.trans ?_, e⟩
  rw [pow_mul, pow_succ']
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_add_right _ 2) (Nat.lt_pow_self (by omega)).le) _).trans
    (Nat.pow_le_pow_right (by positivity) b')⟩

end PureShimura.E.TraceCompCommExtIffMulVecTheory
