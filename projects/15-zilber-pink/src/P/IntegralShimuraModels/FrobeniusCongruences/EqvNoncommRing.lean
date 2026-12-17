import P.IntegralShimuraModels.AutomorphicGradedModel.SubMembershipArithmeticAction
import P.PureShimuraVarieties.GaloisActionOnPoints.RelativeInequalityAt
import P.IntegralShimuraModels.HeckeFrobenius.IsAlgebraic
import P.SiegelThetaBounds.ThetaNullValues.MemNonunitsIffOrValuationSubring

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.HeckeFrobenius.Q
open Matrix PureShimura.L PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof
open PureShimura.AdelicGaloisAction.ShimuraDatumOperations (mulIdentity_7 injectiveInProof_5)
open PureShimura.AdelicGaloisAction (PrimrecConstCondition isAlgebraicIff mapMatrixIdentity_8 expSym_3 isSymmInProof expSym_2 expSym_5 expSym_4 linExpSym matrixEqZero_4 subMembershipLePow)
open PureShimura.matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv subalgebraMvPolynomial DimFinrankCondition ContainsSpecialLinearImpl idealEqFinrank algebraicIndependentEqZero mvPolynomialInProof_3 ActValidCondition MvPolynomialIsHomogeneousCondition_4 submoduleAddSubmonoid)
variable {D : Dt} {p d M N j n : ℕ} {v : valuationSubringInProof p} {V : ValuationSubring ℂ}

section
variable {P Q : ℕ → ValuationSubring ℂ → Prop} {R R' : ∀ p, valuationSubringInProof p → Prop}
theorem impOnePos (h : PrimeValuationSubringCondition P) (k : ∀ p V, p.Prime → V.valuation p < 1 → P p V → Q p V) : PrimeValuationSubringCondition Q :=
  h.imp fun _ a => ⟨a.1, fun p b c V d => k p V b d (a.2 p b c V d)⟩
theorem impPrimeGt (h : PrimeValuationSubringCondition P) : expAevalIdentity fun p v => P p v.V := impOnePos h fun _ _ _ _ a _ => a
theorem impMulPos (h : expAevalIdentity R) (k : ∀ p v, p.Prime → R p v → R' p v) : expAevalIdentity R' := impOnePos h fun p _ a _ b l => k p _ a (b l)
theorem maxGt_2 (h : expAevalIdentity R) (k : expAevalIdentity R') : expAevalIdentity fun p v => R p v ∧ R' p v := let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l t => ⟨b p i (mt (·.mul_right N) j) V l t, d p i (mt (·.mul_left M) j) V l t⟩⟩
theorem ofFiniteProdPosGt {ι : Type} [Finite ι] {R : ι → ∀ p, valuationSubringInProof p → Prop} (h : ∀ i, expAevalIdentity (R i)) : expAevalIdentity fun p v => ∀ i, R i p v := by
  haveI := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l t i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l t⟩
theorem coprimeGt (h : 0 < N) : expAevalIdentity fun p _ => N.Coprime p := ⟨N, h, fun _ a b _ _ _ => ((Nat.Prime.coprime_iff_not_dvd a).2 b).symm⟩
theorem valuationEqOne_51 (hp : p.Prime) (h : N.Coprime p) : v.V.valuation N = 1 :=
  SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.valuationEqOne_16 v.V v.lt hp ((Nat.Prime.coprime_iff_not_dvd hp).1 h.symm)
theorem isFractionRingIsAlgebraicIffMem_2 {c : ℂ} (h : IsAlgebraic ℚ c) : expAevalIdentity fun _ v => c ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine impMulPos (coprimeGt (Int.natAbs_pos.2 d0)) fun p v a b => ?_
  have := (v.V.valuation_le_one_iff _).2 (SiegelModularVarieties.hPowIdentity_8.isIntegralGtPow v.V (i.smul d.sign))
  rwa [smul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, map_mul, Int.cast_natCast, valuationEqOne_51 a b, one_mul,
    v.V.valuation_le_one_iff] at this
theorem primeImp (h : expAevalIdentity R) : FiniteDimensionalValuationSubring R := ⟨⊥, inferInstance, impMulPos h fun _ _ _ a _ => a⟩
theorem impValuationSubring (h : FiniteDimensionalValuationSubring R) (k : ∀ p v, p.Prime → R p v → R' p v) : FiniteDimensionalValuationSubring R' :=
  h.imp fun _ a => ⟨a.1, impMulPos a.2 fun p v b c s => k p v b (c s)⟩
theorem maxGt (h : FiniteDimensionalValuationSubring R) (k : FiniteDimensionalValuationSubring R') : FiniteDimensionalValuationSubring fun p v => R p v ∧ R' p v := by
  obtain ⟨K, _, a⟩ := h
  obtain ⟨L, _, b⟩ := k
  exact ⟨K ⊔ L, inferInstance, impMulPos (maxGt_2 a b) fun p v _ c s =>
    ⟨c.1 fun x t => s x (le_sup_left (b := L) t), c.2 fun x t => s x (le_sup_right (a := K) t)⟩⟩
theorem onePosMatrixGt (K : dualNumber) [f : FiniteDimensional ℚ K] : FiniteDimensionalValuationSubring fun p v => InjInjectivePadicValNatData K v.V p := ⟨K, f, 1, one_pos, fun _ _ _ _ _ _ s => s⟩
end

section
variable {l : ℕ} {α β γ : FlipCondition n ℚ} {A B : FlipCondition n ℤ}
def submoduleInProof_12 (l : ℕ) (α : FlipCondition n ℚ) : Prop := ∃ (k : ℕ) (A : FlipCondition n ℤ), isAlgebraicIff A = (l : ℚ) ^ k • α
theorem submoduleInProof_389 (A : FlipCondition n ℤ) : submoduleInProof_12 l (isAlgebraicIff A) := ⟨0, A, by simp⟩
theorem submoduleInProof_396 {α : FlipCondition D.n ℚ} (h : DenEqvCondition D D (l ^ j) α) : submoduleInProof_12 l α := ⟨j, by simpa using existsMulIdentityExistsImp h⟩
theorem eqvInProof_2 : Eqv l M α α := ⟨0, 0, by simp⟩
theorem eqvInProof (h : Eqv l M α β) : Eqv l M β α := let ⟨k, A, e⟩ := h
  ⟨k, -A, by rw [← neg_sub, smul_neg, e, ← smul_neg]; exact congrArg _ (Matrix.map_neg _ Int.cast_neg A).symm⟩
theorem eqvE (h : Eqv l M α β) (h' : Eqv l M β γ) : Eqv l M α γ := let ⟨k, A, e⟩ := h; let ⟨k', B, e'⟩ := h'
  ⟨k + k', (l : ℤ) ^ k' • A + (l : ℤ) ^ k • B, Matrix.ext fun i j => by
    have a := congrFun₂ e i j
    have b := congrFun₂ e' i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, map_apply, smul_eq_mul] at a b ⊢
    push_cast
    linear_combination l ^ k' * a + l ^ k * b⟩
theorem eqvInProof_34 {δ δ' : FlipCondition n ℚ} (a : submoduleInProof_12 l δ) (b : submoduleInProof_12 l δ') (h : Eqv l M α β) : Eqv l M (δ * α * δ') (δ * β * δ') :=
  let ⟨k, A, e⟩ := h; let ⟨i, B, f⟩ := a; let ⟨i', B', f'⟩ := b
  ⟨i + k + i', B * A * B', by
    change _ = (M : ℚ) • isAlgebraicIff _
    rw [mulIdentity_7, mulIdentity_7, ← smul_mul_assoc, ← mul_smul_comm, show (M : ℚ) • isAlgebraicIff A = _ from e.symm, f, f', smul_mul_smul_comm,
      smul_mul_smul_comm, pow_add, pow_add, mul_sub, sub_mul]⟩
theorem matrixEqOne_5 : isAlgebraicIff (1 : FlipCondition n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem eqvInProof_18 {δ : FlipCondition n ℚ} (a : submoduleInProof_12 l δ) (h : Eqv l M α β) : Eqv l M (δ * α) (δ * β) := by
  simpa only [matrixEqOne_5, mul_one] using eqvInProof_34 a (submoduleInProof_389 1) h
theorem eqvInProof_29 {δ : FlipCondition n ℚ} (a : submoduleInProof_12 l δ) (h : Eqv l M α β) : Eqv l M (α * δ) (β * δ) := by
  simpa only [matrixEqOne_5, one_mul] using eqvInProof_34 (submoduleInProof_389 1) a h
theorem eqvInProof_21 (c : M ∣ N) (h : Eqv l N α β) : Eqv l M α β := let ⟨k, A, e⟩ := h; let ⟨c, f⟩ := c
  ⟨k, (c : ℤ) • A, e.trans (Matrix.ext fun i j => by
    simp only [f, SubgroupZModCondition.isAlgebraicIff, map_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc])⟩
theorem expSymIffAdd (h : expSym M A B) : ∃ W, isAlgebraicIff A - isAlgebraicIff B = (M : ℚ) • isAlgebraicIff W := by
  choose w e using h
  exact ⟨of w, Matrix.ext fun i j => by simpa using congrArg (Int.cast : ℤ → ℚ) (e i j)⟩
theorem eqvInProof_9 (h : expSym M A B) : Eqv l M (isAlgebraicIff A) (isAlgebraicIff B) := let ⟨W, e⟩ := expSymIffAdd h; ⟨0, W, by rw [pow_zero, one_smul]; exact e⟩
theorem expSym_13 (c : M.Coprime l) (h : Eqv l M (isAlgebraicIff A) (isAlgebraicIff B)) : expSym M A B := fun i j => let ⟨k, W, e⟩ := h
  (Nat.isCoprime_iff_coprime.2 (c.pow_right k)).dvd_of_dvd_mul_left ⟨W i j, Int.cast_injective (α := ℚ) (by simpa using congrFun₂ e i j)⟩
end

def subringInProof_11 (V : ValuationSubring ℂ) (n : ℕ) : Subring (FlipCondition n ℂ) := V.subtype.mapMatrix.range
theorem subringIff_9 {A : FlipCondition n ℂ} : A ∈ subringInProof_11 V n ↔ ∀ i j, A i j ∈ V :=
  ⟨fun ⟨B, e⟩ i j => e ▸ (B i j).2, fun h => ⟨of fun i j => ⟨_, h i j⟩, rfl⟩⟩
theorem subringMembership_33 (A : FlipCondition n ℤ) : idealEqFinrank (isAlgebraicIff A) ∈ subringInProof_11 V n := subringIff_9.2 fun i j => by simp
theorem castEqMatrix (A B : FlipCondition n ℚ) : idealEqFinrank (A * B) = idealEqFinrank A * idealEqFinrank B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem subIdentity_18 (A B : FlipCondition n ℚ) : idealEqFinrank (A - B) = idealEqFinrank A - idealEqFinrank B := map_sub (Rat.castHom ℂ).mapMatrix A B
theorem singleIdentity_4 : idealEqFinrank (1 : FlipCondition n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem matrixSubIdentityEq (c : ℕ) (A : FlipCondition n ℚ) : idealEqFinrank ((c : ℚ) • A) = (c : ℂ) • idealEqFinrank A := Matrix.ext fun i j => by simp
theorem subringMembership_101 {α : FlipCondition D.n ℚ} (hp : p.Prime) (c : d.Coprime p) (h : DenEqvCondition D D d α) : idealEqFinrank α ∈ subringInProof_11 v.V D.n := subringIff_9.2 fun i j => by
  obtain ⟨A, e⟩ := existsMulIdentityExistsImp h
  have := (v.V.valuation_le_one_iff _).2 (subringIff_9.1 (subringMembership_33 A) i j)
  rwa [e, matrixSubIdentityEq, Matrix.smul_apply, smul_eq_mul, map_mul, valuationEqOne_51 hp c, one_mul, v.V.valuation_le_one_iff] at this
def TrdegOverCondition (v : valuationSubringInProof p) (j : ℕ) (A : FlipCondition n ℂ) : Prop := ∃ W ∈ subringInProof_11 v.V n, A = (p : ℂ) ^ j • W
section
variable {A B : FlipCondition n ℂ}
theorem TrdegOverCondition.add (h : TrdegOverCondition v j A) (k : TrdegOverCondition v j B) : TrdegOverCondition v j (A + B) :=
  let ⟨_, a, e⟩ := h; let ⟨_, b, f⟩ := k; ⟨_, add_mem a b, by rw [e, f, smul_add]⟩
theorem TrdegOverCondition.submatrixIdentity (h : TrdegOverCondition v j A) (k : B ∈ subringInProof_11 v.V n) : TrdegOverCondition v j (B * A) := let ⟨_, a, e⟩ := h; ⟨_, mul_mem k a, by rw [e, mul_smul_comm]⟩
theorem TrdegOverCondition.r (h : TrdegOverCondition v j A) (k : B ∈ subringInProof_11 v.V n) : TrdegOverCondition v j (A * B) := let ⟨_, a, e⟩ := h; ⟨_, mul_mem a k, by rw [e, smul_mul_assoc]⟩
theorem TrdegOverCondition.existsCharZeroIsAlgClosed (h : TrdegOverCondition v j A) : TrdegOverCondition v j (-A) := by simpa using h.submatrixIdentity (neg_mem (one_mem _))
theorem TrdegOverCondition.subringLinearMap (h : TrdegOverCondition v j A) (e : B = A) : TrdegOverCondition v j B := e ▸ h
theorem zeroMemExpSym : TrdegOverCondition v j (0 : FlipCondition n ℂ) := ⟨0, zero_mem _, by simp⟩
theorem subringMembershipSubIdentity {A B : FlipCondition n ℤ} (h : expSym (p ^ j) A B) : TrdegOverCondition v j (idealEqFinrank (isAlgebraicIff A) - idealEqFinrank (isAlgebraicIff B)) := let ⟨W, e⟩ := expSymIffAdd h
  ⟨_, subringMembership_33 W, by rw [← subIdentity_18, e, matrixSubIdentityEq, Nat.cast_pow]⟩
end
def intermediateFieldInProof_12 (D : Dt) (x : MatrixMvPolynomialCondition D.n ℂ) : Prop := ∀ y ∈ D.X, D.ofRealIdentity_2 y *ᵥ x = 0
structure diagonalFMembership (D : Dt) (E : FlipCondition D.n ℂ) : Prop where
  kl : ∀ x, intermediateFieldInProof_12 D x ↔ E *ᵥ x = x
  sq : E * E = E
  hk : ∀ d α, DenEqvCondition D D d α → idealEqFinrank α * E = E * idealEqFinrank α
def elimInProof_6 (v : valuationSubringInProof p) (E : FlipCondition D.n ℂ) : Prop := E ∈ subringInProof_11 v.V D.n ∧ ∀ (C : D.BaseBaseIsAlgebraicYData) σ y y' u j N, C.SrcTgtCoreConditionToRData σ y y' u → 0 < N → p ^ j ∣ N →
  TrdegOverCondition v j (idealEqFinrank (isAlgebraicIff (u N)) * E - E * idealEqFinrank (isAlgebraicIff (u N)))
theorem mapMatrixInProof {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {g : FlipCondition D.n R} (h : MvPolynomialIsHomogeneousCondition D.L g) : MvPolynomialIsHomogeneousCondition D.L (g.map f) :=
  LinearMap.congr_fun ((Pi.basisFun S _).ext (f₁ := LinearMap.mulLeft S (g.map f) ∘ₗ matrixInProof_14 D.L S)
    (f₂ := LinearMap.mulRight S (g.map f) ∘ₗ matrixInProof_14 D.L S ∘ₗ (g.map f).mulVecLin) fun i => by
      have := congrArg (·.map f) (h (Pi.single i 1))
      have e : f ∘ Pi.single i 1 = Pi.single i 1 := funext fun s => by simp [Pi.single_apply, apply_ite f]
      have e' : f ∘ (g *ᵥ Pi.single i 1) = g.map f *ᵥ Pi.single i 1 := funext fun s => by simp
      simp only [Matrix.map_mul, mapMatrixIdentity_8, e, e'] at this
      rw [Pi.basisFun_apply]; exact this)
theorem isTranscendenceBasisEqTrdeg {ι : Type} [Finite ι] (x : ι → ℂ) (al : ∀ s, IsAlgebraic ℚ (x s)) : ∃ (k : ℕ) (b : Fin k → ℂ) (φ : Fin k → ℂ →ₗ[ℚ] ℚ),
    (∀ i, IsAlgebraic ℚ (b i)) ∧ ∀ s, x s = ∑ i, b i * φ i (x s) := by
  obtain ⟨W, f, m, l⟩ : ∃ W : Submodule ℚ ℂ, FiniteDimensional ℚ W ∧ (∀ s, x s ∈ W) ∧ ∀ y ∈ W, IsIntegral ℚ y :=
    ⟨.span ℚ (Set.range x), .span_of_finite ℚ (Set.finite_range _), fun s => Submodule.subset_span ⟨s, rfl⟩, fun y h => by
      induction h using Submodule.span_induction with
      | mem _ h => obtain ⟨s, rfl⟩ := h; exact (al s).isIntegral
      | zero => exact isIntegral_zero
      | add _ _ _ _ a b => exact a.add b
      | smul c _ _ a => exact a.smul c⟩
  have b := Module.finBasis ℚ W
  choose φ hφ using fun i => (b.coord i).exists_extend
  refine ⟨_, fun i => b i, φ, fun i => (l _ (b i).2).isAlgebraic, fun s =>
    (congrArg W.subtype (b.sum_repr ⟨x s, m s⟩)).symm.trans ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Rat.smul_def, mul_comm, show φ i (x s) = b.repr ⟨x s, m s⟩ i from LinearMap.congr_fun (hφ i) ⟨x s, m s⟩]
  rfl
theorem mulEqSubring {e : FlipCondition D.n ℂ} (al : ∀ i j, IsAlgebraic ℚ (e i j)) (singleIdentity : ∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) :
    ∃ (k : ℕ) (a : Fin k → ℂ) (Z : Fin k → FlipCondition D.n ℤ), (∀ i, IsAlgebraic ℚ (a i)) ∧
      (∀ i x, Z i * ad D.L ℤ x = ad D.L ℤ x * Z i) ∧ e = ∑ i, a i • idealEqFinrank (isAlgebraicIff (Z i)) := by
  obtain ⟨k, b, φ, differentiableOnIdentity, hb⟩ := isTranscendenceBasisEqTrdeg (fun i : Fin D.n × Fin D.n => e i.1 i.2) fun i => al i.1 i.2
  choose d Z _ d0 hZImpl _ using fun i => AdelicGaloisAction.existsElimInl_2 (e.map (φ i)) (e.map (φ i))
  refine ⟨k, fun i => b i / d i, Z, fun i => mem_algebraicClosure_iff.1 (div_mem (mem_algebraicClosure_iff.2 (differentiableOnIdentity i)) (natCast_mem _ _)),
    fun i x => injectiveInProof_5 ?_, Matrix.ext fun s t => (hb (s, t)).trans ?_⟩
  · have c := singleIdentity fun i => x i
    rw [show ad D.L ℂ (fun i => x i) = (ad D.L ℤ x).map Int.cast from (mapMatrixIdentity_8 D.L (Int.castRingHom ℂ) x).symm] at c
    generalize ad D.L ℤ x = A at c ⊢
    rw [mulIdentity_7, mulIdentity_7, hZImpl, smul_mul_assoc, mul_smul_comm]
    refine congrArg (_ • ·) (Matrix.ext fun s t => ?_)
    have u : ∀ (z : ℤ) y, φ i (z * y) = z * φ i y := fun z y => by rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
    have := congrArg (φ i) (congrFun₂ c s t)
    simp only [Matrix.mul_apply, map_apply, map_sum, mul_comm (e s _), u] at this
    simpa only [Matrix.mul_apply, map_apply, mul_comm (φ i (e s _))] using this
  · rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hZImpl, matrixSubIdentityEq, smul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (d0 i).ne')]
    rfl
theorem continuousLinearMapProj (epImpl : GaloisActionOnPoints.IsAlgebraicSubringCondition_2) (e2 : GaloisActionOnPoints.OfRealCondition) (tendstoGtAtTop_2 : AdelicGaloisAction.ExpSymSubgroupCondition) (D : Dt) : ∃ E, diagonalFMembership D E ∧ expAevalIdentity fun _ v => elimInProof_6 v E := by
  obtain ⟨e, subIdentity_4, al, cm, -⟩ := epImpl D
  obtain ⟨sq, singleIdentity, -⟩ := e2 D e subIdentity_4
  let r := Complex.ofRealHom.mapMatrix (m := Fin D.n)
  have polynomialEqMvPolynomial : ∀ y, r e *ᵥ comapIdentity y = comapIdentity (e *ᵥ y) := fun y => funext fun i => (Complex.ofRealHom.map_mulVec e y i).symm
  replace singleIdentity : ∀ x, r e * ad D.L ℂ x = ad D.L ℂ (r e *ᵥ x) ∧ ad D.L ℂ x * r e = ad D.L ℂ (r e *ᵥ x) := singleIdentity
  obtain ⟨k, a, Z, a1, z1Impl, z2Impl⟩ := mulEqSubring (e := r e) (fun i j => (al i j).algHom (Complex.ofRealAm.restrictScalars ℚ))
    fun x => (singleIdentity x).1.trans (singleIdentity x).2.symm
  refine ⟨1 - r e, ⟨fun x => ?_, by rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, sq, sub_self, sub_zero], fun d α h => ?_⟩,
    impMulPos (ofFiniteProdPosGt fun i => isFractionRingIsAlgebraicIffMem_2 (a1 i)) fun p v _ h => ⟨sub_mem (one_mem _) (by
      rw [z2Impl]; exact sum_mem fun i _ => subringIff_9.2 fun s t => mul_mem (h i) (subringIff_9.1 (subringMembership_33 _) s t)), fun C σ y y' u j N m inlInr_2 c => ?_⟩⟩
  · rw [sub_mulVec, one_mulVec, sub_eq_self]
    refine ⟨fun h => xEqZero_2 D.mem (Matrix.ext_of_mulVec_single fun i => ?_), fun h y t => by
      rw [Dt.ofRealIdentity_2, ← subIdentity_4.1 y t, ← polynomialEqMvPolynomial, ← (singleIdentity _).2, ← mulVec_mulVec, h, mulVec_zero]⟩
    rw [← (singleIdentity x).2, ← mulVec_mulVec, show (Pi.single i 1 : MatrixMvPolynomialCondition D.n ℂ) = comapIdentity (Pi.single i 1) from
      funext fun s => by simp [comapIdentity, Pi.single_apply, apply_ite], polynomialEqMvPolynomial, zero_mulVec]
    refine Submodule.span_induction (p := fun w _ => ad D.L ℂ x *ᵥ comapIdentity w = 0) (fun y t => by rw [mulVecDotProductEq, neg_eq_zero]; exact h y t)
      (by rw [show comapIdentity 0 = 0 from funext fun _ => Complex.ofReal_zero, mulVec_zero]) (fun w w' _ _ a b => by
        rw [show comapIdentity (w + w') = comapIdentity w + comapIdentity w' from funext fun _ => Complex.ofReal_add _ _, mulVec_add, a, b, add_zero]) (fun c w _ a => by
        rw [show comapIdentity (c • w) = (c : ℂ) • comapIdentity w from funext fun _ => Complex.ofReal_mul _ _, mulVec_smul, a, smul_zero]) (subIdentity_4.2 _).1
  · obtain ⟨β, -, -, b⟩ := mulIdentity_101 h
    have := congrArg r (cm (matrixInProof_4 α) ⟨⟨isUnit_det_of_right_inverse ((mulIdentity_4 α β).symm.trans (by rw [b]; exact matrixEqOne)),
      mapMatrixInProof (Rat.castHom ℝ) h.2.1.1⟩, h.2.1.2⟩)
    rw [map_mul, map_mul, show r (matrixInProof_4 α) = idealEqFinrank α from Matrix.ext fun i j => Complex.ofReal_ratCast _] at this
    rw [mul_sub, sub_mul, this, mul_one, one_mul]
  · rw [mul_sub, sub_mul, mul_one, one_mul, sub_sub_sub_cancel_left, z2Impl, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_induction _ (TrdegOverCondition v j) (fun _ _ => TrdegOverCondition.add) zeroMemExpSym fun i _ => ((subringMembershipSubIdentity (expSym_4 c (isSymmInProof
      (tendstoGtAtTop_2 D C σ y y' u m _ (z1Impl i) N inlInr_2)))).submatrixIdentity (B := a i • 1) (subringIff_9.2 fun s t => mul_mem (h i) (subringIff_9.1 (one_mem _) s t))).subringLinearMap ?_
    rw [mulIdentity_7, mulIdentity_7, castEqMatrix, castEqMatrix, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, one_mul, smul_sub]
variable {E : FlipCondition D.n ℂ} (P : diagonalFMembership D E) (i : elimInProof_6 v E) {α β γ : FlipCondition D.n ℚ} {A B U : FlipCondition D.n ℤ}
include P i
theorem iffElimCondition : subalgebraMvPolynomial v D j α β ↔ TrdegOverCondition v j ((idealEqFinrank α - idealEqFinrank β) * E) := by
  rw [← subIdentity_18]
  refine ⟨fun h => ?_, fun ⟨W, a, e⟩ x b c s => ⟨(W *ᵥ x) s, show ∑ t, W s t * x t ∈ v.V from sum_mem fun t _ => mul_mem (subringIff_9.1 a s t) (b t), by
    rw [← congrArg (_ *ᵥ ·) ((P.kl x).1 c), mulVec_mulVec, e, smul_mulVec]; rfl⟩⟩
  choose w a b using fun t => h (E · t) (fun s => subringIff_9.1 i.1 s t) ((P.kl _).2 (funext fun s => congrFun₂ P.sq s t))
  exact ⟨of fun s t => w t s, subringIff_9.2 fun s t => a t s, Matrix.ext fun s t => b t s⟩
theorem eqvNoncommRing (h : ValuationAlgebraMapCondition v N j α β) : ValuationAlgebraMapCondition v N j β α :=
  ⟨eqvInProof h.1, (iffElimCondition P i).2 (((iffElimCondition P i).1 h.2).existsCharZeroIsAlgClosed.subringLinearMap (by noncomm_ring))⟩
theorem eqvENoncommRing (h : ValuationAlgebraMapCondition v N j α β) (k : ValuationAlgebraMapCondition v N j β γ) : ValuationAlgebraMapCondition v N j α γ :=
  ⟨eqvE h.1 k.1, (iffElimCondition P i).2 ((((iffElimCondition P i).1 h.2).add ((iffElimCondition P i).1 k.2)).subringLinearMap (by noncomm_ring))⟩
theorem eqvExpSym (h : expSym (N * p ^ j) A B) : ValuationAlgebraMapCondition v N j (isAlgebraicIff A) (isAlgebraicIff B) :=
  ⟨eqvInProof_9 (expSym_4 (Dvd.intro _ rfl) h), (iffElimCondition P i).2 ((subringMembershipSubIdentity (expSym_4 (Dvd.intro_left _ rfl) h)).r i.1)⟩
theorem eqvSubmodule_3 (U : FlipCondition D.n ℤ) (h : ValuationAlgebraMapCondition v N j α β) : ValuationAlgebraMapCondition v N j (isAlgebraicIff U * α) (isAlgebraicIff U * β) :=
  ⟨eqvInProof_18 (submoduleInProof_389 U) h.1, (iffElimCondition P i).2 ((((iffElimCondition P i).1 h.2).submatrixIdentity (subringMembership_33 U)).subringLinearMap (by rw [castEqMatrix, castEqMatrix]; noncomm_ring))⟩
theorem eqvSubmodule_4 (g : memPts D.n) (k : g ∈ D.subMembership M) (h : ValuationAlgebraMapCondition v N j α β) : ValuationAlgebraMapCondition v N j (α * isAlgebraicIff g.1) (β * isAlgebraicIff g.1) :=
  ⟨eqvInProof_29 (submoduleInProof_389 _) h.1, (iffElimCondition P i).2 ((((iffElimCondition P i).1 h.2).r (subringMembership_33 g.1)).subringLinearMap (by
    rw [castEqMatrix, castEqMatrix, ← sub_mul, mul_assoc, P.hk _ _ (existsRatLogSubsemiringDep k).choose_spec, mul_assoc]))⟩
theorem mulIdentityEqv (c : TrdegOverCondition v j (idealEqFinrank (isAlgebraicIff U) * E - E * idealEqFinrank (isAlgebraicIff U))) (h : ValuationAlgebraMapCondition v N j (isAlgebraicIff A) (isAlgebraicIff B)) : ValuationAlgebraMapCondition v N j (isAlgebraicIff (A * U)) (isAlgebraicIff (B * U)) := by
  rw [mulIdentity_7, mulIdentity_7]
  exact ⟨eqvInProof_29 (submoduleInProof_389 _) h.1, (iffElimCondition P i).2 (((((iffElimCondition P i).1 h.2).r (subringMembership_33 U)).add (c.submatrixIdentity (sub_mem (subringMembership_33 A) (subringMembership_33 B)))).subringLinearMap (by
    rw [castEqMatrix, castEqMatrix]; noncomm_ring))⟩
theorem valueNeZero_57 : subalgebraMvPolynomial v D 0 (isAlgebraicIff A) (isAlgebraicIff B) := (iffElimCondition P i).2 ⟨_, mul_mem (sub_mem (subringMembership_33 A) (subringMembership_33 B)) i.1, by simp⟩
omit P i
theorem eqvMemPts_2 (c : M ∣ N) (h : ValuationAlgebraMapCondition v N j α β) : ValuationAlgebraMapCondition v M j α β := ⟨eqvInProof_21 c h.1, h.2⟩
theorem eqvMemPts {g : memPts D.n} (h : g ∈ mvPolynomialInProof_3 v D N j) : ValuationAlgebraMapCondition v N j (isAlgebraicIff g.1) (isAlgebraicIff 1) := ⟨eqvInProof_9 (zModEqOne h.1), matrixEqOne_5 (n := D.n) ▸ h.2⟩
theorem gMemMvPolynomial_8 {g : memPts D.n} (c : N.Coprime p) (k : g ∈ D.subMembership M) (h : ValuationAlgebraMapCondition v N j (isAlgebraicIff g.1) (isAlgebraicIff 1)) : g ∈ mvPolynomialInProof_3 v D N j :=
  ⟨subMembershipMembership_2 k (expSym_13 c h.1), matrixEqOne_5 (n := D.n) ▸ h.2⟩

end PureShimura.HeckeFrobenius.Q
