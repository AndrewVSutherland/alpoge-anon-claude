import P.PureShimuraVarieties.GaloisActionOnPoints.FContractibleSpace
import P.PureShimuraVarieties.HermitianSymmetricDomains.OfRealAmToLinearMap

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory
open Matrix Complex Filter Topology PureShimura.L
open NormedSpace (exp)
variable {D : Dt} {e : FlipCondition D.n ℝ} {u v : MatrixMvPolynomialCondition D.n ℝ}

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem totalDegreeEqElim {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] (δ : 𝔸) (Φ : 𝔸 →ₗ[ℝ] F) :
    HasDerivAt (fun t : ℝ => Φ (exp (t • δ))) (Φ δ) 0 :=
  (Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const δ 0)).congr_deriv (by simp)
open scoped Matrix.Norms.Operator in
theorem derivationRatFunc_2 {n : ℕ} (A : FlipCondition n ℝ) (x : MatrixMvPolynomialCondition n ℝ) (l : MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] F) :
    HasDerivAt (fun t : ℝ => l (exp (t • A) *ᵥ x)) (l (A *ᵥ x)) 0 := totalDegreeEqElim A (l ∘ₗ toLin'.toLinearMap.flip x)
end

variable (D) in
abbrev mvPolynomialIdentity_8 : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ) := Submodule.span ℝ D.X
variable (D) in
def ElimZeroCondition (v : MatrixMvPolynomialCondition D.n ℝ) : Prop := ∀ y ∈ D.X, ad D.L ℝ y *ᵥ v = 0
theorem memConnectedComponentInMemMem : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem mvPolynomialIffMatrix {g g' : FlipCondition D.n ℝ} (a : MvPolynomialIsHomogeneousCondition D.L g) (i : g * g' = 1) (h : u ∈ D.X) (k : g *ᵥ u ∈ D.X) (hvImpl : v ∈ D.X) : g *ᵥ v ∈ D.X :=
  (connectedComponentInEqPtsEq k).le ((isPreconnected_connectedComponentIn.image (g *ᵥ ·)
    (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn ⟨u, h, rfl⟩
      (by rintro _ ⟨w, m, rfl⟩; exact a.pts i (yMemPts m)) ⟨v, hvImpl, rfl⟩)
theorem idealIdentity_3 (Z : MatrixMvPolynomialCondition D.n ℝ) (h : v ∈ mvPolynomialIdentity_8 D) : ad D.L ℝ Z *ᵥ v ∈ mvPolynomialIdentity_8 D :=
  (Submodule.span_le (p := (mvPolynomialIdentity_8 D).comap (ad D.L ℝ Z).mulVecLin)).2 (fun y hy =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (mvPolynomialIdentity_8 D) _).1 fun l hl => (derivationRatFunc_2 _ y l).unique
      ((hasDerivAt_const 0 0).congr_of_eventuallyEq (.of_forall fun t => (Submodule.mem_dualAnnihilator l).1 hl _
        (Submodule.subset_span (by rw [← matrixMapSmulEq]; exact expMembership _ hy))))) h
theorem negMemIdealIdentityMem (Z : MatrixMvPolynomialCondition D.n ℝ) (h : v ∈ mvPolynomialIdentity_8 D) : ad D.L ℝ v *ᵥ Z ∈ mvPolynomialIdentity_8 D := by rw [mulVecDotProductEq]; exact neg_mem (idealIdentity_3 Z h)
theorem ElimZeroCondition.mvPolynomialIdentity_8 (h : ElimZeroCondition D v) (hu : u ∈ mvPolynomialIdentity_8 D) : ad D.L ℝ v *ᵥ u = 0 :=
  (Submodule.span_le (p := LinearMap.ker (ad D.L ℝ v).mulVecLin)).2
    (fun y hy => show ad D.L ℝ v *ᵥ y = 0 by rw [mulVecDotProductEq, h y hy, neg_zero]) hu
theorem ElimZeroCondition.colIdentity (h : ElimZeroCondition D v) (Z : MatrixMvPolynomialCondition D.n ℝ) : ElimZeroCondition D (ad D.L ℝ Z *ᵥ v) := fun y hy => by
  rw [arithmeticEqMvPolynomial, h y hy, mulVec_zero, add_zero, mulVecDotProductEq, h.mvPolynomialIdentity_8 (negMemIdealIdentityMem Z (Submodule.subset_span hy)), neg_zero]
theorem ElimZeroCondition.aevalIff (h : ElimZeroCondition D v) (k : v ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v = 0) : v = 0 := by_contra fun z =>
  ((matrixPosDef D.mem).dotProduct_mulVec_pos z).ne' (by
    rw [matrixInProof_17, neg_mulVec, ← mulVec_mulVec, matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h _ memConnectedComponentInMemMem,
      mulVec_zero, smul_zero, add_zero, dotProduct_neg, star_trivial, k, neg_zero])
theorem finSuccEquivGtScalarColumnImage (h : ElimZeroCondition D v) (k : v ∈ mvPolynomialIdentity_8 D) : v = 0 := h.aevalIff (by
  rw [traceIdentity, show ad D.L ℝ v * ad D.L ℝ v = 0 from mulVec_injective (funext fun z => by
    rw [← mulVec_mulVec, h.mvPolynomialIdentity_8 (negMemIdealIdentityMem z k), zero_mulVec]), trace_zero])
theorem ex (D : Dt) : ∃ e, SubmoduleSpanCondition_4 D e := by
  have o : ∀ w ∈ (toBilin' (isKillingDistinct D.L ℝ)).orthogonal (mvPolynomialIdentity_8 D), ElimZeroCondition D w := fun w h y hy =>
    eq_zero_of_mulVec_eq_zero (detNeZero D.mem) (dotProduct_eq_zero_iff.1 fun z => by
      rw [dotProduct_comm, ← neg_eq_zero, ← vecMulTransposeDotProductMulVecEq, ← toBilin'_apply']
      exact h _ (negMemIdealIdentityMem z (Submodule.subset_span hy)))
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (isKillingDistinct D.L ℝ)) (W := mvPolynomialIdentity_8 D) fun a b h => by
    rwa [toBilin'_apply', traceIdentityTraceMulCommEq, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun v a b => finSuccEquivGtScalarColumnImage (o v b) a)
  refine ⟨LinearMap.toMatrix' (LinearMap.ofIsCompl c (mvPolynomialIdentity_8 D).subtype 0), fun y hy => (LinearMap.toMatrix'_mulVec _ _).trans
    (LinearMap.ofIsCompl_apply_left c ⟨y, Submodule.subset_span hy⟩), fun v => ?_⟩
  obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 (c.codisjoint.eq_top.ge (Submodule.mem_top (x := v)))
  rw [LinearMap.toMatrix'_mulVec, map_add, LinearMap.ofIsCompl_apply_left c ⟨a, p⟩, LinearMap.ofIsCompl_apply_right c ⟨b, q⟩]
  simpa using ⟨p, o b q⟩

section
variable {R : Type} [Field R] [CharZero R] {S T : FlipCondition D.n R}
variable (D) in
def subalgebraMatrix (T : FlipCondition D.n R) : Prop := ∀ x, ad D.L R x * T = T * ad D.L R x
theorem subalgebraMatrix.ad (b : subalgebraMatrix D T) (x : MatrixMvPolynomialCondition D.n R) : ad D.L R (T *ᵥ x) = T * ad D.L R x := mulVec_injective (funext fun z => by
  rw [mulVecDotProductEq, mulVec_mulVec, b, ← mulVec_mulVec, mulVecDotProductEq z, mulVec_neg, neg_neg, mulVec_mulVec])
theorem subalgebraMatrix.specIdentity_2 (a : subalgebraMatrix D S) (b : subalgebraMatrix D T) : S * T = T * S := mulVec_injective (funext fun x => injectiveLieAlgebra D.mem (by
  rw [← mulVec_mulVec, ← mulVec_mulVec, a.ad (T *ᵥ x), b.ad (S *ᵥ x), a.ad, ← a (T *ᵥ x), b.ad, mul_assoc, a]))
theorem subalgebraMatrix.isKillingDistinct (b : subalgebraMatrix D T) : Tᵀ * isKillingDistinct D.L R = isKillingDistinct D.L R * T := mvPolynomialIdentity_4 fun p q => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec p, vecMul_transpose, traceIdentity, traceIdentity, b.ad, b.ad, ← mul_assoc, b]
theorem subalgebraMatrix.map (b : subalgebraMatrix D T) {R' : Type} [Field R'] (φ : R →+* R') : subalgebraMatrix D (T.map φ) := fun x => by
  have c : ∀ i, (D.L.c i).map (Int.cast : ℤ → R') * T.map φ = T.map φ * (D.L.c i).map (Int.cast : ℤ → R') := fun i => by
    have k : (D.L.c i).map (Int.cast : ℤ → R') = (PureShimura.ad D.L R (Pi.single i 1)).map φ := by
      ext p q; simp [PureShimura.ad, Pi.single_apply]
    rw [k, ← Matrix.map_mul, b, Matrix.map_mul]
  simp only [PureShimura.ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, c]
end

theorem traceDivisibility {n : ℕ} {Q m m' : FlipCondition n ℝ} (h : Q.PosDef) (s : mᵀ * Q = Q * m') (t : (m * m').trace = 0) : m = 0 := by
  obtain ⟨P, P', -, i, rfl, -⟩ := mulEqDiagonal_3 h (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have it : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have k : (P' * m * P)ᴴ = P' * m' * P := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) Pᵀ * s * P - Pᵀ * mᵀ * P'ᵀ * i' + it * P' * m' * P
  have z : P' * m * P = 0 := trace_mul_conjTranspose_self_eq_zero_iff.1 (by
    rw [k, show P' * m * P * (P' * m' * P) = P' * (m * m') * P by
      linear_combination (norm := noncomm_ring) P' * m * i * m' * P, trace_mul_cycle, i, one_mul, t])
  linear_combination (norm := noncomm_ring) P * z * P' - i * m * P * P' - m * i

variable (h : SubmoduleSpanCondition_4 D e)
include h
theorem val (a : u ∈ mvPolynomialIdentity_8 D) (b : ElimZeroCondition D (v - u)) : e *ᵥ v = u := sub_eq_zero.1 (finSuccEquivGtScalarColumnImage (fun y hy => by
  rw [show e *ᵥ v - u = v - u - (v - e *ᵥ v) by abel, mulVec_sub, b y hy, (h.2 v).2 y hy, sub_zero]) (sub_mem (h.2 v).1 a))
theorem specIdentity_2 {T : FlipCondition D.n ℝ} (a : ∀ u ∈ mvPolynomialIdentity_8 D, T *ᵥ u ∈ mvPolynomialIdentity_8 D) (b : ∀ v, ElimZeroCondition D v → ElimZeroCondition D (T *ᵥ v)) : T * e = e * T :=
  mulVec_injective (funext fun v => (mulVec_mulVec _ _ _).symm.trans ((val h (a _ (h.2 v).1) (by
    rw [← mulVec_sub]; exact b _ (h.2 v).2)).symm.trans (mulVec_mulVec v e T)))
theorem ofRealIdentity_6 : subalgebraMatrix D e := fun Z => specIdentity_2 h (fun _ => idealIdentity_3 Z) fun _ k => k.colIdentity Z
theorem sNeMass : e * e = e := mulVec_injective (funext fun v => (mulVec_mulVec v e e).symm.trans
  (val h (h.2 v).1 fun y _ => by rw [sub_self, mulVec_zero]))
theorem vanishingIdealIff (ofRealHomInProof_4 : MvPolynomialSubgroupCondition_10) (i j : Fin D.n) : IsAlgebraic ℚ (e i j) := by
  have t : Tendsto (fun σ : ℂ ≃+* ℂ => e.map (σ.toRingHom.comp ofRealHom)) finrankEqProd (𝓝 (e.map ofRealHom)) :=
    tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => tendsto_inf_right (tendsto_iInf' (e p q : ℂ) tendsto_comap)
  refine (isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).1 (ofRealHomInProof_4 _ (((((continuous_const (y := 1)).sub
    ((continuous_id.sub (continuous_const (y := e.map ofRealHom))).pow 2)).matrix_det.tendsto _).comp t).eventually_ne
      (show _ ≠ (0 : ℂ) by simp) |>.mono fun σ d => ?_))
  have s : ∀ φ : ℝ →+* ℂ, e.map φ * e.map φ = e.map φ := fun φ => by rw [← Matrix.map_mul, sNeMass h]
  have c := ((ofRealIdentity_6 h).map (σ.toRingHom.comp ofRealHom)).specIdentity_2 ((ofRealIdentity_6 h).map ofRealHom)
  have hA := s (σ.toRingHom.comp ofRealHom)
  have hE := s ofRealHom
  refine congrFun (congrFun (sub_eq_zero.1 (((isUnit_iff_isUnit_det _).2 (Ne.isUnit d)).mul_right_eq_zero.1
    (show (1 - (e.map (σ.toRingHom.comp ofRealHom) - e.map ofRealHom) ^ 2) *
      (e.map (σ.toRingHom.comp ofRealHom) - e.map ofRealHom) = 0 from ?_))) i) j
  generalize e.map (σ.toRingHom.comp ofRealHom) = A at c hA ⊢
  generalize e.map ofRealHom = E at c hE ⊢
  linear_combination (norm := noncomm_ring) c - hA * A - hA + hA * E + hA * E - A * c - A * hE + E * hA - hE * A - hE * A -
    E * c + hE * E + hE
theorem aevalMemSubmodule {g : FlipCondition D.n ℝ} (a : AutomorphicForms.StarCastGtCondition D g) : g * e = e * g := by
  have i := mul_nonsing_inv g a.1.1
  refine specIdentity_2 h (fun u k => (Submodule.span_le (p := (mvPolynomialIdentity_8 D).comap g.mulVecLin)).2
    (fun y hy => Submodule.subset_span (a.2 y hy)) k) fun v k y hy => ?_
  have := MvPolynomialIsHomogeneousCondition.colIdentity a.1.2 (g⁻¹ *ᵥ y) v
  rwa [k _ (mvPolynomialIffMatrix (MvPolynomialIsHomogeneousCondition.fderivIdentity a.1.2 i) (mul_eq_one_comm.1 i) (a.2 _ hy) (by
    rwa [mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec]) hy), mulVec_zero, mulVec_mulVec y, i, one_mulVec, eq_comm] at this
theorem valuationPrimesMulVecLin {U : CoeffConstantZeroCondition D.n} (t : D.valuationPrimes U D.y₀) {x : MatrixMvPolynomialCondition D.n ℚ} (m : x ∈ U) (z : e *ᵥ isAdicCompleteIdeal x = 0) : x = 0 := by
  have k : ∀ c, isKillingDistinct D.L ℝ *ᵥ isAdicCompleteIdeal c = isAdicCompleteIdeal (isKillingDistinct D.L ℚ *ᵥ c) := fun c => funext fun i => by simp [isAdicCompleteIdeal, isKillingDistinct, mulVec, dotProduct]
  have ofRealIdentity : ElimZeroCondition D (isAdicCompleteIdeal x) := fun y hy => by simpa only [z, sub_zero] using (h.2 (isAdicCompleteIdeal x)).2 y hy
  let V : CoeffConstantZeroCondition D.n :=
    { carrier := {a | ∀ c, ElimZeroCondition D (isAdicCompleteIdeal c) → a ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ c = 0}
      add_mem' := fun a b c p => by rw [add_dotProduct, a c p, b c p, add_zero]
      zero_mem' := fun c _ => zero_dotProduct _
      smul_mem' := fun r a b c p => by rw [smul_dotProduct, b c p, smul_zero] }
  have := t.2 V (fun a _ b q c p => by rw [vecMulTransposeDotProductMulVecEq, q _ (by rw [← matrixIdentityMapNegEq_2]; exact p.colIdentity _), neg_zero]) (by
    rintro _ ⟨-, w, rfl⟩
    refine toRMemSubmodule.2 fun φ c p => ?_
    have := congrArg φ (vecMulTransposeDotProductMulVecEq (L := D.L) D.y₀ w (isAdicCompleteIdeal c))
    rw [p _ memConnectedComponentInMemMem, mulVec_zero, dotProduct_zero, neg_zero, map_zero, k, dotProduct, map_sum] at this
    exact (Finset.sum_congr rfl fun i _ => by
      rw [isAdicCompleteIdeal, mul_comm _ (_ : ℝ), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]; rfl).trans this) m x ofRealIdentity
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun (ofRealIdentity.aevalIff (by
    rw [k]; simpa [isAdicCompleteIdeal, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) this)) i)
theorem mulEqZero {a : FlipCondition D.n ℝ} (m : a ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X))
    (t : ∀ b ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), (e * a * b).trace = 0) : e * a = 0 := by
  obtain ⟨b, p, q⟩ : ∃ b ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), aᵀ * matrixInProof_17 D.L D.y₀ = matrixInProof_17 D.L D.y₀ * b := by
    clear t
    induction m using Algebra.adjoin_induction with
    | mem _ m =>
      obtain ⟨y, hy, rfl⟩ := m
      refine ⟨-ad D.L ℝ (matrixInProof_21 D.L D.y₀ *ᵥ y), neg_mem ((Submodule.span_le (p := (Subalgebra.toSubmodule
        (Algebra.adjoin ℝ (ad D.L ℝ '' D.X))).comap (matrixInProof_14 D.L ℝ))).2 (fun y hy => Algebra.subset_adjoin ⟨y, hy, rfl⟩) ?_), ?_⟩
      · rw [matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
        exact add_mem (Submodule.subset_span hy) (Submodule.smul_mem _ _ (negMemIdealIdentityMem _ (Submodule.subset_span memConnectedComponentInMemMem)))
      · rw [matrixInProof_17, neg_mul_neg, mul_assoc, matrixInProof_71 D.mem.1, sumIffAeval D.mem, mul_neg, ← mul_assoc, mulIdentity_13, neg_mul, neg_neg, mul_assoc]
    | algebraMap r => exact ⟨_, Subalgebra.algebraMap_mem _ r, by simp [Algebra.algebraMap_eq_smul_one]⟩
    | add _ _ _ _ p q => exact p.elim fun b p => q.elim fun c q => ⟨b + c, add_mem p.1 q.1, by
        rw [transpose_add, add_mul, mul_add, p.2, q.2]⟩
    | mul _ _ _ _ p q => exact p.elim fun b p => q.elim fun c q => ⟨c * b, mul_mem q.1 p.1, by
        rw [transpose_mul, mul_assoc, p.2, ← mul_assoc, q.2, mul_assoc]⟩
  refine traceDivisibility (m' := b * e) (matrixPosDef D.mem) ?_ ?_
  · rw [transpose_mul, mul_assoc, ← mul_assoc _ b, ← q, mul_assoc, matrixInProof_17, mul_neg, ← mul_assoc eᵀ, (ofRealIdentity_6 h).isKillingDistinct, neg_mul, mul_assoc,
      mul_assoc, matrixInProof_21, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, (Commute.pow_left (ofRealIdentity_6 h _) 2).eq]
  · rw [← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, sNeMass h, t b p]
omit h
theorem epImpl (ofRealHomInProof_4 : MvPolynomialSubgroupCondition_10) : IsAlgebraicSubringCondition_2 := fun D => (ex D).imp fun _ h =>
  ⟨h, vanishingIdealIff h ofRealHomInProof_4, fun _ => aevalMemSubmodule h, fun _ t _ => ⟨fun _ => valuationPrimesMulVecLin h t, fun _ => mulEqZero h⟩⟩

end PureShimura.GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory
