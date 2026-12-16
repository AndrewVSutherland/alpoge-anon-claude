import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.LowOnePoint

set_option autoImplicit false
noncomputable section
namespace SymplecticEmbeddingZilberPink.VecDotProductVecVecEqZeroIffTheory
open Matrix Complex SubdomainZilberPink Finset SymplecticEmbeddingZilberPink.B
open SiegelModularVarieties (Pt matrixSymplecticGroup submoduleAddSubmonoid Lie idealMvPowerSeries_2 arithmeticActionImpl den OfRealFromRowsCondition existsSurjectiveMapRingHom pNeEval ofRealIdentity toR derivationInProof IntegralIdentityLogCondition minpolyIdentity submoduleInProof_2 normLeSingle SubringIsHomogeneousOneData coefficientNormImpl TendstoFilterCondition SubmoduleFinrankCondition ModelSequenceOfBlowupsCondition LieSubmoduleSubmoduleCondition LieSubmoduleSubmoduleCondition_3 BallEncardCondition matrixInProof_17 SubSubmoduleCondition submoduleSubmodule)
open PureShimura (LieLattice ad isKillingDistinct pts hermitianDomain complexDimension FrameMatrix IsFrame ArithmeticActionCondition_2 DimCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}

theorem tracePos {κ : Type} [Fintype κ] [DecidableEq κ] {G A A' : Matrix κ κ ℝ} (p : G.PosDef) (e : Aᵀ * G = G * A')
    (n : A ≠ 0) : 0 < (A * A').trace := by
  have := (p.inv.transpose.kronecker p).dotProduct_mulVec_pos (x := A.vec) (by rwa [Ne, vec_eq_zero_iff])
  rwa [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, transpose_transpose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, e, trace_mul_comm, ← mul_assoc, ← mul_assoc, nonsing_inv_mul _ p.det_pos.ne'.isUnit, one_mul,
    trace_mul_comm] at this

theorem tracePos_7 (l1 : coefficientNormImpl) {τ : Pt g} (h : τ ∈ pNeEval g) {A : matrixSymplecticGroup g ℝ} (a : SubringIsHomogeneousOneData A) (n : A ≠ 0) :
    0 < (A * (ofRealIdentity τ * A * ofRealIdentity τ)).trace := by
  obtain ⟨s, -, p, -⟩ := (l1 g).1 τ h
  refine tracePos p ?_ n
  unfold SubringIsHomogeneousOneData at a
  unfold matrixInProof_17
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * s * A * ofRealIdentity τ - a * ofRealIdentity τ

variable (L) in
abbrev polynomialMvPolynomial (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := 1 + (2 : ℝ) • ad L ℝ x ^ 2

theorem wIdentity_2 {T : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} (s : Tᵀ = T) (i : (ad L ℝ x)ᵀ * T + T * ad L ℝ x = 0) :
    (-(T * polynomialMvPolynomial L x)).IsHermitian := by
  refine IsHermitian.neg ?_
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, s, transpose_add, transpose_one, transpose_smul,
    pow_two, transpose_mul, polynomialMvPolynomial, pow_two, two_smul, two_smul]
  linear_combination (norm := noncomm_ring) (ad L ℝ x)ᵀ * i + (ad L ℝ x)ᵀ * i - i * ad L ℝ x - i * ad L ℝ x

variable (c : UniformlyEncardCondition L J₀ g m)

theorem productSubmodulesEqProd_2 {R : Type} [Field R] [CharZero R] (h₀ : J₀ ∈ pts L) :
    ∃ π : matrixSymplecticGroup g R →ₗ[R] Fin n → R, ∀ x w, π (continuousLinearMapProj_2 R c x + lowOnePoint R c w) = x := by
  obtain ⟨p, hp⟩ := ((lowOnePoint R c).range.mkQ ∘ₗ continuousLinearMapProj_2 R c).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun x e => by
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 e
    exact xEqY_11 c h₀ (fun _ => Commute.zero_left _) (commuteInProof_5 c w) (by rw [map_zero, add_zero, zero_add, hw]))
  refine ⟨p ∘ₗ (lowOnePoint R c).range.mkQ, fun x w => ?_⟩
  have : (lowOnePoint R c).range.mkQ (lowOnePoint R c w) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨w, rfl⟩
  rw [LinearMap.comp_apply, map_add, this, add_zero]
  exact LinearMap.congr_fun hp x

theorem submoduleInProof_147 (logLeMul : ModelSequenceOfBlowupsCondition) {𝔥 : Lie g} (h : SiegelModularVarieties.MatrixMatrixCondition 𝔥) {Y : matrixSymplecticGroup g ℝ} (y : Y ∈ submoduleInProof_2 𝔥) : SubringIsHomogeneousOneData Y := by
  obtain ⟨𝔰, h1, h2⟩ := (logLeMul g).2.1
  exact (h2 Y).1 (Submodule.span_mono (Set.image_mono fun A a => (h1 A).2 (h A a)) y)

theorem aEqZero_14 (logLeMul : ModelSequenceOfBlowupsCondition) (y : Fin n → ℝ) : SubringIsHomogeneousOneData (continuousLinearMapProj_2 ℝ c y) :=
  submoduleInProof_147 logLeMul (toSubringInProof_3 c logLeMul) ((toRMemSubmodule c _).2 ⟨y, 0, by rw [map_zero, add_zero]⟩)

def aevalMemSubmodule_2 (R : Type) [Field R] : Matrix (Fin n) (Fin n) R :=
  of fun i j => ((c.ρ i).map (Rat.cast : ℚ → R) * (c.ρ j).map (Rat.cast : ℚ → R)).trace

section
variable {R : Type} [Field R] [CharZero R]
theorem coeffIdentity_73 (x y : Fin n → R) : x ⬝ᵥ aevalMemSubmodule_2 c R *ᵥ y = (continuousLinearMapProj_2 R c x * continuousLinearMapProj_2 R c y).trace := by
  rw [continuousLinearMapProj_2, Fintype.linearCombination_apply, Fintype.linearCombination_apply, sum_mul_sum]
  simp only [smul_mul_smul_comm, trace_sum, trace_smul, mulVec, dotProduct, mul_sum, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => (mul_assoc _ _ _).symm.trans (mul_right_comm _ _ _)
theorem matrixTransposeApplyEq_3 : (aevalMemSubmodule_2 c R)ᵀ = aevalMemSubmodule_2 c R := Matrix.ext fun i j => by
  rw [transpose_apply, aevalMemSubmodule_2, of_apply, of_apply, trace_mul_comm]
theorem addEqZero_5 (x : Fin n → R) : (ad L R x)ᵀ * aevalMemSubmodule_2 c R + aevalMemSubmodule_2 c R * ad L R x = 0 := mvPolynomialIdentity_4 fun u v => by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, coeffIdentity_73, coeffIdentity_73,
    mulIdentity_146, mulIdentity_146, zero_mulVec, dotProduct_zero, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc,
    trace_mul_comm (continuousLinearMapProj_2 R c x), mul_assoc, mul_assoc]
  ring
end

section
variable {x : Fin n → ℝ} (s : c.matrixInProof_73 x * c.matrixInProof_73 x = -1)
include s
theorem inrIdentity_2 (y : Fin n → ℝ) : continuousLinearMapProj_2 ℝ c (polynomialMvPolynomial L x *ᵥ y) = -(c.matrixInProof_73 x * continuousLinearMapProj_2 ℝ c y * c.matrixInProof_73 x) := by
  have e := matrixIdentity_208 c x y
  rw [add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul, ← matrixIdentity_208]
  refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
  simp only [two_smul] at e ⊢
  linear_combination (norm := noncomm_ring) e * c.matrixInProof_73 x - c.matrixInProof_73 x * e + s * continuousLinearMapProj_2 ℝ c y + continuousLinearMapProj_2 ℝ c y * s

theorem expIdentity : ad L ℝ x ^ 3 = -ad L ℝ x := by
  have : polynomialMvPolynomial L x * ad L ℝ x = -ad L ℝ x := mvPolynomialIdentity_4 fun u y => congrArg _ (injectiveInProof_30 c (by
    have e := matrixIdentity_208 c x y
    rw [← mulVec_mulVec, inrIdentity_2 c s, neg_mulVec, map_neg]
    refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
    simp only [two_smul] at e ⊢
    linear_combination (norm := noncomm_ring) c.matrixInProof_73 x * e * c.matrixInProof_73 x - e - s * continuousLinearMapProj_2 ℝ c y * c.matrixInProof_73 x + c.matrixInProof_73 x * continuousLinearMapProj_2 ℝ c y * s))
  refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
  simp only [polynomialMvPolynomial, two_smul] at this ⊢
  linear_combination (norm := noncomm_ring) this

theorem matrixIdentity_316 (y : Fin n → ℝ) : ad L ℝ y * polynomialMvPolynomial L x = polynomialMvPolynomial L x * ad L ℝ (polynomialMvPolynomial L x *ᵥ y) :=
  mvPolynomialIdentity_4 fun u v => congrArg _ (injectiveInProof_30 c (by
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulIdentity_146, inrIdentity_2 c s, inrIdentity_2 c s, mulIdentity_146, inrIdentity_2 c s]
    linear_combination (norm := noncomm_ring) c.matrixInProof_73 x * continuousLinearMapProj_2 ℝ c v * c.matrixInProof_73 x * continuousLinearMapProj_2 ℝ c y * s
      - s * continuousLinearMapProj_2 ℝ c y * c.matrixInProof_73 x * continuousLinearMapProj_2 ℝ c v * c.matrixInProof_73 x))
end

variable {c}
theorem matrixIdentity_453 (l1 : coefficientNormImpl) {τ : Pt g} {x : Fin n → ℝ} (h : c.subringMvPolynomial_3 τ x) : c.matrixInProof_73 x * c.matrixInProof_73 x = -1 :=
  h.2 ▸ ((l1 g).1 τ h.1.1).1

theorem posDefInProof_10 (l1 : coefficientNormImpl) (logLeMul : ModelSequenceOfBlowupsCondition) {τ : Pt g} {x : Fin n → ℝ} (h : c.subringMvPolynomial_3 τ x) : (-(aevalMemSubmodule_2 c ℝ * polynomialMvPolynomial L x)).PosDef :=
  .of_dotProduct_mulVec_pos (wIdentity_2 (matrixTransposeApplyEq_3 c) (addEqZero_5 c x)) fun y y0Impl => by
    rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, coeffIdentity_73, inrIdentity_2 c (matrixIdentity_453 l1 h), mul_neg, trace_neg, neg_neg,
      ← h.2]
    exact tracePos_7 l1 h.1.1 (aEqZero_14 c logLeMul y) fun e => y0Impl (injectiveInProof_30 c (e.trans (map_zero _).symm))

theorem ptsIff (l1 : coefficientNormImpl) (logLeMul : ModelSequenceOfBlowupsCondition) (h₀ : J₀ ∈ pts L) {τ : Pt g} {x : Fin n → ℝ} (h : c.subringMvPolynomial_3 τ x) : x ∈ pts L :=
  ⟨expIdentity c (matrixIdentity_453 l1 h), .of_dotProduct_mulVec_pos (wIdentity_2 matrixCastEq (addEqZero x)) fun y y0Impl => by
    rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, traceIdentity, ← trace_neg, ← mul_neg]
    refine tracePos (posDefInProof_10 l1 logLeMul h) ?_ fun e => y0Impl (xEqZero_2 h₀ e)
    have a := addEqZero_5 c y
    have b := matrixIdentity_316 c (matrixIdentity_453 l1 h) y
    change _ = _ * -ad L ℝ (polynomialMvPolynomial L x *ᵥ y)
    generalize ad L ℝ (polynomialMvPolynomial L x *ᵥ y) = E at *
    generalize polynomialMvPolynomial L x = θ at *
    linear_combination (norm := noncomm_ring) aevalMemSubmodule_2 c ℝ * b - a * θ⟩

variable (c)
def instNoIndexOfNat : Lie g := { (continuousLinearMapProj_2 ℚ c).range with
  lie_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨_, mulIdentity_146 c x y⟩ }

theorem submoduleMembership_89 {k : ℕ} (𝔨 : Lie g) (v : Fin k → matrixSymplecticGroup g ℚ) (h : ∀ i, v i ∈ 𝔨) (x : Fin k → ℝ) :
    Fintype.linearCombination ℝ (fun i => (v i).map (Rat.cast : ℚ → ℝ)) x ∈ submoduleInProof_2 𝔨 := by
  rw [Fintype.linearCombination_apply]
  exact (submoduleInProof_2 𝔨).sum_mem fun i _ => (submoduleInProof_2 𝔨).smul_mem _ (Submodule.subset_span ⟨_, h i, rfl⟩)

theorem submoduleIff_83 (Y : matrixSymplecticGroup g ℝ) : Y ∈ submoduleInProof_2 (instNoIndexOfNat c) ↔ ∃ x, continuousLinearMapProj_2 ℝ c x = Y := by
  refine ⟨fun h => (Submodule.span_le (p := (continuousLinearMapProj_2 ℝ c).range)).2 ?_ h, ?_⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, (toRIdentity_6 c x).symm⟩
  · rintro ⟨x, rfl⟩
    exact submoduleMembership_89 (instNoIndexOfNat c) c.ρ (fun i => ⟨Pi.single i 1, (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)⟩) x

theorem existsSubIffMem (l1 : coefficientNormImpl) (logLeMul : ModelSequenceOfBlowupsCondition) (dimInProof_3 : LieSubmoduleSubmoduleCondition) (dimInProof_5 : LieSubmoduleSubmoduleCondition_3) {τ : Pt g} (h : τ ∈ existsSurjectiveMapRingHom c.prodMemF) : ∃ x, c.subringMvPolynomial_3 τ x := by
  have o := memMatrixMembership c l1
  obtain ⟨N, e, -⟩ := (dimInProof_5 g c.τ₀).2.1 _ (subIff_2 logLeMul o)
  have N' : SubSubmoduleCondition (instNoIndexOfNat c) c.τ₀ := ⟨c.mem, fun A ⟨x, a⟩ => toSubringInProof_3 c logLeMul A ((addIff_7 c A).2 ⟨x, 0, by rw [map_zero, add_zero, a]⟩),
    fun A ⟨x, a⟩ => (submoduleIff_83 c _).2 (by rw [o.2, ← a, toRIdentity_6, matrixIdentity_208, ← map_smul]; exact ⟨_, rfl⟩)⟩
  obtain ⟨y, hy⟩ := (submoduleIff_83 c _).1 (((dimInProof_3 g _ _ N).2.2.2.1 _ N').1.2 (by
    rw [submoduleEqMulVecLin l1 o]
    rintro _ ⟨y, -, rfl⟩
    exact (submoduleIff_83 c _).2 ⟨y, rfl⟩) (e ▸ h)).2
  refine ⟨J₀ + (1 / 2 : ℝ) • y, h, ?_⟩
  rw [cardEqAdd, map_add, map_smul, hy, o.2, cardEqAdd]
  module

theorem cardEqMinpoly (l1 : coefficientNormImpl) (logLeMul : ModelSequenceOfBlowupsCondition) (dimInProof_3 : LieSubmoduleSubmoduleCondition) (dimInProof_5 : LieSubmoduleSubmoduleCondition_3) (a3 : BallEncardCondition) : FamIsAlgClosedCondition := fun g n m L J₀ c h₀ τ h => by
  obtain ⟨π, hπ⟩ := productSubmodulesEqProd_2 (R := ℝ) c h₀
  have finiteIndexInProof_14 := memMatrixMembership c l1
  have e : ∀ τ x, c.subringMvPolynomial_3 τ x → (1 / 2 : ℝ) • π (ofRealIdentity τ) = x := fun τ x o => by
    rw [o.2, cardEqAdd, ← map_smul (continuousLinearMapProj_2 ℝ c), hπ, smul_smul]
    simp
  have d : IsPreconnected (existsSurjectiveMapRingHom c.prodMemF) := by
    obtain ⟨N, e, -⟩ := (dimInProof_5 g c.τ₀).2.1 _ (subIff_2 logLeMul finiteIndexInProof_14)
    obtain ⟨D, Φ, ch⟩ := a3 g _ _ N
    rw [e, ← ch.evalDistinct]
    exact ch.conv.isPreconnected.image _ ch.differentiableAtGtTop.continuousOn
  obtain ⟨x, o⟩ := existsSubIffMem c l1 logLeMul dimInProof_3 dimInProof_5 h
  refine ⟨x, (d.image (fun τ => (1 / 2 : ℝ) • π (ofRealIdentity τ)) ((π.continuous_of_finiteDimensional.comp_continuousOn
    ((l1 g).2.2.1.mono (t := existsSurjectiveMapRingHom c.prodMemF) fun _ h => h.1)).const_smul (1 / 2 : ℝ))).subset_connectedComponentIn ⟨_, finiteIndexInProof_14.1, e _ _ finiteIndexInProof_14⟩ ?_ ⟨τ, h, e _ _ o⟩, o⟩
  rintro _ ⟨τ, h, rfl⟩
  obtain ⟨x, o⟩ := existsSubIffMem c l1 logLeMul dimInProof_3 dimInProof_5 h
  exact (congrArg (· ∈ pts L) (e _ _ o)).mpr (ptsIff l1 logLeMul h₀ o)

variable {c}
theorem xMembership_13 (p : FamIsAlgClosedCondition) (h₀ : J₀ ∈ pts L) {τ : Pt g} {x : Fin n → ℝ} (h : c.subringMvPolynomial_3 τ x) : x ∈ hermitianDomain L J₀ :=
  let ⟨_, d, o⟩ := p g n m L J₀ c h₀ τ h.1
  injectiveMatrix_4 c (o.2.symm.trans h.2) ▸ d

end SymplecticEmbeddingZilberPink.VecDotProductVecVecEqZeroIffTheory
