import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.IdealIdentityEqMul
import P.SiegelSubdomainBounds.SubdomainZilberPink.Nonnegative
import P.SiegelSubdomainBounds.SiegelReductionTheory.SIdentityIsUnitIffNeZero
import P.SiegelSubdomainBounds.SiegelReductionTheory.AddIdentity
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNormHsDef
import P.SiegelSubdomainBounds.SiegelReductionTheory.SubmoduleIdentityLie
import P.SiegelSubdomainBounds.SiegelReductionTheory.SubmoduleCoefficientNorm

set_option autoImplicit false
noncomputable section
namespace SymplecticEmbeddingZilberPink.ToCConjOfRealTheory
open Matrix Complex SubdomainZilberPink Finset SymplecticEmbeddingZilberPink.B SymplecticEmbeddingZilberPink.ToROfAssociativeAlgebraTheory
open SiegelModularVarieties (Pt matrixSymplecticGroup submoduleAddSubmonoid Lie idealMvPowerSeries_2 arithmeticActionImpl den OfRealFromRowsCondition existsSurjectiveMapRingHom pNeEval ofRealIdentity toR derivationInProof IntegralIdentityLogCondition minpolyIdentity submoduleInProof_2 normLeSingle SubringIsHomogeneousOneData coefficientNormImpl TendstoFilterCondition SubmoduleFinrankCondition ModelSequenceOfBlowupsCondition matrixInProof_17 SubSubmoduleCondition submoduleSubmodule)
open PureShimura (LieLattice ad isKillingDistinct pts hermitianDomain complexDimension FrameMatrix IsFrame ArithmeticActionCondition_2 DimCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}

open SiegelModularVarieties (toC xiImpl complexOrderIsSymm co grpOverComplexOrder grpOver slice matrixInProof_37 matrixInProof_36)

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {Y Y₀ A A' ξ finiteIndexInProof y : Matrix κ κ ℂ}
def valuationSubringInProof (Y A : Matrix κ κ ℂ) : Prop := Y * A = I • A ∧ A * Y = -(I • A)

theorem vEqZero_13 {V : Type} [AddCommGroup V] [Module ℂ V] {v : V} (h : I • v = -(I • v)) : v = 0 :=
  (smul_eq_zero.1 ((add_smul I I v).trans (add_eq_zero_iff_eq_neg.2 h))).resolve_left
    (by rw [← two_mul]; exact mul_ne_zero two_ne_zero I_ne_zero)

theorem valuationSubringIffMul_2 (s : Y * Y = -1) : valuationSubringInProof Y A ↔ Y * A - A * Y = (2 : ℂ) • I • A := by
  refine ⟨fun h => by rw [h.1, h.2, sub_neg_eq_add, two_smul], fun h => ?_⟩
  have e : (2 * I) • (Y * A + A * Y) = 0 := by
    rw [smul_add, ← mul_smul_comm, ← smul_mul_assoc, mul_smul, ← h, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, s,
      mul_assoc A, s, neg_one_mul, mul_neg_one]
    abel
  have e' := eq_neg_of_add_eq_zero_right ((smul_eq_zero.1 e).resolve_left (mul_ne_zero two_ne_zero I_ne_zero))
  rw [e', sub_neg_eq_add, ← two_smul ℂ] at h
  have e'' := smul_right_injective _ two_ne_zero h
  exact ⟨e'', e'.trans (congrArg Neg.neg e'')⟩

omit [DecidableEq κ] in
theorem valuationSubringInProof.mul (h : valuationSubringInProof Y A) (h' : valuationSubringInProof Y A') : A * A' = 0 := vEqZero_13 ((show A * (Y * A') = _ by
  rw [h'.1, Matrix.mul_smul]).symm.trans (by rw [← Matrix.mul_assoc, h.2, Matrix.neg_mul, Matrix.smul_mul]))

theorem move (e : ξ + finiteIndexInProof = y) (p : valuationSubringInProof Y₀ finiteIndexInProof) (q : valuationSubringInProof (-Y₀) ξ) (h : Y * (1 + y) = (1 + y) * Y₀) (u : IsUnit (1 - y * y)) :
    valuationSubringInProof Y₀ A ↔ valuationSubringInProof Y ((1 + ξ) * A * (1 - ξ)) := by
  have q1Impl : Y₀ * ξ = -(I • ξ) := by rw [← q.1, neg_mul, neg_neg]
  have q2Impl : ξ * Y₀ = I • ξ := neg_injective (by rw [← q.2, mul_neg])
  have analyticAtGtPolynomial : y * Y₀ = -(Y₀ * y) := by rw [← e, add_mul, mul_add, q1Impl, q2Impl, p.1, p.2, neg_add, neg_neg]
  rw [show 1 - y * y = (1 + y) * (1 - y) by noncomm_ring] at u
  have u1 := isUnit_of_mul_isUnit_left u
  have primrecGtUnpair := isUnit_of_mul_isUnit_right u
  have h' : (1 - y) * Y = Y₀ * (1 - y) := u1.mul_right_cancel (by
    have : y * (y * Y₀) = Y₀ * y * y := by rw [analyticAtGtPolynomial, mul_neg, ← mul_assoc, analyticAtGtPolynomial, neg_mul, neg_neg]
    rw [mul_assoc, h]
    linear_combination (norm := noncomm_ring) -this)
  have a : ∀ A, valuationSubringInProof Y₀ A ↔ valuationSubringInProof Y ((1 + y) * A * (1 - y)) := fun A => and_congr
    (by rw [← mul_assoc, ← mul_assoc, h, ← smul_mul_assoc, primrecGtUnpair.mul_left_inj, ← mul_smul_comm, mul_assoc, u1.mul_right_inj])
    (by rw [mul_assoc _ _ Y, h', ← mul_assoc, ← smul_mul_assoc, ← neg_mul, primrecGtUnpair.mul_left_inj, ← mul_smul_comm, ← mul_neg,
      mul_assoc, u1.mul_right_inj])
  have b : ∀ A, valuationSubringInProof Y₀ A → (1 + y) * A * (1 - y) = (1 + ξ) * A * (1 - ξ) := fun A v => by
    rw [← e, ← add_assoc, add_mul _ finiteIndexInProof, p.mul v, add_zero, mul_assoc, mul_assoc, ← sub_sub, mul_sub _ _ finiteIndexInProof, v.mul p, sub_zero]
  refine ⟨fun v => b A v ▸ (a A).1 v, fun v => ?_⟩
  obtain ⟨w, hw⟩ := u1.exists_right_inv
  obtain ⟨w', hw'⟩ := primrecGtUnpair.exists_left_inv
  obtain ⟨A₁, e1⟩ : ∃ A₁, (1 + y) * A₁ * (1 - y) = (1 + ξ) * A * (1 - ξ) :=
    ⟨w * ((1 + ξ) * A * (1 - ξ) * w'), by rw [← mul_assoc _ w, hw, one_mul, mul_assoc _ w', hw', mul_one]⟩
  have v1 := (a A₁).2 (e1 ▸ v)
  have i1Impl : (1 + ξ) * (1 - ξ) = 1 := by linear_combination (norm := noncomm_ring) -q.mul q
  rw [b A₁ v1, (IsUnit.of_mul_eq_one_right _ i1Impl).mul_left_inj, (IsUnit.of_mul_eq_one _ i1Impl).mul_right_inj] at e1
  exact e1 ▸ v1
end

theorem toCIdentity (A B : matrixSymplecticGroup g ℝ) : toC (A * B) = toC A * toC B := Matrix.map_mul (f := ofRealHom)
abbrev EEImpl (L : LieLattice n) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ := ad L ℂ fun i => x i
variable (c : UniformlyEncardCondition L J₀ g m)
theorem toCIdentity_20 (x : Fin n → ℝ) : toC (continuousLinearMapProj_2 ℝ c x) = continuousLinearMapProj_2 ℂ c fun i => x i := by
  ext p q; simp [toC, castInProof_3, Matrix.sum_apply]
theorem toCIdentity_8 (x : Fin n → ℝ) (v : Fin n → ℂ) :
    toC (c.matrixInProof_73 x) * continuousLinearMapProj_2 ℂ c v - continuousLinearMapProj_2 ℂ c v * toC (c.matrixInProof_73 x) = (2 : ℂ) • continuousLinearMapProj_2 ℂ c (EEImpl L x *ᵥ v) := by
  have e : toC (c.matrixInProof_73 x) = continuousLinearMapProj_2 ℂ c ((2 : ℂ) • fun i => (x i : ℂ)) + lowOnePoint ℂ c fun i => c.t i := by
    ext p q; simp [toC, cardEqAdd, castInProof_3, castInProof_10, Matrix.sum_apply, mul_sum, mul_assoc]
  have := addIdentity_90 c ((2 : ℂ) • fun i => (x i : ℂ)) v (fun i => c.t i) 0
  rw [map_zero, add_zero, matrixIdentity_13, map_smul (matrixInProof_14 L ℂ), smul_mulVec, map_smul _ _ (_ *ᵥ _)] at this
  rw [e]
  exact this
variable {c}
theorem toCIdentity_10 {τ : Pt g} (h : τ ∈ pNeEval g) : toC (ofRealIdentity τ) * toC (ofRealIdentity τ) = -1 := by
  rw [← toCIdentity, ((SiegelModularVarieties.coefficientNormInProof_2 g).1 τ h).1]
  exact (map_neg ofRealHom.mapMatrix 1).trans (by rw [map_one])
theorem valuationSubringIff_15 {τ : Pt g} {x : Fin n → ℝ} (o : c.subringMvPolynomial_3 τ x) (v : Fin n → ℂ) :
    valuationSubringInProof (toC (ofRealIdentity τ)) (continuousLinearMapProj_2 ℂ c v) ↔ EEImpl L x *ᵥ v = I • v := by
  rw [valuationSubringIffMul_2 (toCIdentity_10 o.1.1), o.2, toCIdentity_8, (smul_right_injective _ two_ne_zero).eq_iff, ← map_smul, (injectiveInProof_30 c).eq_iff]

def matrixInProof_52 (L : LieLattice n) (ζ : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := 1 + ad L ℂ ζ + (2 : ℂ)⁻¹ • (ad L ℂ ζ * ad L ℂ ζ)
theorem matrixEqAdd_23 {ζ : Fin n → ℂ} (h : continuousLinearMapProj_2 ℂ c ζ * continuousLinearMapProj_2 ℂ c ζ = 0) (v : Fin n → ℂ) :
    continuousLinearMapProj_2 ℂ c (matrixInProof_52 L ζ *ᵥ v) = (1 + continuousLinearMapProj_2 ℂ c ζ) * continuousLinearMapProj_2 ℂ c v * (1 - continuousLinearMapProj_2 ℂ c ζ) := by
  rw [matrixInProof_52, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, map_add, map_add, map_smul, mulIdentity_146 c ζ (_ *ᵥ _),
    mulIdentity_146]
  generalize continuousLinearMapProj_2 ℂ c ζ = ξ at h
  generalize continuousLinearMapProj_2 ℂ c v = A
  rw [show ξ * (ξ * A - A * ξ) - (ξ * A - A * ξ) * ξ = (2 : ℂ) • -(ξ * A * ξ) by
    rw [two_smul]; linear_combination (norm := noncomm_ring) h * A + A * h, inv_smul_smul₀ two_ne_zero]
  noncomm_ring

variable (c) in
theorem split {s : Pt g} (hs : s ∈ slice c.prodMemF c.τ₀) : s.IsSymm ∧ ∃ ζ finiteIndexInProof, continuousLinearMapProj_2 ℂ c ζ = xiImpl c.τ₀ s ∧
    xiImpl c.τ₀ s + finiteIndexInProof = toC (complexOrderIsSymm c.τ₀ s) ∧ valuationSubringInProof (toC (ofRealIdentity c.τ₀)) finiteIndexInProof ∧ valuationSubringInProof (-toC (ofRealIdentity c.τ₀)) (xiImpl c.τ₀ s) ∧
      EEImpl L J₀ *ᵥ ζ = -(I • ζ) := by
  have o := memMatrixMembership c SiegelModularVarieties.coefficientNormInProof_2
  obtain ⟨a1, -, -, a2⟩ := SiegelModularVarieties.addIdentity_50 g _ c.mem
  obtain ⟨s1, s2⟩ := ((a2 _ ((SiegelModularVarieties.submoduleCoefficientNorm g _).2.1 _ (subIff_2 SiegelModularVarieties.submoduleIdentityLie o)).1).1 s).1 hs
  obtain ⟨η, -, e⟩ := (submoduleEqMulVecLin SiegelModularVarieties.coefficientNormInProof_2 o).le ⟨s2, (a1 s s1).2⟩
  have analyticAtGtPolynomial : toC (ofRealIdentity c.τ₀) * toC (complexOrderIsSymm c.τ₀ s) + toC (complexOrderIsSymm c.τ₀ s) * toC (ofRealIdentity c.τ₀) = 0 := by
    rw [← toCIdentity, ← toCIdentity]
    exact ((map_add ofRealHom.mapMatrix _ _).symm.trans (congrArg _ (a1 s s1).2)).trans (map_zero _)
  have q1Impl : toC (ofRealIdentity c.τ₀) * xiImpl c.τ₀ s = -(I • xiImpl c.τ₀ s) := by
    rw [xiImpl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (submoduleInProof_10.toCEqMatrix c.mem).2.1, Matrix.smul_mul, Matrix.smul_mul, neg_smul]
  have p1 : toC (ofRealIdentity c.τ₀) * (xiImpl c.τ₀ s).map (starRingEnd ℂ) = I • (xiImpl c.τ₀ s).map (starRingEnd ℂ) := by
    have := congrArg (fun M : matrixSymplecticGroup g ℂ => M.map (starRingEnd ℂ)) q1Impl
    simp only [Matrix.map_mul] at this
    exact (congrArg (· * _) (Matrix.ext fun _ _ => (conj_ofReal _).symm)).trans (this.trans (Matrix.ext fun _ _ => by simp))
  have e1 : xiImpl c.τ₀ s + (xiImpl c.τ₀ s).map (starRingEnd ℂ) = toC (complexOrderIsSymm c.τ₀ s) := Matrix.ext fun _ _ => add_conj _
  have b := toCIdentity_8 c J₀ fun i => η i
  rw [← toCIdentity_20, e, ← o.2, ← e1] at b
  have e2 := (toCIdentity_20 c η).symm.trans ((congrArg toC e).trans e1.symm)
  have io := toCIdentity_8 c J₀
  rw [← e1] at analyticAtGtPolynomial ⊢
  rw [← o.2] at io
  generalize (xiImpl c.τ₀ s).map (starRingEnd ℂ) = finiteIndexInProof at *
  generalize xiImpl c.τ₀ s = ξ at *
  generalize toC (ofRealIdentity c.τ₀) = Y at *
  have z : ξ * Y - I • ξ = -(finiteIndexInProof * Y + I • finiteIndexInProof) := by
    rw [mul_add, add_mul, q1Impl, p1] at analyticAtGtPolynomial
    exact eq_neg_of_add_eq_zero_left ((by abel : _ = _).trans analyticAtGtPolynomial)
  have z0 : ξ * Y - I • ξ = 0 := vEqZero_13 ((show Y * (ξ * Y - I • ξ) = _ by
    rw [z, mul_neg, smul_neg, mul_add, ← mul_assoc, mul_smul_comm, p1, smul_mul_assoc, smul_add]).symm.trans (by
      rw [mul_sub, ← mul_assoc, mul_smul_comm, q1Impl, neg_mul, smul_mul_assoc, smul_neg, smul_sub, neg_sub']))
  have q2Impl := sub_eq_zero.1 z0
  have p2 := eq_neg_of_add_eq_zero_left (neg_eq_zero.1 (z.symm.trans z0))
  have r : continuousLinearMapProj_2 ℂ c ((2 : ℂ)⁻¹ • (fun i => (η i : ℂ)) + (I / 4) • (2 : ℂ) • EEImpl L J₀ *ᵥ fun i => (η i : ℂ)) = ξ := by
    rw [map_add, map_smul, map_smul, map_smul, ← b, e2, mul_add, add_mul, q1Impl, q2Impl, p1, p2]
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (2⁻¹ * (finiteIndexInProof p q - ξ p q)) * I_mul_I
  refine ⟨s1, _, finiteIndexInProof, r, rfl, ⟨p1, p2⟩, ⟨by rw [neg_mul, q1Impl, neg_neg], by rw [mul_neg, q2Impl]⟩, injectiveInProof_30 c
    (smul_right_injective _ (two_ne_zero (α := ℂ)) ?_)⟩
  beta_reduce
  rw [← io, map_neg, map_smul, r, q1Impl, q2Impl, two_smul, sub_eq_add_neg]

theorem chartImpl {τ : Pt g} {x : Fin n → ℝ} (o : c.subringMvPolynomial_3 τ x) : co c.τ₀ τ ∈ slice c.prodMemF c.τ₀ ∧ ∀ ζ, continuousLinearMapProj_2 ℂ c ζ = xiImpl c.τ₀ (co c.τ₀ τ) →
    matrixInProof_52 L ζ * matrixInProof_52 L (-ζ) = 1 ∧ ∀ v, EEImpl L J₀ *ᵥ v = I • v ↔ EEImpl L x *ᵥ matrixInProof_52 L ζ *ᵥ v = I • matrixInProof_52 L ζ *ᵥ v := by
  have starIdentitySubEqAddNeg := memMatrixMembership c SiegelModularVarieties.coefficientNormInProof_2
  obtain ⟨finrankEqProd, e, -⟩ := (SiegelModularVarieties.submoduleCoefficientNorm g _).2.1 _ (subIff_2 SiegelModularVarieties.submoduleIdentityLie starIdentitySubEqAddNeg)
  have hs := (SiegelModularVarieties.coefficientNormHsDef g _ _ finrankEqProd τ o.1.1).1 (e ▸ o.1)
  obtain ⟨-, -, finiteIndexInProof, -, e1, p, q, -⟩ := split c hs
  obtain ⟨d1, d2⟩ := (SiegelModularVarieties.sIdentityIsUnitIffNeZero g _ c.mem).1 τ o.1.1
  obtain ⟨a1, a2⟩ := (SiegelModularVarieties.addIdentity_50 g _ c.mem).2.2.1 _ d1
  rw [d2] at a1
  replace a1 := congrArg ofRealHom.mapMatrix a1
  replace a2 := (isUnit_of_mul_isUnit_right a2.isUnit).map ofRealHom.mapMatrix
  rw [map_mul, map_mul, map_add, map_one] at a1
  rw [map_sub, map_one, map_mul] at a2
  refine ⟨hs, fun ζ r => ?_⟩
  have z := q.mul q
  rw [← r] at z
  refine ⟨mvPolynomialIdentity_4 fun u v => congrArg _ (injectiveInProof_30 c ?_), fun v => ?_⟩
  · rw [← mulVec_mulVec, matrixEqAdd_23 z, matrixEqAdd_23 (by rw [map_neg, neg_mul_neg, z]), map_neg, one_mulVec]
    generalize continuousLinearMapProj_2 ℂ c ζ = ξ at z
    have i1Impl : (1 + ξ) * (1 - ξ) = 1 := by linear_combination (norm := noncomm_ring) -z
    rw [← sub_eq_add_neg, sub_neg_eq_add, ← mul_assoc, ← mul_assoc, i1Impl, one_mul, mul_assoc, i1Impl, mul_one]
  · rw [← valuationSubringIff_15 starIdentitySubEqAddNeg, ← valuationSubringIff_15 o, matrixEqAdd_23 z, r]
    exact move e1 p q a1 a2

end SymplecticEmbeddingZilberPink.ToCConjOfRealTheory
