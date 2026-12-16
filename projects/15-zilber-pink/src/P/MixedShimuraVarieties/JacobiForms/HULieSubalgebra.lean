import P.MixedShimuraVarieties.CutOutByForms.MatrixSubmoduleCompletionCondition
import P.MixedShimuraVarieties.ThetaFormComparison.ImLmToC
import P.MixedShimuraVarieties.JacobiForms.ArithmeticActionIdentity
import P.MixedShimuraVarieties.MixedSiegelBounds.ToColsToBlocksFromBlocks
import P.MixedShimuraVarieties.JacobiForms.LieBack
import P.MixedShimuraVarieties.MixedShimuraData.ToBlocksFromBlocksN
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.LowOnePoint

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.ArithmeticActionDenCondition
open Matrix Complex PureShimura PureShimura.L MixedShimura MixedShimura.S MixedShimura.ProjectiveVarietiesImpl
open SiegelModularVarieties (Pt matrixSymplecticGroup Lie ofRealIdentity pNeEval)
open OptimalSubvarieties (rootMultiplicityEqD boundedDegreeMembership detEqUniv matrixInProof_12 submoduleInProof_88)
open SymplecticEmbeddingZilberPink.B (continuousLinearMapProj_2 lowOnePoint castInProof_3 castInProof_10 xEqY_11 commuteInProof_5)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r g' m : ℕ} {D : Datum n} {μ₀ μ : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r}

def mvPolynomialIdentity_20 {R : Type} [Zero R] (A : matrixSymplecticGroup (g + r) R) (C : matrixSymplecticGroup g' R) : matrixSymplecticGroup (g + g' + (r + 0)) R := rootMultiplicityEqD (g := g') (r := 0) (g₁ := g) (r₁ := r) A C
section
variable {R : Type} [Field R] (A A' : matrixSymplecticGroup (g + r) R) (C C' : matrixSymplecticGroup g' R)
theorem addIdentity_815 : mvPolynomialIdentity_20 A C + mvPolynomialIdentity_20 A' C' = mvPolynomialIdentity_20 (A + A') (C + C') := OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.addIdentity_98 (g := g') (r := 0) A A' C C'
theorem subIdentity_320 : mvPolynomialIdentity_20 A C - mvPolynomialIdentity_20 A' C' = mvPolynomialIdentity_20 (A - A') (C - C') := OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.subIdentity_20 (g := g') (r := 0) A A' C C'
theorem zeroEq (t : R) : t • mvPolynomialIdentity_20 A C = mvPolynomialIdentity_20 (t • A) (t • C) := OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.matrixSmulApplyEq (g := g') (r := 0) A C t
theorem mulIdentity_420 : mvPolynomialIdentity_20 A C * mvPolynomialIdentity_20 A' C' = mvPolynomialIdentity_20 (A * A') (C * C') := OptimalSubvarieties.LT.ReindexApplyFromBlocksTheory.mulIdentity_100 (g := g') (r := 0) A A' C C'
theorem mulIdentityEq {S : Type} [Zero S] (f : R → S) (h : f 0 = 0) : (mvPolynomialIdentity_20 A C).map f = mvPolynomialIdentity_20 (A.map f) (C.map f) :=
  OptimalSubvarieties.LT.ReindexApplyFromBlocksTheory.surjectiveMapApplyEq (g := g') (r := 0) f h A C
variable {A A' C C'}
theorem aIdentity_202 (h : mvPolynomialIdentity_20 A C = mvPolynomialIdentity_20 A' C') : A = A' ∧ C = C' := OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.aIdentity_17 (g := g') (r := 0) h
end
theorem mulIdentity_453 {σ : Pt g'} : σ ∈ detEqUniv g' 0 ↔ σ ∈ pNeEval g' := ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
theorem isDomainIdeal (a : SubmoduleFrameSubalgebraEmbGraphData) {σ : Pt g'} (h : σ ∈ pNeEval g') : OptimalSubvarieties.grImpl (g := g') (r := 0) σ = matrixInProof_12 (ofRealIdentity σ) := by
  have := congrArg OptimalSubvarieties.coeffMembership (a.l.extInProof_9 g' 0 σ (mulIdentity_453.2 h)).2.2.1
  rw [((a.l.extInProof_7 g' 0).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1] at this
  refine Eq.trans ?_ this
  ext (i | i) (j | j) <;> rfl
theorem botBound_2 (𝔥 : Lie (g + r)) : OptimalSubvarieties.detNeAlgebraMap g ⊥ ≤ 𝔥 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨_, rfl, rfl⟩
  simpa using 𝔥.zero_mem)
theorem starIdentity {k : ℕ} {x : MatrixMvPolynomialCondition k ℝ} {A : Matrix (Fin k) (Fin n) ℂ} : comapIdentity ((2 : ℝ) • x) = A *ᵥ ((2 * I) • μ) ↔ comapIdentity x = A *ᵥ (I • μ) := by
  rw [mul_smul, mulVec_smul, show comapIdentity ((2 : ℝ) • x) = (2 : ℂ) • comapIdentity x from funext fun i => by simp [comapIdentity]]
  exact (smul_right_injective _ two_ne_zero).eq_iff

variable (e : RankMatrixCondition D μ₀ r B 𝔲) (c : SymplecticEmbeddingZilberPink.UniformlyEncardCondition B.D.L B.D.y₀ g' m)
theorem matrixEqComapIdentity_3 (x : MatrixMvPolynomialCondition B.D.n ℝ) : matrixInProof_12 (c.matrixInProof_73 x) = continuousLinearMapProj_2 ℂ c (comapIdentity ((2 : ℝ) • x)) + lowOnePoint ℂ c (comapIdentity c.t) := by
  rw [SymplecticEmbeddingZilberPink.B.cardEqAdd, ← map_smul]
  generalize (2 : ℝ) • x = y
  ext; simp [matrixInProof_12, castInProof_3, castInProof_10, Matrix.sum_apply, comapIdentity]
theorem addIdentity_896 (x w) : (continuousLinearMapProj_2 ℂ c x + lowOnePoint ℂ c w).map re = continuousLinearMapProj_2 ℝ c (re ∘ x) + lowOnePoint ℝ c (re ∘ w) := by
  ext; simp [castInProof_3, castInProof_10, Matrix.sum_apply]
theorem addIdentity_1270 (φ : ℂ →ₗ[ℚ] ℚ) (x w) : (continuousLinearMapProj_2 ℂ c x + lowOnePoint ℂ c w).map φ = continuousLinearMapProj_2 ℚ c (φ ∘ x) + lowOnePoint ℚ c (φ ∘ w) := by
  ext; simp [castInProof_3, castInProof_10, Matrix.sum_apply, mul_comm (x _), mul_comm (w _), ← Rat.smul_def, mul_comm (φ _)]
def dEqAdd (R : Type) [Field R] : (MatrixMvPolynomialCondition n R × MatrixMvPolynomialCondition m R) →ₗ[R] matrixSymplecticGroup (g + g' + (r + 0)) R where
  toFun p := mvPolynomialIdentity_20 (ex R e.ρ p.1) (continuousLinearMapProj_2 R c (mvPolynomialInProof_5 R e.α *ᵥ p.1) + lowOnePoint R c p.2)
  map_add' p q := by
    simp only [addIdentity_815, Prod.fst_add, Prod.snd_add, map_add, mulVec_add]
    exact congrArg _ (add_add_add_comm ..)
  map_smul' t p := by simp only [zeroEq, Prod.smul_fst, Prod.smul_snd, map_smul, mulVec_smul, smul_add, RingHom.id_apply]
theorem SubmoduleMatrixCondition_4 (x w) : dEqAdd e c ℚ (x, w) = mvPolynomialIdentity_20 (e.ρ x) (continuousLinearMapProj_2 ℚ c (e.α *ᵥ x) + lowOnePoint ℚ c w) := congrArg (mvPolynomialIdentity_20 · _) (piEqSumUnivMapSumEq e.ρ LinearMap.id x)
theorem addIdentityMapZeroEq (φ : ℂ →ₗ[ℚ] ℚ) (x w) : (dEqAdd e c ℂ (x, w)).map φ = dEqAdd e c ℚ (φ ∘ x, φ ∘ w) := by
  rw [SubmoduleMatrixCondition_4, ← piEqSumUnivMapSumEq, ← castHomIdentity_2, ← addIdentity_1270]; exact mulIdentityEq _ _ _ φ.map_zero
theorem lieDefMulIdentityEq_2 (x w y v) : ⁅dEqAdd e c ℚ (x, w), dEqAdd e c ℚ (y, v)⁆ = dEqAdd e c ℚ (ad D.L ℚ x *ᵥ y, 0) := by
  rw [Ring.lie_def, SubmoduleMatrixCondition_4, SubmoduleMatrixCondition_4, SubmoduleMatrixCondition_4, mulIdentity_420, mulIdentity_420, subIdentity_320, SymplecticEmbeddingZilberPink.B.addIdentity_90, (e.colIdentity x).2.2, mvPolynomialIdentity_56, map_zero, add_zero (continuousLinearMapProj_2 ℚ c _)]
theorem xEqY_34 {x w y v} (h : dEqAdd e c ℚ (x, w) = dEqAdd e c ℚ (y, v)) : x = y := by
  rw [SubmoduleMatrixCondition_4, SubmoduleMatrixCondition_4] at h
  exact inj e (aIdentity_202 h).1 (xEqY_11 c B.D.mem (commuteInProof_5 c w) (commuteInProof_5 c v) (aIdentity_202 h).2)
def EmbeddingDimAddSubgroupToOverData (D : Datum n) (U : CoeffConstantZeroCondition n) : Prop := ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U
theorem mulVecZeroLie : EmbeddingDimAddSubgroupToOverData D ⊤ := fun _ _ _ _ => trivial
theorem infinitePlaceDistinct : EmbeddingDimAddSubgroupToOverData D ⊥ := by rintro _ - _ rfl; exact mulVec_zero _
variable {U : CoeffConstantZeroCondition n} (u : EmbeddingDimAddSubgroupToOverData D U)
def hUImpl : Lie (g + g' + (r + 0)) := { (U.prod ⊤).map (dEqAdd e c ℚ) with
  lie_mem' := by
    rintro _ _ ⟨p, a, rfl⟩ ⟨q, b, rfl⟩
    exact ⟨(_, 0), ⟨u _ a.1 _ b.1, trivial⟩, (lieDefMulIdentityEq_2 e c p.1 p.2 q.1 q.2).symm⟩ }
theorem iffIntegralBoundSubmodule {A} : A ∈ hUImpl e c u ↔ ∃ x ∈ U, ∃ w, dEqAdd e c ℚ (x, w) = A :=
  ⟨fun ⟨p, a, h⟩ => ⟨p.1, a.1, p.2, h⟩, fun ⟨x, a, w, h⟩ => ⟨(x, w), ⟨a, trivial⟩, h⟩⟩
theorem integralBoundIffSubmodule {x w} : dEqAdd e c ℂ (x, w) ∈ OptimalSubvarieties.integralBound (hUImpl e c u) ↔ x ∈ submoduleInProof_88 ℂ (U : Set (MatrixMvPolynomialCondition n ℚ)) := by
  rw [OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.toCMemIntegralBound, fEqFinrank.iffSubmodule_2]
  refine forall_congr' fun φ => ?_
  rw [addIdentityMapZeroEq, iffIntegralBoundSubmodule]
  exact ⟨fun ⟨y, a, v, h⟩ => xEqY_34 e c h ▸ a, fun a => ⟨_, a, _, rfl⟩⟩
theorem integralBoundLeLinearMap : OptimalSubvarieties.integralBound (hUImpl e c u) ≤ LinearMap.range (dEqAdd e c ℂ) := Submodule.span_le.2 (by
  rintro _ ⟨_, ⟨p, -, rfl⟩, rfl⟩
  refine ⟨(ofRealIdentity_3 ℂ p.1, ofRealIdentity_3 ℂ p.2), mEqN fun φ => ?_⟩
  have k : ∀ {N} (x : MatrixMvPolynomialCondition N ℚ), φ ∘ ofRealIdentity_3 ℂ x = φ 1 • x := fun x => funext fun i =>
    (congrArg φ (Rat.smul_one_eq_cast ℂ _).symm).trans ((φ.map_smul _ _).trans (mul_comm _ _))
  rw [addIdentityMapZeroEq, k, k, ← Prod.smul_mk, map_smul, ← mvPolynomialIdentity_39, one_smul]; rfl)
variable (a : SubmoduleFrameSubalgebraEmbGraphData)
include a
theorem evalIffAeval : ∀ A ∈ hUImpl e c u, OptimalSubvarieties.LowLieCondition A := fun A h => by
  obtain ⟨x, -, w, rfl⟩ := (iffIntegralBoundSubmodule e c u).1 h
  obtain ⟨s, t, k⟩ := (e.colIdentity x).1
  rw [SubmoduleMatrixCondition_4]
  exact ⟨(OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.iffMatrixOneApply (g := g') (r := 0)).2 ⟨s, SymplecticEmbeddingZilberPink.B.toSubringInProof_3 c a.G.f.conjInProof_18 _ ((SymplecticEmbeddingZilberPink.B.addIff_7 c _).2 ⟨_, _, rfl⟩)⟩, t,
    (OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.lowIff_2 (g := g') (r := 0) t).2 ⟨k, fun j => j.elim0⟩⟩
variable {c} {τ : MatrixMvPolynomialCondition B.D.n ℝ → Pt g'} (natDegreeEqQ : PureShimuraBounds.B.KInProof c τ)
include natDegreeEqQ
theorem addEqComapIdentity (h : μ ∈ hermitianDomain D μ₀) : mvPolynomialPolynomial_3 e τ μ ∈ detEqUniv (g + g') (r + 0) ∧ OptimalSubvarieties.grImpl (mvPolynomialPolynomial_3 e τ μ) = dEqAdd e c ℂ ((2 * I) • μ, comapIdentity c.t) := by
  obtain ⟨x, p, q⟩ := vMembership_4 e h
  obtain ⟨k, -, k'⟩ := (a.l.lieCondition g r g' 0).1 (e.σ μ).1 (τ (e.σ μ).2)
  have o := natDegreeEqQ _ x.2
  have s := k.2 ⟨x.1, mulIdentity_453.2 o.1.1⟩
  refine ⟨s, (k' s).trans ?_⟩
  rw [isDomainIdeal a o.1.1, o.2, matrixEqComapIdentity_3, starIdentity.2 p, q]; rfl
theorem subIff_2 (h : μ ∈ hermitianDomain D μ₀) : OptimalSubvarieties.IntegralIdentityLogCondition (hUImpl e c u) (mvPolynomialPolynomial_3 e τ μ) ↔ μ ∈ submoduleInProof_88 ℂ (U : Set (MatrixMvPolynomialCondition n ℚ)) := by
  obtain ⟨p, q⟩ := addEqComapIdentity e a natDegreeEqQ h
  rw [OptimalSubvarieties.IntegralIdentityLogCondition, and_iff_right p, and_iff_right (evalIffAeval e c u a), q, integralBoundIffSubmodule, Submodule.smul_mem_iff _ (by simp)]
variable (pt : SymplecticEmbeddingZilberPink.FamIsAlgClosedCondition)
include pt
theorem gEqInl {T} (h : OptimalSubvarieties.IntegralIdentityLogCondition (hUImpl e c u) T) : T ∈ mvPolynomialPolynomial_3 e τ '' hermitianDomain D μ₀ := by
  obtain ⟨⟨ν, w⟩, k⟩ := integralBoundLeLinearMap e c u h.2.2
  obtain ⟨μ, rfl⟩ : ∃ μ, (2 * I) • μ = ν := ⟨(2 * I)⁻¹ • ν, smul_inv_smul₀ (by simp) _⟩
  obtain ⟨s, σ, rfl⟩ := OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.detEqFromCols (g := g') (r := 0) a.l.extInProof_9 h.1 k.symm
  obtain ⟨k1Impl, -, k2Impl⟩ := (a.l.lieCondition g r g' 0).1 s σ
  obtain ⟨m1, prodEqMul⟩ := k1Impl.1 h.1
  obtain ⟨p, q⟩ := aIdentity_202 (k.trans (k2Impl h.1))
  replace q := q.trans (isDomainIdeal a prodEqMul.2)
  obtain ⟨x, hx, o⟩ := pt g' _ m _ _ c B.D.mem σ ((OptimalSubvarieties.JacobiForms.U.arithmeticMem a.G.f.coefficientNormInProof_4).2 ⟨prodEqMul.2, (SymplecticEmbeddingZilberPink.B.toRMemSubmodule c _).2
    ⟨_, _, (congrArg (Matrix.map · re) q).symm.trans (addIdentity_896 c _ _)⟩⟩)
  have z := (castRingHomIdentity_3 e (μ := μ) (x := (s, x))).2 ⟨⟨m1, hx⟩, starIdentity.1 (xEqY_11 c B.D.mem (commuteInProof_5 c _) (commuteInProof_5 c _)
    (q.trans ((congrArg matrixInProof_12 o.2).trans (matrixEqComapIdentity_3 c x)))).symm, p.symm⟩
  refine ⟨μ, z.1, ?_⟩
  rw [mvPolynomialPolynomial_3, ← z.2]
  exact congrArg (boundedDegreeMembership (g := g') (r := 0) s) ((a.G.f.coefficientNormInProof_4 g').2.1 (natDegreeEqQ x hx).1.1 prodEqMul.2 ((natDegreeEqQ x hx).2.trans o.2.symm))
theorem evalDistinct (h : μ ∈ existsSurjectiveMapRingHom D μ₀ U) : OptimalSubvarieties.IntegralIdentityLogCondition (hUImpl e c u) (mvPolynomialPolynomial_3 e τ μ) ∧ OptimalSubvarieties.submoduleSubmodule (hUImpl e c u) (mvPolynomialPolynomial_3 e τ μ) = mvPolynomialPolynomial_3 e τ '' existsSurjectiveMapRingHom D μ₀ U := by
  have k := (subIff_2 e u a natDegreeEqQ h.1).2 h.2
  refine ⟨k, Set.ext fun T => k.submoduleSubmoduleIff.trans ⟨fun t => ?_, ?_⟩⟩
  · obtain ⟨ν, p, rfl⟩ := gEqInl e u a natDegreeEqQ pt t
    exact ⟨ν, ⟨p, (subIff_2 e u a natDegreeEqQ p).1 t⟩, rfl⟩
  · rintro ⟨ν, p, rfl⟩
    exact (subIff_2 e u a natDegreeEqQ p.1).2 p.2
theorem top (h : μ ∈ hermitianDomain D μ₀) : OptimalSubvarieties.IntegralIdentityLogCondition (hUImpl e c mulVecZeroLie) (mvPolynomialPolynomial_3 e τ μ) ∧ OptimalSubvarieties.submoduleSubmodule (hUImpl e c mulVecZeroLie) (mvPolynomialPolynomial_3 e τ μ) = mvPolynomialPolynomial_3 e τ '' hermitianDomain D μ₀ := by
  have k : existsSurjectiveMapRingHom D μ₀ ⊤ = hermitianDomain D μ₀ := Set.ext fun _ => and_iff_left (fEqFinrank.iffSubmodule_2.2 fun _ => trivial)
  exact k ▸ evalDistinct e mulVecZeroLie a natDegreeEqQ pt (k.ge h)
theorem pNeNatDegree_2 {𝔩 T} (h : OptimalSubvarieties.IntegralIdentityLogCondition 𝔩 T) (s : OptimalSubvarieties.submoduleSubmodule 𝔩 T ⊆ mvPolynomialPolynomial_3 e τ '' hermitianDomain D μ₀) :
    ∃ U, EmbeddingDimAddSubgroupToOverData D U ∧ (existsSurjectiveMapRingHom D μ₀ U).Nonempty ∧ OptimalSubvarieties.submoduleSubmodule 𝔩 T = mvPolynomialPolynomial_3 e τ '' existsSurjectiveMapRingHom D μ₀ U := by
  obtain ⟨U, hU'⟩ : ∃ U : CoeffConstantZeroCondition n, ∀ x, x ∈ U ↔ ∃ w, dEqAdd e c ℚ (x, w) ∈ 𝔩 := ⟨(𝔩.toSubmodule.comap (dEqAdd e c ℚ)).map (LinearMap.fst _ _ _),
    fun x => ⟨by rintro ⟨p, k, rfl⟩; exact ⟨p.2, k⟩, fun ⟨w, k⟩ => ⟨(x, w), k, rfl⟩⟩⟩
  have u : EmbeddingDimAddSubgroupToOverData D U := fun x p y q => let ⟨w, p⟩ := (hU' x).1 p; let ⟨v, q⟩ := (hU' y).1 q
    (hU' _).2 ⟨0, lieDefMulIdentityEq_2 e c x w y v ▸ 𝔩.lie_mem p q⟩
  have s' : OptimalSubvarieties.submoduleSubmodule 𝔩 T ⊆ mvPolynomialPolynomial_3 e τ '' existsSurjectiveMapRingHom D μ₀ U := fun T' t => by
    obtain ⟨ν, p, rfl⟩ := s t
    have := (h.submoduleSubmoduleIff.1 t).2.2
    rw [(addEqComapIdentity e a natDegreeEqQ p).2, OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.toCMemIntegralBound] at this
    exact ⟨ν, ⟨p, (Submodule.smul_mem_iff _ (show 2 * I ≠ 0 by simp)).1 (fEqFinrank.iffSubmodule_2.2 fun φ => (hU' _).2 ⟨_, addIdentityMapZeroEq e c φ _ _ ▸ this φ⟩)⟩, rfl⟩
  obtain ⟨μ, p, rfl⟩ := s' (OptimalSubvarieties.yMemSubmoduleSubmodule 𝔩 h.1)
  refine ⟨U, u, ⟨μ, p⟩, s'.antisymm ?_⟩
  obtain ⟨t1, t2⟩ := top e a natDegreeEqQ pt p.1
  obtain ⟨-, mt, finrankEqProd, nz, -, un⟩ := (a.l.extInProof_3 _ _).2.2 _ h.1
  obtain ⟨-, u1, primrecGtUnpair, -⟩ := un ⊥ (by rintro _ rfl; exact isSymm_zero)
  have hDepthEqBy := fun 𝔩 h => (a.l.extInProof_12 (g + g') (r + 0) 𝔩 (mvPolynomialPolynomial_3 e τ μ) h).2.2.2.1
  have ce : ∀ A ∈ hUImpl e c mulVecZeroLie, ∀ Z ∈ hUImpl e c infinitePlaceDistinct, ⁅A, Z⁆ = 0 := fun A p Z q => by
    obtain ⟨x, -, w, rfl⟩ := (iffIntegralBoundSubmodule e c _).1 p
    obtain ⟨_, rfl, v, rfl⟩ := (iffIntegralBoundSubmodule e c _).1 q
    rw [lieDefMulIdentityEq_2, mulVec_zero]; exact map_zero _
  have z1Impl := (nz _ (evalIffAeval e c infinitePlaceDistinct a)).2 ((mt _ t1.2.2).trans fun A p =>
    (LieSubalgebra.mem_normalizer_iff _ _).2 fun Z q => ce A p Z q ▸ zero_mem _)
  have z2Impl := ((hDepthEqBy _ z1Impl _ u1).2.2.2.1.1 fun T t => by
    obtain ⟨ν, q, rfl⟩ := t2.le (OptimalSubvarieties.submoduleSubmoduleInclusion (show hUImpl e c infinitePlaceDistinct ≤ hUImpl e c mulVecZeroLie from fun _ ⟨p, _, k⟩ => ⟨p, ⟨trivial, trivial⟩, k⟩) _ t)
    have := t.2
    rw [(addEqComapIdentity e a natDegreeEqQ q).2, (addEqComapIdentity e a natDegreeEqQ p.1).2, ← map_sub, Prod.mk_sub_mk, integralBoundIffSubmodule, ← smul_sub, Submodule.smul_mem_iff _ (by simp),
      fEqFinrank.iffSubmodule_2] at this
    rw [sub_eq_zero.1 (xEqZero_5 this)]
    exact OptimalSubvarieties.yMemSubmoduleSubmodule _ h.1).trans ((OptimalSubvarieties.minpolyIdentityBound inf_le_right _).trans primrecGtUnpair.le)
  obtain ⟨y1Impl, y2⟩ := (hDepthEqBy _ (hDepthEqBy _ (finrankEqProd _ h).1 _ (finrankEqProd _ t1).1).1 _ z1Impl).2.2.2.2 fun Z q => (LieSubalgebra.mem_normalizer_iff _ _).2 fun A p => by
    rw [← lie_skew, ce A p.2 Z q, neg_zero]; exact zero_mem _
  rw [finrank_bot] at z2Impl
  rw [← (evalDistinct e u a natDegreeEqQ pt p).2]
  refine (OptimalSubvarieties.submoduleSubmoduleInclusion (fun A k => ?_) _).trans ((hDepthEqBy _ y1Impl _ (finrankEqProd _ h).1).2.2.2.1.2
    (le_trans (by omega) (OptimalSubvarieties.minpolyIdentityBound (le_inf le_sup_left inf_le_left) _)))
  obtain ⟨x, k', w, rfl⟩ := (iffIntegralBoundSubmodule e c u).1 k
  obtain ⟨v, k⟩ := (hU' x).1 k'
  rw [show (x, w) = (x, v) + (0, w - v) by simp, map_add]
  exact add_mem ((le_sup_left : _ ≤ _ ⊔ hUImpl e c infinitePlaceDistinct) ⟨k, _, ⟨trivial, trivial⟩, rfl⟩)
    ((le_sup_right : _ ≤ (𝔩 ⊓ hUImpl e c mulVecZeroLie) ⊔ _) ⟨(0, _), ⟨rfl, trivial⟩, rfl⟩)
end MixedShimuraBounds.ArithmeticActionDenCondition
