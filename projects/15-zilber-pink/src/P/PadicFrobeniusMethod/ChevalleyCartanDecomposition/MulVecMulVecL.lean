import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.LocCondition
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.MemSInfVecMulEqSum
import P.PureShimuraVarieties.SymplecticEmbeddings.TopologicalClosureCosSqArctan
import P.PureShimuraVarieties.AdelicGaloisAction.IsAlgebraicFinrankBoundMap
import P.PureShimuraVarieties.AdelicGaloisAction.Cardinal

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.SplitTorusWeights
open Matrix PureShimura.L PureShimura.ChevalleyGroups PureShimura.LT.A PadicFrobenius Complex
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Decompositions (subMemSubmodule logBound_4)
open matrixInProof_3 (idealEqFinrank algebraicIndependentEqZero)
variable {n N m l l₀ : ℕ} {L : LieLattice n} {L' : LieLattice N} {L'' : LieLattice m} {Q : Matrix (Fin N) (Fin n) ℂ}

theorem algebraMapIdentity_5 {c : ℂ} (h : ∀ σ : valuationSubringArithmeticAction, σ c = c) : ∃ q : ℚ, (q : ℂ) = c := PureShimura.GaloisActionOnPoints.CosAddSinAddTheory.aIdentity_6 (SiegelModularVarieties.F.isAlgebraicFinrankBoundMap SiegelModularVarieties.F.cardinalInProof) h
variable (L L' Q) in
def matrixInProof_25 : Prop := ∀ x y, Q *ᵥ B L x y = B L' (Q *ᵥ x) (Q *ᵥ y)
theorem matrixIff_3 : matrixInProof_25 L L' Q ↔ ∀ x, Q * ad L ℂ x = ad L' ℂ (Q *ᵥ x) * Q := forall_congr' fun x =>
  (ext_iff_mulVec.trans (forall_congr' fun y => by rw [fderivIdentityEvalEq, fderivIdentityEvalEq, mulVec_mulVec, mulVec_mulVec])).symm
theorem matrixInProof_25.mul {Q' : Matrix (Fin m) (Fin N) ℂ} (a : matrixInProof_25 L' L'' Q') (b : matrixInProof_25 L L' Q) : matrixInProof_25 L L'' (Q' * Q) := fun x y => by
  rw [← mulVec_mulVec, b, a, mulVec_mulVec, mulVec_mulVec]
theorem matrixInProof_25.map (a : matrixInProof_25 L L' Q) (σ : valuationSubringArithmeticAction) : matrixInProof_25 L L' (Q.map σ) := fun x y => by
  rw [← xIdentity_8 σ x, ← xIdentity_8 σ y, ← mulVecDotProductEq_2, ← mulVecDotProductEq_5, ← mulVecDotProductEq_5, ← mulVecDotProductEq_5, a, mulVecDotProductEq_2]
theorem matrixInProof_25.fderivIdentity {L' : LieLattice n} {P P' : FlipCondition n ℂ} (a : matrixInProof_25 L L' P) (e : P * P' = 1) : matrixInProof_25 L' L P' := fun x y => by
  rw [← one_mulVec (B L _ _), ← mul_eq_one_comm.1 e, ← mulVec_mulVec, a, mulVec_mulVec x, mulVec_mulVec y, e, one_mulVec, one_mulVec]
theorem mapZeroMatrixIffMem {H : SingleSubmoduleSpanCoprimeData N l} {x} (σ : valuationSubringArithmeticAction) (h : x ∈ MatrixConditionCondition H) : S σ x ∈ MatrixConditionCondition H := fun i f => (congrArg σ (h i f)).trans (map_zero σ)
theorem MatrixStdSurjectiveProjectionData.map {H : SingleSubmoduleSpanCoprimeData N l} {H₀ : SingleSubmoduleSpanCoprimeData n l₀} (q : MatrixStdSurjectiveProjectionData H H₀ Q) (σ : valuationSubringArithmeticAction) : MatrixStdSurjectiveProjectionData H H₀ (Q.map σ) :=
  ⟨q.σ, q.σ₀, matrixIff_3.1 (matrixInProof_25.map q.colIdentity σ), fun v => let ⟨w, e⟩ := q.surjectiveMulVec (S σ.symm v); ⟨S σ w, by rw [← mulVecDotProductEq_5, e, xIdentity_8]⟩,
    fun x h => by rw [← xIdentity_8 σ x, ← mulVecDotProductEq_5]; exact mapZeroMatrixIffMem σ (q.aevalIff_3 _ (mapZeroMatrixIffMem _ h))⟩
theorem subalgebraInProof_5.map {π} (h : subalgebraInProof_5 L π) (σ : valuationSubringArithmeticAction) : subalgebraInProof_5 L (π.map σ) := fun x => ext_iff_mulVec.2 fun y => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← fderivIdentityEvalEq, ← fderivIdentityEvalEq, ← xIdentity_8 σ x, ← xIdentity_8 σ y, ← mulVecDotProductEq_2, ← mulVecDotProductEq_5, ← mulVecDotProductEq_5, h.r, mulVecDotProductEq_2]
theorem subalgebraInProof_5.cjImpl {π P P' : FlipCondition n ℂ} {L' : LieLattice n} (h : subalgebraInProof_5 L π) (a : matrixInProof_25 L L' P) (e : P * P' = 1) : subalgebraInProof_5 L' (P * π * P') :=
  fun x => ext_iff_mulVec.2 fun y => by
    simp only [← mulVec_mulVec, ← fderivIdentityEvalEq]
    rw [a.fderivIdentity e, h.r, a, mulVec_mulVec x, e, one_mulVec]
theorem mulNonsingInvIsUnitIffIsUnitDet : SubgroupTopCondition_4 := fun D C g => by
  obtain ⟨σ, u, -, hm, c⟩ := g.derivationEqTop
  have e := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 u)
  rw [M.submoduleEqIntegralBound] at c
  have k : ∀ x, g.P₀ *ᵥ x ∈ integralBound g.𝔱 ↔ x ∈ MatrixConditionCondition g.H₀ := fun x => ⟨fun a => xMembership_18 σ fun h b => mulVec_injective_of_isUnit u (by
    rw [matrixIff_3.2 hm, M.integralBoundEqZero_2 g.factorialBound _ (c h b) _ a, mulVec_zero]), c x⟩
  refine ⟨g.factorialBound, σ, u, hm, k, fun τ => ⟨σ, σ, matrixIff_3.1 (((matrixIff_3.2 hm).fderivIdentity e).mul ((matrixIff_3.2 hm).map τ)), mulVec_surjective_iff_isUnit.2
    ((IsUnit.of_mul_eq_one_right _ e).mul (u.map τ.toRingHom.mapMatrix)), fun x a => (k _).1 ?_⟩⟩
  rw [mulVec_mulVec, ← mul_assoc, e, one_mul, ← xIdentity_8 τ x, ← mulVecDotProductEq_5]
  exact M.integralBoundMembership_6 τ (c _ (mapZeroMatrixIffMem _ a))

variable {D : Dt} {s : PadicFrobenius.submoduleInProof_7} {y y' : MatrixMvPolynomialCondition D.n ℝ} {E : Matrix (Fin s.s.N) (Fin D.n) ℂ} {g : FlipCondition s.s.N ℂ}
variable (s y E) in
structure frameInProof : Prop where
  surjectiveMulVec : Function.Surjective E.mulVec
  lm : matrixInProof_25 D.L s.H.L E
  ker : ∀ x, E *ᵥ x = 0 ↔ ∀ y' ∈ D.X, D.ofRealIdentity_2 y' *ᵥ x = 0
  rk : (E * D.natDegreeNeEval_2 y).rank = s.s.m
  up : ∀ x, E *ᵥ D.natDegreeNeEval_2 y *ᵥ x ∈ submoduleInProof_108 s.H ℂ (Bp s.μ) ∧ E *ᵥ (1 - D.pm y) *ᵥ x ∈ submoduleInProof_108 s.H ℂ (Bp (-s.μ))ᶜ
theorem matrixIffFrame : matrixInProof_3.Frame s.s y E ↔ frameInProof s y E := by
  have r : E.rank = s.s.N ↔ Function.Surjective E.mulVec :=
    ⟨fun h => LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range E.mulVecLin) (h.trans (by simp))),
      fun h => by rw [Matrix.rank, LinearMap.range_eq_top.2 h]; simp⟩
  have v : ∀ (A : FlipCondition D.n ℂ) a, E a ᵥ* A = 0 ↔ ∀ x, (E *ᵥ A *ᵥ x) a = 0 := fun A a =>
    dotProduct_eq_zero_iff.symm.trans (forall_congr' fun x => by rw [← dotProduct_mulVec]; rfl)
  have w1Impl : ∀ a, s.s.w a ≠ 2 ↔ s.H.wt a ∉ Bp s.μ := fun a => by
    have := s.hH.2.2 a; have := (s.s.w a).2
    simp only [Bp, Set.mem_setOf_eq, Ne, Fin.ext_iff]; omega
  have w2Impl : ∀ a, s.s.w a = 0 ↔ s.H.wt a ∉ (Bp (-s.μ))ᶜ := fun a => by
    have := s.hH.2.2 a
    simp only [Bp, Set.mem_compl_iff, Set.mem_setOf_eq, Fin.ext_iff, dotProduct_neg]; omega
  have submoduleExpSym : ∀ a, E a ᵥ* D.pm y = E a ↔ E a ᵥ* (1 - D.pm y) = 0 := fun a => by rw [vecMul_sub, vecMul_one, sub_eq_zero, eq_comm]
  simp only [matrixInProof_3.Frame, r, ← s.hH.2.1, ← matrixIff_3, w1Impl, w2Impl, submoduleExpSym, v]
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, fun x => ⟨fun i f => (e i).1 f x, fun i f => (e i).2 f x⟩⟩,
    fun f => ⟨f.1, f.2, f.3, f.4, fun i => ⟨fun a x => (f.5 x).1 i a, fun a x => (f.5 x).2 i a⟩⟩⟩
theorem frameInProof.mul (f : frameInProof s y E) (a : Lie.IsUnitCondition s.H.L g) (r : (g * E * D.natDegreeNeEval_2 y').rank = s.s.m)
    (u : ∀ x, (g * E) *ᵥ D.natDegreeNeEval_2 y' *ᵥ x ∈ submoduleInProof_108 s.H ℂ (Bp s.μ) ∧ (g * E) *ᵥ (1 - D.pm y') *ᵥ x ∈ submoduleInProof_108 s.H ℂ (Bp (-s.μ))ᶜ) : frameInProof s y' (g * E) :=
  ⟨fun v => by
    obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 a.1 v
    obtain ⟨w, rfl⟩ := f.surjectiveMulVec w
    exact ⟨w, (mulVec_mulVec _ _ _).symm⟩, (matrixIff_3.2 a.2).mul f.lm, fun x => by
      rw [← f.ker, ← mulVec_mulVec, (mulVec_injective_of_isUnit a.1).eq_iff' (mulVec_zero _)], r, u⟩
theorem frameInProof.cjImpl (f : frameInProof s y E) (a : Lie.IsUnitCondition s.H.L g) {G G' : FlipCondition D.n ℂ} (b : PureShimura.L.MvPolynomialIsHomogeneousCondition D.L G) (e : G * G' = 1) (c : comapIdentity y' = G *ᵥ comapIdentity y)
    (k : g * E = E * G') : frameInProof s y' (g * E) := by
  have t : G' * D.ofRealIdentity_2 y' = D.ofRealIdentity_2 y * G' := by rw [Dt.ofRealIdentity_2, b.fderivIdentity e, c, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]; rfl
  have t2 : G' * D.ofRealIdentity_2 y' ^ 2 = D.ofRealIdentity_2 y ^ 2 * G' := SemiconjBy.pow_right t 2
  have p1 : G' * D.natDegreeNeEval_2 y' = D.natDegreeNeEval_2 y * G' := by simp [Dt.natDegreeNeEval_2, mul_add, add_mul, t, t2]
  have p2 : G' * (1 - D.pm y') = (1 - D.pm y) * G' := by simp [Dt.pm, mul_sub, sub_mul, t, t2]
  refine f.mul a (by
    rw [k, Matrix.mul_assoc, p1, ← Matrix.mul_assoc, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_left_inverse e), f.rk]) fun x => ?_
  rw [k, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec x G', mulVec_mulVec x G', p1, p2, ← mulVec_mulVec, ← mulVec_mulVec]
  exact f.up _
theorem andSelfMemNhdsWithin {H : SingleSubmoduleSpanCoprimeData N l} {E : Matrix (Fin N) (Fin D.n) ℂ} (f : matrixInProof_25 D.L H.L E) {z} (e : E *ᵥ (-I • comapIdentity y) = z) (c : z ∈ MatrixConditionCondition H) (x a) :
    (E *ᵥ D.natDegreeNeEval_2 y *ᵥ x) a = (coeffGt H a z + coeffGt H a z ^ 2) / 2 * (E *ᵥ x) a ∧
      (E *ᵥ (1 - D.pm y) *ᵥ x) a = (2 + coeffGt H a z - coeffGt H a z ^ 2) / 2 * (E *ᵥ x) a := by
  have k : ∀ x, (E *ᵥ D.ofRealIdentity_2 y *ᵥ x) a = I * coeffGt H a z * (E *ᵥ x) a := fun x => by
    rw [mul_assoc, ← coeffGtIdentity c, ← e, ← f, map_smul, LinearMap.smul_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    simp [fderivIdentityEvalEq, Dt.ofRealIdentity_2]
  simp only [Dt.natDegreeNeEval_2, Dt.pm, sq, neg_mulVec, sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, one_mulVec, mulVec_neg, mulVec_sub,
    mulVec_add, mulVec_smul, Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, k]
  exact ⟨by linear_combination (-(coeffGt H a z + coeffGt H a z ^ 2) / 2 * (E *ᵥ x) a) * I_mul_I,
    by linear_combination (-(coeffGt H a z - coeffGt H a z ^ 2) / 2 * (E *ᵥ x) a) * I_mul_I⟩
theorem frameInProof.co (f : frameInProof s y E) (c : E *ᵥ (-I • comapIdentity y) ∈ MatrixConditionCondition s.H) : LstSubgroupCondition s.H s.μ (E *ᵥ (-I • comapIdentity y)) := by
  generalize e : E *ᵥ (-I • comapIdentity y) = z at *
  have k : ∀ a, (s.H.wt a ⬝ᵥ s.μ ≤ 0 → coeffGt s.H a z + coeffGt s.H a z ^ 2 = 0) ∧ (s.H.wt a ⬝ᵥ s.μ < 0 → coeffGt s.H a z = -1) := fun a => by
    obtain ⟨x, u⟩ := f.surjectiveMulVec (evalIdentity a)
    obtain ⟨p1, p2⟩ := andSelfMemNhdsWithin f.lm e c x a
    rw [u, show evalIdentity a a = 1 from Pi.single_eq_same _ _] at p1 p2
    have : s.H.wt a ⬝ᵥ s.μ ≤ 0 → coeffGt s.H a z + coeffGt s.H a z ^ 2 = 0 := fun b => by linear_combination 2 * (f.up x).1 a b.not_gt - 2 * p1
    exact ⟨this, fun b => by linear_combination (f.up x).2 a (not_not.2 (subgroupEquivEval.not_right.2 b.not_ge)) - p2 + this b.le / 2⟩
  refine ⟨c, fun a => ?_⟩
  obtain ⟨b, u⟩ := Decompositions.topInProof s.hH.1 a
  have v := k b
  rw [Decompositions.eqNegOfAddEqZeroRightNegDotProductEq u, scaleRootsPolynomial s.hH.1 c u] at v
  have := s.hH.2.2 a
  have := (s.s.w a).2
  rcases lt_trichotomy (s.H.wt a ⬝ᵥ s.μ) 0 with t | t | t
  · rw [(k a).2 t, show s.H.wt a ⬝ᵥ s.μ = -1 by omega]; simp
  · rw [t, Int.cast_zero]; linear_combination (k a).1 t.le / 2 - v.1 (by omega) / 2
  · rw [show s.H.wt a ⬝ᵥ s.μ = 1 by omega, Int.cast_one]; linear_combination -v.2 (by omega)

variable {𝔱 : CoeffConstantZeroCondition D.n} {H₀ : SingleSubmoduleSpanCoprimeData D.n l₀} {P : FlipCondition D.n ℂ}
namespace AlgebraicNumbersMatrixIntermediate
variable (d : AlgebraicNumbersMatrixIntermediate D 𝔱 H₀ P)
include d
theorem r : P * P⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 d.un)
theorem natDegreeEqQ : P⁻¹ * P = 1 := mul_eq_one_comm.1 d.r
theorem zMod_7 (x) : P *ᵥ P⁻¹ *ᵥ x = x := by rw [mulVec_mulVec, d.r, one_mulVec]
theorem mvPolynomialInProof_3 (x) : P⁻¹ *ᵥ P *ᵥ x = x := by rw [mulVec_mulVec, d.natDegreeEqQ, one_mulVec]
theorem valGt : matrixInProof_25 H₀.L D.L P := matrixIff_3.2 d.hm
theorem caImpl {x} (h : x ∈ integralBound 𝔱) : P⁻¹ *ᵥ x ∈ MatrixConditionCondition H₀ := (d.aevalIff_3 _).1 ((d.zMod_7 x).symm ▸ h)
theorem y0Impl (c : ℂ) : c • comapIdentity D.y₀ ∈ integralBound 𝔱 := Submodule.smul_mem _ _ (M.comapIdentityMemIntegralBound d.factorialBound.1.2.2)
theorem surjectiveMulVec (f : frameInProof s y E) : Function.Surjective (E * P).mulVec := fun v =>
  let ⟨w, e⟩ := f.surjectiveMulVec v; ⟨P⁻¹ *ᵥ w, by rw [← mulVec_mulVec, d.zMod_7, e]⟩
theorem matrixIffValGt (f : frameInProof s y E) (c : ∀ a ∈ 𝔱, AddSubgroupIsOpenDifferentiableOn s.H (E *ᵥ comapIdentity (isAdicCompleteIdeal a))) : MatrixStdSurjectiveProjectionData s.H H₀ (E * P) :=
  ⟨s.hH.1, d.σ, matrixIff_3.1 (f.lm.mul d.valGt), d.surjectiveMulVec f, fun x a => mulVec_mulVec x E P ▸
    M.integralBoundLeLinearMap (W := (MatrixConditionCondition s.H).comap E.mulVecLin) (fun t b => LT.comapIdentityIdentity_6 t ▸ c t b) ((d.aevalIff_3 x).2 a)⟩
theorem zModMulVecMulVecMem {H : SingleSubmoduleSpanCoprimeData N l} {E : Matrix (Fin N) (Fin D.n) ℂ} (q : MatrixStdSurjectiveProjectionData H H₀ (E * P)) {x} (h : x ∈ integralBound 𝔱) : E *ᵥ x ∈ MatrixConditionCondition H := by
  rw [← d.zMod_7 x, mulVec_mulVec]; exact q.aevalIff_3 _ (d.caImpl h)
theorem existsNumberFieldFinrank (nil : ForAllDataCharZeroCondition) (f : frameInProof s D.y₀ E) {b : Fin s.l → _} (hb : ∀ k, s.H.wt (b k) = Pi.single k 1) : ∃ g ∈ G s.H ⊤ (⊤ : Subring ℂ),
    frameInProof s D.y₀ (g * E) ∧ MatrixStdSurjectiveProjectionData s.H H₀ (g * E * P) ∧ ∃ t : Fin s.l → _, ∀ k, (g * E * P) (b k) (t k) = 1 := by
  have σ := s.hH.1
  have γ := (mvPolynomialInProof_10 σ).1
  obtain ⟨k, k1Impl, q⟩ := existsSubring_16 nil σ d.σ (matrixIff_3.1 (f.lm.mul d.valGt)) (d.surjectiveMulVec f)
  rw [← Matrix.mul_assoc] at q
  have c := d.zModMulVecMulVecMem q (d.y0Impl (-I))
  have lm := (matrixIff_3.2 (γ.lieInProof_4 k1Impl).2).mul f.lm
  have injectiveIdentity : ∀ v, ∃ x, (k * E) *ᵥ x = v := fun v => let ⟨x, e⟩ := q.surjectiveMulVec v; ⟨P *ᵥ x, (mulVec_mulVec _ _ _).trans e⟩
  have p := andSelfMemNhdsWithin lm rfl c
  have c3Impl : ∀ a, coeffGt s.H a ((k * E) *ᵥ (-I • comapIdentity D.y₀)) ∈ ({0, 1, -1} : Set ℂ) := fun a => by
    obtain ⟨x, e⟩ := injectiveIdentity (evalIdentity a)
    obtain ⟨m, u, v⟩ := LT.mulEqDiagonal_2 D.mem (x := P *ᵥ evalIdentity (q.row a).choose) (fun z => evalIdentityNeZero_3 (by rw [← d.mvPolynomialInProof_3 (evalIdentity _), z, mulVec_zero])) (by
      rw [← d.zMod_7 (comapIdentity _), ← fderivIdentityEvalEq, ← d.valGt, evalIdentityEqCoeffGt (d.caImpl (M.comapIdentityMemIntegralBound d.factorialBound.1.2.2)), mulVec_smul])
    rw [← d.zMod_7 (-I • _), mulVec_mulVec, ← q.existsNeZeroInjective (d.caImpl (d.y0Impl _)) (q.row a).choose_spec, mulVec_smul, map_smul, v, smul_eq_mul, ← mul_assoc]
    obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = -1 := by rw [abs_le] at u; omega
    all_goals simp
  generalize (k * E) *ᵥ (-I • comapIdentity D.y₀) = z at *
  obtain ⟨ν, v⟩ := coeffGtIdentity_4 σ c fun a => by
    rcases c3Impl a with t | t | t
    exacts [⟨0, by simpa using t⟩, ⟨1, by simpa using t⟩, ⟨-1, by simpa using t⟩]
  replace c3Impl : ∀ a, s.H.wt a ⬝ᵥ ν = 0 ∨ s.H.wt a ⬝ᵥ ν = 1 ∨ s.H.wt a ⬝ᵥ ν = -1 := fun a => by
    have := c3Impl a
    simp only [v, Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact_mod_cast this
  obtain ⟨ρ, r1, r2, -⟩ := σ.refine s.μ
  obtain ⟨ρ', addBound, zMod_4, -⟩ := σ.refine ν
  obtain ⟨k', k2Impl, e⟩ := Decompositions.mulEqOne γ.toTwoFamGenSymData k1Impl
  obtain ⟨u, u1, w, ⟨w1Impl, ω, w2Impl, -⟩, u', primrecGtUnpair, rfl⟩ := γ.submonoidEqMul (fun a b _ => r1 a b) (fun a b _ => addBound a b) k2Impl
  obtain ⟨x, x1, e1⟩ := Decompositions.invInv γ.toTwoFamGenSymData u1
  obtain ⟨x', x2Impl, e2⟩ := Decompositions.invInv γ.toTwoFamGenSymData primrecGtUnpair
  have y1Impl := gMembership_3 (γ.submoduleBound_7 (C := addSubgroupLam s.μ) (fun a _ b => r2 a b.2) x1).2
  have y2 := gMembership_3 (γ.submoduleBound_7 (C := addSubgroupLam ν) (fun a _ b => zMod_4 a b.2) x2Impl).2
  have key : ∀ a b, x' *ᵥ (k * E) *ᵥ a = (k * E) *ᵥ b → (w * k * E) *ᵥ a = x *ᵥ E *ᵥ b := fun a b t => by
    rw [← one_mulVec (E *ᵥ b), ← mul_eq_one_comm.1 e, ← mulVec_mulVec _ _ k, mulVec_mulVec b, ← t, mulVec_mulVec _ _ x', mul_assoc _ u', e2,
      mul_one, mulVec_mulVec _ x, ← mul_assoc, mul_eq_one_comm.1 e1, one_mul, mulVec_mulVec, Matrix.mul_assoc]
  have a1 := γ.lieInProof_4 (mul_mem w1Impl k1Impl)
  have f1 : frameInProof s D.y₀ (w * k * E) := f.mul a1 (by
    rw [Matrix.mul_assoc, rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 a1.1), f.rk]) fun a => by
      obtain ⟨b, t⟩ := injectiveIdentity (x' *ᵥ (k * E) *ᵥ D.natDegreeNeEval_2 D.y₀ *ᵥ a)
      obtain ⟨b', t'⟩ := injectiveIdentity (x' *ᵥ (k * E) *ᵥ (1 - D.pm D.y₀) *ᵥ a)
      have m := y2.1 ((k * E) *ᵥ D.natDegreeNeEval_2 D.y₀ *ᵥ a) fun i j => by
        rcases c3Impl i with o | o | o <;> simp [(p a i).1, v, o, Bp] at j ⊢
      have m' := y2.2 ((k * E) *ᵥ (1 - D.pm D.y₀) *ᵥ a) fun i j => by
        rcases c3Impl i with o | o | o <;> simp [o, Bp] at j
        norm_num [(p a i).2, v, o]
      rw [key _ (D.natDegreeNeEval_2 D.y₀ *ᵥ b) (funext fun i => by
          have := m i
          rw [(p b i).1, t]
          rcases c3Impl i with o | o | o <;> simp_all only [Bp, Set.mem_setOf_eq] <;> norm_num at this ⊢ <;> exact this),
        key _ ((1 - D.pm D.y₀) *ᵥ b') (funext fun i => by
          have := m' i
          rw [(p b' i).2, t']
          rcases c3Impl i with o | o | o <;> simp_all only [Bp, Set.mem_setOf_eq, Set.mem_compl_iff, dotProduct_neg] <;> norm_num at this ⊢ <;>
            exact this)]
      exact ⟨y1Impl.1 _ (f.up b).1, y1Impl.2 _ (f.up b').2⟩
  have q1Impl := q.mul (γ.lieInProof_4 w1Impl) (mulIff_4.2 fun a b i j => w2Impl a b fun o => i (by rw [o, show s.H.wt b = 0 from j, map_zero]; rfl))
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc] at q1Impl
  choose t ht using q1Impl.row
  obtain ⟨v', hvImpl⟩ : ∃ v : Fin s.l → ℂˣ, ∀ j, v j * (w * k * E * P) (b j) (t (b j)) = 1 :=
    ⟨fun j => (Units.mk0 _ (ht (b j)))⁻¹, fun j => inv_mul_cancel₀ (ht (b j))⟩
  have t1 := Decompositions.logBoundMemSubring (H := s.H) v'
  have a2 := γ.lieInProof_4 (gMembership (Λ := ⊤) t1)
  have mvPolynomialIff : ∀ T, logBound_4 s.H v' ∈ intermediateFieldAlgebraicClosure s.H ℂ T := fun T => mulIff_4.2 fun a b i j =>
    diagonal_apply_ne _ fun o => i (o ▸ j)
  refine ⟨_, mul_mem (gMembership t1) (mul_mem w1Impl k1Impl), ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_assoc _ _ P]
  refine ⟨f1.mul a2 (by rw [Matrix.mul_assoc, rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 a2.1), f1.rk]) fun a => ?_,
    q1Impl.mul a2 (mvPolynomialIff _), t ∘ b, fun j => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec _ (logBound_4 _ _)]
    exact ⟨mvPolynomialIff _ _ (f1.up a).1, mvPolynomialIff _ _ (f1.up a).2⟩
  · rw [logBound_4, diagonal_mul, hb, Decompositions.singleIdentity_13]
    exact hvImpl j
theorem tor {g g' : FlipCondition D.n ℂ} (a : matrixInProof_25 D.L D.L g) (e : g * g' = 1) (f : ∀ x ∈ integralBound 𝔱, g *ᵥ x = x) : ∃ u, g * P = P * logBound_4 H₀ u := by
  have h := matrixIff_3.1 ((d.valGt.fderivIdentity d.r).mul (a.mul d.valGt))
  obtain ⟨y, m, -, r⟩ := idealMemAdjoin d.σ
  obtain ⟨u, -, k⟩ := Decompositions.coeffIff.1 ((mvPolynomialInProof_10 d.σ).2.tor (A := ⊤) h (g' := P⁻¹ * (g' * P)) (by
    rw [mul_assoc, mul_assoc, ← mul_assoc P, d.r, one_mul, ← mul_assoc g, e, one_mul, d.natDegreeEqQ]) (fun i j z => by_contra fun o => z
      (sub_eq_zero.2 (r _ _ ((mvPolynomialEqInr (d₀ := (coeffGt H₀ · y)) (d := (coeffGt H₀ · y))).1 (by
        rw [← diagonalIdentity_3 m, h, ← mulVec_mulVec, ← mulVec_mulVec, f _ ((d.aevalIff_3 y).2 m), d.mvPolynomialInProof_3]) i j o).symm))) fun _ => trivial)
  exact ⟨u, by rw [← k, ← mul_assoc, d.r, one_mul]⟩
end AlgebraicNumbersMatrixIntermediate

end PureShimura.PadicEtaleCharts.SplitTorusWeights
