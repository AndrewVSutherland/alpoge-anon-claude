import P.MixedShimuraVarieties.MixedShimuraData.SubgroupZModSpanIdentityDerivation
import P.MixedShimuraVarieties.LieAlgebraLifts.ArithmeticAction
import P.MixedShimuraVarieties.LieAlgebraLifts.MkMulMkReindexAlgEquiv
import P.PureShimuraVarieties.HermitianSymmetricDomains.ScalarColumnImage

set_option autoImplicit false
noncomputable section
namespace MixedShimura.T
open Matrix PureShimura PureShimura.L PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition PureShimura.AdelicGaloisAction.arithmeticActionSubring
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 SubringIsHomogeneousOneData submoduleAddSubmonoid pNeEval)

section
variable {E F : Dt} {α : Matrix (Fin F.n) (Fin E.n) ℚ} {U : CoeffConstantZeroCondition E.n} {y : MatrixMvPolynomialCondition E.n ℝ} {z : MatrixMvPolynomialCondition F.n ℝ}
structure MatrixMulApplyCondition (E F : Dt) (α : Matrix (Fin F.n) (Fin E.n) ℚ) : Prop where
  inj : Function.Injective (matrixInProof_4 α).mulVecLin
  colIdentity : ∀ a b, α *ᵥ (ad E.L ℚ a *ᵥ b) = ad F.L ℚ (α *ᵥ a) *ᵥ (α *ᵥ b)
variable (h : MatrixMulApplyCondition E F α)
include h
theorem MatrixMulApplyCondition.zModIff : matrixInProof_4 α *ᵥ y ∈ submoduleInProof_2 (U.map α.mulVecLin) ↔ y ∈ submoduleInProof_2 U := by
  rw [submoduleIdentity_3]
  exact ⟨fun ⟨_, a, e⟩ => h.inj e ▸ a, fun a => ⟨y, a, rfl⟩⟩
theorem MatrixMulApplyCondition.intermediateFieldGt : F.Sub (U.map α.mulVecLin) ↔ E.Sub U :=
  ⟨fun s a u b v => by
    rw [← submoduleIff_8, ← h.zModIff, matrixIdentity_8, submoduleIff_8, h.colIdentity]
    exact s _ ⟨a, u, rfl⟩ _ ⟨b, v, rfl⟩, by
    rintro s _ ⟨a, u, rfl⟩ _ ⟨b, v, rfl⟩
    exact ⟨_, s a u b v, h.colIdentity a b⟩⟩
variable (r : ∀ w, ad F.L ℝ z *ᵥ (matrixInProof_4 α *ᵥ w) = matrixInProof_4 α *ᵥ (ad E.L ℝ y *ᵥ w)) (hz : z ∈ F.X)
include r hz
theorem MatrixMulApplyCondition.inlEqMvPolynomial (o : E.SubSubmoduleCondition U y) : F.SubSubmoduleCondition (U.map α.mulVecLin) z := ⟨hz, h.intermediateFieldGt.2 o.2.1, by
  rintro _ ⟨a, u, rfl⟩
  rw [mulVecLin_apply, ← matrixIdentity_8, r]
  exact h.zModIff.2 (o.2.2 a u)⟩
theorem MatrixMulApplyCondition.minpolyIdentity : F.minpolyIdentity (U.map α.mulVecLin) z = E.minpolyIdentity U y := by
  have : submoduleInProof_2 (U.map α.mulVecLin) ⊓ F.pp z = (submoduleInProof_2 U ⊓ E.pp y).map (matrixInProof_4 α).mulVecLin := by
    rw [submoduleIdentity_3]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨w, a, rfl⟩, b⟩
      refine ⟨w, ⟨a, -(ad E.L ℝ y *ᵥ w), h.inj ?_⟩, rfl⟩
      have := mulVecLinApplyMulVecMulVecEq hz b
      rw [mulVecLin_apply, r, r] at this
      simp only [mulVecLin_apply, mulVec_neg, this, neg_neg]
    · rintro _ ⟨_, ⟨a, w, rfl⟩, rfl⟩
      exact ⟨⟨_, a, rfl⟩, _, r w⟩
  rw [Dt.minpolyIdentity, this, ← (Submodule.equivMapOfInjective _ h.inj _).finrank_eq]
  rfl
end

variable {g : ℕ}
section
variable {R : Type} [CommRing R]
variable (R g) in
def psImpl : (matrixSymplecticGroup g R × matrixSymplecticGroup g R) →ₐ[R] matrixSymplecticGroup (g + g) R := (reindexAlgEquiv R R (OptimalSubvarieties.e3Impl g g)).toAlgHom.comp (AlgHom.ofLinearMap
  ⟨⟨fun p => fromBlocks p.1 0 0 p.2, fun p q => by simp [fromBlocks_add]⟩, fun c p => by simp [fromBlocks_smul]⟩
  fromBlocks_one fun p q => by simp [fromBlocks_multiply])
theorem reindexIdentity_3 (p : matrixSymplecticGroup g R × matrixSymplecticGroup g R) : psImpl g R p = reindex (OptimalSubvarieties.e3Impl g g) (OptimalSubvarieties.e3Impl g g) (fromBlocks p.1 0 0 p.2) := rfl
theorem aIdentity_99 {A : matrixSymplecticGroup (g + g) R} {p : matrixSymplecticGroup g R × matrixSymplecticGroup g R}
    (h : ∀ u v, A (OptimalSubvarieties.e3Impl g g u) (OptimalSubvarieties.e3Impl g g v) = fromBlocks p.1 0 0 p.2 u v) : A = psImpl g R p :=
  Matrix.ext fun a b => by rw [reindexIdentity_3, reindex_apply, submatrix_apply, ← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
theorem injectiveInProof_76 : Function.Injective (psImpl g R) := fun _ _ h =>
  have := fromBlocks_inj.1 ((reindex _ _).injective h)
  Prod.ext this.1 this.2.2.2
theorem matrixIff_4 {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) (A B : matrixSymplecticGroup g R) :
    (psImpl g R (A, B)).map f = psImpl g S (A.map f, B.map f) := by
  simp only [reindexIdentity_3, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h]
theorem reindexIdentityTransposeReindexEq_2 (A B : matrixSymplecticGroup g R) : (psImpl g R (A, B))ᵀ = psImpl g R (Aᵀ, Bᵀ) := by
  simp only [reindexIdentity_3, transpose_reindex, fromBlocks_transpose, transpose_zero]
theorem addIdentity_1004 : J (Fin (g + g)) R = psImpl g R (J (Fin g) R, J (Fin g) R) := aIdentity_99 fun u v => by
  rcases u with ((a | a) | (a | a)) <;> rcases v with ((b | b) | (b | b)) <;>
    simp [OptimalSubvarieties.e3Impl, Matrix.J, one_apply, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
theorem addIdentityMapMul {A B : matrixSymplecticGroup g R} (a : SubringIsHomogeneousOneData A) (b : SubringIsHomogeneousOneData B) : SubringIsHomogeneousOneData (psImpl g R (A, B)) := by
  rw [SubringIsHomogeneousOneData, addIdentity_1004, reindexIdentityTransposeReindexEq_2, ← map_mul, ← map_mul, ← map_add, ← map_zero (psImpl g R)]
  exact congrArg _ (Prod.ext a b)
theorem rangeInclusionIdentity_7 {n n' m : ℕ} (e : Fin n ⊕ Fin n' ≃ Fin m) (c : Fin n → matrixSymplecticGroup g ℤ) (c' : Fin n' → matrixSymplecticGroup g ℤ) (x : MatrixMvPolynomialCondition n R) (x' : MatrixMvPolynomialCondition n' R) :
    rangeInclusion R (elimBound_2 e c c') (elimBound_2 e x x') = rangeInclusion R c x + rangeInclusion R c' x' := by
  simp only [rangeInclusionCast, ← e.sum_comp, elimBoundEqElim, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
end
theorem elimBoundIdentity_23 {n n' m : ℕ} (e : Fin n ⊕ Fin n' ≃ Fin m) (γ : memPts n) (δ : memPts n') (x : MatrixMvPolynomialCondition n ℚ) (x' : MatrixMvPolynomialCondition n' ℚ) :
    algebraMapIffMul (evalEqZero e γ δ) *ᵥ elimBound_2 e x x' = elimBound_2 e (algebraMapIffMul γ *ᵥ x) (algebraMapIffMul δ *ᵥ x') := by rw [algebraMapIffMul, castInProof_6, elimBoundIdentity_3]; rfl

variable {B B' : SubmoduleFinAttributeCandData g} {B₂ : SubmoduleFinAttributeCandData (g + g)} {E₂ : Dt} (e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n)
  (e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n) (b : Fin B.DsImpl.n → matrixSymplecticGroup g ℤ) (b' : Fin B'.DsImpl.n → matrixSymplecticGroup g ℤ) (b₂ : Fin B₂.DsImpl.n → matrixSymplecticGroup (g + g) ℤ)
structure matrixInProof_25 (Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ) : Prop where
  (p : SubgroupZModCondition_2 e) (p₂ : SubgroupZModCondition_2 e₂) (m : AlgebraicNumbersMatrixIntermediate B.DsImpl b B.π) (m' : AlgebraicNumbersMatrixIntermediate B'.DsImpl b' B'.π) (m₂ : AlgebraicNumbersMatrixIntermediate B₂.DsImpl b₂ B₂.π)
  ex : ∀ (R : Type) [CommRing R] a d a' d', ∃ s, Λ.map (Int.cast : ℤ → R) *ᵥ elimBound_2 e₂ (elimBound_2 B.e a d) (elimBound_2 B'.e a' d') =
    elimBound_2 B₂.e s (elimBound_2 e d d') ∧ rangeInclusion R b₂ s = psImpl g R (rangeInclusion R b a, rangeInclusion R b' a')
variable {e e₂ b b' b₂}
theorem existsMatrix_8 (p : SubgroupZModCondition_2 e) (p₂ : SubgroupZModCondition_2 e₂) (m : AlgebraicNumbersMatrixIntermediate B.DsImpl b B.π) (m' : AlgebraicNumbersMatrixIntermediate B'.DsImpl b' B'.π) (m₂ : AlgebraicNumbersMatrixIntermediate B₂.DsImpl b₂ B₂.π) :
    ∃ Λ, matrixInProof_25 e e₂ b b' b₂ Λ := by
  have z : ∀ n, SubringIsHomogeneousOneData (0 : matrixSymplecticGroup n ℤ) := fun n => (submoduleInProof_150 n ℤ).zero_mem
  choose u hu using fun i => m₂.surjectiveMulVec (elimBound_2 e₂ (elimBound_2 B.e (fun i => psImpl g ℤ (b i, 0)) 0) (elimBound_2 B'.e (fun i => psImpl g ℤ (0, b' i)) 0) i) (by
    obtain ⟨i | i, rfl⟩ := e₂.surjective i
    · obtain ⟨i | i, rfl⟩ := B.e.surjective i <;> rw [elimBoundEqElim, Sum.elim_inl, elimBoundEqElim]
      exacts [addIdentityMapMul (m.sp i) (z _), z _]
    · obtain ⟨i | i, rfl⟩ := B'.e.surjective i <;> rw [elimBoundEqElim, Sum.elim_inr, elimBoundEqElim]
      exacts [addIdentityMapMul (z _) (m'.sp i), z _])
  refine ⟨Matrix.of (elimBound_2 B₂.e (fun i k => u k i) (elimBound_2 e (fun i => Pi.single (e₂ (.inl (B.e (.inr i)))) 1)
    fun i => Pi.single (e₂ (.inr (B'.e (.inr i)))) 1)), p, p₂, m, m', m₂, fun R _ a d a' d' => ?_⟩
  generalize hw : elimBound_2 e₂ (elimBound_2 B.e a d) (elimBound_2 B'.e a' d') = w
  refine ⟨∑ k, w k • (Int.castRingHom R ∘ u k), (elimBoundIdentity_5 _ _ fun v : MatrixMvPolynomialCondition E₂.n ℤ => (fun j => (v j : R)) ⬝ᵥ w).trans
    ((elimBoundIff_2 _ _ _ _).2 ⟨funext fun i => by simp [dotProduct, mul_comm], (elimBoundIdentity_5 _ _ fun v : MatrixMvPolynomialCondition E₂.n ℤ => (fun j => (v j : R)) ⬝ᵥ w).trans
      ((elimBoundIff_2 _ _ _ _).2 ⟨funext fun i => ?_, funext fun i => ?_⟩)⟩), ?_⟩
  · simp [dotProduct, Pi.single_apply, ← hw, elimBoundEqElim]
  · simp [dotProduct, Pi.single_apply, ← hw, elimBoundEqElim]
  · simp only [map_sum, map_smul, ← rangeInclusionIdentity_2, hu]
    refine (rangeInclusionCast w).symm.trans ?_
    rw [← hw, rangeInclusionIdentity_7, rangeInclusionIdentity_7, rangeInclusionIdentity_7]
    simp only [rangeInclusionCast, matrixIff_4 (Int.cast : ℤ → R) Int.cast_zero, Pi.zero_apply, Matrix.map_zero (Int.cast : ℤ → R) Int.cast_zero, smul_zero, Finset.sum_const_zero,
      add_zero, ← map_smul, ← map_sum, ← map_add]
    exact congrArg _ (Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum]))
theorem gEqInl {R : Type} (w : MatrixMvPolynomialCondition E₂.n R) : ∃ a d a' d', w = elimBound_2 e₂ (elimBound_2 B.e a d) (elimBound_2 B'.e a' d') := by
  obtain ⟨u, v, rfl⟩ := uEqElimBound e₂ w
  obtain ⟨a, d, rfl⟩ := uEqElimBound B.e u
  obtain ⟨a', d', rfl⟩ := uEqElimBound B'.e v
  exact ⟨a, d, a', d', rfl⟩
variable {Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ}
theorem matrixCast_4 {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) : matrixInProof_4 (A.map (Int.cast : ℤ → ℚ)) = A.map (Int.cast : ℤ → ℝ) :=
  Matrix.ext fun _ _ => Rat.cast_intCast _
variable (h : matrixInProof_25 e e₂ b b' b₂ Λ)
include h
section
variable {R : Type} [Field R] [CharZero R]
theorem matrixInProof_25.iff {a d a' d' s t} : Λ.map (Int.cast : ℤ → R) *ᵥ elimBound_2 e₂ (elimBound_2 B.e a d) (elimBound_2 B'.e a' d') = elimBound_2 B₂.e s t ↔
    rangeInclusion R b₂ s = psImpl g R (rangeInclusion R b a, rangeInclusion R b' a') ∧ t = elimBound_2 e d d' := by
  obtain ⟨s', u, v⟩ := h.ex R a d a' d'
  rw [u, ← v, elimBoundIff_2, h.m₂.injectiveRangeInclusion.eq_iff, eq_comm, eq_comm (a := t)]
theorem matrixInProof_25.inj : Function.Injective (Λ.map (Int.cast : ℤ → R)).mulVecLin := (injective_iff_map_eq_zero _).2 fun w z => by
  obtain ⟨a, d, a', d', rfl⟩ := gEqInl (e₂ := e₂) w
  obtain ⟨u, v⟩ := h.iff.1 (z.trans elimBoundEqZero.symm)
  have u := injectiveInProof_76 ((map_zero (psImpl g R)).trans ((map_zero _).symm.trans u))
  obtain ⟨rfl, rfl⟩ := (elimBoundIff_2 _ _ _ _).1 (elimBoundEqZero.trans v)
  rw [← h.m.injectiveRangeInclusion ((map_zero _).trans (congrArg Prod.fst u)), ← h.m'.injectiveRangeInclusion ((map_zero _).trans (congrArg Prod.snd u)), elimBoundEqZero, elimBoundEqZero,
    elimBoundEqZero]
theorem matrixInProof_25.colIdentity (v w : MatrixMvPolynomialCondition E₂.n R) : Λ.map (Int.cast : ℤ → R) *ᵥ (ad E₂.L R v *ᵥ w) =
    ad B₂.E.L R (Λ.map Int.cast *ᵥ v) *ᵥ (Λ.map Int.cast *ᵥ w) := by
  obtain ⟨a, d, a', d', rfl⟩ := gEqInl (e₂ := e₂) v
  obtain ⟨c, f, c', f', rfl⟩ := gEqInl (e₂ := e₂) w
  obtain ⟨s, u, v⟩ := h.ex R a d a' d'
  obtain ⟨t, u', v'⟩ := h.ex R c f c' f'
  rw [u, u', elimBoundIdentity_2 h.p₂, elimBoundIdentity_2 B.prodIdentity_2, elimBoundIdentity_2 B'.prodIdentity_2, elimBoundIdentity_2 B₂.prodIdentity_2, h.iff, h.m₂.colIdentity, h.m.colIdentity, h.m'.colIdentity, v, v', ← map_mul, ← map_mul,
    ← map_sub]
  exact ⟨rfl, elimBoundIdentity_2 h.p ..⟩
end
theorem matrixInProof_25.evalIdentity : MatrixMulApplyCondition E₂ B₂.E (Λ.map Int.cast) := ⟨by rw [matrixCast_4]; exact h.inj, h.colIdentity⟩
theorem matrixInProof_25.subgroupEquiv_2 (l1 : SiegelModularVarieties.coefficientNormImpl) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (lv : F.CanonicalHeightsImpl) {γ} (m : γ ∈ E₂.subMembership 3) : ∃ η, PureShimura.ArithmeticActionCondition_2 B₂.E.L B₂.E.y₀ η ∧
    ∀ w, algebraMapIffMul η *ᵥ (Λ.map Int.cast *ᵥ w) = Λ.map Int.cast *ᵥ (algebraMapIffMul γ *ᵥ w) := by
  obtain ⟨_, u, _, u', rfl⟩ := (subMembershipIff_2 h.p₂ lv dvd_rfl γ).1 m
  obtain ⟨α, v, δ, t, rfl⟩ := (subMembershipIff_2 B.prodIdentity_2 lv dvd_rfl _).1 u
  obtain ⟨α', v', δ', t', rfl⟩ := (subMembershipIff_2 B'.prodIdentity_2 lv dvd_rfl _).1 u'
  obtain ⟨β, q⟩ := h.m.xIdentity_6 l2Impl l1 (((lv _ 3).1 _).1 v).1
  obtain ⟨β', q'⟩ := h.m'.xIdentity_6 l2Impl l1 (((lv _ 3).1 _).1 v').1
  let β₂ : submoduleAddSubmonoid (g + g) := ⟨psImpl g ℤ (β.1, β'.1), by
    rw [SymplecticGroup.mem_iff, addIdentity_1004, reindexIdentityTransposeReindexEq_2, ← map_mul, ← map_mul]
    exact congrArg _ (Prod.ext β.2 β'.2)⟩
  obtain ⟨α₂, s, q₂⟩ := h.m₂.existsIsAlgebraic l2Impl β₂
  refine ⟨evalEqZero B₂.e α₂ (evalEqZero e δ δ'), (iffElimBoundMapMul B₂.prodIdentity_2 _ _).2 ⟨s, (iffElimBoundMapMul h.p _ _).2
    ⟨(((lv _ 3).1 _).1 t).1, (((lv _ 3).1 _).1 t').1⟩⟩, fun w => ?_⟩
  obtain ⟨a, d, a', d', rfl⟩ := gEqInl (e₂ := e₂) w
  obtain ⟨c, k, k'⟩ := h.ex ℚ a d a' d'
  have i : β₂.1.map (Int.castRingHom ℚ) * β₂⁻¹.1.map (Int.castRingHom ℚ) = 1 := by
    rw [← Matrix.map_mul, SiegelModularVarieties.colIdentityMemValuationSubring.mulEqOne_16]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  simp only [k, elimBoundIdentity_23]
  refine (h.iff.2 ⟨overEqLift i ((q₂.map (Int.castRingHom ℚ) c).symm.trans ?_), rfl⟩).symm
  rw [k', show β₂.1.map (Int.castRingHom ℚ) = _ from matrixIff_4 _ (map_zero _) _ _, ← map_mul, ← map_mul]
  exact congrArg _ (Prod.ext (q.map (Int.castRingHom ℚ) a) (q'.map (Int.castRingHom ℚ) a'))
end MixedShimura.T
