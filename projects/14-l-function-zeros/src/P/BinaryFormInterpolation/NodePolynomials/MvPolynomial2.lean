module

public import P.BinaryFormInterpolation.NodePolynomials.PolynomialLcoeff
public import P.BinaryFormInterpolation.NodePolynomials.DifferentialEqAevalAeval
public import P.BinaryFormInterpolation.NodePolynomials.RelEqENNReal
public import P.GaloisGaussianGeometry.BaseGeometryExistence.RelEqPadicValInt

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.NodeIfTrueTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

namespace DegreeCoeffCondition_2

theorem submoduleSystemIffArithmeticAction_2 {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (r : Matrix κ ι R) (x : ι → M.W) :
    x ∈ (SubmoduleSystem.Sub.comap r (⊥ : M.Sub κ)).1 ↔ arithmeticAction M.W r x = 0 := by
  rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot]

theorem addEqOne_17 (m : ℕ) : matrixInProof_385 F m + matrixInProof_362 F m = 1 := by
  ext p q
  simp only [matrixInProof_385, matrixInProof_362, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> omega

theorem arithmeticActionIdentity_161 {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → R) (x : ι → M.W) (q : ι) : arithmeticAction M.W (Matrix.diagonal d) x q = d q • x q := by
  rw [arithmeticActionEqSum]
  simp [Matrix.diagonal_apply, ite_smul]

theorem arithmeticActionIdentity_178 {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → Prop) [DecidablePred P] (x : ι → M.W) (q : ι) :
    arithmeticAction M.W (Matrix.diagonal fun p => if P p then (1 : R) else 0) x q = if P q then x q else 0 := by
  rw [arithmeticActionIdentity_161]
  split_ifs <;> simp

theorem submoduleSystemIff_9 {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (f : κ → ι) (x : ι → M.W) : x ∈ (SubmoduleSystem.Sub.comap (selImpl R f) (⊥ : M.Sub κ)).1 ↔ x ∘ f = 0 := by
  rw [submoduleSystemIffArithmeticAction_2, arithmeticActionIdentity_7]

theorem arithmeticActionIdentity_142 {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (l h : Matrix ι ι R) (hlh : l + h = 1) (r : Matrix κ ι R) (x : ι → M.W)
    (hl : arithmeticAction M.W l x = 0) : arithmeticAction M.W (r * h) x = arithmeticAction M.W r x := by
  rw [arithmeticActionIdentity]
  congr 1
  have := arithmeticActionIdentity_5 l h x
  rw [hlh, arithmeticActionEqEval, hl, zero_add] at this
  exact this.symm

def detEqFromCols (b m : ℕ) : Matrix (Fin b × Fin k) (Fin b × Fin k) ℤ :=
  Matrix.of fun fIff matrixFIff => if fIff.2 = matrixFIff.2 then
    (((F.univErase fIff.2).comp (Polynomial.X + Polynomial.C (F.node fIff.2))) ^ (2 * F.intermediateFieldFrame - m) *
      (Polynomial.X : ℤ[X]) ^ (matrixFIff.1 : ℕ)).coeff fIff.1 else 0

theorem detNeZero_63 (b m : ℕ) : (detEqFromCols F b m).det ≠ 0 := by
  rw [← Matrix.det_reindex_self (toLex : Fin b × Fin k ≃ Lex (Fin b × Fin k)),
    Matrix.det_of_lowerTriangular]
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, detEqFromCols, Matrix.of_apply, if_true,
      Polynomial.coeff_mul_X_pow', le_refl, Nat.sub_self]
    rw [OfRealSumOfNonnegNodeTheory.univEraseEqPow F]
    exact pow_ne_zero _ (OfRealSumOfNonnegNodeTheory.powNeZero_2 F _)
  · intro i j hij
    rw [OrderDual.toDual_lt_toDual] at hij
    have h := Prod.Lex.lt_iff.1 hij
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, detEqFromCols, Matrix.of_apply,
      Polynomial.coeff_mul_X_pow']
    split_ifs with h1 h2
    · exfalso
      rcases h with h | ⟨_, h'⟩
      · exact absurd h2 (not_le.2 (Fin.lt_def.1 h))
      · have h1Impl : (ofLex i).2 = (ofLex j).2 := h1
        rw [h1Impl] at h'
        exact lt_irrefl _ h'
    · rfl
    · rfl

def mvPolynomialInProof_92 (b m : ℕ) (h : m + b ≤ 2 * F.intermediateFieldFrame) (fIff : Fin b × Fin k) : Fin (2 * F.intermediateFieldFrame) × Fin k :=
  (⟨m + fIff.1, by have := fIff.1.isLt; omega⟩, fIff.2)

theorem injectiveMvPolynomial_6 {b m : ℕ} (h : m + b ≤ 2 * F.intermediateFieldFrame) : Function.Injective (mvPolynomialInProof_92 F b m h) := by
  intro c c' he
  simp only [mvPolynomialInProof_92, Prod.mk.injEq, Fin.mk.injEq] at he
  exact Prod.ext (Fin.ext (by omega)) he.2

theorem selIdentity_10 {b m : ℕ} (h : m + b ≤ 2 * F.intermediateFieldFrame) :
    matrixInProof_381 F b m = detEqFromCols F b m * selImpl ℤ (mvPolynomialInProof_92 F b m h) := by
  classical
  ext fIff q
  rw [Matrix.mul_apply]
  by_cases hq : ∃ matrixFIff, mvPolynomialInProof_92 F b m h matrixFIff = q
  · obtain ⟨matrixFIff, rfl⟩ := hq
    rw [Finset.sum_eq_single matrixFIff]
    · simp [matrixInProof_381, detEqFromCols, selImpl, mvPolynomialInProof_92]
    · intro c _ hc
      simp only [selImpl]
      rw [if_neg, mul_zero]
      intro he
      exact hc (injectiveMvPolynomial_6 F h he.symm)
    · simp
  · rw [Finset.sum_eq_zero]
    · simp only [matrixInProof_381, Matrix.of_apply]
      split_ifs with h1
      · rw [Polynomial.coeff_mul_X_pow', if_neg]
        intro hle
        have hj := fIff.1.isLt
        apply hq
        refine ⟨(⟨(q.1 : ℕ) - m, by omega⟩, q.2), ?_⟩
        exact Prod.ext (Fin.ext (by simp only [mvPolynomialInProof_92]; omega)) rfl
      · rfl
    · intro c _
      simp only [selImpl]
      rw [if_neg, mul_zero]
      intro he
      exact hq ⟨c, he.symm⟩

end DegreeCoeffCondition_2

open DegreeCoeffCondition_2 in
theorem grpOverBound_17 (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (finiteIndexInProof_16 : b ∣ 2 * F.intermediateFieldFrame)
    {B : ℕ → SaturatedFamily A.M} (hB : Antitone B) (hfin : ∀ i, (B i).HasFiniteDegree) {t : ℕ} (ht : t < 2 * F.intermediateFieldFrame / b) :
    NodeXPowCompTheory.differentialEqAevalAeval (A.pl ℓ).T ((A.realize ℓ (F.subInProof_83 b B)).map F.matrixInProof_40) (fun s => NodeXPowCompTheory.matrixInProof_332 F b (s * b)) t ≤
      (A.realize ℓ (F.subInProof_83 b B) ⊓ SubmoduleSystem.Sub.comap (matrixInProof_385 F (t * b)) ⊥).map F.matrixInProof_40 := by
  classical
  have hX : A.realize ℓ (F.subInProof_83 b B) ∈ (A.pl ℓ).T.C _ := (A.isPure_and_localRank_eq_rank ℓ _).1.1
  induction t with
  | zero =>
    have h0 : matrixInProof_385 F (0 * b) = 0 := by
      ext p q
      simp [matrixInProof_385, Matrix.diagonal_apply]
    rw [h0, SubmoduleSystem.Sub.comapSubmoduleEqTop, inf_top_eq]
    exact le_rfl
  | succ t ih =>
    have ht' : t < 2 * F.intermediateFieldFrame / b := by omega
    have hle : t * b + b ≤ 2 * F.intermediateFieldFrame :=
      calc t * b + b = (t + 1) * b := (add_one_mul t b).symm
        _ ≤ 2 * F.intermediateFieldFrame / b * b := Nat.mul_le_mul_right _ ht.le
        _ ≤ 2 * F.intermediateFieldFrame := Nat.div_mul_le_self _ _
    rw [NodeXPowCompTheory.differentialEqAevalAeval]
    refine (inf_le_inf_right _ (ih ht')).trans ?_
    rw [← SubmoduleSystem.Sub.comapSubmoduleIdentity_2, SubmoduleSystem.Sub.comapEqV]
    refine SubmoduleSystem.Sub.monoIdentity _ ?_
    have hZC : A.realize ℓ (F.subInProof_83 b B) ⊓ SubmoduleSystem.Sub.comap (matrixInProof_385 F (t * b)) ⊥ ⊓
        SubmoduleSystem.Sub.comap (NodeXPowCompTheory.matrixInProof_332 F b (t * b) * F.matrixInProof_40) ⊥ ∈ (A.pl ℓ).T.C _ :=
      (A.pl ℓ).T.inf_comap_mem_C _ _ ((A.pl ℓ).T.inf_comap_mem_C _ _ hX _ ((A.pl ℓ).T.bot_mem' _)) _
        ((A.pl ℓ).T.bot_mem' _)
    have ha : A.realize ℓ (F.subInProof_83 b B) ⊓ SubmoduleSystem.Sub.comap (matrixInProof_385 F (t * b)) ⊥ ⊓
        SubmoduleSystem.Sub.comap (NodeXPowCompTheory.matrixInProof_332 F b (t * b) * F.matrixInProof_40) ⊥ ≤
        SubmoduleSystem.Sub.comap (detEqFromCols F b (t * b) * selImpl ℤ (mvPolynomialInProof_92 F b (t * b) hle)) ⊥ := by
      rw [SubmoduleSystem.Sub.iffIffConst]
      intro x hx
      rw [SubmoduleSystem.Sub.subMatrixEq, SubmoduleSystem.Sub.subMatrixEq] at hx
      have hx1 := (submoduleSystemIffArithmeticAction_2 _ _).1 hx.1.2
      have hx2 := (submoduleSystemIffArithmeticAction_2 _ _).1 hx.2
      rw [submoduleSystemIffArithmeticAction_2, ← selIdentity_10, ← matrixIdentity_405 F hle,
        arithmeticActionIdentity_142 _ _ (addEqOne_17 F (t * b)) _ x hx1]
      exact hx2
    have hb0Impl : (A.realize ℓ (F.subInProof_83 b B) ⊓ SubmoduleSystem.Sub.comap (matrixInProof_385 F (t * b)) ⊥ ⊓
        SubmoduleSystem.Sub.comap (NodeXPowCompTheory.matrixInProof_332 F b (t * b) * F.matrixInProof_40) ⊥).map (selImpl ℤ (mvPolynomialInProof_92 F b (t * b) hle)) = ⊥ := by
      have hY := (A.pl ℓ).T.map_mem_C (selImpl ℤ (mvPolynomialInProof_92 F b (t * b) hle)) _ hZC
      have hk := ArithmeticProofFramework.EvalIdentityCastNeZeroCondition.comapSubmoduleEqBot_6 A ℓ (ArithmeticProofFramework.EvalIdentityCastNeZeroCondition.injectiveMulVec_5 (detNeZero_63 F b (t * b))) hY
      rwa [inf_eq_left.2 (SubmoduleSystem.Sub.comapSubmoduleIff.2 (by rw [SubmoduleSystem.Sub.comapEqV]; exact ha))] at hk
    have hc := SubmoduleSystem.Sub.comapSubmoduleIff.1 hb0Impl.le
    refine le_inf (inf_le_left.trans inf_le_left) ?_
    rw [SubmoduleSystem.Sub.iffIffConst]
    intro x hx
    have hx' := hx
    rw [SubmoduleSystem.Sub.subMatrixEq, SubmoduleSystem.Sub.subMatrixEq] at hx'
    have hx1 := (submoduleSystemIffArithmeticAction_2 _ _).1 hx'.1.2
    have hx3 := (submoduleSystemIff_9 _ x).1 (SubmoduleSystem.Sub.iffIffConst.1 hc hx)
    rw [submoduleSystemIffArithmeticAction_2]
    funext q
    unfold matrixInProof_385
    simp only [arithmeticActionIdentity_178, Pi.zero_apply]
    split_ifs with hq
    · by_cases hq' : (q.1 : ℕ) < t * b
      · have := congrFun hx1 q
        unfold matrixInProof_385 at this
        simp only [arithmeticActionIdentity_178, if_pos hq', Pi.zero_apply] at this
        exact this
      · have hq2Impl : (q.1 : ℕ) < t * b + b := by rwa [add_one_mul] at hq
        have e : mvPolynomialInProof_92 F b (t * b) hle (⟨(q.1     : ℕ) - t * b, by omega⟩, q.2) = q :=
          Prod.ext (Fin.ext (by simp only [mvPolynomialInProof_92]; omega)) rfl
        have := congrFun hx3 (⟨(q.1 : ℕ) - t * b,   by omega⟩, q.2)
        rw [Function.comp_apply, e] at this
        exact this
    · rfl

end ArtinLSeries.NodeInterpolation.NodeIfTrueTheory
