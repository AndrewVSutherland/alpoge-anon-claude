module
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddNeTopNeTopOfLeNeTop

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.WordSumSumSumCommTheory
open ArithmeticGaussianGeometry

variable {A : ArithmeticGaussianGeometry} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

section Action
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]

omit [Fintype κ] in
theorem arithmeticActionEqSum (t : Matrix κ ι R) (x : ι → W) (k : κ) : arithmeticAction W t x k = ∑ i, t k i • x i := rfl

omit [Fintype μ] in
theorem arithmeticActionIdentity (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) : arithmeticAction W (s * t) x = arithmeticAction W s (arithmeticAction W t x) :=
  ArithmeticProofFramework.arithmeticActionIdentity s t x

omit [Fintype κ] in
theorem arithmeticActionIdentity_15 (e : ι ≃ κ) (x : ι → W) : arithmeticAction W (reindexMatrix R e) x = x ∘ e.symm := by
  funext k
  rw [ArithmeticProofFramework.arithmeticActionEqSum, Finset.sum_eq_single (e.symm k) (fun i _ hi => ?_) (by simp)]
  · simp [reindexMatrix]
  · simp [reindexMatrix, show e i ≠ k from fun h => hi (by rw [← h, e.symm_apply_apply])]

omit [Fintype κ] [Fintype κ'] in
theorem arithmeticActionEqElim_2 (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (x : ι ⊕ ι' → W) :
    arithmeticAction W (Matrix.fromBlocks t 0 0 t') x = Sum.elim (arithmeticAction W t (x ∘ .inl)) (arithmeticAction W t' (x ∘ .inr)) := by
  rw [ArithmeticProofFramework.arithmeticActionEqElim_2]; simp; rfl

theorem arithmeticActionEqInl (x : ι ⊕ κ → W) : arithmeticAction W (intMatrixCast R (projLeftMatrix ι κ)) x = x ∘ .inl := by
  funext i; simp [ArithmeticProofFramework.arithmeticActionEqSum, intMatrixCast, projLeftMatrix]

omit [Fintype ι] in
theorem arithmeticActionCastRingHom (x : κ → W) : arithmeticAction W (intMatrixCast R (inclRightMatrix ι κ)) x = Sum.elim (fun _ => 0) x := by
  funext j
  rcases j with i | k
  · simp [ArithmeticProofFramework.arithmeticActionEqSum, intMatrixCast, inclRightMatrix]
  · rw [ArithmeticProofFramework.arithmeticActionEqSum, Finset.sum_eq_single k (fun k' _ h => by simp [intMatrixCast, inclRightMatrix, Ne.symm h]) (by simp)]
    simp [intMatrixCast, inclRightMatrix]
end Action

omit [Fintype ι] in
theorem sIdentity_6 {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' :=
  Subtype.ext (SetLike.ext h)

theorem specIffTop {t : Matrix κ ι ℚ} {S : A.M.Sub ι} {y} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, arithmeticAction A.M.W t x = y := Submodule.mem_map

private theorem submoduleSystemIffArithmeticAction {t : Matrix κ ι ℚ} {S : A.M.Sub κ} {y} :
    y ∈ (S.comap t).1 ↔ arithmeticAction A.M.W t y ∈ S.1 := Submodule.mem_comap

private theorem iffIff {S S' : A.M.Sub ι} {y} : y ∈ (S ⊓ S').1 ↔ y ∈ S.1 ∧ y ∈ S'.1 := Iff.rfl

theorem iffSub {e : ι ≃ κ} {S : A.M.Sub ι} {y} : y ∈ (reindexSubspace e S).1 ↔ y ∘ e ∈ S.1 := by
  rw [specIffTop]
  simp only [arithmeticActionIdentity_15]
  refine ⟨fun ⟨x, hx, hxy⟩ => ?_, fun h => ⟨y ∘ e, h, by funext k; simp⟩⟩
  convert hx using 1; subst hxy; funext i; simp

theorem inlIff {S : A.M.Sub ι} {S' : A.M.Sub κ} {y} :
    y ∈ (directSumSubspace S S').1 ↔ y ∘ .inl ∈ S.1 ∧ y ∘ .inr ∈ S'.1 := Iff.rfl

theorem flatIffElim {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) y ∈ S.1 := by
  rw [flat, submoduleSystemIffArithmeticAction, arithmeticActionCastRingHom]

theorem castRingHomIffElim {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (firstProjection S).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  rw [firstProjection, specIffTop]
  simp only [arithmeticActionEqInl]
  exact ⟨fun ⟨x, hx, hxy⟩ => ⟨x ∘ .inr, by rwa [← hxy, Sum.elim_comp_inl_inr]⟩,
    fun ⟨z, hz⟩ => ⟨_, hz, Sum.elim_comp_inl y z⟩⟩

omit [Fintype κ] in
theorem iffKeyInf [Finite κ] {S : κ → A.M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  classical
  have := Fintype.ofFinite κ
  refine ⟨fun h j => (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  rw [← Finset.inf_univ_eq_iInf]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => trivial
  | insert j T _ ih => rw [Finset.inf_insert]; exact ⟨h j, ih⟩

theorem iffEquivIdentity {U : ι → A.M.Sub Unit} {y} : y ∈ (BinaryForms.piSubspace U).1 ↔ ∀ j, (fun _ => y j) ∈ (U j).1 := by
  classical
  rw [BinaryForms.piSubspace, iffKeyInf]
  refine forall_congr' fun j => ?_
  change arithmeticAction A.M.W _ y ∈ (U j).1 ↔ _
  convert Iff.rfl using 3
  change y j = ∑ i, (if i = j then (1 : ℚ) else 0) • y i
  rw [Finset.sum_eq_single j (fun i _ h => by simp [h]) (by simp)]; simp

theorem equivEqS (S : A.M.Sub ι) : reindexSubspace (.refl ι) S = S :=
  sIdentity_6 fun y => by rw [iffSub]; rfl

theorem sIdentityEq (e : ι ≃ κ) (f : κ ≃ μ) (S : A.M.Sub ι) : reindexSubspace f (reindexSubspace e S) = reindexSubspace (e.trans f) S :=
  sIdentity_6 fun y => by rw [iffSub, iffSub, iffSub]; rfl

theorem sumCongrIdentity (e : ι ≃ ι') (f : κ ≃ κ') (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    reindexSubspace (e.sumCongr f) (directSumSubspace S S') = directSumSubspace (reindexSubspace e S) (reindexSubspace f S') :=
  sIdentity_6 fun y => by rw [iffSub, inlIff, inlIff, iffSub, iffSub]; rfl

theorem sumCommIdentity (S : A.M.Sub ι) (S' : A.M.Sub κ) : reindexSubspace (.sumComm ι κ) (directSumSubspace S S') = directSumSubspace S' S :=
  sIdentity_6 fun y => by rw [iffSub, inlIff, inlIff]; exact and_comm

theorem sumAssocEqS (S : A.M.Sub ι) (S' : A.M.Sub κ) (S'' : A.M.Sub μ) :
    reindexSubspace (.sumAssoc ι κ μ) (directSumSubspace (directSumSubspace S S') S'') = directSumSubspace S (directSumSubspace S' S'') :=
  sIdentity_6 fun y => by rw [iffSub, inlIff, inlIff, inlIff, inlIff]; exact and_assoc

theorem emptySumIdentity [IsEmpty ι] (S : A.M.Sub ι) (S' : A.M.Sub κ) : reindexSubspace (.emptySum ι κ) (directSumSubspace S S') = S' := by
  refine sIdentity_6 fun y => ?_
  rw [iffSub, inlIff, show (y ∘ Equiv.emptySum ι κ) ∘ Sum.inl = 0 from funext fun i => isEmptyElim i]
  exact (and_iff_right S.1.zero_mem).trans (iff_of_eq (congrArg (· ∈ S'.1) (funext fun k => by simp)))

theorem uIdentity (U : A.M.Sub Unit) : BinaryForms.piSubspace (fun _ : Unit => U) = U :=
  sIdentity_6 fun y => by rw [iffEquivIdentity]; exact ⟨fun h => h (), fun h _ => h⟩

theorem elimIdentity_5 (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    BinaryForms.piSubspace (Sum.elim U U') = directSumSubspace (BinaryForms.piSubspace U) (BinaryForms.piSubspace U') :=
  sIdentity_6 fun y => by rw [iffEquivIdentity, inlIff, iffEquivIdentity, iffEquivIdentity, Sum.forall]; rfl

theorem evalDistinctIdentity (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : rationalImage (s * t) S = rationalImage s (rationalImage t S) :=
  sIdentity_6 fun y => by
    have hc : intMatrixCast ℚ (s * t) = intMatrixCast ℚ s * intMatrixCast ℚ t := by ext m i; simp [intMatrixCast, Matrix.mul_apply]
    simp only [rationalImage, specIffTop, hc, ArithmeticProofFramework.arithmeticActionIdentity]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨_, ⟨x, hx, rfl⟩, h⟩, fun ⟨_, ⟨x, hx, hz⟩, h⟩ => ⟨x, hx, hz ▸ h⟩⟩

theorem evalDistinctEqS [DecidableEq ι] (S : A.M.Sub ι) : rationalImage (1 : Matrix ι ι ℤ) S = S := by
  have hc : intMatrixCast ℚ (1 : Matrix ι ι ℤ) = 1 := by ext i j; simp [intMatrixCast, Matrix.one_apply]
  refine sIdentity_6 fun y => ?_
  rw [rationalImage, hc, specIffTop]
  simp only [ArithmeticProofFramework.arithmeticActionEqEval]
  exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx, fun h => ⟨y, h, rfl⟩⟩

omit [Fintype ι] [Fintype κ] in
private theorem matrixIdentity_857 (q : ℤ) (t : Matrix κ ι ℤ) : intMatrixCast ℚ (q • t) = (q : ℚ) • intMatrixCast ℚ t := by
  ext k i; simp [intMatrixCast]

theorem evalDistinctIdentity_8 {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : rationalImage (q • t) S = rationalImage t S := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  refine sIdentity_6 fun y => ?_
  simp only [rationalImage, specIffTop, matrixIdentity_857, ArithmeticProofFramework.actIdentity]
  refine ⟨fun ⟨x, hx, h⟩ => ⟨(q : ℚ) • x, S.1.smul_mem _ hx, by rw [← h, LinearMap.map_smul]⟩,
    fun ⟨x, hx, h⟩ => ⟨(q : ℚ)⁻¹ • x, S.1.smul_mem _ hx, ?_⟩⟩
  rw [← h, LinearMap.map_smul, smul_smul, mul_inv_cancel₀ hq', one_smul]

theorem evalDistinctIdentity_7 (t : Matrix κ ι ℤ) (f : κ ≃ κ') (S : A.M.Sub ι) :
    rationalImage (t.submatrix f.symm id) S = reindexSubspace f (rationalImage t S) := by
  refine sIdentity_6 fun y => ?_
  rw [iffSub, rationalImage, rationalImage, specIffTop, specIffTop]
  have hact (x : ι → A.M.W) : arithmeticAction A.M.W (intMatrixCast ℚ (t.submatrix f.symm id)) x = arithmeticAction A.M.W (intMatrixCast ℚ t) x ∘ f.symm :=
    funext fun k => by simp [ArithmeticProofFramework.arithmeticActionEqSum, intMatrixCast]
  simp only [hact]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, by rw [← h]; funext k; simp⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, by rw [h]; funext k; simp⟩⟩

theorem evalDistinctIdentity_5 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    rationalImage (Matrix.fromBlocks t 0 0 t') (directSumSubspace S S') = directSumSubspace (rationalImage t S) (rationalImage t' S') := by
  refine sIdentity_6 fun y => ?_
  have hc : intMatrixCast ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (intMatrixCast ℚ t) 0 0 (intMatrixCast ℚ t') := by
    simp [intMatrixCast, Matrix.fromBlocks_map]
  simp only [rationalImage, hc, specIffTop, inlIff, arithmeticActionEqElim_2]
  refine ⟨fun ⟨x, ⟨hx, hx'⟩, h⟩ => ⟨⟨_, hx, by rw [← h]; rfl⟩, _, hx', by rw [← h]; rfl⟩, ?_⟩
  rintro ⟨⟨a, ha, hay⟩, b, hb, hby⟩
  refine ⟨Sum.elim a b, ⟨ha, hb⟩, funext fun k => ?_⟩
  rcases k with k | k
  exacts [congrFun hay k, congrFun hby k]

theorem elimIdentity_30 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    firstProjection (reindexSubspace (.sumSumSumComm ι κ ι' κ') (directSumSubspace X Y)) = directSumSubspace (firstProjection X) (firstProjection Y) := by
  refine sIdentity_6 fun y => ?_
  simp only [castRingHomIffElim, iffSub, inlIff]
  constructor
  · rintro ⟨z, hX, hY⟩
    refine ⟨⟨z ∘ .inl, ?_⟩, z ∘ .inr, ?_⟩
    exacts [by convert hX using 1; funext a; rcases a with a | a <;> rfl,
      by convert hY using 1; funext a; rcases a with a | a <;> rfl]
  · rintro ⟨⟨z, hz⟩, z', hz'⟩
    refine ⟨Sum.elim z z', ?_, ?_⟩
    exacts [by convert hz using 1; funext a; rcases a with a | a <;> rfl,
      by convert hz' using 1; funext a; rcases a with a | a <;> rfl]

theorem flatIdentity_7 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    flat (reindexSubspace (.sumSumSumComm ι κ ι' κ') (directSumSubspace X Y)) = directSumSubspace (flat X) (flat Y) := by
  refine sIdentity_6 fun y => ?_
  simp only [flatIffElim, iffSub, inlIff]
  refine and_congr (iff_of_eq (congrArg (· ∈ X.1) ?_)) (iff_of_eq (congrArg (· ∈ Y.1) ?_)) <;>
    funext a <;> rcases a with a | a <;> rfl

theorem comapSubmoduleIdentity_81 (S : A.M.Sub ι) (S' : A.M.Sub κ) : directSumSubspace S S' =
    S.comap (intMatrixCast ℚ (projLeftMatrix ι κ)) ⊓ S'.comap (intMatrixCast ℚ (projLeftMatrix κ ι) * reindexMatrix ℚ (.sumComm ι κ)) := by
  refine sIdentity_6 fun y => ?_
  rw [inlIff, iffIff, submoduleSystemIffArithmeticAction, submoduleSystemIffArithmeticAction, arithmeticActionIdentity, arithmeticActionIdentity_15, arithmeticActionEqInl, arithmeticActionEqInl]
  rfl

theorem appIdentity_23 (φ : A.M.toSubmoduleSystem.Hom A.M.toSubmoduleSystem) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    φ.app (ι ⊕ κ) (directSumSubspace S S') = directSumSubspace (φ.app ι S) (φ.app κ S') := by
  rw [comapSubmoduleIdentity_81, comapSubmoduleIdentity_81, map_inf, φ.app_comap, φ.app_comap]

theorem valueNonneg_29 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.IsStepGenerated S) : 0 ≤ A.globalImageDefect t S :=
  tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

theorem actIdentity_3 (g : renamingGroup MixedAlphabetIndex) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.globalImageDefect t ((A.act.hom g).app ι S) = A.globalImageDefect t S := by
  simp only [ArithmeticGaussianGeometry.globalImageDefect, ArithmeticGaussianGeometry.toRealIdentity, ArithmeticGaussianGeometry.actIdentity_5]

theorem submatrixIdentity_10 (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.globalImageDefect (t.submatrix f.symm e.symm) (reindexSubspace e S) = A.globalImageDefect t S := by
  simp only [ArithmeticGaussianGeometry.globalImageDefect, ArithmeticGaussianGeometry.toRealIdentity, ArithmeticGaussianGeometry.submatrixIdentity_4]

theorem matrixEqAdd_11 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) {S : A.M.Sub ι} {S' : A.M.Sub ι'} (h : A.IsStepGenerated S)
    (h' : A.IsStepGenerated S') : A.globalImageDefect (Matrix.fromBlocks t 0 0 t') (directSumSubspace S S') = A.globalImageDefect t S + A.globalImageDefect t' S' := by
  have h₁ := ArithmeticGaussianGeometry.summableFinrankNe t h; have h₂ := ArithmeticGaussianGeometry.summableFinrankNe t' h'
  rw [ArithmeticGaussianGeometry.globalImageDefect, ArithmeticGaussianGeometry.globalImageDefect, ArithmeticGaussianGeometry.globalImageDefect, ← (ArithmeticGaussianGeometry.summableGtLog h₁).tsum_add (ArithmeticGaussianGeometry.summableGtLog h₂)]
  refine tsum_congr fun ℓ => ?_
  rw [ArithmeticGaussianGeometry.toRealIdentity, ArithmeticGaussianGeometry.toRealIdentity, ArithmeticGaussianGeometry.toRealIdentity, ArithmeticGaussianGeometry.localImageDefectENNReal_blockDiagonal,
    ENNReal.toReal_add (ArithmeticGaussianGeometry.matrixDistinct ℓ h₁) (ArithmeticGaussianGeometry.matrixDistinct ℓ h₂), mul_add]

theorem mulLeEvalDistinct_2 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.IsStepGenerated S) :
    A.globalImageDefect (s * t) S ≤ A.globalImageDefect s (rationalImage t S) + A.globalImageDefect t S := by
  have h₁ := ArithmeticGaussianGeometry.summableFinrankNe t h; have h₂ := ArithmeticGaussianGeometry.summableFinrankNe s (subInProof_16 (intMatrixCast ℚ t) h)
  have h₃ := ArithmeticGaussianGeometry.summableFinrankNe (s * t) h
  have hle : A.globalImageDefectENNReal (s * t) S ≤ A.globalImageDefectENNReal s (rationalImage t S) + A.globalImageDefectENNReal t S := by
    rw [ArithmeticGaussianGeometry.globalImageDefectENNReal, ArithmeticGaussianGeometry.globalImageDefectENNReal, ArithmeticGaussianGeometry.globalImageDefectENNReal, ← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun ℓ => by rw [← mul_add]; gcongr; exact ArithmeticGaussianGeometry.localImageDefectENNReal_mul_le ℓ s t S
  rw [ArithmeticGaussianGeometry.primesENNRealIdentity h₁, ArithmeticGaussianGeometry.primesENNRealIdentity h₂, ArithmeticGaussianGeometry.primesENNRealIdentity h₃, ← ENNReal.toReal_add h₂ h₁]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h₂, h₁⟩) hle

private theorem submoduleSystemEqOne [DecidableEq ι] {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    ∃ s : Matrix ι κ ℤ, s * t = (t.transpose * t).det • (1 : Matrix ι ι ℤ) ∧ (t.transpose * t).det ≠ 0 := by
  refine ⟨(t.transpose * t).adjugate * t.transpose, by rw [Matrix.mul_assoc, Matrix.adjugate_mul], fun h0 => ?_⟩
  obtain ⟨v, hvImpl, hEqInProof_36⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have htv : t.mulVec v = 0 := by
    have h := congrArg (dotProduct v) hEqInProof_36
    rw [dotProduct_zero, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h
    exact dotProduct_self_eq_zero.1 h
  exact hvImpl (ht (by rw [htv, Matrix.mulVec_zero]))

theorem evalDistinctIdentity_2 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) (S : A.M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (rationalImage t S) = FiniteMassSubmoduleSystem.rank S := by
  classical
  obtain ⟨s, hst, hq⟩ := submoduleSystemEqOne ht
  set q := (t.transpose * t).det
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hinv : ((q : ℚ)⁻¹ • intMatrixCast ℚ s) * intMatrixCast ℚ t = 1 := by
    have h1 : intMatrixCast ℚ s * intMatrixCast ℚ t = (q : ℚ) • 1 := by
      ext i j; simpa [intMatrixCast, Matrix.mul_apply, Matrix.one_apply] using congrArg (fun m => (m i j : ℚ)) hst
    rw [Matrix.smul_mul, h1, smul_smul, inv_mul_cancel₀ hq', one_smul]
  have hkerImpl : (SubmoduleSystem.Sub.comap (intMatrixCast ℚ t) ⊥ : A.M.Sub ι) = ⊥ := sIdentity_6 fun x => by
    rw [submoduleSystemIffArithmeticAction]
    refine ⟨fun h => (Submodule.mem_bot ℚ).2 ?_, fun h => by rw [(Submodule.mem_bot ℚ).1 h, map_zero]; exact zero_mem _⟩
    rw [← ArithmeticProofFramework.arithmeticActionEqEval (R := ℚ) x, ← hinv, ArithmeticProofFramework.arithmeticActionIdentity, (Submodule.mem_bot ℚ).1 h, map_zero]
  conv_rhs => rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ t) S]
  rw [hkerImpl, inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot, add_zero]

theorem evalDistinctIdentity_3 {q : ℕ} (hq : 1 ≤ q) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {S : A.M.Sub ι}
    (h : A.IsStepGenerated S) : A.globalImageDefect ((q : ℤ) • t) S = A.globalImageDefect t S + FiniteMassSubmoduleSystem.rank S * Real.log q := by
  have hq0Impl : (q : ℤ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hq)
  have h₁ := ArithmeticGaussianGeometry.summableFinrankNe t h; have h₂ := ArithmeticGaussianGeometry.summableFinrankNe ((q : ℤ) • t) h
  have hpos : 0 ≤ FiniteMassSubmoduleSystem.rank (rationalImage t S) * Real.log |((q : ℤ) : ℝ)| :=
    mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by simp; exact_mod_cast hq))
  rw [ArithmeticGaussianGeometry.primesENNRealIdentity h₁, ArithmeticGaussianGeometry.primesENNRealIdentity h₂, ArithmeticGaussianGeometry.primesENNRealIdentity_2 hq0Impl, ENNReal.toReal_add h₁ ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hpos, evalDistinctIdentity_2 ht]
  simp

end ArithmeticProofFramework.WordSumSumSumCommTheory
