module
public import P.VojtaSharpForm.SizedDerivations.MatrixConditionCondition
public import P.VojtaSharpForm.SizedDerivations.GermSized

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm.MatrixConditionCondition_5
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives
open Fintype (card)

section Values
variable {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F)

private theorem aevalEqC {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [Arithmetic.V.PointImpl.val, hx]

theorem addNePadicValRat {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [aevalEqC z hx, aevalEqC z hy, aevalEqC z (add_mem hx hy), ← map_add]
  rfl

theorem algebraMapInProof_2 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [aevalEqC z hx, aevalEqC z hy, aevalEqC z (mul_mem hx hy), ← map_mul]
  rfl

private theorem valueEqZero_2 : z.val 0 = 0 := by
  rw [aevalEqC z z.A.zero_mem]
  exact map_zero z.φ

private theorem valuationEqOne : z.val 1 = 1 := by
  rw [aevalEqC z z.A.one_mem]
  exact map_one z.φ

theorem algebraMapEqSum {σ : Type} (s : Finset σ) (x : σ → K) (hx : ∀ i ∈ s, x i ∈ z.A) :
    z.val (∑ i ∈ s, x i) = ∑ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valueEqZero_2 z
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      addNePadicValRat z (hx i (Finset.mem_insert_self i s)) (z.A.sum_mem fun j hj => hx j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hx j (Finset.mem_insert_of_mem hj)]

theorem eqOrNeInvZeroEq {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h : z.val x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h (valueEqZero_2 z)
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← algebraMapInProof_2 z hx hx', mul_inv_cancel₀ hx0, valuationEqOne z]
end Values

private theorem mvPolynomialIdentity_17 (𝒢 : Germ ℚ) {x y : 𝒢.K} (hx : x ∈ 𝒢.z.A) (hy : y ∈ 𝒢.z.A) (h : 𝒢.z.val y ≠ 0) :
    x / y ∈ 𝒢.z.A ∧ 𝒢.z.val (x / y) = 𝒢.z.val x / 𝒢.z.val y := by
  have hy' := 𝒢.isLocal y hy h
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ⟨mul_mem hx hy', by rw [algebraMapInProof_2 _ hx hy', eqOrNeInvZeroEq _ hy hy' h]⟩

private theorem finset_sum_derivation_apply {K σ : Type} [Field K] [CharZero K] (s : Finset σ) (c : σ → K)
    (w : σ → Derivation ℚ K K) (x : K) : (∑ k ∈ s, c k • w k) x = ∑ k ∈ s, c k * w k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]

variable {𝒢 𝒢' : Germ ℚ} (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢')

theorem arithmeticMem_4 {y : 𝒢.K} (hy : y ∈ 𝒢.z.A) : ε.j y ∈ 𝒢'.z.A ∧ 𝒢'.z.val (ε.j y) = 𝒢.z.val y := by
  obtain ⟨h₁, h₂⟩ := ε.val y hy
  exact ⟨h₁, by simpa using h₂⟩

variable {a X L r : ℕ} {ι : Type} [Fintype ι] {n : ℕ} (f : ι → 𝒢.K) (I : Fin r → ι) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K)
  (v' : Fin r ⊕ Fin n → Derivation ℚ 𝒢'.K 𝒢'.K)

private theorem arithmeticMem_2 (injectiveAlgebraMap_25 : CharZeroGermCondition) (hR : 𝒢.IntermediateFieldValMaskMaskData a X L 2) (hvImpl : 𝒢.LeadInlCarrier X L v) (hf : 𝒢.FieldIdentitySubmatrixCondition a X L f)
    (k : Fin r) (l : ι) :
    v k (f l) / f l ∈ 𝒢.z.A ∧ 𝒢.z.val (v k (f l) / f l) = 𝒢.z.val (v k (f l)) / 𝒢.z.val (f l) :=
  mvPolynomialIdentity_17 𝒢 ((injectiveAlgebraMap_25 ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (v k) hR (hf.2 l).1 (hvImpl.2 k)).1 (hf.2 l).1.1 (hf.2 l).2

omit [Fintype ι] in
private theorem matrixEqMapMatrix_2 (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y)) :
    (Matrix.of fun k b => v' (.inl k) (ε.j (f (I b))) / ε.j (f (I b))) =
      ε.j.mapMatrix (Matrix.of fun k b => v k (f (I b)) / f (I b)) := by
  ext k b
  simp [hlift, map_div₀]

private theorem matrixNeZero_87 (injectiveAlgebraMap_25 : CharZeroGermCondition) (hR : 𝒢.IntermediateFieldValMaskMaskData a X L 2) (hvImpl : 𝒢.LeadInlCarrier X L v)
    (hf : 𝒢.FieldIdentitySubmatrixCondition a X L f) (hdetImpl : (matrixInProof_80 (𝒢.z.val ∘ f) (𝒢.mvPolynomialIffEval v f) I).det ≠ 0) :
    (Matrix.of fun k b => v k (f (I b)) / f (I b)).det ≠ 0 := by
  have hm := fun k b => arithmeticMem_2 f v injectiveAlgebraMap_25 hR hvImpl hf k (I b)
  let N : Matrix (Fin r) (Fin r) 𝒢.z.A := Matrix.of fun k b => ⟨_, (hm k b).1⟩
  have h₁ : (Matrix.of fun k b => v k (f (I b)) / f (I b)) = 𝒢.z.A.subtype.mapMatrix N := by
    ext k b
    rfl
  have h₂ : matrixInProof_80 (𝒢.z.val ∘ f) (𝒢.mvPolynomialIffEval v f) I = 𝒢.z.φ.mapMatrix N := by
    ext k b
    simp only [matrixInProof_80, Germ.mvPolynomialIffEval, Matrix.of_apply, Function.comp_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, N]
    rw [← aevalEqC _ (hm k b).1]
    exact (hm k b).2.symm
  intro h₀
  rw [h₁, ← RingHom.map_det] at h₀
  have hN : N.det = 0 := by simpa using h₀
  apply hdetImpl
  rw [h₂, ← RingHom.map_det, hN, map_zero]

theorem matrixNeZero_85 (injectiveAlgebraMap_25 : CharZeroGermCondition) (hR : 𝒢.IntermediateFieldValMaskMaskData a X L 2) (hvImpl : 𝒢.LeadInlCarrier X L v) (hf : 𝒢.FieldIdentitySubmatrixCondition a X L f)
    (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y)) (hdetImpl : (matrixInProof_80 (𝒢.z.val ∘ f) (𝒢.mvPolynomialIffEval v f) I).det ≠ 0) :
    (Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b))).det ≠ 0 := by
  rw [matrixEqMapMatrix_2 ε f I v v' hlift, ← RingHom.map_det]
  exact (map_ne_zero ε.j).2 (matrixNeZero_87 f I v injectiveAlgebraMap_25 hR hvImpl hf hdetImpl)

omit [Fintype ι] in
private theorem aevalEqMatrix_7 (g : Fin r → 𝒢'.K) (k : Fin r) :
    aevalInProof_2 (ε.j ∘ f ∘ I) g (v' (.inl k)) =
      ((Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b))) *ᵥ g) k := by
  simp only [aevalInProof_2, Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem aevalEqMatrix_4 (injectiveAlgebraMap_25 : CharZeroGermCondition) (hR : 𝒢.IntermediateFieldValMaskMaskData a X L 2) (hvImpl : 𝒢.LeadInlCarrier X L v) (hf : 𝒢.FieldIdentitySubmatrixCondition a X L f)
    (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y)) (g : Fin r → 𝒢'.K) (hg : ∀ b, g b ∈ 𝒢'.z.A) (a : Fin r) :
    aevalInProof_2 (ε.j ∘ f ∘ I) g (v' (.inl a)) ∈ 𝒢'.z.A ∧
      𝒢'.z.val (aevalInProof_2 (ε.j ∘ f ∘ I) g (v' (.inl a))) =
        (matrixInProof_80 (𝒢.z.val ∘ f) (𝒢.mvPolynomialIffEval v f) I *ᵥ (𝒢'.z.val ∘ g)) a := by
  have hm := fun b => arithmeticMem_2 f v injectiveAlgebraMap_25 hR hvImpl hf a (I b)
  have heq : aevalInProof_2 (ε.j ∘ f ∘ I) g (v' (.inl a)) = ∑ b, g b * ε.j (v a (f (I b)) / f (I b)) := by
    simp only [aevalInProof_2, Function.comp_apply, hlift, map_div₀]
  have hmem : ∀ b ∈ Finset.univ, g b * ε.j (v a (f (I b)) / f (I b)) ∈ 𝒢'.z.A :=
    fun b _ => mul_mem (hg b) (arithmeticMem_4 ε (hm b).1).1
  rw [heq]
  refine ⟨𝒢'.z.A.sum_mem hmem, ?_⟩
  rw [algebraMapEqSum _ _ _ hmem]
  simp only [Matrix.mulVec, dotProduct, matrixInProof_80, Germ.mvPolynomialIffEval, Matrix.of_apply, Function.comp_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [algebraMapInProof_2 _ (hg b) (arithmeticMem_4 ε (hm b).1).1, (arithmeticMem_4 ε (hm b).1).2, (hm b).2, mul_comm]

theorem existsSubmoduleSpan_4 (injectiveAlgebraMap_25 : CharZeroGermCondition) (hR : 𝒢.IntermediateFieldValMaskMaskData a X L 2) (hvImpl : 𝒢.LeadInlCarrier X L v)
    (hf : 𝒢.FieldIdentitySubmatrixCondition a X L f) (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y))
    (hdetImpl : (matrixInProof_80 (𝒢.z.val ∘ f) (𝒢.mvPolynomialIffEval v f) I).det ≠ 0) (y : Fin r → 𝒢'.K) :
    ∃ d ∈ Submodule.span 𝒢'.K (Set.range v'), ∀ i, d (ε.j (f (I i))) / ε.j (f (I i)) = y i := by
  set M := Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b)) with hM
  have hDiagonalEqDet : IsUnit M.det := isUnit_iff_ne_zero.2 (matrixNeZero_85 ε f I v v' injectiveAlgebraMap_25 hR hvImpl hf hlift hdetImpl)
  set c := y ᵥ* M⁻¹
  refine ⟨∑ k, c k • v' (.inl k),
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩), fun i => ?_⟩
  have hc : c ᵥ* M = y := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul M hDiagonalEqDet, Matrix.vecMul_one]
  rw [← hc, finset_sum_derivation_apply, Finset.sum_div]
  simp only [Matrix.vecMul, dotProduct, hM, Matrix.of_apply, mul_div_assoc]

theorem gIdentity_26 (injectiveAlgebraMap_25 : CharZeroGermCondition) (hR : 𝒢.IntermediateFieldValMaskMaskData a X L 2) (hvImpl : 𝒢.LeadInlCarrier X L v)
    (hf : 𝒢.FieldIdentitySubmatrixCondition a X L f) (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y))
    (hdetImpl : (matrixInProof_80 (𝒢.z.val ∘ f) (𝒢.mvPolynomialIffEval v f) I).det ≠ 0) (γ g : Fin r → 𝒢'.K)
    (h : ∀ a, aevalInProof_2 (ε.j ∘ f ∘ I) γ (v' (.inl a)) = aevalInProof_2 (ε.j ∘ f ∘ I) g (v' (.inl a))) : γ = g := by
  set M := Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b)) with hM
  have hDiagonalEqDet : IsUnit M.det := isUnit_iff_ne_zero.2 (matrixNeZero_85 ε f I v v' injectiveAlgebraMap_25 hR hvImpl hf hlift hdetImpl)
  have hZInProof : M *ᵥ γ = M *ᵥ g := funext fun k => by
    rw [hM, ← aevalEqMatrix_7 ε f I v', ← aevalEqMatrix_7 ε f I v', h k]
  calc γ = M⁻¹ *ᵥ (M *ᵥ γ) := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hDiagonalEqDet, Matrix.one_mulVec]
    _ = g := by rw [hZInProof, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hDiagonalEqDet, Matrix.one_mulVec]

theorem dEqZero_14 (injectiveAlgebraMap_25 : CharZeroGermCondition) (hR : 𝒢.IntermediateFieldValMaskMaskData a X L 2) (hvImpl : 𝒢.LeadInlCarrier X L v)
    (hf : 𝒢.FieldIdentitySubmatrixCondition a X L f) (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y)) (hnew : ∀ y i, v' (.inr i) (ε.j y) = 0)
    (hdetImpl : (matrixInProof_80 (𝒢.z.val ∘ f) (𝒢.mvPolynomialIffEval v f) I).det ≠ 0) {τ : Type} (c : τ → 𝒢'.K)
    (hc : ∀ k ∉ Set.range ε.e, 𝒢'.T k ∈ Set.range c) (d : Derivation ℚ 𝒢'.K 𝒢'.K)
    (hd : d ∈ Submodule.span 𝒢'.K (Set.range v')) (hdfImpl : ∀ i, d (ε.j (f (I i))) = 0) (hdc : ∀ i, d (c i) = 0) :
    d = 0 := by
  set M := Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b)) with hM
  have hDiagonalEqDet : IsUnit M.det := isUnit_iff_ne_zero.2 (matrixNeZero_85 ε f I v v' injectiveAlgebraMap_25 hR hvImpl hf hlift hdetImpl)
  obtain ⟨coef, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hd
  have happ : ∀ x : 𝒢.K, (∑ k, coef k • v' k) (ε.j x) = ∑ k, coef (.inl k) * v' (.inl k) (ε.j x) := by
    intro x
    rw [finset_sum_derivation_apply, Fintype.sum_sum_type]
    simp [hnew]
  have hzeroImpl : (coef ∘ Sum.inl) ᵥ* M = 0 := funext fun i => by
    simp only [Matrix.vecMul, dotProduct, hM, Matrix.of_apply, Function.comp_apply, Pi.zero_apply, ← mul_div_assoc,
      ← Finset.sum_div]
    rw [← happ, hdfImpl i, zero_div]
  have hinl : coef ∘ Sum.inl = 0 := by
    rw [← Matrix.vecMul_one (coef ∘ Sum.inl), ← Matrix.mul_nonsing_inv M hDiagonalEqDet, ← Matrix.vecMul_vecMul, hzeroImpl,
      Matrix.zero_vecMul]
  have hkill : ∀ x : 𝒢.K, (∑ k, coef k • v' k) (ε.j x) = 0 := by
    intro x
    rw [happ]
    exact Finset.sum_eq_zero fun k _ => by simp [show coef (.inl k) = 0 from congrFun hinl k]
  refine SizedCommutatorApplyTheory.dEqZero injectiveAlgebraMap_25 𝒢' _ fun k => ?_
  by_cases hk : k ∈ Set.range ε.e
  · obtain ⟨i, rfl⟩ := hk
    rw [ε.coord]
    exact hkill _
  · obtain ⟨t, ht⟩ := hc k hk
    rw [← ht]
    exact hdc t

section SubgroupCoreConditionCondition
variable {K κ : Type} [Field K] [CharZero K] [Fintype κ] (t g : κ → K)

private theorem aevalIdentity_415 (x y : Derivation ℚ K K) : aevalInProof_2 t g (x + y) = aevalInProof_2 t g x + aevalInProof_2 t g y := by
  simp only [aevalInProof_2, Derivation.add_apply, add_div, mul_add, Finset.sum_add_distrib]

private theorem aevalIdentity_287 (c : K) (x : Derivation ℚ K K) : aevalInProof_2 t g (c • x) = c * aevalInProof_2 t g x := by
  simp only [aevalInProof_2, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem aevalEqZero_159 : aevalInProof_2 t g 0 = 0 := by
  simp [aevalInProof_2]
end SubgroupCoreConditionCondition

theorem aevalIdentity_146 {K κ κ' μ : Type} [Field K] [CharZero K] [Fintype κ] [Fintype κ'] (t g : κ → K)
    (t' g' : κ' → K) (e : μ → Derivation ℚ K K) (h : ∀ m, aevalInProof_2 t g (e m) = aevalInProof_2 t' g' (e m))
    {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K (Set.range e)) : aevalInProof_2 t g d = aevalInProof_2 t' g' d := by
  induction hd using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    exact h m
  | zero => rw [aevalEqZero_159, aevalEqZero_159]
  | add x y _ _ hx hy => rw [aevalIdentity_415, aevalIdentity_415, hx, hy]
  | smul c x _ hx => rw [aevalIdentity_287, aevalIdentity_287, hx]

theorem rangeMembership_18 {K ι κ : Type} [Field K] [Fintype κ] [DecidableEq κ] {R : ℕ} (hR : 0 < R)
    (f : ι → K) (γ : κ → K) (l : κ) (hl : γ l = 1) (h : RangeCondition_8 R f γ) (i : κ) (hi : i ≠ l) :
    γ i ∈ Set.range f ∨ γ i + 1 ∈ Set.range f := by
  have h₁ := h l (fun j => if j = i then 1 else 0) fun j => by split_ifs <;> (simp; try omega)
  have h₂ := h l (fun j => (if j = i then 1 else 0) + if j = l then 1 else 0) fun j => by
    by_cases hji : j = i
    · subst hji
      simp [hi]
      omega
    · by_cases hjl : j = l <;> (simp [hji, hjl, Ne.symm hi]; try omega)
  simp only [hl, div_one, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Int.cast_add, add_mul, Finset.sum_add_distrib] at h₁ h₂
  rcases h₁ with h₁ | h₁
  · right
    rcases h₂ with h₂ | h₂
    · rw [h₁, zero_add] at h₂
      exact absurd h₂ one_ne_zero
    · exact h₂
  · exact Or.inl h₁

end Arithmetic.V.SharpForm.MatrixConditionCondition_5
