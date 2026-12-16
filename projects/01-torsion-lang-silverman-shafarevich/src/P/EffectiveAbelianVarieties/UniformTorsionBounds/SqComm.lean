import P.EffectiveAbelianVarieties.UniformTorsionBounds.HImageDisjoint

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.SubmatrixMulSubmatrixIdIdTheory
open Matrix
open Fintype (card)

def addSubgroupLam (R : Type) [Ring R] : Prop := ∀ (δ : ℕ) (x y : R), 0 < δ → δ • x = δ • y → x = y

theorem nsmulEqMulMulLeftCancel : addSubgroupLam ℝ := fun δ x y hδ h => by
  rw [nsmul_eq_mul, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hδ.ne') h

theorem subEqZeroNe (hZImpl : EvalDetLogCondition) : addSubgroupLam subringZMod := fun δ x y hδ h => by
  refine sub_eq_zero.mp (hZImpl.2.1 δ _ (by exact_mod_cast hδ.ne') ?_)
  rw [smul_sub, natCast_zsmul, natCast_zsmul, h, sub_self]

section alg
variable {κ ι : Type} {R : Type} [Ring R]

theorem xEqY_74 (hR : addSubgroupLam R) {X Y : Matrix κ ι R} {δ : ℕ} (hδ : 0 < δ) (h : δ • X = δ • Y) : X = Y := by
  ext i j; exact hR δ _ _ hδ (by simpa using congrFun (congrFun h i) j)

theorem torsionPointsEq_9 (δ : ℕ) (a : Matrix κ ι ℤ) : adjoinEqA R (δ • a) = δ • adjoinEqA R a := by ext; simp

theorem singleIdentity_12 [DecidableEq ι] : adjoinEqA R (1 : Matrix ι ι ℤ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [h, one_apply]

theorem torsionPointsEq_4 (a : Matrix κ ι ℤ) : adjoinEqA R aᵀ = (adjoinEqA R a)ᵀ := rfl

theorem mulIdentity_868 [Fintype κ] [DecidableEq ι] {a : Matrix ι κ ℤ} {T : Matrix κ ι ℤ} {δ : ℕ} (h : a * T = δ • 1) :
    adjoinEqA R a * adjoinEqA R T = δ • 1 := by rw [← mulIdentity_14, h, torsionPointsEq_9, singleIdentity_12]

variable [Fintype ι] [Fintype κ]

theorem mulIdentity_1450 (hR : addSubgroupLam R) {A : Matrix κ ι R} {A' : Matrix ι κ R} {J : Matrix ι ι R} {J' : Matrix κ κ R}
    {δ : ℕ} (hδ : 0 < δ) [DecidableEq ι] [DecidableEq κ] (h1 : A' * A = δ • 1) (h2 : A * A' = δ • 1)
    (hc : A * J = J' * A) : A' * J' = J * A' := by
  refine xEqY_74 hR hδ ?_
  calc δ • (A' * J') = A' * J' * (A * A') := by rw [h2, Matrix.mul_smul, Matrix.mul_one]
    _ = A' * (A * J) * A' := by rw [hc]; simp only [Matrix.mul_assoc]
    _ = δ • (J * A') := by rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]

theorem mulIdentity_905 (hR : addSubgroupLam R) {A : Matrix κ ι R} {A' : Matrix ι κ R} {J : Matrix ι ι R} {J' : Matrix κ κ R}
    {δ : ℕ} (hδ : 0 < δ) [DecidableEq ι] [DecidableEq κ] (h1 : A' * A = δ • 1) (hc : A * J = J' * A) (hJImpl : J' * J' = -1) :
    J * J = -1 := by
  refine xEqY_74 hR hδ ?_
  calc δ • (J * J) = A' * (A * J) * J := by
        rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
    _ = A' * (J' * J') * A := by
        rw [hc, Matrix.mul_assoc, Matrix.mul_assoc, hc]; simp only [Matrix.mul_assoc]
    _ = δ • (-1) := by rw [hJImpl, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, h1, smul_neg]

theorem isWeightedHomogeneousAeval {μ : Type} [Fintype μ] {A : Matrix κ ι R} {B : Matrix ι μ R} {J₁ : Matrix μ μ R}
    {J : Matrix ι ι R} {J' : Matrix κ κ R} (hB : B * J₁ = J * B) (hA : A * J = J' * A) :
    A * B * J₁ = J' * (A * B) := by
  rw [Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]

end alg

section int
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem sq_comm {A B : Matrix ι ι ℤ} {δ : ℕ} (hδ : 0 < δ) (h : A * B = δ • 1) : B * A = δ • 1 := by
  have hd : A.det ≠ 0 := by
    intro h0
    have := congrArg det h
    rw [det_mul, h0, zero_mul, ← Nat.cast_smul_eq_nsmul ℤ, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ (by exact_mod_cast hδ.ne') this.symm
  have e1 : A.det • (B * A) = A.det • (δ • (1 : Matrix ι ι ℤ)) := by
    calc A.det • (B * A) = (A.adjugate * A) * (B * A) := by rw [adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = A.adjugate * (A * B) * A := by simp only [Matrix.mul_assoc]
      _ = A.det • (δ • (1 : Matrix ι ι ℤ)) := by
          rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, adjugate_mul, smul_comm]
  ext i j
  exact mul_left_cancel₀ hd (by simpa only [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun e1 i) j)

theorem mulIdentity_992 (hc : card ι = card κ) {T : Matrix κ ι ℤ} {a : Matrix ι κ ℤ} {δ : ℕ} (hδ : 0 < δ)
    (h : a * T = δ • 1) : T * a = δ • 1 := by
  let e := Fintype.equivOfCardEq hc
  have h1 : a.submatrix id e * T.submatrix e id = δ • 1 := by
    rw [submatrix_mul_equiv, h, submatrix_id_id]
  have h2 := sq_comm hδ h1
  rw [← submatrix_mul T a e id e Function.bijective_id] at h2
  ext i j
  have := congrFun (congrFun h2 (e.symm i)) (e.symm j)
  simpa [one_apply] using this

end int

section blocks
variable {ι κ : Type}

theorem fromBlocksIdentity_13 {R : Type} [Ring R] (A : Matrix ι ι ℤ) (D : Matrix κ κ ℤ) :
    adjoinEqA R (fromBlocks A 0 0 D) = fromBlocks (adjoinEqA R A) 0 0 (adjoinEqA R D) := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp

theorem fromBlocksPosDef_6 [Fintype ι] [Fintype κ] {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (hA.1.fromBlocks (by simp) hD.1) fun x hx => ?_
  have key : star x ⬝ᵥ (fromBlocks A 0 0 D *ᵥ x) = star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) +
      star (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
    simp [dotProduct, Fintype.sum_sum_type, fromBlocks_mulVec]
  rw [key]
  by_cases ha : x ∘ Sum.inl = 0
  · have hb : x ∘ Sum.inr ≠ 0 := fun hb => hx (by
      funext i; rcases i with i | i
      exacts [congrFun ha i, congrFun hb i])
    rw [ha]; simpa using hD.dotProduct_mulVec_pos hb
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos ha) (hD.posSemidef.dotProduct_mulVec_nonneg _)

end blocks

section sys
variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem mulIff_20 {L : EvenAevalIdentityValuationData Γ ι} {L' : EvenAevalIdentityValuationData Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ adjoinEqA ℝ a * L.j = L'.j * adjoinEqA ℝ a ∧ ∀ s ∈ Δ, adjoinEqA subringZMod a * L.ρ s = L'.ρ s * adjoinEqA subringZMod a :=
  Iff.rfl

theorem fromBlocksIdentity_28 (L : EvenAevalIdentityValuationData Γ ι) (L' : EvenAevalIdentityValuationData Γ κ) : (L.mprInProof L').j = fromBlocks L.j 0 0 L'.j := rfl
theorem fromBlocksIdentity_22 (L : EvenAevalIdentityValuationData Γ ι) (L' : EvenAevalIdentityValuationData Γ κ) (s : Γ) : (L.mprInProof L').ρ s = fromBlocks (L.ρ s) 0 0 (L'.ρ s) := rfl

theorem inrBound (hZImpl : EvalDetLogCondition) (L : EvenAevalIdentityValuationData Γ ι) (L' : EvenAevalIdentityValuationData Γ κ) (Δ : Subgroup Γ) : IsSaturatedImpl (Hom L L' Δ) := by
  unfold IsSaturatedImpl
  intro m a hm ha
  rw [mulIff_20] at ha ⊢
  simp only [torsionPointsEq_9, Matrix.smul_mul, Matrix.mul_smul] at ha
  exact ⟨xEqY_74 nsmulEqMulMulLeftCancel hm ha.1, fun s hs => xEqY_74 (subEqZeroNe hZImpl) hm (ha.2 s hs)⟩

theorem unfoldMulIff (L : EvenAevalIdentityValuationData Γ ι) : CardSubringZModCondition L L := by
  unfold CardSubringZModCondition IsHomogeneousEvalCondition_4
  exact ⟨rfl, 1, mulIff_20.2 ⟨by rw [singleIdentity_12, Matrix.one_mul, Matrix.mul_one],
    fun s _ => by rw [singleIdentity_12, Matrix.one_mul, Matrix.mul_one]⟩, 1, one_pos, 1, by simp⟩

theorem mulIdentityMulIff (hZImpl : EvalDetLogCondition) {L : EvenAevalIdentityValuationData Γ ι} {L' : EvenAevalIdentityValuationData Γ κ} (h : CardSubringZModCondition L L') : CardSubringZModCondition L' L := by
  obtain ⟨hc, T, hT, δ, hδ, a, ha⟩ := h
  have hb := mulIdentity_992 hc hδ ha
  rw [mulIff_20] at hT
  unfold CardSubringZModCondition IsHomogeneousEvalCondition_4
  exact ⟨hc.symm, a, mulIff_20.2 ⟨mulIdentity_1450 nsmulEqMulMulLeftCancel hδ (mulIdentity_868 ha) (mulIdentity_868 hb) hT.1,
    fun s _ => mulIdentity_1450 (subEqZeroNe hZImpl) hδ (mulIdentity_868 ha) (mulIdentity_868 hb) (hT.2 s (Subgroup.mem_top s))⟩,
    δ, hδ, T, hb⟩

theorem mulIffUnfold {L₁ L : EvenAevalIdentityValuationData Γ ι} {L' : EvenAevalIdentityValuationData Γ κ} (h₁ : CardSubringZModCondition L₁ L) (h : CardSubringZModCondition L L') : CardSubringZModCondition L₁ L' := by
  obtain ⟨_, T₁, hT₁, δ₁, hδ₁, a₁, ha₁⟩ := h₁
  obtain ⟨hc, T, hT, δ, hδ, a, ha⟩ := h
  rw [mulIff_20] at hT₁ hT
  unfold CardSubringZModCondition IsHomogeneousEvalCondition_4
  refine ⟨hc, T * T₁, mulIff_20.2 ⟨?_, fun s hs => ?_⟩, δ * δ₁, Nat.mul_pos hδ hδ₁, a₁ * a, ?_⟩
  · rw [mulIdentity_14]; exact isWeightedHomogeneousAeval hT₁.1 hT.1
  · rw [mulIdentity_14]; exact isWeightedHomogeneousAeval (hT₁.2 s hs) (hT.2 s hs)
  · calc a₁ * a * (T * T₁) = a₁ * (a * T) * T₁ := by simp only [Matrix.mul_assoc]
      _ = (δ * δ₁) • 1 := by
        rw [ha, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ha₁, mul_smul]

theorem addSubmonoidInProof_12 {L : EvenAevalIdentityValuationData Γ ι} {L' : EvenAevalIdentityValuationData Γ κ} (h : CardSubringZModCondition L L') (χ : Γ → subringZMod) (hp : addSubmonoidInProof χ L') :
    addSubmonoidInProof χ L := by
  obtain ⟨hc, T, hT, δ, hδ, a, ha⟩ := h
  obtain ⟨E', hj, ⟨hE1, hE2Impl⟩, hMap_3⟩ := hp
  rw [mulIff_20] at hT
  unfold addSubmonoidInProof IsAlgebraicInlIdentityCondition IsRiemannForm
  refine ⟨Tᵀ * E' * T, mulIdentity_905 nsmulEqMulMulLeftCancel hδ (mulIdentity_868 ha) hT.1 hj, ⟨?_, ?_⟩, fun s => ?_⟩
  · simp [transpose_mul, hE1, Matrix.mul_assoc]
  · have hj2 : L.jᵀ * (adjoinEqA ℝ T)ᵀ = (adjoinEqA ℝ T)ᵀ * L'.jᵀ := by
      rw [← transpose_mul, ← transpose_mul, hT.1]
    have e : L.jᵀ * adjoinEqA ℝ (Tᵀ * E' * T) = (adjoinEqA ℝ T)ᴴ * (L'.jᵀ * adjoinEqA ℝ E') * adjoinEqA ℝ T := by
      calc L.jᵀ * adjoinEqA ℝ (Tᵀ * E' * T) = L.jᵀ * (adjoinEqA ℝ T)ᵀ * adjoinEqA ℝ E' * adjoinEqA ℝ T := by
            rw [mulIdentity_14, mulIdentity_14, torsionPointsEq_4]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hj2, conjTranspose_eq_transpose_of_trivial]; simp only [Matrix.mul_assoc]
    have inj : Function.Injective (adjoinEqA ℝ T).mulVec := by
      intro v w hvw
      have := congrArg (adjoinEqA ℝ a *ᵥ ·) hvw
      simp only [mulVec_mulVec, mulIdentity_868 ha, smul_mulVec, one_mulVec] at this
      exact funext fun i => nsmulEqMulMulLeftCancel δ _ _ hδ (by simpa using congrFun this i)
    rw [e]; exact hE2Impl.conjTranspose_mul_mul_same inj
  · have h1 := hT.2 s (Subgroup.mem_top s)
    have h2 : (L.ρ s)ᵀ * (adjoinEqA subringZMod T)ᵀ = (adjoinEqA subringZMod T)ᵀ * (L'.ρ s)ᵀ := by
      rw [← transpose_mul, ← transpose_mul, h1]
    calc (L.ρ s)ᵀ * adjoinEqA subringZMod (Tᵀ * E' * T) * L.ρ s
        = (L.ρ s)ᵀ * (adjoinEqA subringZMod T)ᵀ * adjoinEqA subringZMod E' * (adjoinEqA subringZMod T * L.ρ s) := by
          rw [mulIdentity_14, mulIdentity_14, torsionPointsEq_4]; simp only [Matrix.mul_assoc]
      _ = (adjoinEqA subringZMod T)ᵀ * ((L'.ρ s)ᵀ * adjoinEqA subringZMod E' * L'.ρ s) * adjoinEqA subringZMod T := by
          rw [h2, h1]; simp only [Matrix.mul_assoc]
      _ = χ s • adjoinEqA subringZMod (Tᵀ * E' * T) := by
          rw [hMap_3 s, Matrix.mul_smul, Matrix.smul_mul, mulIdentity_14, mulIdentity_14, torsionPointsEq_4]

theorem hTHa {L L₁ : EvenAevalIdentityValuationData Γ ι} {L' L₁' : EvenAevalIdentityValuationData Γ κ} (h : CardSubringZModCondition L₁ L) (h' : CardSubringZModCondition L₁' L') :
    CardSubringZModCondition (L₁.mprInProof L₁') (L.mprInProof L') := by
  obtain ⟨_, T, hT, δ, hδ, a, ha⟩ := h
  obtain ⟨_, T', hT', δ', hLe_2, a', ha'⟩ := h'
  rw [mulIff_20] at hT hT'
  unfold CardSubringZModCondition IsHomogeneousEvalCondition_4
  refine ⟨rfl, fromBlocks T 0 0 T', mulIff_20.2 ⟨?_, fun s hs => ?_⟩, δ * δ', Nat.mul_pos hδ hLe_2,
    fromBlocks (δ' • a) 0 0 (δ • a'), ?_⟩
  · rw [fromBlocksIdentity_13, fromBlocksIdentity_28, fromBlocksIdentity_28, fromBlocks_multiply, fromBlocks_multiply]; simp [hT.1, hT'.1]
  · rw [fromBlocksIdentity_13, fromBlocksIdentity_22, fromBlocksIdentity_22, fromBlocks_multiply, fromBlocks_multiply]; simp [hT.2 s hs, hT'.2 s hs]
  · have e1 : δ' • a * T = (δ * δ') • (1 : Matrix ι ι ℤ) := by
      rw [Matrix.smul_mul, ha, smul_smul, Nat.mul_comm]
    have e2 : δ • a' * T' = (δ * δ') • (1 : Matrix κ κ ℤ) := by rw [Matrix.smul_mul, ha', smul_smul]
    rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, e1, e2]
    rw [← fromBlocks_one, fromBlocks_smul]; simp only [smul_zero]

theorem fromBlocksInProof_9 {L : EvenAevalIdentityValuationData Γ ι} {L' : EvenAevalIdentityValuationData Γ κ} (χ : Γ → subringZMod) (E : Matrix ι ι ℤ) (E' : Matrix κ κ ℤ)
    (h : IsAlgebraicInlIdentityCondition χ L E) (h' : IsAlgebraicInlIdentityCondition χ L' E') : IsAlgebraicInlIdentityCondition χ (L.mprInProof L') (fromBlocks E 0 0 E') := by
  obtain ⟨hj, ⟨hE1, hE2Impl⟩, hMap_3⟩ := h
  obtain ⟨hj', ⟨hPowBoundEqZero, powBoundInProof_1964⟩, hHj_2⟩ := h'
  unfold IsAlgebraicInlIdentityCondition IsRiemannForm
  refine ⟨?_, ⟨?_, ?_⟩, fun s => ?_⟩
  · rw [fromBlocksIdentity_28, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]; simp [hj, hj']
  · rw [fromBlocks_transpose, hE1, hPowBoundEqZero, fromBlocks_neg]; simp
  · have e : (fromBlocks L.j 0 0 L'.j)ᵀ * (fromBlocks E 0 0 E').map (Int.cast : ℤ → ℝ) =
        fromBlocks (L.jᵀ * E.map (Int.cast : ℤ → ℝ)) 0 0 (L'.jᵀ * E'.map (Int.cast : ℤ → ℝ)) := by
      rw [fromBlocks_map, fromBlocks_transpose, fromBlocks_multiply]; simp
    rw [fromBlocksIdentity_28, e]; exact fromBlocksPosDef_6 hE2Impl powBoundInProof_1964
  · rw [fromBlocksIdentity_22, fromBlocksIdentity_13, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul]
    simp [hMap_3 s, hHj_2 s]

end sys
end TorsionPoints.P.SubmatrixMulSubmatrixIdIdTheory

open TorsionPoints.P.SubmatrixMulSubmatrixIdIdTheory in
theorem TorsionPoints.P.torsionPoints_11 (hZH : TorsionPoints.EvalDetLogCondition) : TorsionPoints.IsSaturatedAddSubmonoidCondition := by
  unfold TorsionPoints.IsSaturatedAddSubmonoidCondition TorsionPoints.KeepKeepData
  intro Γ ι κ _ _ _ _ _ L L'
  exact ⟨fun Δ => inrBound hZH L L' Δ, unfoldMulIff L,
    fun h => ⟨mulIdentityMulIff hZH h, fun L₁ h₁ => mulIffUnfold h₁ h, fun χ hp => addSubmonoidInProof_12 h χ hp⟩,
    fun L₁ L₁' h₁ h₁' => hTHa h₁ h₁', fun χ E E' hE hEImpl => fromBlocksInProof_9 χ E E' hE hEImpl⟩
