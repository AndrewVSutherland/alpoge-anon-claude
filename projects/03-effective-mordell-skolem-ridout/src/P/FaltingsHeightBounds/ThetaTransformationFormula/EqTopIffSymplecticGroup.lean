module
public import P.FaltingsHeightBounds.ThetaTransformationFormula.FrameCondition

public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix

variable {g : ℕ}

private def subgroupSymplecticGroup (g : ℕ) : Subgroup (symplecticGroup (Fin g) ℤ) :=
  Subgroup.closure {γ : symplecticGroup (Fin g) ℤ | γ.1 = J (Fin g) ℤ ∨
      (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ.1 = fromBlocks 1 B 0 1) ∨
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ γ.1 = fromBlocks U 0 0 (U⁻¹)ᵀ}

private def symplecticGroupInProof_3 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 S 0 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp [hS], by simp⟩⟩

private def symplecticGroupInProof_9 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 0 S 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp [hS], by simp, by simp⟩⟩

private def symplecticGroupInProof (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks U 0 0 Vᵀ, SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp, by
    rw [← transpose_mul, mul_eq_one_comm.1 h]; simp⟩⟩

private lemma symplecticGroupMembership_6 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroupInProof_3 S hS ∈ subgroupSymplecticGroup g :=
  Subgroup.subset_closure (Or.inr (Or.inl ⟨S, hS, rfl⟩))

private lemma symplecticGroupMembership_4 (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1) :
    symplecticGroupInProof U V h ∈ subgroupSymplecticGroup g := by
  refine Subgroup.subset_closure (Or.inr (Or.inr ⟨U, isUnit_det_of_right_inverse h, ?_⟩))
  simp [symplecticGroupInProof, inv_eq_right_inv h]

private lemma symplecticGroupMembership_12 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroupInProof_9 S hS ∈ subgroupSymplecticGroup g := by
  have hJImpl : SymplecticGroup.symJ (Fin g) ℤ ∈ subgroupSymplecticGroup g :=
    Subgroup.subset_closure (Or.inl rfl)
  have hneg : (-S)ᵀ = -S := by rw [transpose_neg, hS]
  have key : symplecticGroupInProof_9 S hS = SymplecticGroup.symJ (Fin g) ℤ *
      symplecticGroupInProof_3 (-S) hneg * (SymplecticGroup.symJ (Fin g) ℤ)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    apply Subtype.ext
    simp [symplecticGroupInProof_9, symplecticGroupInProof_3, SymplecticGroup.coe_J, J, fromBlocks_multiply]
  rw [key]
  exact mul_mem (mul_mem hJImpl (symplecticGroupMembership_6 _ _)) (inv_mem hJImpl)

private lemma symplecticGroupEqElim (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (symplecticGroupInProof_3 S hS).1 *ᵥ Sum.elim a c = Sum.elim (a + S *ᵥ c) c := by
  simp [symplecticGroupInProof_3, fromBlocks_mulVec]

private lemma symplecticGroupEqElim_8 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (symplecticGroupInProof_9 S hS).1 *ᵥ Sum.elim a c = Sum.elim a (S *ᵥ a + c) := by
  simp [symplecticGroupInProof_9, fromBlocks_mulVec]

private lemma blockDiagonalIdentity (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1)
    (a c : Fin g → ℤ) :
    (symplecticGroupInProof U V h).1 *ᵥ Sum.elim a c = Sum.elim (U *ᵥ a) (Vᵀ *ᵥ c) := by
  simp [symplecticGroupInProof, fromBlocks_mulVec]

private def ElimSingleCondition (F : Finset (Fin g)) (γ : symplecticGroup (Fin g) ℤ) : Prop :=
  ∀ j ∉ F, γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0 ∧
    γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)

private lemma ElimSingleCondition.mul {F : Finset (Fin g)} {γ δ : symplecticGroup (Fin g) ℤ}
    (hγ : ElimSingleCondition F γ) (hδ : ElimSingleCondition F δ) : ElimSingleCondition F (γ * δ) := by
  intro j hj
  simp only [MulMemClass.coe_mul, ← mulVec_mulVec, (hδ j hj).1, (hδ j hj).2, (hγ j hj).1,
    (hγ j hj).2, and_self]

private lemma singleIdentity_60 (j : Fin g) :
    (Sum.elim (Pi.single j 1) 0 : Fin g ⊕ Fin g → ℤ) = Pi.single (Sum.inl j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

private lemma singleIdentity_70 (j : Fin g) :
    (Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) : Fin g ⊕ Fin g → ℤ) =
      Pi.single (Sum.inr j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

private lemma inrEqInl_2 (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inr j) y = J (Fin g) ℤ y (Sum.inl j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inl j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← singleIdentity_60, h] at h2
  rw [singleIdentity_60, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

private lemma inlEqInr_3 (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inl j) y = -J (Fin g) ℤ y (Sum.inr j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inr j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← singleIdentity_70, h] at h2
  rw [singleIdentity_70, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

private def FamIsAlgebraicCondition (v : Fin g ⊕ Fin g → ℤ) : Prop :=
  ∀ d : ℤ, (∀ x, d ∣ v x) → IsUnit d

private lemma FamIsAlgebraicCondition.hprimElim {v : Fin g ⊕ Fin g → ℤ} (hvImpl : FamIsAlgebraicCondition v)
    (γ : symplecticGroup (Fin g) ℤ) : FamIsAlgebraicCondition (γ.1 *ᵥ v) := by
  intro d hd
  apply hvImpl d
  have hv' : v = (γ⁻¹).1 *ᵥ (γ.1 *ᵥ v) := by
    rw [mulVec_mulVec, ← MulMemClass.coe_mul, inv_mul_cancel]; simp
  intro x
  rw [hv']
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun y _ => Dvd.dvd.mul_left (hd y) _

private def symplecticGroupInProof_12 (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  symplecticGroupInProof_3 (single i i k) (by simp)

private def symplecticGroupInProof_10 (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  symplecticGroupInProof_9 (single i i k) (by simp)

private def symplecticGroupInProof_6 (i j : Fin g) (k : ℤ) (hij : i ≠ j) : symplecticGroup (Fin g) ℤ :=
  symplecticGroupInProof (1 + single i j k) (1 - single i j k) (by
    have h0 : single i j k * single i j k = 0 := by simp [Ne.symm hij]
    rw [add_mul, one_mul, mul_sub, mul_one, h0]; abel)

private lemma symplecticGroupMembership_3 (i : Fin g) (k : ℤ) : symplecticGroupInProof_12 i k ∈ subgroupSymplecticGroup g :=
  symplecticGroupMembership_6 _ _

private lemma symplecticGroupMembership_5 (i : Fin g) (k : ℤ) : symplecticGroupInProof_10 i k ∈ subgroupSymplecticGroup g :=
  symplecticGroupMembership_12 _ _

private lemma symplecticGroupMembership_2 (i j : Fin g) (k : ℤ) (hij : i ≠ j) :
    symplecticGroupInProof_6 i j k hij ∈ subgroupSymplecticGroup g :=
  symplecticGroupMembership_4 _ _ _

private lemma symplecticGroupEqElim_2 (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (symplecticGroupInProof_12 i k).1 *ᵥ Sum.elim a c = Sum.elim (a + Pi.single i (k * c i)) c := by
  rw [symplecticGroupInProof_12, symplecticGroupEqElim]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

private lemma symplecticGroupEqElim_4 (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (symplecticGroupInProof_10 i k).1 *ᵥ Sum.elim a c = Sum.elim a (Pi.single i (k * a i) + c) := by
  rw [symplecticGroupInProof_10, symplecticGroupEqElim_8]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

private lemma symplecticGroupEqElim_3 (i j : Fin g) (k : ℤ) (hij : i ≠ j) (a c : Fin g → ℤ) :
    (symplecticGroupInProof_6 i j k hij).1 *ᵥ Sum.elim a c =
      Sum.elim (a + Pi.single i (k * a j)) (c - Pi.single j (k * c i)) := by
  rw [symplecticGroupInProof_6, blockDiagonalIdentity]
  congr 1 <;> funext x <;>
    simp [add_mulVec, sub_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]

private lemma symplecticGroupInProof_4 {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    ElimSingleCondition F (symplecticGroupInProof_12 i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [symplecticGroupEqElim_2] <;> congr 1 <;> funext x <;> simp [Pi.single_apply, hij]

private lemma symplecticGroupInProof_5 {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    ElimSingleCondition F (symplecticGroupInProof_10 i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [symplecticGroupEqElim_4] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, hij]

private lemma symplecticGroupInProof_2 {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) (hij : i ≠ j) : ElimSingleCondition F (symplecticGroupInProof_6 i j k hij) := by
  intro l hl
  have hilImpl : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [symplecticGroupEqElim_3] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, hilImpl, hjl]

private def expBound (a c : Fin g → ℤ) : ℕ :=
  ∑ x, ((a x).natAbs + 2 * (c x).natAbs)

private lemma expBoundStrictBound {a c a' c' : Fin g → ℤ} (i : Fin g)
    (h : ∀ x, x ≠ i → a' x = a x ∧ c' x = c x)
    (hi : (a' i).natAbs + 2 * (c' i).natAbs < (a i).natAbs + 2 * (c i).natAbs) :
    expBound a' c' < expBound a c := by
  refine Finset.sum_lt_sum (fun x _ => ?_) ⟨i, Finset.mem_univ _, hi⟩
  by_cases hx : x = i
  · subst hx; exact hi.le
  · rw [(h x hx).1, (h x hx).2]

private lemma natAbsStrictBound (x y : ℤ) (hy : y ≠ 0) (h : y.natAbs ≤ x.natAbs) :
    ∃ k : ℤ, (x + k * y).natAbs < x.natAbs := by
  refine ⟨if (0 < x) = (0 < y) then -1 else 1, ?_⟩
  split_ifs with hs <;> simp at hs <;> omega

private lemma oneMemClassCoeOne (F : Finset (Fin g)) : ElimSingleCondition F 1 := by
  intro j _
  simp only [OneMemClass.coe_one, one_mulVec, and_self]

private lemma algebraicIndependentGtIdeal (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) (n : ℕ) :
    ∀ a c : Fin g → ℤ, expBound a c = n → (∀ j ∉ F, a j = 0 ∧ c j = 0) →
      FamIsAlgebraicCondition (Sum.elim a c) → ∃ h : symplecticGroup (Fin g) ℤ, h ∈ subgroupSymplecticGroup g ∧
        ElimSingleCondition F h ∧ h.1 *ᵥ Sum.elim a c = Sum.elim (Pi.single p 1) 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a c hn hs hprim
  have step : ∀ (m : symplecticGroup (Fin g) ℤ) (a' c' : Fin g → ℤ), m ∈ subgroupSymplecticGroup g →
      ElimSingleCondition F m → m.1 *ᵥ Sum.elim a c = Sum.elim a' c' → expBound a' c' < expBound a c →
      (∀ j ∉ F, a' j = 0 ∧ c' j = 0) →
        ∃ h : symplecticGroup (Fin g) ℤ, h ∈ subgroupSymplecticGroup g ∧
          ElimSingleCondition F h ∧ h.1 *ᵥ Sum.elim a c = Sum.elim (Pi.single p 1) 0 := by
    intro m a' c' hm isHomogeneousGt algebraMapInProof_147 hw hs'
    obtain ⟨h, hh, hFInProof_5, hhv⟩ := ih _ (hn ▸ hw) a' c' rfl hs' (algebraMapInProof_147 ▸ hprim.hprimElim m)
    exact ⟨h * m, mul_mem hh hm, hFInProof_5.mul isHomogeneousGt, by
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, algebraMapInProof_147, hhv]⟩
  have subalgebraConditionGt_2 : ∀ i, (a i ≠ 0 ∨ c i ≠ 0) → i ∈ F := fun i hi => by
    by_contra h
    rcases hi with hi | hi
    · exact hi (hs i h).1
    · exact hi (hs i h).2
  have supp : ∀ (i : Fin g) (t : ℤ) (f : Fin g → ℤ), i ∈ F → (∀ j ∉ F, f j = 0) →
      ∀ j ∉ F, (f + Pi.single i t : Fin g → ℤ) j = 0 := by
    intro i t f hi hf j hj
    have : j ≠ i := fun h => hj (h ▸ hi)
    simp [hf j hj, this]
  have hSymplecticGroup_2 : ∀ (i : Fin g) (t : ℤ) (f : Fin g → ℤ), i ∈ F → (∀ j ∉ F, f j = 0) →
      ∀ j ∉ F, (Pi.single i t + f : Fin g → ℤ) j = 0 := by
    intro i t f hi hf j hj
    rw [add_comm]; exact supp i t f hi hf j hj
  by_cases hA : ∃ i, a i ≠ 0 ∧ c i ≠ 0
  · obtain ⟨i, hai, hci⟩ := hA
    have hIntegrableIdentity_3 := subalgebraConditionGt_2 i (Or.inl hai)
    rcases le_or_gt (c i).natAbs (a i).natAbs with hle | hlt
    · obtain ⟨k, hk⟩ := natAbsStrictBound (a i) (c i) hci hle
      exact step (symplecticGroupInProof_12 i k) _ _ (symplecticGroupMembership_3 i k) (symplecticGroupInProof_4 hIntegrableIdentity_3 k)
        (symplecticGroupEqElim_2 i k a c) (expBoundStrictBound i (fun x hx => by simp [hx]) (by simp; omega))
        (fun j hj => ⟨supp i _ a hIntegrableIdentity_3 (fun j hj => (hs j hj).1) j hj, (hs j hj).2⟩)
    · obtain ⟨k, hk⟩ := natAbsStrictBound (c i) (a i) hai hlt.le
      exact step (symplecticGroupInProof_10 i k) _ _ (symplecticGroupMembership_5 i k) (symplecticGroupInProof_5 hIntegrableIdentity_3 k)
        (symplecticGroupEqElim_4 i k a c) (expBoundStrictBound i (fun x hx => by simp [hx]) (by simp; omega))
        (fun j hj => ⟨(hs j hj).1, hSymplecticGroup_2 i _ c hIntegrableIdentity_3 (fun j hj => (hs j hj).2) j hj⟩)
  push Not at hA
  by_cases hB : ∃ i, c i ≠ 0
  · obtain ⟨i, hci⟩ := hB
    have hai : a i = 0 := by
      by_contra h; exact hci (hA i h)
    have hIntegrableIdentity_3 := subalgebraConditionGt_2 i (Or.inr hci)
    refine step (symplecticGroupInProof_10 i (-1) * symplecticGroupInProof_12 i 1) (a + Pi.single i (c i))
      (Pi.single i (-(c i)) + c) (mul_mem (symplecticGroupMembership_5 i _) (symplecticGroupMembership_3 i _))
      ((symplecticGroupInProof_5 hIntegrableIdentity_3 _).mul (symplecticGroupInProof_4 hIntegrableIdentity_3 _)) ?_
      (expBoundStrictBound i (fun x hx => by simp [hx]) (by simp [hai]; omega))
      (fun j hj => ⟨supp i _ a hIntegrableIdentity_3 (fun j hj => (hs j hj).1) j hj,
        hSymplecticGroup_2 i _ c hIntegrableIdentity_3 (fun j hj => (hs j hj).2) j hj⟩)
    rw [MulMemClass.coe_mul, ← mulVec_mulVec, symplecticGroupEqElim_2, symplecticGroupEqElim_4]
    simp [hai]
  push Not at hB
  have hc : c = 0 := funext hB
  subst hc
  by_cases hC : ∃ i j, i ≠ j ∧ a i ≠ 0 ∧ a j ≠ 0
  · have key : ∀ i j (hij : i ≠ j), a i ≠ 0 → a j ≠ 0 →
        (a j).natAbs ≤ (a i).natAbs →
        ∃ h : symplecticGroup (Fin g) ℤ, h ∈ subgroupSymplecticGroup g ∧ ElimSingleCondition F h ∧
          h.1 *ᵥ Sum.elim a 0 = Sum.elim (Pi.single p 1) 0 := by
      intro i j hij hai haj hle
      obtain ⟨k, hk⟩ := natAbsStrictBound (a i) (a j) haj hle
      have hIntegrableIdentity_3 := subalgebraConditionGt_2 i (Or.inl hai)
      have hRangeNeSubtype := subalgebraConditionGt_2 j (Or.inl haj)
      refine step (symplecticGroupInProof_6 i j k hij) (a + Pi.single i (k * a j)) 0
        (symplecticGroupMembership_2 i j k hij) (symplecticGroupInProof_2 hIntegrableIdentity_3 hRangeNeSubtype k hij) ?_
        (expBoundStrictBound i (fun x hx => by simp [hx]) (by simp; omega))
        (fun l hl => ⟨supp i _ a hIntegrableIdentity_3 (fun j hj => (hs j hj).1) l hl, rfl⟩)
      rw [symplecticGroupEqElim_3]; simp
    obtain ⟨i, j, hij, hai, haj⟩ := hC
    rcases le_total (a j).natAbs (a i).natAbs with hle | hle
    · exact key i j hij hai haj hle
    · exact key j i hij.symm haj hai hle
  push Not at hC
  obtain ⟨q, hq⟩ : ∃ q, a q ≠ 0 := by
    by_contra h
    push Not at h
    have h2 := hprim 2 (fun x => by cases x <;> simp [h])
    rw [Int.isUnit_iff] at h2
    omega
  have hCardIdentity_5 := subalgebraConditionGt_2 q (Or.inl hq)
  obtain ⟨u, ha⟩ : ∃ u, a = Pi.single q u := ⟨a q, funext fun x => by
    by_cases hx : x = q
    · subst hx; simp
    · simp [hx, hC q x (Ne.symm hx) hq]⟩
  subst ha
  have hu : IsUnit u := hprim u (fun x => by
    cases x with
    | inl x => by_cases hx : x = q <;> simp [hx]
    | inr x => simp)
  rcases Int.isUnit_iff.1 hu with rfl | rfl
  · by_cases hqp : q = p
    · subst hqp
      exact ⟨1, one_mem _, oneMemClassCoeOne F, by rw [OneMemClass.coe_one, one_mulVec]⟩
    · refine ⟨symplecticGroupInProof_6 q p (-1) hqp * symplecticGroupInProof_6 p q 1 (Ne.symm hqp),
        mul_mem (symplecticGroupMembership_2 _ _ _ _) (symplecticGroupMembership_2 _ _ _ _),
        (symplecticGroupInProof_2 hCardIdentity_5 hp _ _).mul (symplecticGroupInProof_2 hp hCardIdentity_5 _ _), ?_⟩
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, symplecticGroupEqElim_3, symplecticGroupEqElim_3]
      congr 1 <;> funext x <;> simp [Pi.single_apply, Ne.symm hqp] <;> split_ifs <;> omega
  · by_cases hqp : q = p
    · subst hqp
      refine ⟨symplecticGroupInProof_10 q 1 * symplecticGroupInProof_12 q (-2) * symplecticGroupInProof_10 q 1,
        mul_mem (mul_mem (symplecticGroupMembership_5 _ _) (symplecticGroupMembership_3 _ _)) (symplecticGroupMembership_5 _ _),
        ((symplecticGroupInProof_5 hp _).mul (symplecticGroupInProof_4 hp _)).mul (symplecticGroupInProof_5 hp _), ?_⟩
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, ← mulVec_mulVec, ← mulVec_mulVec,
        symplecticGroupEqElim_4, symplecticGroupEqElim_2, symplecticGroupEqElim_4]
      congr 1 <;> funext x <;> simp [Pi.single_apply] <;> split_ifs <;> omega
    · refine ⟨symplecticGroupInProof_6 q p 1 hqp * symplecticGroupInProof_6 p q (-1) (Ne.symm hqp),
        mul_mem (symplecticGroupMembership_2 _ _ _ _) (symplecticGroupMembership_2 _ _ _ _),
        (symplecticGroupInProof_2 hCardIdentity_5 hp _ _).mul (symplecticGroupInProof_2 hp hCardIdentity_5 _ _), ?_⟩
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, symplecticGroupEqElim_3, symplecticGroupEqElim_3]
      congr 1 <;> funext x <;> simp [Pi.single_apply, Ne.symm hqp] <;> split_ifs <;> omega

private lemma existsSymplecticGroupElim_2 (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) (a c : Fin g → ℤ)
    (hs : ∀ j ∉ F, a j = 0 ∧ c j = 0) (hcp : c p = 1) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ subgroupSymplecticGroup g ∧ ElimSingleCondition F h ∧
      h.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      h.1 *ᵥ Sum.elim a c = Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set e : Fin g → ℤ := Pi.single p 1 with he
  set S : Matrix (Fin g) (Fin g) ℤ := single p p (a ⬝ᵥ c) - (vecMulVec a e + vecMulVec e a)
    with hSdef
  have hS : Sᵀ = S := by
    rw [hSdef, transpose_sub, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
      transpose_single, add_comm (vecMulVec e a)]
  set d : Fin g → ℤ := c - e with vecMulVecInProof_2
  have hd : d p = 0 := by simp [vecMulVecInProof_2, he, hcp]
  have hdd : vecMulVec e d * vecMulVec e d = 0 := by
    ext x y
    simp only [mul_apply, vecMulVec_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single p (fun z _ hz => by simp [he, hz]) (by simp)]
    simp [hd]
  have hUV : (1 + vecMulVec e d) * (1 - vecMulVec e d) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, hdd]; abel
  have hSc : a + S *ᵥ c = 0 := by
    funext x
    simp [hSdef, sub_mulVec, add_mulVec, vecMulVec_mulVec, single_mulVec, he, hcp,
      Pi.single_apply, Function.update_apply]
  refine ⟨symplecticGroupInProof _ _ hUV * symplecticGroupInProof_3 S hS,
    mul_mem (symplecticGroupMembership_4 _ _ _) (symplecticGroupMembership_6 _ _), ?_, ?_, ?_⟩
  · intro j hj
    have hjpImpl : p ≠ j := fun h => hj (h ▸ hp)
    have hdj : d j = 0 := by simp [vecMulVecInProof_2, he, (hs j hj).2, Ne.symm hjpImpl]
    have hSingleIdentity_12 : S *ᵥ Pi.single j 1 = 0 := by
      funext x
      simp [hSdef, he, hjpImpl, Ne.symm hjpImpl, (hs j hj).1, Pi.single_apply, vecMulVec_apply]
    constructor
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, symplecticGroupEqElim, blockDiagonalIdentity]
      congr 1 <;> funext x <;>
        simp [he, hdj, Pi.single_apply, vecMulVec_apply, one_apply]
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, symplecticGroupEqElim, hSingleIdentity_12,
        blockDiagonalIdentity]
      congr 1 <;> funext x <;>
        simp [he, Ne.symm hjpImpl, Pi.single_apply, vecMulVec_apply, one_apply]
  · rw [MulMemClass.coe_mul, ← mulVec_mulVec, symplecticGroupEqElim, blockDiagonalIdentity]
    congr 1 <;> funext x <;>
      simp [he, hd, Pi.single_apply, vecMulVec_apply, one_apply]
  · rw [MulMemClass.coe_mul, ← mulVec_mulVec, symplecticGroupEqElim, hSc, blockDiagonalIdentity]
    congr 1 <;> funext x <;>
      simp [sub_mulVec, vecMulVec_mulVec, he, vecMulVecInProof_2, hcp, Pi.single_apply]

private lemma elimEqInl_3 (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) : (γ.1 *ᵥ Sum.elim (Pi.single p 1) 0) x = γ.1 x (Sum.inl p) := by
  rw [singleIdentity_60, mulVec_single_one]; rfl

private lemma singleEqInr_2 (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) :
    (γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1)) x = γ.1 x (Sum.inr p) := by
  rw [singleIdentity_70, mulVec_single_one]; rfl

private lemma existsSymplecticGroupElim (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F)
    (γ : symplecticGroup (Fin g) ℤ) (hγ : ElimSingleCondition F γ) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ subgroupSymplecticGroup g ∧ ElimSingleCondition F h ∧
      (h * γ).1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      (h * γ).1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) =
        Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set v := γ.1 *ᵥ Sum.elim (Pi.single p 1) 0 with hvImpl
  have hsvImpl : ∀ j ∉ F, (v ∘ Sum.inl) j = 0 ∧ (v ∘ Sum.inr) j = 0 := by
    intro j hj
    have hpj : p ≠ j := fun h => hj (h ▸ hp)
    simp only [Function.comp_apply, hvImpl, elimEqInl_3,
      inrEqInl_2 γ j (hγ j hj).1, inlEqInr_3 γ j (hγ j hj).2]
    simp [J, one_apply, hpj]
  have hprim : FamIsAlgebraicCondition (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr)) := by
    rw [Sum.elim_comp_inl_inr, hvImpl]
    refine FamIsAlgebraicCondition.hprimElim (fun d hd => isUnit_of_dvd_one ?_) γ
    simpa using hd (Sum.inl p)
  obtain ⟨h₁, hh₁, hF₁, hv₁⟩ := algebraicIndependentGtIdeal F p hp _ _ _ rfl hsvImpl hprim
  rw [Sum.elim_comp_inl_inr] at hv₁
  set δ := h₁ * γ with hδ
  have hδ₁ : δ.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 := by
    rw [hδ, MulMemClass.coe_mul, ← mulVec_mulVec, ← hvImpl, hv₁]
  have hMvPolynomialIdentity_17 : ElimSingleCondition F δ := hF₁.mul hγ
  set w := δ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) with hw
  have hMulMemAdjoin : ∀ j ∉ F, (w ∘ Sum.inl) j = 0 ∧ (w ∘ Sum.inr) j = 0 := by
    intro j hj
    have hpj : p ≠ j := fun h => hj (h ▸ hp)
    simp only [Function.comp_apply, hw, singleEqInr_2,
      inrEqInl_2 δ j (hMvPolynomialIdentity_17 j hj).1, inlEqInr_3 δ j (hMvPolynomialIdentity_17 j hj).2]
    simp [J, one_apply, hpj]
  have hwp : (w ∘ Sum.inr) p = 1 := by
    simp only [Function.comp_apply, hw, singleEqInr_2, inrEqInl_2 δ p hδ₁]
    simp [J]
  obtain ⟨h₂, hh₂, hF₂, he₂, hf₂⟩ := existsSymplecticGroupElim_2 F p hp _ _ hMulMemAdjoin hwp
  rw [Sum.elim_comp_inl_inr] at hf₂
  refine ⟨h₂ * h₁, mul_mem hh₂ hh₁, hF₂.mul hF₁, ?_, ?_⟩
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, hδ₁, he₂]
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, ← hw, hf₂]

private lemma symplecticGroupInProof_14 (F : Finset (Fin g)) :
    ∀ γ : symplecticGroup (Fin g) ℤ, ElimSingleCondition F γ → γ ∈ subgroupSymplecticGroup g := by
  induction F using Finset.induction_on with
  | empty =>
    intro γ hγ
    have hSubMemIdeal_2 : γ = 1 := by
      apply Subtype.ext
      ext x y
      rw [OneMemClass.coe_one]
      cases y with
      | inl j =>
        have := congrFun (hγ j (Finset.notMem_empty j)).1 x
        rw [elimEqInl_3, singleIdentity_60] at this
        rw [this]; simp [one_apply, Pi.single_apply]
      | inr j =>
        have := congrFun (hγ j (Finset.notMem_empty j)).2 x
        rw [singleEqInr_2, singleIdentity_70] at this
        rw [this]; simp [one_apply, Pi.single_apply]
    rw [hSubMemIdeal_2]; exact one_mem _
  | insert p F hp ih =>
    intro γ hγ
    obtain ⟨h, hh, hFInProof_5, h₁, h₂⟩ :=
      existsSymplecticGroupElim _ p (Finset.mem_insert_self p F) γ hγ
    have hF : ElimSingleCondition F (h * γ) := by
      intro j hj
      by_cases hjpImpl : j = p
      · subst hjpImpl; exact ⟨h₁, h₂⟩
      · exact (hFInProof_5.mul hγ) j (by simp [hjpImpl, hj])
    have hγ' : γ = h⁻¹ * (h * γ) := by group
    rw [hγ']
    exact mul_mem (inv_mem hh) (ih _ hF)

theorem eqTopIffSymplecticGroup : SubgroupClosureCondition := by
  intro g
  rw [eq_top_iff]
  intro γ _
  exact symplecticGroupInProof_14 Finset.univ γ fun j hj => absurd (Finset.mem_univ j) hj

end Arithmetic.AbelianHeights
