module
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.SymplecticGroupSingleMulVec

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix MemToSubmonoidClosureToSubmonoidTheory

variable {g : ℕ}

private def NatAbsMinCondition (F : Finset (Fin g)) (p : Fin g) (a c : Fin g → ℤ) : Prop :=
  (∀ j ∉ F, a j = 0 ∧ c j = 0) ∧ FamIsAlgebraicCondition (Sum.elim a c) ∧ a p % 2 = 1 ∧
    (∀ i, i ≠ p → a i % 2 = 0) ∧ ∀ i, c i % 2 = 0

private lemma NatAbsMinCondition.hprimElim {F : Finset (Fin g)} {p : Fin g} {a c a' c' : Fin g → ℤ}
    (h : NatAbsMinCondition F p a c) {m : symplecticGroup (Fin g) ℤ} (hm : m ∈ subgroupSymplecticGroup_2 g)
    (isHomogeneousGt : ElimSingleCondition F m) (hvImpl : m.1 *ᵥ Sum.elim a c = Sum.elim a' c') :
    NatAbsMinCondition F p a' c' := by
  obtain ⟨hs, hprim, h1, h2, h3⟩ := h
  have hd : ∀ x, (2 : ℤ) ∣ Sum.elim a' c' x - Sum.elim a c x := fun x => by
    rw [← hvImpl]; exact subDivisibility_10 (subgroupClosureInduction hm) _ x
  refine ⟨fun j hj => ?_, by rw [← hvImpl]; exact hprim.hprimElim m, ?_, fun i hi => ?_, fun i => ?_⟩
  · have e := isHomogeneousGt.inlIdentity_50 (Sum.elim a c) hj
    rw [hvImpl] at e
    simp only [Sum.elim_inl, Sum.elim_inr] at e
    exact ⟨e.1.trans (hs j hj).1, e.2.trans (hs j hj).2⟩
  · have e := hd (Sum.inl p)
    simp only [Sum.elim_inl] at e
    omega
  · have e := hd (Sum.inl i)
    simp only [Sum.elim_inl] at e
    have := h2 i hi
    omega
  · have e := hd (Sum.inr i)
    simp only [Sum.elim_inr] at e
    have := h3 i
    omega

private def SymplecticGroupElimCondition (F : Finset (Fin g)) (p : Fin g) (a c : Fin g → ℤ) : Prop :=
  ∃ h : symplecticGroup (Fin g) ℤ, h ∈ subgroupSymplecticGroup_2 g ∧ ElimSingleCondition F h ∧
    h.1 *ᵥ Sum.elim a c = Sum.elim (Pi.single p 1) 0

private def mapDomainInProof_2 (p : Fin g) (f : Fin g → ℤ) : ℕ :=
  ∑ i ∈ Finset.univ.erase p, (f i).natAbs

private lemma sumCongrNeOfMemEraseEq {p : Fin g} {f f' : Fin g → ℤ} (h : ∀ i, i ≠ p → f' i = f i) :
    mapDomainInProof_2 p f' = mapDomainInProof_2 p f :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.ne_of_mem_erase hi)]

private lemma sumLtSumMemEraseLt {p i : Fin g} {f f' : Fin g → ℤ} (hip : i ≠ p)
    (h : ∀ x, x ≠ i → x ≠ p → f' x = f x) (hi : (f' i).natAbs < (f i).natAbs) :
    mapDomainInProof_2 p f' < mapDomainInProof_2 p f := by
  refine Finset.sum_lt_sum (fun x hx => ?_) ⟨i, Finset.mem_erase.2 ⟨hip, Finset.mem_univ _⟩, hi⟩
  by_cases hxi : x = i
  · subst hxi; exact hi.le
  · rw [h x hxi (Finset.ne_of_mem_erase hx)]

private lemma natAbsStrictBound_3 (x y : ℤ) (hy : y ≠ 0) (h : y.natAbs < x.natAbs) :
    ∃ k : ℤ, (x + 2 * k * y).natAbs < x.natAbs := by
  refine ⟨if (0 < x) = (0 < y) then -1 else 1, ?_⟩
  split_ifs with hs <;> simp at hs <;> omega

private lemma algebraicIndependentGtIdeal (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) :
    ∀ n₁ n₂ n₃ n₄ : ℕ, ∀ a c : Fin g → ℤ, (a p).natAbs = n₁ → mapDomainInProof_2 p c = n₂ →
      (c p).natAbs = n₃ → mapDomainInProof_2 p a = n₄ → NatAbsMinCondition F p a c → SymplecticGroupElimCondition F p a c := by
  intro n₁
  induction n₁ using Nat.strong_induction_on with
  | _ n₁ ih₁ =>
  intro n₂
  induction n₂ using Nat.strong_induction_on with
  | _ n₂ ih₂ =>
  intro n₃
  induction n₃ using Nat.strong_induction_on with
  | _ n₃ vecMulVecInProof_4 =>
  intro n₄
  induction n₄ using Nat.strong_induction_on with
  | _ n₄ vecMulVecInProof_5 =>
  intro a c hn₁ hn₂ hn₃ hn₄ hA
  subst hn₁ hn₂ hn₃ hn₄
  obtain ⟨hs, hprim, hp1, hpa, hpc⟩ := hA
  have subalgebraConditionGt_2 : ∀ i, (a i ≠ 0 ∨ c i ≠ 0) → i ∈ F := fun i hi => by
    by_contra h
    rcases hi with hi | hi
    · exact hi (hs i h).1
    · exact hi (hs i h).2
  have step : ∀ (m : symplecticGroup (Fin g) ℤ) (a' c' : Fin g → ℤ), m ∈ subgroupSymplecticGroup_2 g →
      ElimSingleCondition F m → m.1 *ᵥ Sum.elim a c = Sum.elim a' c' →
      (NatAbsMinCondition F p a' c' → SymplecticGroupElimCondition F p a' c') → SymplecticGroupElimCondition F p a c := by
    intro m a' c' hm isHomogeneousGt algebraMapInProof_147 hr
    obtain ⟨h, hh, hFInProof_5, hhv⟩ := hr (NatAbsMinCondition.hprimElim ⟨hs, hprim, hp1, hpa, hpc⟩ hm isHomogeneousGt algebraMapInProof_147)
    exact ⟨h * m, mul_mem hh hm, hFInProof_5.mul isHomogeneousGt, by
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, algebraMapInProof_147, hhv]⟩
  have hap : a p ≠ 0 := by omega
  by_cases hcp : c p = 0
  swap
  · have hNeInProof : (c p).natAbs ≠ (a p).natAbs := by have := hpc p; omega
    rcases lt_or_gt_of_ne hNeInProof with hlt | hgt
    · obtain ⟨k, hk⟩ := natAbsStrictBound_3                       (a p) (c p) hcp hlt
      have hlt' : ((a + Pi.single p (2 * k * c p)     : Fin g → ℤ) p).natAbs < (a p).natAbs := by
        simpa using hk
      exact step _ _ _ (symplecticGroupMembership_3 p k) (symplecticGroupInProof_4         hp k) (symplecticGroupEqElim_2 p k a c)
        fun h' => ih₁ _ hlt' _ _ _ _ _ rfl rfl rfl    rfl h'
    · obtain ⟨k, hk⟩ := natAbsStrictBound_3                       (c p) (a p) hap hgt
      have hlt' : ((Pi.single p (2 * k * a p) + c     : Fin g → ℤ) p).natAbs < (c p).natAbs := by
        simpa [add_comm] using hk
      exact step _ _ _ (symplecticGroupMembership_5 p k) (symplecticGroupInProof_5         hp k)
        (symplecticGroupEqElim_4 p k a c)
        fun h' => vecMulVecInProof_4 _ hlt' _ _ _ rfl (sumCongrNeOfMemEraseEq   fun i hi => by simp [hi]) rfl rfl h'
  by_cases hC : ∃ i, i ≠ p ∧ c i ≠ 0
  · obtain ⟨i, hip, hci⟩ := hC
    have hIntegrableIdentity_3 := subalgebraConditionGt_2 i (Or.inr hci)
    have hNeInProof : (c i).natAbs ≠ (a p).natAbs := by have := hpc i; omega
    rcases lt_or_gt_of_ne hNeInProof with hlt | hgt
    · obtain ⟨k, hk⟩ := natAbsStrictBound_3 (a p) (c i) hci hlt
      have hlt' :
          ((a + Pi.single i (2 * k * c p) + Pi.single p (2 * k * c i) : Fin g → ℤ) p).natAbs <
            (a p).natAbs := by simpa [hcp, hip] using hk
      exact step _ _ _ (symplecticGroupMembership_11 i p k) (symplecticGroupInProof_13 hIntegrableIdentity_3 hp k) (symplecticGroupEqElim_6 i p k a c)
        fun h' => ih₁ _ hlt' _ _ _ _ _ rfl rfl rfl rfl h'
    · obtain ⟨k, hk⟩ := natAbsStrictBound_3 (c i) (a p) hap hgt
      have hlt' : mapDomainInProof_2 p (c + Pi.single i (2 * k * a p) + Pi.single p (2 * k * a i)) <
          mapDomainInProof_2 p c := sumLtSumMemEraseLt hip (fun x hxi hxp => by simp [hxi, hxp])
            (by simpa [hip] using hk)
      exact step _ _ _ (symplecticGroupMembership_8 i p k) (symplecticGroupInProof_7 hIntegrableIdentity_3 hp k)
        (symplecticGroupEqElim_5 i p k a c)
        fun h' => ih₂ _ hlt' _ _ _ _ rfl rfl rfl rfl h'
  push Not at hC
  have hc0 : c = 0 := funext fun i => by
    by_cases hi : i = p
    · subst hi; exact hcp
    · exact hC i hi
  subst hc0
  by_cases hA' : ∃ i, i ≠ p ∧ a i ≠ 0
  · obtain ⟨i, hip, hai⟩ := hA'
    have hIntegrableIdentity_3 := subalgebraConditionGt_2 i (Or.inl hai)
    have hNeInProof : (a i).natAbs ≠ (a p).natAbs := by have := hpa i hip; omega
    rcases lt_or_gt_of_ne hNeInProof with hlt | hgt
    · obtain ⟨k, hk⟩ := natAbsStrictBound_3 (a p) (a i) hai hlt
      have hlt' : ((a + Pi.single p (2 * k * a i) : Fin g → ℤ) p).natAbs < (a p).natAbs := by
        simpa using hk
      exact step _ (a + Pi.single p (2 * k * a i)) 0 (symplecticGroupMembership_2 p i k (Ne.symm hip))
        (symplecticGroupInProof_2 hp hIntegrableIdentity_3 k _) (by rw [symplecticGroupEqElim_3]; simp)
        fun h' => ih₁ _ hlt' _ _ _ _ _ rfl rfl rfl rfl h'
    · obtain ⟨k, hk⟩ := natAbsStrictBound_3 (a i) (a p) hap hgt
      have hlt' : mapDomainInProof_2 p (a + Pi.single i (2 * k * a p)) < mapDomainInProof_2 p a :=
        sumLtSumMemEraseLt hip (fun x hxi _ => by simp [hxi]) (by simpa using hk)
      exact step _ (a + Pi.single i (2 * k * a p)) 0 (symplecticGroupMembership_2 i p k hip)
        (symplecticGroupInProof_2 hIntegrableIdentity_3 hp k _) (by rw [symplecticGroupEqElim_3]; simp)
        fun h' => vecMulVecInProof_5 _ hlt' _ _ (by simp [Ne.symm hip]) rfl rfl rfl h'
  push Not at hA'
  obtain ⟨u, ha⟩ : ∃ u, a = Pi.single p u := ⟨a p, funext fun x => by
    by_cases hx : x = p
    · subst hx; simp
    · simp [hx, hA' x hx]⟩
  subst ha
  have hu : IsUnit u := hprim u (fun x => by
    cases x with
    | inl x => by_cases hx : x = p <;> simp [hx]
    | inr x => simp)
  rcases Int.isUnit_iff.1 hu with rfl | rfl
  · exact ⟨1, one_mem _, oneMemClassCoeOne F, by rw [OneMemClass.coe_one, one_mulVec]⟩
  · refine ⟨symplecticGroupInProof_11 p, symplecticGroupMembership_13 p, symplecticGroupInProof_8 hp, ?_⟩
    rw [symplecticGroupEqElim_7]
    congr 1
    · funext x; simp [Pi.single_apply]; split_ifs <;> omega
    · simp

private lemma existsSymplecticGroupElim_2 (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) (a c : Fin g → ℤ)
    (hs : ∀ j ∉ F, a j = 0 ∧ c j = 0) (hcp : c p = 1) (ha2Impl : ∀ i, a i % 2 = 0)
    (hc2Impl : ∀ i, i ≠ p → c i % 2 = 0) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ subgroupSymplecticGroup_2 g ∧ ElimSingleCondition F h ∧
      h.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      h.1 *ᵥ Sum.elim a c = Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set e : Fin g → ℤ := Pi.single p 1 with he
  set S : Matrix (Fin g) (Fin g) ℤ := single p p (a ⬝ᵥ c) - (vecMulVec a e + vecMulVec e a)
    with hSdef
  have hS : Sᵀ = S := by
    rw [hSdef, transpose_sub, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
      transpose_single, add_comm (vecMulVec e a)]
  set b : Fin g → ℤ := fun i => a i / 2 with hBEqMatrix
  have hab : a = 2 • b := funext fun i => by
    simp only [Pi.smul_apply, hBEqMatrix, nsmul_eq_mul, Nat.cast_ofNat]
    have := ha2Impl i
    omega
  set S' : Matrix (Fin g) (Fin g) ℤ := single p p (b ⬝ᵥ c) - (vecMulVec b e + vecMulVec e b)
    with vecMulVecInProof_3
  have hS' : S'ᵀ = S' := by
    rw [vecMulVecInProof_3, transpose_sub, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
      transpose_single, add_comm (vecMulVec e b)]
  have hS2 : S = 2 • S' := by
    rw [hSdef, vecMulVecInProof_3, hab, smul_dotProduct]
    ext x y
    simp [vecMulVec_apply, single_apply]
    split_ifs <;> ring
  set d : Fin g → ℤ := c - e with vecMulVecInProof_2
  have hd : d p = 0 := by simp [vecMulVecInProof_2, he, hcp]
  have hdd : vecMulVec e d * vecMulVec e d = 0 := by
    ext x y
    simp only [mul_apply, vecMulVec_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single p (fun z _ hz => by simp [he, hz]) (by simp)]
    simp [hd]
  have hUV : (1 + vecMulVec e d) * (1 - vecMulVec e d) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, hdd]; abel
  have hU : ArithmeticAbelianHeightsCondition_3 2 (1 + vecMulVec e d) := subIff_52.2 fun x y => by
    simp only [add_sub_cancel_left, vecMulVec_apply]
    apply Dvd.dvd.mul_left
    by_cases hy : y = p
    · subst hy; simp [hd]
    · have := hc2Impl y hy
      simp [vecMulVecInProof_2, he, hy]
      omega
  have hSc : a + S *ᵥ c = 0 := by
    funext x
    simp [hSdef, sub_mulVec, add_mulVec, vecMulVec_mulVec, single_mulVec, he, hcp,
      Pi.single_apply, Function.update_apply]
  refine ⟨symplecticGroupInProof _ _ hUV * symplecticGroupInProof_3 S hS,
    mul_mem (symplecticGroupMembership_4 _ _ _ hU) (symplecticGroupMembership_6 _ S' _ hS' hS2), ?_, ?_, ?_⟩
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

private lemma ArithmeticAbelianHeightsCondition_3.subEqZero_20 {ι : Type} [DecidableEq ι] {M : Matrix ι ι ℤ}
    (hM : ArithmeticAbelianHeightsCondition_3 2 M) (x y : ι) : (M x y - if x = y then 1 else 0) % 2 = 0 := by
  have := subIff_52.1 hM x y
  simp only [Matrix.sub_apply, one_apply] at this
  omega

private lemma existsSymplecticGroupElim (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F)
    (γ : symplecticGroup (Fin g) ℤ) (hγ : ElimSingleCondition F γ) (vecMulVecInProof : ArithmeticAbelianHeightsCondition_3 2 γ.1) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ subgroupSymplecticGroup_2 g ∧ ElimSingleCondition F h ∧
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
  have hadm : NatAbsMinCondition F p (v ∘ Sum.inl) (v ∘ Sum.inr) := by
    refine ⟨hsvImpl, hprim, ?_, fun i hi => ?_, fun i => ?_⟩
    · have h0 := vecMulVecInProof.subEqZero_20 (Sum.inl p) (Sum.inl p)
      simp only [↓reduceIte] at h0
      simp only [Function.comp_apply, hvImpl, elimEqInl_3]
      omega
    · have h0 := vecMulVecInProof.subEqZero_20 (Sum.inl i) (Sum.inl p)
      simp only [Sum.inl.injEq, hi, ↓reduceIte] at h0
      simp only [Function.comp_apply, hvImpl, elimEqInl_3]
      omega
    · have h0 := vecMulVecInProof.subEqZero_20 (Sum.inr i) (Sum.inl p)
      simp only [reduceCtorEq, ↓reduceIte] at h0
      simp only [Function.comp_apply, hvImpl, elimEqInl_3]
      omega
  obtain ⟨h₁, hh₁, hF₁, hv₁⟩ := algebraicIndependentGtIdeal F p hp _ _ _ _ _ _ rfl rfl rfl rfl hadm
  rw [Sum.elim_comp_inl_inr] at hv₁
  set δ := h₁ * γ with hδ
  have hδ₁ : δ.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 := by
    rw [hδ, MulMemClass.coe_mul, ← mulVec_mulVec, ← hvImpl, hv₁]
  have hMvPolynomialIdentity_17 : ElimSingleCondition F δ := hF₁.mul hγ
  have hδ2 : ArithmeticAbelianHeightsCondition_3 2 δ.1 := by
    rw [hδ, MulMemClass.coe_mul]
    exact subIffSubMul (subgroupClosureInduction hh₁) vecMulVecInProof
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
  have hwa : ∀ i, (w ∘ Sum.inl) i % 2 = 0 := fun i => by
    have h0 := hδ2.subEqZero_20 (Sum.inl i) (Sum.inr p)
    simp only [reduceCtorEq, ↓reduceIte] at h0
    simp only [Function.comp_apply, hw, singleEqInr_2]
    omega
  have hwc : ∀ i, i ≠ p → (w ∘ Sum.inr) i % 2 = 0 := fun i hi => by
    have h0 := hδ2.subEqZero_20 (Sum.inr i) (Sum.inr p)
    simp only [Sum.inr.injEq, hi, ↓reduceIte] at h0
    simp only [Function.comp_apply, hw, singleEqInr_2]
    omega
  obtain ⟨h₂, hh₂, hF₂, he₂, hf₂⟩ := existsSymplecticGroupElim_2 F p hp _ _ hMulMemAdjoin hwp hwa hwc
  rw [Sum.elim_comp_inl_inr] at hf₂
  refine ⟨h₂ * h₁, mul_mem hh₂ hh₁, hF₂.mul hF₁, ?_, ?_⟩
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, hδ₁, he₂]
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, ← hw, hf₂]

private lemma symplecticGroupInProof_15 (F : Finset (Fin g)) :
    ∀ γ : symplecticGroup (Fin g) ℤ, ElimSingleCondition F γ → ArithmeticAbelianHeightsCondition_3 2 γ.1 →
      γ ∈ subgroupSymplecticGroup_2 g := by
  induction F using Finset.induction_on with
  | empty =>
    intro γ hγ _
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
    intro γ hγ vecMulVecInProof
    obtain ⟨h, hh, hFInProof_5, h₁, h₂⟩ :=
      existsSymplecticGroupElim _ p (Finset.mem_insert_self p F) γ hγ vecMulVecInProof
    have hF : ElimSingleCondition F (h * γ) := by
      intro j hj
      by_cases hjpImpl : j = p
      · subst hjpImpl; exact ⟨h₁, h₂⟩
      · exact (hFInProof_5.mul hγ) j (by simp [hjpImpl, hj])
    have hc : ArithmeticAbelianHeightsCondition_3 2 (h * γ).1 := by
      rw [MulMemClass.coe_mul]
      exact subIffSubMul (subgroupClosureInduction hh) vecMulVecInProof
    have hγ' : γ = h⁻¹ * (h * γ) := by group
    rw [hγ']
    exact mul_mem (inv_mem hh) (ih _ hF hc)

theorem symplecticGroupUniv : MatrixSymplecticGroupCondition_18 := by
  intro g γ hγ h2
  exact submonoidMembership_5 (γ := ⟨γ, hγ⟩)
    (symplecticGroupInProof_15 Finset.univ ⟨γ, hγ⟩
      (fun j hj => absurd (Finset.mem_univ j) hj) h2)

end Arithmetic.AbelianHeights
