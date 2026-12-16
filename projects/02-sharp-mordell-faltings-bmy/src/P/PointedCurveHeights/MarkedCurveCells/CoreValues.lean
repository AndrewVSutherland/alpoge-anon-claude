import P.PointedCurveHeights.MarkedCurveCells.TableLinear
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

noncomputable section

open MvPolynomial Arithmetic.V.EffectiveForm

namespace Arithmetic.MilnorWood.MarkedCurves.ProofTable

private theorem monotoneGenus : Monotone GenusImpl.ex := fun a b h => by
  simp only [GenusImpl.ex]
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem yLeGenus (d y : ℕ) : y ≤ GenusImpl.ex^[d] y := by
  induction d generalizing y with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    refine le_trans ?_ (ih _)
    simp only [GenusImpl.ex]
    calc y ≤ y + 2 := by omega
      _ = (y + 2) ^ 1 := (pow_one _).symm
      _ ≤ (y + 2) ^ (y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem genusBound_3 {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : GenusImpl.ex^[i] b ≤ GenusImpl.ex^[j] b' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm i d, Function.iterate_add_apply]
  exact (monotoneGenus.iterate i hb).trans (yLeGenus d _)

private theorem genusBound_4 (g n : ℕ) (hg : 0 < g) :
    (n + 1) * GenusImpl.powLeAck_2 g ≤ arithmeticGeneratorsCondition g n ∧ 2 * GenusImpl.powLeAck_2 g ≤ arithmeticGeneratorsCondition g n := by
  have hH : GenusImpl.powLeAck_2 g ≤ GenusImpl.powLeAck_2 (g + n) := by
    simp only [GenusImpl.powLeAck_2]
    exact genusBound_3 (genusBound_3 le_rfl (by omega)) (by omega)
  have hgn : g + n ≤ GenusImpl.powLeAck_2 (g + n) := by
    simp only [GenusImpl.powLeAck_2]
    exact yLeGenus _ _
  have hex : GenusImpl.ex (GenusImpl.powLeAck_2 (g + n)) ≤ arithmeticGeneratorsCondition g n := by
    simpa [arithmeticGeneratorsCondition] using genusBound_3 (i := 1) (j := 3) (by norm_num) (le_refl (GenusImpl.powLeAck_2 (g + n)))
  have hsq : (GenusImpl.powLeAck_2 (g + n) + 2) * (GenusImpl.powLeAck_2 (g + n) + 2) ≤ GenusImpl.ex (GenusImpl.powLeAck_2 (g + n)) := by
    simp only [GenusImpl.ex]
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  constructor
  · exact (Nat.mul_le_mul (by omega) (by omega)).trans (hsq.trans hex)
  · exact (Nat.mul_le_mul (by omega) (by omega)).trans (hsq.trans hex)

theorem coreValues : ArithmeticGeneratorsCondition_29 := by
  intro coreInProof_3 values g n N S co hg hS hcoImpl hrange
  classical
  let B := GenusImpl.rangeIccInProof g
  let cardEquivFin_9 : Fin B.card → ℕ × ℤ := fun k => (B.equivFin.symm k).1
  have hInjectiveEqEquivFin_3 : Function.Injective cardEquivFin_9 := fun k k' h => B.equivFin.symm.injective (Subtype.ext h)
  have hRangeIdentity_21 : Set.range cardEquivFin_9 = B := by
    ext q
    constructor
    · rintro ⟨k, rfl⟩
      exact (B.equivFin.symm k).2
    · intro hq
      exact ⟨B.equivFin ⟨q, hq⟩, by simp [cardEquivFin_9]⟩
  have hinImpl : ∀ q, q ∈ rangeIccInProof g n → ∃ k, co k = q := fun q hq => by
    have : q ∈ Set.range co := by rw [hrange]; exact hq
    exact this
  have prodMulDistribHprod : ∀ k, co k ∈ rangeIccInProof g n := fun k => by
    have : co k ∈ Set.range co := ⟨k, rfl⟩
    rw [hrange] at this
    exact this
  have hinl : ∀ k : Fin B.card, ∃ k', co k' = Sum.inl (cardEquivFin_9 k) := fun k =>
    hinImpl _ (by simp only [rangeIccInProof, Finset.inl_mem_disjSum]; exact (B.equivFin.symm k).2)
  have hinr : ∀ (i : Fin n) (j : Fin (4 * g + 2)), (j : ℕ) ≠ 0 → ∃ k, co k = Sum.inr (i, (j : ℕ)) :=
    fun i j hj => hinImpl _ (by simp [rangeIccInProof]; omega)
  choose a ha using hinl
  let b : Fin n → Fin (4 * g + 2) → Option (Fin N) := fun i j =>
    if h : (j : ℕ) = 0 then none else some (Classical.choose (hinr i j h))
  have hb0Impl : ∀ i (j : Fin (4 * g + 2)), (j : ℕ) = 0 → b i j = none := fun i j h => by simp only [b, h, ↓reduceDIte]
  have hb1 : ∀ i (j : Fin (4 * g + 2)) (h : (j : ℕ) ≠ 0), ∃ k, b i j = some k ∧ co k = Sum.inr (i, (j : ℕ)) :=
    fun i j h => ⟨_, by simp only [b, h, ↓reduceDIte], Classical.choose_spec (hinr i j h)⟩
  obtain ⟨E₀, hCorePoint, distInProof_12⟩ := coreInProof_3.point g B.card S cardEquivFin_9 hg hS hInjectiveEqEquivFin_3 hRangeIdentity_21
  obtain ⟨E₁, hValuesCard, hCoeffMemExpBound⟩ := values g B.card S cardEquivFin_9 hg hS hInjectiveEqEquivFin_3 hRangeIdentity_21
  let σ : Fin n → Fin B.card ⊕ Fin (4 * g + 2) → MvPolynomial (Fin N) ℤ := fun i =>
    Sum.elim (fun k => X (a k)) fun j => (b i j).elim (C 1) X
  let G : Option (Fin n) × Fin (GenusImpl.powLeAck_2 g) → MvPolynomial (Fin N) ℤ := fun t =>
    t.1.elim (rename a (E₀ t.2)) fun i => aeval (σ i) (E₁ t.2)

  have hBaseMembership : ∀ t, Bounded (2 * GenusImpl.powLeAck_2 g) (G t) := by
    rintro ⟨_ | i, r⟩
    · obtain ⟨-, -, -, -, -, -, -, -, -, hAevalIdentity_4, -⟩ :=
        boundedDegree_2 (Fin B.card) (Fin N) (GenusImpl.powLeAck_2 g) 0 (E₀ r) 0
      exact (boundedDegree_2 (Fin N) (Fin N) _ (2 * GenusImpl.powLeAck_2 g) _ 0).1 (by omega) (hAevalIdentity_4 (hCorePoint r) a)
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hComapAlgebraMap, -⟩ :=
        boundedDegree_2 (Fin B.card ⊕ Fin (4 * g + 2)) (Fin N) (GenusImpl.powLeAck_2 g) 1 (E₁ r) 0
      obtain ⟨-, -, hX, hC, -⟩ := boundedDegree_2 (Fin N) (Fin N) 1 1 0 0
      have hσ : ∀ v, Bounded 1 (σ i v) := by
        rintro (k | j)
        · exact hX _
        · simp only [σ, Sum.elim_inr]
          cases b i j with
          | none => exact hC 1 (by norm_num)
          | some k => exact hX k
      have := hComapAlgebraMap (hValuesCard r) (σ i) hσ
      exact (boundedDegree_2 _ (Fin N) _ (2 * GenusImpl.powLeAck_2 g) _ 0).1 (by omega) this
  have hGval : ∀ (L : Type) [Field L] [CharZero L] (x : Fin N → L) (t : Option (Fin n) × Fin (GenusImpl.powLeAck_2 g)),
      aeval x (G t) = t.1.elim (aeval (x ∘ a) (E₀ t.2))
        fun i => aeval (Sum.elim (x ∘ a) fun j => (b i j).elim 1 x) (E₁ t.2) := by
    intro L _ _ x t
    rcases t with ⟨_ | i, r⟩
    · simp [G, aeval_rename]
    · simp only [G, Option.elim_some]
      rw [show aeval (σ i) (E₁ r) = bind₁ (σ i) (E₁ r) from rfl, aeval_bind₁]
      refine congrArg (fun f => aeval f (E₁ r)) (funext fun v => ?_)
      rcases v with k | j
      · simp [σ]
      · simp only [σ, Sum.elim_inr]
        cases b i j <;> simp
  have hcoords : ∀ (L : Type) [Field L] (M : CellData L g n) (x : Fin N → L), M.evalIdentity_2 ∘ co = x →
      x ∘ a = M.toMvPolynomialPolynomialConstBallData.imLmEqReLm cardEquivFin_9 := by
    intro L _ M x hx
    funext k
    rw [← hx]
    simp [CellData.evalIdentity_2, GenusImpl.MvPolynomialPolynomialConstBallData.imLmEqReLm, ha]
  have hValuationSubringIdentity : ∀ (L : Type) [Field L] (M : CellData L g n) (x : Fin N → L), M.evalIdentity_2 ∘ co = x → M.IsAdmissibleImpl →
      ∀ i (j : Fin (4 * g + 2)), M.val i j = (b i j).elim 1 x := by
    intro L _ M x hx hM i j
    by_cases hj : (j : ℕ) = 0
    · rw [hb0Impl i j hj, hj]
      exact (hM.2 i).1
    · obtain ⟨k, hk, hTotalDegreeLePow⟩ := hb1 i j hj
      rw [hk, ← hx]
      simp [CellData.evalIdentity_2, hTotalDegreeLePow]
  have key : ∀ (L : Type) [Field L] [CharZero L] (x : Fin N → L),
      (∀ t, aeval x (G t) = 0) ↔ ∃ M : CellData L g n, M.IsFormImpl S ∧ M.evalIdentity_2 ∘ co = x := by
    intro L _ _ x
    simp only [hGval]
    constructor
    · intro hx
      obtain ⟨C, hC, hValueNonneg_34⟩ := (distInProof_12 L (x ∘ a)).1 fun r => hx (none, r)
      have hp : ∀ i, ∃ p, IsPointInProof C p ∧ ∀ j : Fin (4 * g + 2), p j = (b i j).elim 1 x := fun i =>
        (hCoeffMemExpBound L C _ hC).1 fun r => by rw [hValueNonneg_34]; exact hx (some i, r)
      choose p hp hpvImpl using hp
      refine ⟨⟨C, p⟩, ⟨hC, hC.1, hp⟩, ?_⟩
      funext k
      have hk := prodMulDistribHprod k
      rcases hTotalDegreeLePow : co k with q | ⟨i, j⟩
      · rw [hTotalDegreeLePow] at hk
        simp only [rangeIccInProof, Finset.inl_mem_disjSum] at hk
        have hq : cardEquivFin_9 (B.equivFin ⟨q, hk⟩) = q := by simp [cardEquivFin_9]
        have hak : a (B.equivFin ⟨q, hk⟩) = k := hcoImpl (by rw [ha, hq, hTotalDegreeLePow])
        have := congrFun hValueNonneg_34 (B.equivFin ⟨q, hk⟩)
        simp only [Function.comp_apply, hak, GenusImpl.MvPolynomialPolynomialConstBallData.imLmEqReLm, hq] at this
        simp [CellData.evalIdentity_2, hTotalDegreeLePow, this]
      · rw [hTotalDegreeLePow] at hk
        simp only [rangeIccInProof, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_Icc] at hk
        have hj : ((⟨j, by omega⟩ : Fin (4 * g + 2)) : ℕ) ≠ 0 := by simp; omega
        obtain ⟨k', hk', hLeTransIdentity_55⟩ := hb1 i ⟨j, by omega⟩ hj
        have hkkImpl : k' = k := hcoImpl (by rw [hLeTransIdentity_55, hTotalDegreeLePow])
        have := hpvImpl i ⟨j, by omega⟩
        rw [hk', hkkImpl] at this
        simp [CellData.evalIdentity_2, hTotalDegreeLePow, this]
    · rintro ⟨M, hM, hAevalEqZero⟩ ⟨_ | i, r⟩
      · exact (distInProof_12 L (x ∘ a)).2 ⟨M.toMvPolynomialPolynomialConstBallData, hM.1, (hcoords L M x hAevalEqZero).symm⟩ r
      · simp only [Option.elim_some]
        rw [hcoords L M x hAevalEqZero]
        exact (hCoeffMemExpBound L M.toMvPolynomialPolynomialConstBallData _ hM.1).2 ⟨M.val i, hM.2.2 i, hValuationSubringIdentity L M x hAevalEqZero hM.2 i⟩ r
  let e := Fintype.equivFin (Option (Fin n) × Fin (GenusImpl.powLeAck_2 g))
  have hcard : Fintype.card (Option (Fin n) × Fin (GenusImpl.powLeAck_2 g)) ≤ arithmeticGeneratorsCondition g n := by
    simpa [Fintype.card_prod, Fintype.card_option] using (genusBound_4 g n hg).1
  refine ⟨fun k => if h : (k : ℕ) < Fintype.card (Option (Fin n) × Fin (GenusImpl.powLeAck_2 g))
    then G (e.symm ⟨k, h⟩) else 0, fun k => ?_, fun L _ _ x => ?_⟩
  · dsimp only
    split_ifs
    · exact (boundedDegree_2 (Fin N) (Fin N) _ _ _ 0).1 (genusBound_4 g n hg).2 (hBaseMembership _)
    · exact (boundedDegree_2 (Fin N) (Fin N) (arithmeticGeneratorsCondition g n) 0 0 0).2.1
  · rw [← key L x]
    constructor
    · intro hx t
      have := hx ⟨e t, (e t).2.trans_le hcard⟩
      dsimp only at this
      simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply] at this
      exact this
    · intro hx k
      dsimp only
      split_ifs
      · exact hx _
      · exact map_zero _

end Arithmetic.MilnorWood.MarkedCurves.ProofTable
