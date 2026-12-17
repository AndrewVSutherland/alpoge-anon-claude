module
public import P.EllipticGaloisImages.AuxiliaryFunctions.MvPolynomialLeAnalyticOrderAt2
public import P.EllipticGaloisImages.AuxiliaryFunctions.Nonnegative
public import P.EllipticGaloisImages.AuxiliaryFunctions.ExpEqModularForm2


@[expose] public section

namespace LargeGaloisImage.E
open Corollaries hiding matrixZMod_3 DetModularGroupCondition finsuppSingle iccZMod_3 zModFinsuppSingle zModMatrixZMod iccZMod qParamIccZMod qParamIccZMod_2
  icc modularFormDiscriminant_3 iccZMod_2 iccZModIcc mvPowerSeriesSubring zModStdAddChar_2 mvPolynomialInProof_27 univFilter CoreMatrixZModSubringQParamData
open UpperHalfPlane Matrix Real Function.Periodic Filter Topology Asymptotics
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : matrixZMod_3 p} {F : CardZModCondition p → matrixZMod_2 p → ℍ → ℂ} {ψ : CardZModCondition p}
  {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → subringInProof_6 p}
  {m : CardZModCondition p → Fin r → Fin r → subringInProof_6 p} {R : CardZModCondition p → ℍ → ℍ → ℂ}

open Finset Module
open scoped Classical
variable {U W : Sub p} {i y : ℕ}

theorem mulIdentity_756 (g h : SL(2, ZMod p)) (X : matrixZMod_2 p) (x : ℝ) : wt i y ((g⁻¹).1 * ψ * h.1 : CardZModCondition p) X x = wt i y ψ (g.1 * X * (h⁻¹).1) x := by
  have e : X = (g⁻¹).1 * (g.1 * X * (h⁻¹).1) * h.1 := by
    simp [Matrix.mul_assoc, ← Matrix.mul_assoc g.1.adjugate, adjugate_mul]
  have a := (g⁻¹).2.trans_ne one_ne_zero
  have b := h.2.trans_ne one_ne_zero
  conv_lhs => rw [e, CardZModCondition.sumIdentity_32, wt, H.iffSubmoduleMemMapEquiv (U := ψ) a b, H.mulIff_11 (U := ψ) a b]
  rfl

theorem elimBound_23 (h : (#{A | A ∈ W ∧ A.det = 0} : ℝ) ≤ 2 * p) : #{l | ∃ u ≠ 0, elimInProof_7 0 l u ∈ W} ≤ 4 := by
  choose! u h1 h2 using fun l (a : l ∈ ({l | ∃ u ≠ 0, elimInProof_7 0 l u ∈ W} : Finset _)) => (mem_filter.1 a).2
  have := card_le_card_of_injOn (s := ({l | ∃ u ≠ 0, elimInProof_7 0 l u ∈ W} : Finset _) ×ˢ (univ.erase (0 : ZMod p)))
    (t := {A | A ∈ W ∧ A.det = 0}) (fun z => z.2 • elimInProof_7 0 z.1 (u z.1)) (fun z a => mem_filter.2 ⟨mem_univ _,
      W.smul_mem _ (h2 _ (mem_product.1 a).1), by simp [(lIdentity_7 (h1 _ (mem_product.1 a).1) z.1).1.2]⟩) fun ⟨l, k⟩ a ⟨l', k'⟩ a' e => by
    have s := lIdentity_7 (h1 _ (mem_product.1 a).1) l
    obtain rfl := s.2 l' (u l') fun v b => by
      simpa [smul_mulVec, b, show k ≠ 0 from (mem_erase.1 (mem_product.1 a).2).1] using congrArg (· *ᵥ v) e
    exact Prod.ext rfl (smul_left_injective _ s.1.1 e)
  rw [card_product, card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at this
  have := this.trans (show _ ≤ 2 * p by exact_mod_cast h)
  have p2 := (Fact.out : p.Prime).two_le
  exact Nat.le_of_mul_le_mul_right (this.trans (by omega)) (show 0 < p - 1 by omega)

theorem sumLeMatrix_5 (n : Option (ZMod p) → ℕ) : (n none * p ^ 2 - p * ∑ l, (n l : ℝ) : ℝ) ≤ matrixInProof_298 n := by
  simp only [matrixInProof_298, mul_sub, sum_sub_distrib, ← sum_mul]
  push_cast
  rw [mul_comm (p : ℝ)]
  gcongr
  exact le_of_eq_of_le (by simp [corollariesInProof_8, matrixInProof_165]) (single_le_sum (fun _ _ => by positivity) (mem_univ none))

set_option maxHeartbeats 800000 in
theorem powBoundInProof_598 (E : ∀ g : SL(2, ZMod p), iccZModIcc 0 c (g.1 * ψ) m₀ N₀ = iccZModIcc 0 c ψ m₀ N₀)
    (H : DetModularGroupCondition (i, y) N₀ m₀ c F) (y1Impl : 1 ≤ y) (hy : y ≤ p ^ (4 - i)) (hψ : ψ.subalgebraInProof (i, y)) :
    iccZModIcc 0 c ψ m₀ N₀ ≤ (10 ^ 8 * p * N₀ : ℕ) := by
  have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have e1 : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := by simp
  have one : ∀ g : SL(2, ZMod p), (iccZModIcc 0 c ψ m₀ N₀ : ℝ) ≤ 48 * N₀ * ∑ a ∈ Icc 1 m₀, ∑ d ∈ Icc 1 m₀, ∑ b,
      (a : ℝ) * wt i y ψ (g.1 * matrixZMod_4 a b d) (a * d) + p * N₀ * ∑ l, wt i y ψ (g.1 * elimInProof_7 0 l ![1, 0]) 0 +
      (p * ∑ l, (ext 0 ψ N₀ l : ℝ) - ext 0 ψ N₀ none * p ^ 2) := fun g => by
    have a := (g⁻¹).2.trans_ne one_ne_zero
    have w : ∀ X x, wt i y ((g⁻¹).1 * ψ : CardZModCondition p) X x = wt i y ψ (g.1 * X) x := fun X x => by simpa using mulIdentity_756 (ψ := ψ) g 1 X x
    have h1 := sumLeMatrix_5 (coeffEqSupport 0 c ((g⁻¹).1 * ψ))
    have h2 := sumLeMatrix_5 (ext 0 ψ N₀)
    have h3 : (0 : ℝ) ≤ p * icc c ((g⁻¹).1 * ψ) m₀ := mul_nonneg (by positivity) (Int.cast_nonneg (mul_nonneg (by norm_num)
      (sum_nonneg fun k hk => (H.mulNonneg_3 (hψ.left a) (k := (p * k) ^ 2) (pow_pos (Nat.mul_pos (Fact.out : p.Prime).pos
        (mem_Icc.1 hk).1) 2) 0).1)))
    have h4 : ∑ l, (coeffEqSupport 0 c ((g⁻¹).1 * ψ) l : ℝ) = N₀ * ∑ l, wt i y ψ (g.1 * elimInProof_7 0 l ![1, 0]) 0 := by
      refine (sum_congr rfl fun l _ => ?_).trans (mul_sum _ _ _).symm
      have := (H.2.2 _ (hψ.left a)).2.2.2.2.2.1 _ (lIdentity_7 e1 l).1.2 (lIdentity_7 e1 l).1.1
      rw [← w, ← this, coeffEqSupport, ← Int.cast_natCast, Int.toNat_of_nonneg ((Int.cast_nonneg_iff (R := ℝ)).1
        (this ▸ mul_nonneg (Nat.cast_nonneg _) (valueNonneg_26 _ _ _ _ _)))]
    have h5 : (iccZMod 0 c ((g⁻¹).1 * ψ) m₀ : ℝ) ≤ 2 * N₀ * ∑ a ∈ Icc 1 m₀, ∑ d ∈ Icc 1 m₀, ∑ b,
        (a : ℝ) * wt i y ψ (g.1 * matrixZMod_4 a b d) (a * d) := by
      simp only [iccZMod, if_true, mul_sum, mul_left_comm (2 * N₀ : ℝ), ← w]
      push_cast
      gcongr with a' ha d hd b
      exact_mod_cast (H.mulNonneg_3 (hψ.left a) (Nat.mul_pos (mem_Icc.1 ha).1 (mem_Icc.1 hd).1) (matrixZMod_4 a' b d)).2
    rw [← E g⁻¹, iccZModIcc, fEqG_2 a, matrixIdentity_315]
    push_cast
    rw [h4] at h1
    linarith [show (0 : ℝ) ≤ coeffEqSupport 0 c ((g⁻¹).1 * ψ) none * p ^ 2 by positivity]
  have all := card_nsmul_le_sum _ _ _ fun g (_ : g ∈ univ) => one g
  simp only [sum_add_distrib, ← mul_sum _ _ (_ * N₀ : ℝ), sum_comm (s := (univ : Finset SL(2, ZMod p)))] at all
  simp only [sum_add_distrib, ← mul_sum (univ : Finset
    SL(2, ZMod p)), matrixEqRange_3 (U := ψ), mul_add, mul_left_comm _ (y / p ^ (4 - i) : ℝ), ← mul_sum _ _ (y / p ^ (4 - i) : ℝ), mul_zero, neg_zero,
    exp_zero, one_mul, sum_const, card_univ, nsmul_eq_mul] at all
  obtain ⟨β, hValuePos_27, b1Impl, b2Impl, b3Impl⟩ : ∃ β : ℝ, 0 ≤ β ∧ ext 0 ψ N₀ none = 10 ^ 6 * N₀ * β ∧ (∀ u ≠ 0, nonnegativeInProof ψ (elimInProof_7 0 none u) ≤
      Fintype.card SL(2, ZMod p) * if i = 2 then β else 1) ∧ ∀ u ≠ 0, nonnegativeInProof (DetPairingOrthogonal ψ) (elimInProof_7 0 none u) ≤
      Fintype.card SL(2, ZMod p) * (2 * p ^ (4 - i) / p ^ 2 * β) := by
    rw [ext]
    by_cases k : ∃ u ≠ 0, CardZModCondition.notInPrime ψ (elimInProof_7 0 none u)
    · refine ⟨1, zero_le_one, by rw [if_pos k]; push_cast; ring, fun u _ => by simpa using nonnegativeLeCard _ _, fun u a => le_trans (by simp)
        ((evalEqZero_3 (W := DetPairingOrthogonal ψ) (fun _ : Unit => elimInProof_7 0 none u) (fun _ => (lIdentity_7 a _).1) fun _ _ _ => rfl).trans
        ((mul_le_mul_of_nonneg_right (detLeFinrank_2 _ _) (by positivity)).trans_eq (by rw [finrankIdentity_25 ψ, hψ.1]; ring)))⟩
    · have z : ∀ W : Sub p, (∀ X ∈ W, CardZModCondition.notInPrime ψ X) → ∀ u ≠ 0, nonnegativeInProof W (elimInProof_7 0 none u) = 0 := fun W a u b => by
        rw [nonnegativeInProof, filter_false_of_mem, card_empty, Nat.cast_zero]
        exact fun g _ e => k ⟨_, mt (eq_zero_of_mulVec_eq_zero (g.2.trans_ne one_ne_zero)) b,
          a _ (by simpa only [elimInProof_7, if_true, mul_vecMulVec] using e)⟩
      refine ⟨0, le_rfl, by simp [if_neg k], fun u a => ?_, fun u a => by simp [z (DetPairingOrthogonal ψ) (fun _ => .inl) u a]⟩
      split_ifs with e
      exacts [by simp [z ψ (fun _ b => .inr ⟨hψ.1.trans e, b⟩) u a], by simpa using nonnegativeLeCard _ _]
  have y1Impl : (1 : ℝ) ≤ y := Nat.one_le_cast.2 y1Impl
  have hy : (y : ℝ) ≤ p ^ (4 - i) := by exact_mod_cast hy
  have a1 := iccLeCard (v := 2 * π / √y) (by positivity) (by positivity) m₀ b2Impl
  have a2 := iccLeCard (v := 2 * π * √y / p ^ 2) (by positivity) (by positivity) m₀ b3Impl
  have d1 := detLeFinrank 0 (.inr (detDistinct hψ).1)
  have d2 := detLeFinrank_2 (DetPairingOrthogonal ψ) 0
  have d3 := fun e => detLeFinrank 0 (.inr ((detDistinct hψ).2 e))
  have f := fun W : Sub p => evalEqZero_3 (W := W) _ (fun l => (lIdentity_7 e1 l).1) fun l l' => (lIdentity_7 e1 l').2 l _
  have f1 := (f ψ).trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).2 d1) (by positivity))
  have f2 := (f (DetPairingOrthogonal ψ)).trans (mul_le_mul_of_nonneg_right d2 (by positivity))
  simp only [finrankIdentity_25 ψ, hψ.1, nonnegativeInProof, div_pow, mul_pow _ (√y), sq_sqrt (zero_le_one.trans y1Impl)] at a1 a2 d1 d2 d3 f1 f2
  have hi : i = 3 ∨ i = 2 := hψ.2.imp And.left And.left
  have x : ∑ l, (ext 0 ψ N₀ l : ℝ) ≤ 8 * (10 ^ 6 * N₀) := by
    have : #{l | ∃ u ≠ 0, CardZModCondition.notInPrime ψ (elimInProof_7 0 l u)} ≤ 8 := by
      rcases hi with rfl | rfl
      · exact ((card_le_card (monotone_filter_right _ fun l _ ⟨u, a, b⟩ => ⟨u, a, b.resolve_right fun e =>
          absurd (hψ.1.symm.trans e.1) (by simp)⟩)).trans (elimBound_23 (W := DetPairingOrthogonal ψ) (d2.trans (by norm_num; linarith)))).trans (by omega)
      · exact (card_le_card fun l a => let ⟨u, a, b⟩ := (mem_filter.1 a).2; mem_union.2 (b.imp
          (fun b => mem_filter.2 ⟨mem_univ _, u, a, b⟩) fun b => mem_filter.2 ⟨mem_univ _, u, a, b.2⟩)).trans
          ((card_union_le _ _).trans (add_le_add (elimBound_23 (W := DetPairingOrthogonal ψ) (le_of_mul_le_mul_right ((d3 rfl).trans_eq (by ring)) (by positivity)))
            (elimBound_23 (W := ψ) (le_of_mul_le_mul_right (d1.trans_eq (by ring)) (by positivity)))))
    simp only [ext, ← Nat.cast_sum, ← sum_filter, sum_const, smul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ (by convert this)
  have EvalEvalCondition : (0 : ℝ) < Fintype.card SL(2, ZMod p) := Nat.cast_pos.2 Fintype.card_pos
  generalize (Fintype.card SL(2, ZMod p) : ℝ) = G at *
  have isUnitInProof_122 : 1 ≤ (2 * π) ^ 2 := one_le_pow₀ (by linarith [pi_gt_three])
  have q := fun n => one_le_pow₀ (n := n) (one_le_two.trans p2)
  replace a1 := a1.trans (show _ ≤ G * (16 * p + 2 * p ^ 2 * β) from (mul_le_mul_of_nonneg_right (show _ ≤ G * p ^ (4 - i) by
    rw [div_div_eq_mul_div]; exact (div_le_self (by positivity) isUnitInProof_122).trans (by gcongr)) (by positivity)).trans (by
      rcases hi with rfl | rfl <;> norm_num <;> field_simp <;> nlinarith [q 2, q 3, mul_nonneg hValuePos_27 ((q 4).trans' zero_le_one)]))
  replace a2 := (mul_le_mul_of_nonneg_left a2 (show (0 : ℝ) ≤ y / p ^ (4 - i) by positivity)).trans
    (show _ ≤ G * (14 * p + 4 * p ^ 2 * β) from (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (show _ ≤ G * p ^ 4 / y by
      rw [div_div_eq_mul_div, ← pow_mul]; gcongr; exact le_mul_of_one_le_left (by positivity) isUnitInProof_122) (by positivity)) (by positivity)).trans
      (by rcases hi with rfl | rfl <;> norm_num <;> field_simp <;> nlinarith [q 2]))
  replace f1 := f1.trans (show _ ≤ G * 4 by rcases hi with rfl | rfl <;> field_simp <;> linarith)
  replace f2 := (mul_le_of_le_one_left (sum_nonneg fun _ _ => Nat.cast_nonneg _) (div_le_one_of_le₀ hy (by positivity))).trans
    (f2.trans (show _ ≤ G * 2 by rcases hi with rfl | rfl <;> norm_num <;> field_simp <;> linarith))
  rw [← Int.cast_le (R := ℝ)]
  push_cast
  refine le_of_mul_le_mul_left (all.trans ?_) EvalEvalCondition
  have inlInr_2 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  have submoduleMatrix : (0 : ℝ) ≤ p * N₀ := by positivity
  rw [b1Impl]
  linarith [mul_le_mul_of_nonneg_left a1 inlInr_2, mul_le_mul_of_nonneg_left a2 inlInr_2, mul_le_mul_of_nonneg_left f1 submoduleMatrix,
    mul_le_mul_of_nonneg_left f2 submoduleMatrix, mul_le_mul_of_nonneg_left x (show 0 ≤ G * p by positivity), mul_nonneg EvalEvalCondition.le submoduleMatrix,
    show 0 ≤ G * N₀ * β * p ^ 2 by positivity]

end LargeGaloisImage.E
