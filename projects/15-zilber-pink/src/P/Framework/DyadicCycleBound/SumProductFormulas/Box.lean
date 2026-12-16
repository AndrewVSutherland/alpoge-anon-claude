module
public import P.Framework.DyadicCycleBound.SumProductFormulas.AddMonoidAlgebraSignType

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.AbsProdMapDomainRingHomTheory
open Finset Classical
open Fintype (card)
noncomputable section

def polynomialIdentity (i k : ℕ) : matrixInProof_7 →+ (Fin i → ZMod k) where
  toFun e j := (e j : ℤ)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

def box (i d : ℕ) : Set matrixInProof_7 := {e | (∀ j ∈ e.support, j < i) ∧ lengthInProof e ≤ d}

lemma natAbsBound_7 (e : matrixInProof_7) (j : ℕ) : (e j).natAbs ≤ lengthInProof e := by
  unfold lengthInProof
  by_cases h : j ∈ e.support
  · exact Finset.single_le_sum (f := fun k => (e k).natAbs) (fun _ _ => Nat.zero_le _) h
  · simp [Finsupp.notMem_support_iff.mp h]

lemma injOnPolynomialIdentity (i d : ℕ) : Set.InjOn (polynomialIdentity i (2 * d + 1)) (box i d) := by
  intro e he e' heImpl h
  ext j
  by_cases hj : j < i
  · have h1 := congrFun h ⟨j, hj⟩
    simp only [polynomialIdentity, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h1
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
    have a1 : |e j| ≤ d := by rw [Int.abs_eq_natAbs]; exact_mod_cast (natAbsBound_7 e j).trans he.2
    have a2 : |e' j| ≤ d := by rw [Int.abs_eq_natAbs]; exact_mod_cast (natAbsBound_7 e' j).trans heImpl.2
    have := Int.eq_zero_of_abs_lt_dvd h1 (by
      rw [abs_lt]; push_cast; constructor <;> linarith [abs_le.mp a1, abs_le.mp a2])
    linarith
  · have h0 : ∀ f ∈ box i d, f j = 0 := fun f hf => by
      by_contra hNeInProof; exact hj (hf.1 j (Finsupp.mem_support_iff.mpr hNeInProof))
    rw [h0 e he, h0 e' heImpl]

lemma zModEqAddMonoidAlgebra (i d : ℕ) (P : matrixInProof_7 → Prop) :
    ∃ φ : AddMonoidAlgebra ℤ (Fin i → ZMod (2 * d + 1)) →+ ℚ, ∀ w : submoduleInProof_3, (∀ e ∈ w.coeff.support, e ∈ box i d) →
      coeffSum P w = φ (AddMonoidAlgebra.mapDomainRingHom ℤ (polynomialIdentity i (2 * d + 1)) w) := by
  classical
  set s := Function.invFunOn (polynomialIdentity i (2 * d + 1)) (box i d)
  have hinv : ∀ e ∈ box i d, s (polynomialIdentity i (2 * d + 1) e) = e := fun e he => (injOnPolynomialIdentity i d).leftInvOn_invFunOn he
  refine ⟨{ toFun := fun v => coeffSum P (AddMonoidAlgebra.mapDomain s v), map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · simp [coeffSum]
  · intro v v'
    simp only [AddMonoidAlgebra.mapDomain_add, coeffSum, AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (by simp) (by intros; split_ifs <;> push_cast <;> ring)
  · intro w hw
    show coeffSum P w = coeffSum P (AddMonoidAlgebra.mapDomain s (AddMonoidAlgebra.mapDomain (polynomialIdentity i (2 * d + 1)) w))
    congr 1
    simp only [AddMonoidAlgebra.mapDomain]
    rw [← Finsupp.mapDomain_comp, Finsupp.mapDomain_congr (f := s ∘ polynomialIdentity i (2 * d + 1)) (g := id)
      (fun e he => hinv e (hw e he)), Finsupp.mapDomain_id]

lemma mulEqCoeff {G : Type} [Fintype G] [AddMonoid G] (φ : AddMonoidAlgebra ℤ G →+ ℚ)
    (a b : AddMonoidAlgebra ℤ G) : φ (a * b) = ∑ g, a.coeff g * φ (.single g 1 * b) := by
  conv_lhs => rw [← a.sum_coeff_single]
  rw [Finsupp.sum_fintype _ _ (fun _ => AddMonoidAlgebra.single_zero _), Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [show (AddMonoidAlgebra.single g (a.coeff g) : AddMonoidAlgebra ℤ G) = a.coeff g • .single g 1 by
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], smul_mul_assoc, map_zsmul, zsmul_eq_mul]

theorem matrixLeCard_6 {X Y M : Type} [Fintype X] [Fintype Y] [Fintype M] {i d : ℕ} (P : matrixInProof_7 → Prop) (T : X → Y → submoduleInProof_3)
    (A : M → X → submoduleInProof_3) (B : M → Y → submoduleInProof_3) (hT : ∀ x y, T x y = ∑ m, A m x * B m y)
    (prodMulDistribHprod : ∀ x y, ∀ e ∈ (T x y).coeff.support, e ∈ box i d) :
    (Matrix.of fun x y => coeffSum P (T x y)).rank ≤ (2 * d + 1) ^ i * card M := by
  obtain ⟨φ, hφ⟩ := zModEqAddMonoidAlgebra i d P
  have hmat : (Matrix.of fun x y => coeffSum P (T x y)) =
      (Matrix.of fun x (idealIdentity : (Fin i → ZMod (2 * d + 1)) × M) =>
        (((AddMonoidAlgebra.mapDomainRingHom ℤ (polynomialIdentity i (2 * d + 1)) (A idealIdentity.2 x)).coeff idealIdentity.1 : ℤ) : ℚ)) *
      Matrix.of fun (idealIdentity : (Fin i → ZMod (2 * d + 1)) × M) y =>
        φ (.single idealIdentity.1 1 * AddMonoidAlgebra.mapDomainRingHom ℤ (polynomialIdentity i (2 * d + 1)) (B idealIdentity.2 y)) := by
    ext x y
    rw [Matrix.of_apply, hφ _ (prodMulDistribHprod x y), hT, map_sum, map_sum]
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun m _ => by rw [map_mul, mulEqCoeff]
  rw [hmat]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans_eq ?_)
  simp [Fintype.card_prod, ZMod.card]

variable {X : Type} [Fintype X]

lemma detLeCard_5 (A : Matrix X X ℚ) (r : X → ℚ) (h : ∀ x y, |A x y| ≤ r x) :
    |A.det| ≤ (card X).factorial * ∏ x, r x := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => ∏ x, r x) fun σ _ => ?_).trans_eq ?_)
  · have hs : |((Equiv.Perm.sign σ : ℤ) : ℚ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [abs_mul, hs, one_mul, Finset.abs_prod, ← Equiv.prod_comp σ r]
    gcongr with i
    exact h _ _
  · simp [Fintype.card_perm, nsmul_eq_mul]

def normLeBoundedContinuousFunction (S : Finset X) (A E : Matrix X X ℚ) : Matrix X X ℚ := Matrix.of fun x y => if x ∈ S then A x y else E x y

lemma rankBound_7 (A E : Matrix X X ℚ) (S : Finset X) (h : (normLeBoundedContinuousFunction S A E).det ≠ 0) :
    #S ≤ A.rank := by
  have hli := (Matrix.linearIndependent_rows_of_det_ne_zero h).comp ((↑) : S → X) Subtype.val_injective
  have mulLeAdd : ((fun i => normLeBoundedContinuousFunction S A E i) ∘ ((↑) : S → X)) = fun x : S => A.row x := by
    funext x; ext y; simp [normLeBoundedContinuousFunction, x.2, Matrix.row]
  rw [mulLeAdd] at hli
  rw [Matrix.rank_eq_finrank_span_row, ← Fintype.card_coe, ← finrank_span_eq_card hli]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

lemma detCard (A E : Matrix X X ℚ) {a ε : ℚ} (hε : 0 < ε) (hABound_6 : ε ≤ a) (hA : ∀ x y, |A x y| ≤ a)
    (hE : ∀ x y, |E x y| ≤ ε) :
    |(A + E).det| ≤ 2 ^ card X * ((card X).factorial * (ε ^ card X * (a / ε) ^ A.rank)) := by
  have hsum : (A + E).det = ∑ S : Finset X, (normLeBoundedContinuousFunction S A E).det := by
    have := (Matrix.detRowAlternating (R := ℚ) (n := X)).toMultilinearMap.map_add_univ A E
    simp only [AlternatingMap.coe_multilinearMap] at this
    refine this.trans (Finset.sum_congr rfl fun S _ => congrArg _ ?_)
    ext x y
    simp only [normLeBoundedContinuousFunction, Matrix.of_apply, Finset.piecewise]
    split_ifs <;> rfl
  have h1 : 1 ≤ a / ε := by rw [le_div_iff₀ hε]; linarith
  have key : ∀ S : Finset X, |(normLeBoundedContinuousFunction S A E).det| ≤ (card X).factorial * (ε ^ card X * (a / ε) ^ A.rank) := by
    intro S
    by_cases hd : (normLeBoundedContinuousFunction S A E).det = 0
    · rw [hd, abs_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hε.le _) (pow_nonneg (by linarith) _))
    refine (detLeCard_5 _ (fun x => if x ∈ S then a else ε) fun x y => ?_).trans ?_
    · simp only [normLeBoundedContinuousFunction, Matrix.of_apply]
      split_ifs
      exacts [hA x y, hE x y]
    · gcongr
      calc (∏ x, if x ∈ S then a else ε) = ∏ x, ε * (if x ∈ S then a / ε else 1) := by
            refine Finset.prod_congr rfl fun x _ => ?_
            split_ifs
            · field_simp
            · ring
        _ = ε ^ card X * (a / ε) ^ #S := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_ite_mem, Finset.univ_inter,
              Finset.prod_const]
        _ ≤ _ := by
            gcongr
            exact rankBound_7 A E S hd
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun S _ => key S).trans_eq ?_)
  simp [Finset.card_univ, Fintype.card_finset, nsmul_eq_mul]

lemma oneLeDet (Z : Matrix X X ℤ) : 1 ≤ |(1 - 2 • Z).det| := by
  refine Int.one_le_abs fun h => ?_
  have := congrArg (Int.castRingHom (ZMod 2)) h
  rw [RingHom.map_det, map_zero] at this
  have h2 : (Int.castRingHom (ZMod 2)).mapMatrix (1 - 2 • Z) = 1 := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, map_sub, eq_intCast,
      Matrix.one_apply]
    split_ifs <;> simp <;> left <;> decide
  rw [h2, Matrix.det_one] at this
  exact one_ne_zero this

lemma cardBound_59 (A : Matrix X X ℚ) {h : ℕ} (hN : 0 < card X) (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, CoreCondition (1 / (16 * card X)) (adjoinEqTop (x = y) / 2) (A x y)) :
    (4 : ℚ) ^ card X ≤ (2 ^ h * (16 * card X)) ^ A.rank := by
  simp only [CoreCondition] at hc
  choose z hz using hc
  have hE : ∀ x y, |(Matrix.of fun x y => adjoinEqTop (x = y) / 2 - A x y - z x y : Matrix X X ℚ) x y| ≤ 1 / (16 * card X) :=
    fun x y => hz x y
  have hMulLeExp_5 : A + Matrix.of (fun x y => adjoinEqTop (x = y) / 2 - A x y - z x y) =
      (1 / 2 : ℚ) • (Int.castRingHom ℚ).mapMatrix (1 - 2 • Matrix.of z) := by
    ext x y
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.sub_apply, Matrix.one_apply, adjoinEqTop, smul_eq_mul, eq_intCast]
    split_ifs <;> simp only [nsmul_eq_mul] <;> push_cast <;> ring
  have hdetImpl : (A + Matrix.of (fun x y => adjoinEqTop (x = y) / 2 - A x y - z x y)).det =
      (1 / 2) ^ card X * (((1 - 2 • Matrix.of z).det : ℤ) : ℚ) := by
    rw [hMulLeExp_5, Matrix.det_smul, ← RingHom.map_det]
    rfl
  have hN' : (1 : ℚ) ≤ card X := by exact_mod_cast hN
  have hε : (0 : ℚ) < 1 / (16 * card X) := by positivity
  have hABound_6 : 1 / (16 * (card X : ℚ)) ≤ 2 ^ h :=
    calc 1 / (16 * (card X : ℚ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      _ ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have up := detCard A _ hε hABound_6 hA hE
  have low : (1 / 2 : ℚ) ^ card X ≤ |(A + Matrix.of (fun x y => adjoinEqTop (x = y) / 2 - A x y - z x y)).det| := by
    rw [hdetImpl, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℚ) < 1 / 2)]
    have : (1 : ℚ) ≤ |(((1 - 2 • Matrix.of z).det : ℤ) : ℚ)| := by exact_mod_cast oneLeDet (Matrix.of z)
    nlinarith [pow_pos (by norm_num : (0 : ℚ) < 1 / 2) (card X)]
  have hfac : (((card X).factorial : ℕ) : ℚ) ≤ (card X : ℚ) ^ card X := by exact_mod_cast Nat.factorial_le_pow _
  have hdivImpl : (2 : ℚ) ^ h / (1 / (16 * card X)) = 2 ^ h * (16 * card X) := by field_simp
  rw [hdivImpl] at up
  have h8Impl : (2 : ℚ) * card X * (1 / (16 * card X)) = 1 / 8 := by field_simp; norm_num
  have : (1 / 2 : ℚ) ^ card X ≤ (1 / 8) ^ card X * (2 ^ h * (16 * card X)) ^ A.rank :=
    calc (1 / 2 : ℚ) ^ card X
        ≤ 2 ^ card X * ((card X).factorial * ((1 / (16 * card X)) ^ card X * (2 ^ h * (16 * card X)) ^ A.rank)) :=
          low.trans up
      _ ≤ 2 ^ card X * ((card X) ^ card X * ((1 / (16 * card X)) ^ card X * (2 ^ h * (16 * card X)) ^ A.rank)) := by
          gcongr
      _ = _ := by
          rw [← h8Impl, mul_pow (2 * (card X : ℚ)) (1 / (16 * card X)), mul_pow (2 : ℚ) (card X : ℚ)]
          ring
  calc (4 : ℚ) ^ card X = 8 ^ card X * (1 / 2) ^ card X := by rw [← mul_pow]; norm_num
    _ ≤ 8 ^ card X * ((1 / 8) ^ card X * (2 ^ h * (16 * card X)) ^ A.rank) := by gcongr
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num

theorem cardLeRank (A : Matrix X X ℚ) {h : ℕ} (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, CoreCondition (1 / (16 * card X)) (adjoinEqTop (x = y) / 2) (A x y)) :
    card X ≤ A.rank * (h + Nat.log 2 (card X) + 8) := by
  rcases Nat.eq_zero_or_pos (card X) with hN | hN
  · rw [hN]
    exact Nat.zero_le _
  have h4 := cardBound_59 A hN hA hc
  have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (card X)
  have key : (4 : ℕ) ^ card X ≤ (2 ^ (h + Nat.log 2 (card X) + 5)) ^ A.rank := by
    have : ((4 : ℕ) ^ card X : ℚ) ≤ ((2 ^ (h + Nat.log 2 (card X) + 5) : ℕ) : ℚ) ^ A.rank := by
      push_cast
      refine h4.trans (pow_le_pow_left₀ (by positivity) ?_ _)
      have : (card X : ℚ) ≤ 2 ^ (Nat.log 2 (card X) + 1) := by exact_mod_cast hlt.le
      calc (2 : ℚ) ^ h * (16 * card X) ≤ 2 ^ h * (16 * 2 ^ (Nat.log 2 (card X) + 1)) := by gcongr
        _ = 2 ^ (h + Nat.log 2 (card X) + 5) := by ring
    exact_mod_cast this
  rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul] at key
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp key
  nlinarith

end
end ArithmeticProofFramework.DyadicCycleBound.AbsProdMapDomainRingHomTheory
