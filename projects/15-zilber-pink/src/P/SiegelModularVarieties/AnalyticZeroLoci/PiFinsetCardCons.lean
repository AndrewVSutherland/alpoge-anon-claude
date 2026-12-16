import P.SiegelModularVarieties.AnalyticZeroLoci.YUConditionMatrixConditionCondition
import P.PureShimuraBounds.ZariskiClosureBounds.Range
import P.SiegelThetaBounds.IntegralClosureBounds.BinaryPolynomial

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Z.hMap_28
open MvPolynomial Finset AckLeAckLtAckRightTheory
open SiegelModularVarieties.IntegralClosureBounds (submoduleInProof_10 colIdentityMemValuationSubring subIff)
open PureShimura.Z.IsPrimeMvPolynomialCondition (Ls rangeNatDegree_2)
section
variable {k : Type} [Field k] {v : AbsoluteValue k ℝ} {E B : ℝ} (e : 1 ≤ E) (u : ∀ p q, v (p + q) ≤ E * max (v p) (v q))
include e u
theorem sumLeCard_20 {ι : Type} (t : Finset ι) {f : ι → k} (b : 0 ≤ B) (h : ∀ i ∈ t, v (f i) ≤ B) : v (∑ i ∈ t, f i) ≤ E ^ t.card * B := by
  induction t using Finset.cons_induction with
  | empty => simpa using b
  | cons a t m ih =>
    rw [sum_cons, card_cons, pow_succ', mul_assoc]
    exact (u _ _).trans (mul_le_mul_of_nonneg_left (max_le ((h a (mem_cons_self _ _)).trans (le_mul_of_one_le_left b (one_le_pow₀ e)))
      (ih fun i m => h i (mem_cons_of_mem m))) (one_pos.le.trans e))
theorem monicEqZero_2 {m : ℤ} {R : ℕ} (h : m.natAbs ≤ R) : v m ≤ E ^ R := by
  have : ∀ n : ℕ, v n ≤ E ^ n := fun n => by simpa using sumLeCard_20 e u (range n) (f := fun _ => 1) one_pos.le fun _ _ => by simp
  refine le_trans ?_ (pow_le_pow_right₀ e h)
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg <;> simpa using this n
theorem pNeNatDegree {a : ℕ → k} {d R : ℕ} {x : k} (l : d ≤ R) (h : ∑ i ∈ range (d + 1), a i * x ^ i = 0) (b : ∀ i, v (a i) ≤ B) :
    v (a d * x) ≤ E ^ R * B := by
  have b0Impl := (v.nonneg _).trans (b 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e l) b0Impl)
  obtain z | z := le_total (v x) 1
  · exact (map_mul v _ _).trans_le ((mul_le_of_le_one_right (v.nonneg _) z).trans ((b d).trans (le_mul_of_one_le_left b0Impl (one_le_pow₀ e))))
  obtain _ | d := d
  · rw [show a 0 = 0 by simpa using h]
    simpa using b0Impl
  have p := pow_pos (one_pos.trans_le z) d
  have := sumLeCard_20 e u (range (d + 1)) (f := fun i => a i * x ^ i) (mul_nonneg b0Impl p.le) fun i m => by
    rw [map_mul, map_pow]
    exact mul_le_mul (b i) (pow_le_pow_right₀ z (Nat.lt_succ_iff.1 (mem_range.1 m))) (by positivity) b0Impl
  rw [sum_range_succ, add_eq_zero_iff_eq_neg] at h
  rw [h, v.map_neg, pow_succ' x, ← mul_assoc, map_mul, map_pow, card_range, ← mul_assoc] at this
  exact le_of_mul_le_mul_right this p
end
theorem mulIdentityNatAbs : SubringPderivGtCondition := fun k σ _ R Q v s y ω factorialBound n al finsuppAntidiagIffDegree dq psImpl s0 u hy eq => by
  have e := Real.one_le_exp s0
  have k1Impl : ∀ c : k, IsAlgebraicSubringCondition R (c : ℂ) → v (R.factorial * c) ≤ Real.exp s ^ (R.factorial + R + R) := fun c ⟨P, p0, d, b, z⟩ => by
    have b' : ∀ i, (P.coeff i).natAbs ≤ R := fun i => by
      have := b i
      rw [← Int.natCast_natAbs] at this
      exact_mod_cast this
    obtain ⟨m, hm⟩ : P.coeff P.natDegree ∣ (R.factorial : ℤ) :=
      Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 (mt Polynomial.leadingCoeff_eq_zero.1 p0)) (b' _)))
    have := pNeNatDegree e u (a := fun i => (P.coeff i : k)) (x := c) d (Subtype.ext (by
      simpa [Polynomial.aeval_eq_sum_range] using z)) fun i => monicEqZero_2 e u (b' i)
    rw [← Int.cast_natCast, hm, Int.cast_mul, mul_right_comm, mul_comm, map_mul, add_assoc, pow_add, pow_add]
    exact mul_le_mul (monicEqZero_2 e u (Nat.le_of_dvd R.factorial_pos (Int.natAbs_dvd_natAbs.2 (Dvd.intro_left _ hm.symm)))) this (v.nonneg _)
      (by positivity)
  let q : ℕ → k := fun i => ∑ m ∈ (Q.coeff i).support, ⟨_, al _ ((psImpl i).2 m)⟩ * ∏ j, y j ^ m j
  have hq : ∀ i, (q i : ℂ) = eval (fun j => (y j : ℂ)) (Q.coeff i) := fun i => by simp [q, eval_eq']
  have := pNeNatDegree e u (a := fun i => R.factorial * q i) (x := ω) (B := Real.exp s ^ finrankEqSubmodule R * Real.exp s ^ (R.factorial + R + R)) dq (by
    simp only [mul_assoc, ← mul_sum]
    refine mul_eq_zero_of_right _ (Subtype.ext ?_)
    simpa [hq, Polynomial.eval₂_eq_sum_range] using eq) fun i => by
      simp only [q, mul_sum, ← mul_assoc]
      refine (sumLeCard_20 e u _ (by positivity) fun m _ => ?_).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e (cardBound_8 n (psImpl i).1))
        (by positivity))
      rw [map_mul, map_prod]
      exact (mul_le_of_le_one_right (v.nonneg _) (prod_le_one₀ (fun _ _ => v.nonneg _) fun j _ => by
        rw [map_pow]; exact pow_le_one₀ (v.nonneg _) (hy j))).trans (k1Impl _ ((psImpl i).2 m))
  rw [show q Q.natDegree = 1 from Subtype.ext ((hq _).trans (by rw [finsuppAntidiagIffDegree.coeff_natDegree, map_one]; rfl)), mul_one, ← pow_add,
    ← pow_add] at this
  rw [Real.exp_nat_mul]
  refine this.trans (pow_le_pow_right₀ e (le_trans ?_ (powBoundUnfold (k := 2) factorialBound)))
  have := isUnitFactorial R
  have : 3 * R + 3 ≤ finrankEqSubmodule R := by nlinarith [idealLeValuationBound R]
  exact le_trans (by omega) (mulLeMax (a := 3) (x := finrankEqSubmodule R) (by omega) le_rfl)

variable {σ τ K : Type} [Field K] {f g : MvPolynomial σ ℤ} {N M : ℕ} {e : σ → K} {p q : K}
def TotalDegreeCondition (N : ℕ) (f : MvPolynomial σ ℤ) : Prop := submoduleInProof_10 f N (2 ^ N)
theorem TotalDegreeCondition.up (h : submoduleInProof_10 f N (2 ^ M)) {L : ℕ} (l : N ≤ L) (l' : M ≤ L) : TotalDegreeCondition L f := fun t ρ a b => (h t ρ a b).trans
  (mul_le_mul (pow_le_pow_right₀ one_le_two l') (pow_le_pow_right₀ a l) (by positivity) (by positivity))
theorem TotalDegreeCondition.mul (h : TotalDegreeCondition N f) (h' : TotalDegreeCondition M g) : TotalDegreeCondition (N + M) (f * g) := fun t ρ a b => by
  rw [map_mul, norm_mul, pow_add, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h t ρ a b) (h' t ρ a b) (norm_nonneg _) (by positivity)
theorem TotalDegreeCondition.add (h : TotalDegreeCondition N f) (h' : TotalDegreeCondition N g) : TotalDegreeCondition (N + 1) (f + g) := TotalDegreeCondition.up (N := N) (M := N + 1) (fun t ρ a b => by
  rw [map_add, pow_succ]
  linarith [norm_add_le (aeval t f) (aeval t g), h t ρ a b, h' t ρ a b]) (Nat.le_succ N) le_rfl
theorem TotalDegreeCondition.existsCharZeroIsAlgClosed (h : TotalDegreeCondition N f) : TotalDegreeCondition N (-f) := fun t ρ a b => by rw [map_neg, norm_neg]; exact h t ρ a b
theorem TotalDegreeCondition.supportEqAlgebraMap (h : TotalDegreeCondition N f) (r : σ → τ) : TotalDegreeCondition N (rename r f) := fun t ρ a b => by rw [aeval_rename]; exact h _ ρ a fun i => b _
theorem TotalDegreeCondition.aevalEqPolynomial (p3Impl : subIff) (h : TotalDegreeCondition N f) (i : σ) : TotalDegreeCondition (N + N) (pderiv i f) :=
  TotalDegreeCondition.up (N := N) (M := N + N) (by rw [pow_add]; exact (p3Impl σ f N _ i).1 h) (Nat.le_add_right _ _) le_rfl
theorem mvPolynomialInProof_200 : TotalDegreeCondition N (1 : MvPolynomial σ ℤ) := TotalDegreeCondition.up (N := 0) (M := 0) (fun _ _ _ _ => by simp) N.zero_le N.zero_le
theorem valuationLePow_7 : TotalDegreeCondition N (0 : MvPolynomial σ ℤ) := TotalDegreeCondition.up (N := 0) (M := 0) (fun _ _ _ _ => by simp) N.zero_le N.zero_le
def frameInProof (e : σ → K) (N : ℕ) (q : K) : Prop := ∃ a b, TotalDegreeCondition N a ∧ TotalDegreeCondition N b ∧ aeval e b ≠ 0 ∧ q * aeval e b = aeval e a
theorem TotalDegreeCondition.finrankIdentity (h : TotalDegreeCondition N f) : frameInProof e N (aeval e f) := ⟨f, 1, h, mvPolynomialInProof_200, by simp, by simp⟩
theorem finrankIdentity_16 : frameInProof e N 0 := by simpa using (valuationLePow_7 (N := N)).finrankIdentity (e := e)
theorem singleEqOne : frameInProof e N 1 := by simpa using (mvPolynomialInProof_200 (N := N)).finrankIdentity (e := e)
theorem frameInProof.up (h : frameInProof e N q) (l : N ≤ M) : frameInProof e M q := let ⟨a, b, x, y, z⟩ := h; ⟨a, b, TotalDegreeCondition.up x l l, TotalDegreeCondition.up y l l, z⟩
theorem frameInProof.mul (h : frameInProof e N p) (h' : frameInProof e M q) : frameInProof e (N + M) (p * q) :=
  let ⟨a, b, x, y, z, w⟩ := h
  let ⟨a', b', x', y', z', w'⟩ := h'
  ⟨a * a', b * b', x.mul x', y.mul y', by rw [map_mul]; exact mul_ne_zero z z', by rw [map_mul, map_mul, ← w, ← w']; ring⟩
theorem frameInProof.add (h : frameInProof e N p) (h' : frameInProof e M q) : frameInProof e (N + M + 1) (p + q) :=
  let ⟨a, b, x, y, z, w⟩ := h
  let ⟨a', b', x', y', z', w'⟩ := h'
  ⟨a * b' + b * a', b * b', (x.mul y').add (y.mul x'), TotalDegreeCondition.up (y.mul y') (Nat.le_succ _) (Nat.le_succ _),
    by rw [map_mul]; exact mul_ne_zero z z', by rw [map_add, map_mul, map_mul, map_mul, ← w, ← w']; ring⟩
theorem frameInProof.existsCharZeroIsAlgClosed (h : frameInProof e N q) : frameInProof e N (-q) := let ⟨a, b, x, y, z, w⟩ := h; ⟨-a, b, x.existsCharZeroIsAlgClosed, y, z, by rw [map_neg, neg_mul, w]⟩
theorem frameInProof.fderivIdentity (h : frameInProof e N q) : frameInProof e N q⁻¹ := by
  obtain rfl | t := eq_or_ne q 0
  · rwa [inv_zero]
  obtain ⟨a, b, x, y, z, w⟩ := h
  exact ⟨b, a, y, x, w ▸ mul_ne_zero t z, by rw [← w, inv_mul_cancel_left₀ t]⟩
theorem frameMembership (t : Finset τ) {x : τ → K} (h : ∀ i, frameInProof e N (x i)) : frameInProof e (t.card * (N + 1)) (∑ i ∈ t, x i) := by
  induction t using Finset.cons_induction with
  | empty => exact finrankIdentity_16
  | cons a t m ih => rw [sum_cons, card_cons]; exact ((h a).add ih).up (le_of_eq (by ring))
theorem frameMembership_5 (t : Finset τ) {x : τ → K} (h : ∀ i, frameInProof e N (x i)) : frameInProof e (t.card * N) (∏ i ∈ t, x i) := by
  induction t using Finset.cons_induction with
  | empty => exact singleEqOne
  | cons a t m ih => rw [prod_cons, card_cons]; exact ((h a).mul ih).up (le_of_eq (by ring))
theorem frameFactorial {s : ℕ} {A : Matrix (Fin s) (Fin s) K} (h : ∀ i j, frameInProof e N (A i j)) : frameInProof e (s.factorial * (s * N + 1)) A.det := by
  rw [Matrix.det_apply']
  refine (frameMembership (N := s * N) univ fun π => ?_).up (by simp [Fintype.card_perm])
  have := frameMembership_5 univ fun i => h (π i) i
  rw [card_univ, Fintype.card_fin] at this
  obtain z | z := Int.units_eq_one_or π.sign <;> rw [z]
  · simpa using this
  · simpa using this.existsCharZeroIsAlgClosed
variable [CharZero K] [Fintype σ] (d : Derivation ℚ K K)
theorem differentialEqAevalAeval (x : σ → K) (P : MvPolynomial σ ℤ) : d (aeval x P) = ∑ j, aeval x (pderiv j P) * d (x j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, pderiv_C, map_zero, zero_mul, sum_const_zero]; rw [eq_intCast, d.map_intCast]
  | add p q a b => simp only [map_add, a, b, add_mul, sum_add_distrib]
  | mul_X p i a =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, a, map_add, add_mul, sum_add_distrib, pderiv_X, Pi.single_apply, mul_sum,
      mul_assoc, apply_ite (aeval x), map_one, map_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
theorem frameInProof.aevalEqPolynomial (p3Impl : subIff) (n : Fintype.card σ ≤ N) (l : 1 ≤ N) (b : ∀ j, frameInProof e (N + N) (d (e j))) (h : frameInProof e N q) : frameInProof e (13 * N ^ 2) (d q) := by
  have k : ∀ a, TotalDegreeCondition N a → frameInProof e (N * (4 * N + 1)) (d (aeval e a)) := fun a x => by
    rw [differentialEqAevalAeval]
    exact (frameMembership univ fun j => (x.aevalEqPolynomial p3Impl j).finrankIdentity.mul (b j)).up (Nat.mul_le_mul n (by omega))
  obtain ⟨a, c, x, y, z, w⟩ := id h
  have t := congrArg d w
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at t
  rw [show d q = (d (aeval e a) + -(q * d (aeval e c))) * (aeval e c)⁻¹ by rw [← t]; field_simp; ring]
  exact (((k a x).add (h.mul (k c y)).existsCharZeroIsAlgClosed).mul y.finrankIdentity.fderivIdentity).up (by nlinarith)
theorem mvPolynomialEqRange (p1 : colIdentityMemValuationSubring) (p3Impl : subIff) : CharZeroDerivationCondition_26 := fun K κ _ _ _ s R δ e I factorialBound n st eq m l => by
  classical
  have isUnitLead : 65536 ≤ R := factorialBound
  have du : ∀ a b, δ a (e (I b)) = if a = b then 1 else 0 := fun a b => (congrFun₂ st.dual a b).trans Matrix.one_apply
  have matrixInProof_54 : s ≤ R := (Fintype.card_fin s).ge.trans ((Fintype.card_le_of_injective I fun a b h => by
    simpa using ((du a a).symm.trans (h ▸ rfl)).trans (du a b)).trans n)
  have de : ∀ a j, frameInProof e (R + R) (δ a (e j)) := fun a j => by
    obtain ⟨Q, q1Impl, q2Impl, q3Impl⟩ := eq j
    have r : e ∘ (fun o : Option (Fin s) => o.elim j I) = fun o => o.elim (e j) (e ∘ I) := funext fun o => by cases o <;> rfl
    have t := differentialEqAevalAeval (δ a) (fun o : Option (Fin s) => o.elim (e j) (e ∘ I)) Q
    rw [q2Impl, map_zero, Fintype.sum_option] at t
    simp only [Option.elim_none, Option.elim_some, Function.comp_apply, du, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true] at t
    refine ⟨_, _, ((TotalDegreeCondition.aevalEqPolynomial p3Impl q1Impl (some a)).supportEqAlgebraMap fun o => o.elim j I).existsCharZeroIsAlgClosed, (TotalDegreeCondition.aevalEqPolynomial p3Impl q1Impl none).supportEqAlgebraMap fun o => o.elim j I, ?_, ?_⟩
    · rwa [aeval_rename, r]
    · rw [map_neg, aeval_rename, aeval_rename, r]
      linear_combination -t
  have key : ∀ m, ∃ T : Finset K, Ls δ (Set.range e ∪ Set.range e⁻¹) m = T ∧ T.card ≤ finrankEqSubmodule^[3 * m + 1] R ∧ ∀ q ∈ T, frameInProof e (finrankEqSubmodule^[3 * m + 1] R) q := fun m => by
    induction m with
    | zero =>
      have f : ∀ j, frameInProof e (finrankEqSubmodule R) (e j) := fun j => by
        simpa using (TotalDegreeCondition.up (f := X j) (N := 1) (M := 0) (L := finrankEqSubmodule R) (fun t ρ _ b => by simpa using b j) (le_trans (by omega) (bLePow_2 R))
          (Nat.zero_le _)).finrankIdentity (e := e)
      refine ⟨univ.image e ∪ univ.image e⁻¹, by rw [Ls, coe_union, coe_image, coe_image, coe_univ, Set.image_univ, Set.image_univ], (card_union_le _ _).trans ((Nat.add_le_add (card_image_le.trans n)
        (card_image_le.trans n)).trans (show R + R ≤ finrankEqSubmodule R by nlinarith [idealLeValuationBound R])), fun q h => ?_⟩
      obtain h | h := mem_union.1 h <;> obtain ⟨j, -, rfl⟩ := mem_image.1 h
      exacts [f j, (f j).fderivIdentity]
    | succ m ih =>
      obtain ⟨T, t1, t2, t3Impl⟩ := ih
      have l := xLePow_2 (3 * m + 1) R
      rw [show 3 * (m + 1) + 1 = 3 + (3 * m + 1) by ring, Function.iterate_add_apply]
      generalize finrankEqSubmodule^[3 * m + 1] R = N at t2 t3Impl l
      have c : (Fintype.piFinset fun _ : Fin s => T).card ≤ finrankEqSubmodule N := (Fintype.card_piFinset_const T s).trans_le (derivIdealSheafIterate_pow_le (by omega) (by omega))
      have derivationRatFunc_2 : ∀ x ∈ Fintype.piFinset fun _ : Fin s => T, frameInProof e (N.factorial * (N * (13 * N ^ 2) + 1)) (rangeNatDegree_2 δ x) := fun x h =>
        (frameFactorial fun a b => (t3Impl _ (Fintype.mem_piFinset.1 h b)).aevalEqPolynomial (δ a) p3Impl (n.trans l) (by omega) fun j => (de a j).up (by omega)).up
          (Nat.mul_le_mul (Nat.factorial_le (matrixInProof_54.trans l)) (Nat.succ_le_succ (Nat.mul_le_mul_right _ (matrixInProof_54.trans l))))
      have two : ∀ a b, a ≤ finrankEqSubmodule (finrankEqSubmodule N) → b ≤ finrankEqSubmodule (finrankEqSubmodule N) → a + b ≤ finrankEqSubmodule^[3] N := fun a b x y =>
        show a + b ≤ finrankEqSubmodule (finrankEqSubmodule (finrankEqSubmodule N)) by nlinarith [idealLeValuationBound (finrankEqSubmodule (finrankEqSubmodule N))]
      have valuationLePow : N.factorial * (N * (13 * N ^ 2) + 1) ≤ finrankEqSubmodule (finrankEqSubmodule N) := mulLeMax (isUnitFactorial N) (le_trans (by
        have : 13 * N ^ 3 ≤ N * N ^ 3 := Nat.mul_le_mul_right _ (by omega)
        nlinarith [Nat.zero_le (N ^ 3), Nat.zero_le (N ^ 2)]) (derivIdealSheafIterate_pow_le (a := N + 2) (b := 4) le_rfl (by omega)))
      refine ⟨T ∪ image₂ (fun x x' => rangeNatDegree_2 δ x / rangeNatDegree_2 δ x') (Fintype.piFinset fun _ => T) (Fintype.piFinset fun _ => T), ?_,
        (card_union_le _ _).trans (two _ _ (t2.trans (xLePow_2 2 N)) ((card_image₂_le _ _ _).trans (mulLeMax c c))), fun q h => ?_⟩
      · rw [Ls, t1, coe_union, coe_image₂, show (↑(Fintype.piFinset fun _ : Fin s => T) : Set (Fin s → K)) = {x | ∀ a, x a ∈ (T : Set K)} from
          Set.ext fun x => Fintype.mem_piFinset]
      obtain h | h := mem_union.1 h
      · exact (t3Impl q h).up (xLePow_2 3 N)
      · obtain ⟨x, a, x', b, rfl⟩ := mem_image₂.1 h
        rw [div_eq_mul_inv]
        exact ((derivationRatFunc_2 x a).mul (derivationRatFunc_2 x' b).fderivIdentity).up (two _ _ valuationLePow valuationLePow)
  obtain ⟨T, t1, t2, t3Impl⟩ := key m
  have top : finrankEqSubmodule (finrankEqSubmodule^[3 * m + 1] R) ≤ A 1 R := by
    rw [← Function.iterate_succ_apply' finrankEqSubmodule]
    refine (powLeAck_4 _ R).trans (le_trans ?_ (ack_succ_right_le_ack_succ_left 5 R))
    rw [ack_succ_succ]
    refine ack_le_ack le_rfl (le_trans ?_ ((ackBound_7 (k := 1) (by omega)).trans (ack_le_ack (by omega) le_rfl)))
    exact le_trans (by nlinarith) (idealLeValuationBound R)
  generalize finrankEqSubmodule^[3 * m + 1] R = N at t2 t3Impl top
  have psImpl : ∀ a : MvPolynomial κ ℤ, TotalDegreeCondition N a → matrixInProof_9 (A 1 R) a := fun a h =>
    matrixInProof_46 ⟨(p1 κ a N _ h).1.trans (bLePow_2 N), fun μ => by
      have : |a.coeff μ| ≤ ((2 ^ N : ℕ) : ℤ) := by exact_mod_cast (p1 κ a N _ h).2 μ
      exact subringMono (subringInProof_14 (K := ℤ) this Nat.one_le_two_pow) (derivIdealSheafIterate_pow_le (by omega) (by omega))⟩ top
  intro L
  rw [show L = T from t1, Set.ncard_coe_finset]
  exact ⟨t2.trans ((bLePow_2 N).trans top), fun q h => let ⟨a, b, x, y, z⟩ := t3Impl q h; ⟨a, b, psImpl a x, psImpl b y, z⟩⟩
end PureShimuraBounds.Z.hMap_28
