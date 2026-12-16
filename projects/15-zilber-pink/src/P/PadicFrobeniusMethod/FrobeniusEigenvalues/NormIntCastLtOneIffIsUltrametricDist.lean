import P.PadicFrobeniusMethod.FrobeniusEigenvalues.IsNilpotentMinpoly

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix Dt
open SubgroupZModCondition (subringInProof Eqv isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
variable {p n : ℕ}
abbrev primesSubringMonomial (p : ℕ) := {q : Nat.Primes // q.1 ≠ p}
def subringMonomial (p : ℕ) : ℚ →+* expAevalIdentity p := Pi.ringHom fun _ => Rat.castHom _
theorem matrixEqSubringMonomial (α : FlipCondition n ℚ) : matrixInProof_10 p α = (subringMonomial p).mapMatrix α := rfl
theorem matrixIdentity_17 (α β : FlipCondition n ℚ) : matrixInProof_10 p (α * β) = matrixInProof_10 p α * matrixInProof_10 p β := map_mul (subringMonomial p).mapMatrix α β
theorem matrixIdentity_22 : matrixInProof_10 p (1 : FlipCondition n ℚ) = 1 := map_one (subringMonomial p).mapMatrix
theorem matrixIdentity_103 (α : FlipCondition n ℚ) (k : ℕ) : matrixInProof_10 p (α ^ k) = matrixInProof_10 p α ^ k := map_pow (subringMonomial p).mapMatrix α k
theorem matrixIdentity_198 (α β : FlipCondition n ℚ) : matrixInProof_10 p (α - β) = matrixInProof_10 p α - matrixInProof_10 p β := map_sub (subringMonomial p).mapMatrix α β
theorem matrixIdentity_136 (α : FlipCondition n ℚ) (x : MatrixMvPolynomialCondition n ℚ) : matrixInProof_10 p α *ᵥ isAdicCompleteIdeal_2 p x = isAdicCompleteIdeal_2 p (α *ᵥ x) :=
  funext fun i => (RingHom.map_mulVec (subringMonomial p) α x i).symm
theorem mvPolynomialEqMul (p : ℕ) : Nonempty (primesSubringMonomial p) := by
  obtain ⟨q, h, hq⟩ := Nat.exists_infinite_primes (p + 1)
  exact ⟨⟨⟨q, hq⟩, fun e => by simp only at e; omega⟩⟩
theorem injectiveSubringMonomial : Function.Injective (subringMonomial p) := fun _ _ h => (mvPolynomialEqMul p).elim fun q => Rat.cast_injective (congrFun h q)
theorem matrixIdentity_52 : Function.Injective (matrixInProof_10 p : FlipCondition n ℚ → _) := Matrix.map_injective injectiveSubringMonomial
theorem injectiveInProof_64 : Function.Injective (isAdicCompleteIdeal_2 p : MatrixMvPolynomialCondition n ℚ → _) := fun _ _ h => funext fun i => injectiveSubringMonomial (congrFun h i)
theorem mulIdentity_7 (A B : FlipCondition n ℤ) : isAlgebraicIff (A * B) = isAlgebraicIff A * isAlgebraicIff B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem powIdentity_76 (A : FlipCondition n ℤ) (k : ℕ) : isAlgebraicIff (A ^ k) = isAlgebraicIff A ^ k := map_pow (Int.castRingHom ℚ).mapMatrix A k
def PosLinMonLinData (q : primesSubringMonomial p) (r : ℝ) (a : FlipCondition n (expAevalIdentity p)) : Prop := ∀ i j, ‖a i j q‖ ≤ r
variable {q : primesSubringMonomial p} {r s : ℝ} {a b a' b' : FlipCondition n (expAevalIdentity p)} {M : ℕ}
theorem PosLinMonLinData.mul (h : PosLinMonLinData q r a) (h' : PosLinMonLinData q s b) (hr : 0 ≤ r) (hs : 0 ≤ s) : PosLinMonLinData q (r * s) (a * b) := fun i j => by
  rw [Matrix.mul_apply, Finset.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs) fun k _ =>
    (norm_mul _ _).trans_le (mul_le_mul (h i k) (h' k j) (norm_nonneg _) hr)
theorem PosLinMonLinData.add (h : PosLinMonLinData q r a) (h' : PosLinMonLinData q r b) : PosLinMonLinData q r (a + b) := fun i j =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (h' i j))
theorem PosLinMonLinData.existsCharZeroIsAlgClosed (h : PosLinMonLinData q r a) : PosLinMonLinData q r (-a) := fun i j => (norm_neg _).trans_le (h i j)
theorem PosLinMonLinData.mono (h : PosLinMonLinData q r a) (e : r ≤ s) : PosLinMonLinData q s a := fun i j => (h i j).trans e
theorem PosLinMonLinData.symm (h : PosLinMonLinData q r (a - b)) : PosLinMonLinData q r (b - a) := neg_sub a b ▸ h.existsCharZeroIsAlgClosed
theorem PosLinMonLinData.trans (h : PosLinMonLinData q r (a - b)) (h' : PosLinMonLinData q r (b - b')) : PosLinMonLinData q r (a - b') := sub_add_sub_cancel a b b' ▸ h.add h'
theorem matrixInProof_126 (A : FlipCondition n ℤ) : PosLinMonLinData q 1 (matrixInProof_10 p (isAlgebraicIff A)) := fun i j =>
  (congrArg norm (Rat.cast_intCast (A i j))).trans_le (IsUltrametricDist.norm_intCast_le_one _ _)
theorem outEqF : PosLinMonLinData q 1 (1 : FlipCondition n (expAevalIdentity p)) := by
  have := matrixInProof_126 (q := q) (1 : FlipCondition n ℤ)
  rwa [isAlgebraicIff, Matrix.map_one _ Int.cast_zero Int.cast_one, matrixIdentity_22] at this
theorem PosLinMonLinData.valuationIdentity_13 (h : PosLinMonLinData q 1 a) (h' : PosLinMonLinData q 1 b) : PosLinMonLinData q 1 (a * b) := one_mul (1 : ℝ) ▸ h.mul h' one_pos.le one_pos.le
theorem PosLinMonLinData.pow (h : PosLinMonLinData q 1 a) (k : ℕ) : PosLinMonLinData q 1 (a ^ k) := by
  induction k with
  | zero => exact pow_zero a ▸ outEqF
  | succ k ih => exact pow_succ a k ▸ ih.valuationIdentity_13 h
theorem PosLinMonLinData.coeffMemW (h : PosLinMonLinData q r (a - a')) (h' : PosLinMonLinData q r (b - b')) (hr : 0 ≤ r) (ha : PosLinMonLinData q 1 a) (hb : PosLinMonLinData q 1 b') :
    PosLinMonLinData q r (a * b - a' * b') := by
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by noncomm_ring]
  exact (one_mul r ▸ ha.mul h' one_pos.le hr).add (mul_one r ▸ h.mul hb hr one_pos.le)
theorem haPowZero (hr : 0 ≤ r) : PosLinMonLinData q r (a - a) := fun i j => by simpa using hr
theorem PosLinMonLinData.computableGtPow (h : PosLinMonLinData q r (a - a')) (hr : 0 ≤ r) (ha : PosLinMonLinData q 1 a) (ha' : PosLinMonLinData q 1 a') (k : ℕ) : PosLinMonLinData q r (a ^ k - a' ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact haPowZero hr
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.coeffMemW h hr (ha.pow k) ha'
theorem normIff_2 : SubfieldCoprimeCondition M a b ↔ ∀ q : primesSubringMonomial p, PosLinMonLinData q ‖(M : ℚ_[q.1.1])‖ (a - b) := ⟨fun h q i j => h i j q, fun h i j q => h q i j⟩
theorem normLeHouse (q : primesSubringMonomial p) (M : ℕ) : ‖(M : ℚ_[q.1.1])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ M
theorem oneDivisibility (q : primesSubringMonomial p) {M' : ℕ} (h : M ∣ M') : ‖(M' : ℚ_[q.1.1])‖ ≤ ‖(M : ℚ_[q.1.1])‖ := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (normLeHouse q k)
theorem PosLinMonLinData.subAddCancelMono (h : PosLinMonLinData q r (a - b)) (hr : r ≤ 1) (hb : PosLinMonLinData q 1 b) : PosLinMonLinData q 1 a := sub_add_cancel a b ▸ (h.mono hr).add hb
theorem subfieldInProof_3.int {u : ℕ → FlipCondition n ℤ} (h : subfieldInProof_3 u a) : PosLinMonLinData q 1 a :=
  (normIff_2.1 (h 1 one_pos (Nat.coprime_one_left p)) q).symm.subAddCancelMono (normLeHouse q 1) (matrixInProof_126 _)
theorem denDivisibility {x : ℚ} (h : ‖(x : ℚ_[q.1.1])‖ ≤ 1) : ¬ q.1.1 ∣ x.den := fun e => by
  have h1 : ‖((x.num : ℤ) : ℚ_[q.1.1])‖ < 1 := by
    rw [← Rat.cast_intCast, ← Rat.mul_den_eq_num, Rat.cast_mul, norm_mul, Rat.cast_natCast]
    refine (mul_le_of_le_one_left (norm_nonneg _) h).trans_lt ?_
    exact_mod_cast (Padic.norm_intCast_lt_one_iff (k := (x.den : ℤ))).2 (Int.natCast_dvd_natCast.2 e)
  exact q.1.2.one_lt.ne' (Nat.eq_one_of_dvd_coprimes x.reduced
    (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 h1)) e)
theorem finitePlaceEqAlgebraMap (S : Set (primesSubringMonomial p)) (hM : 0 < M) {α : FlipCondition n ℚ} (h : ∀ q ∈ S, PosLinMonLinData q ‖(M : ℚ_[q.1.1])‖ (matrixInProof_10 p α)) :
    ∃ (d : ℕ) (A : FlipCondition n ℤ), 0 < d ∧ (∀ q ∈ S, ¬ q.1.1 ∣ d) ∧ (d : ℚ) • α = (M : ℚ) • isAlgebraicIff A := by
  have h0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have h1 : ∀ i : Fin n × Fin n, ∃ k, ∏ j : Fin n × Fin n, (α j.1 j.2 / M).den = (α i.1 i.2 / M).den * k := fun i =>
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose k hk using h1
  refine ⟨_, .of fun i j => (α i j / M).num * k (i, j), Finset.prod_pos fun (j : Fin n × Fin n) (_ : j ∈ Finset.univ) => (α j.1 j.2 / M).den_pos, fun q hq e => ?_,
    Matrix.ext fun i j => ?_⟩
  · obtain ⟨j, -, e⟩ := (Prime.dvd_finset_prod_iff q.1.2.prime _).1 e
    refine denDivisibility ?_ e
    rw [Rat.cast_div, norm_div, Rat.cast_natCast]
    exact div_le_one_of_le₀ (h q hq j.1 j.2) (norm_nonneg _)
  · rw [hk (i, j)]
    simp only [isAlgebraicIff, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, of_apply, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
      ← Rat.mul_den_eq_num]
    field_simp
theorem eqvInProof_5 {α β : FlipCondition n ℚ} (hM : 0 < M) (h : SubfieldCoprimeCondition M (matrixInProof_10 p α) (matrixInProof_10 p β)) : Eqv p M α β := by
  obtain ⟨d, A, h0, h1, h2⟩ := finitePlaceEqAlgebraMap Set.univ hM (α := α - β) fun q _ => matrixIdentity_198 α β ▸ normIff_2.1 h q
  refine ⟨d.primeFactorsList.length, A, ?_⟩
  rw [← Nat.cast_pow, ← Nat.eq_prime_pow_of_unique_prime_dvd h0.ne' fun {l} hl e => by_contra fun e' =>
    h1 ⟨⟨l, hl⟩, e'⟩ trivial e, h2]
theorem valuationIdentity_7 (hp : p.Prime) (q : primesSubringMonomial p) : ‖(p : ℚ_[q.1.1])‖ = 1 := (normLeHouse q p).antisymm (not_lt.1 fun h => q.2
  ((Nat.prime_dvd_prime_iff_eq q.1.2 hp).1 (Int.natCast_dvd_natCast.1 (Padic.norm_intCast_lt_one_iff.1 (by exact_mod_cast h)))))
theorem matrixInProof_124 (hp : p.Prime) {α β : FlipCondition n ℚ} (h : Eqv p M α β) : SubfieldCoprimeCondition M (matrixInProof_10 p α) (matrixInProof_10 p β) := fun i j q => by
  obtain ⟨k, A, e⟩ := h
  have := congrArg (fun x : ℚ => ‖(x : ℚ_[q.1.1])‖) (congrFun (congrFun e i) j)
  simp only [isAlgebraicIff, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, norm_mul, norm_pow, valuationIdentity_7 hp q,
    one_pow, one_mul, Rat.cast_intCast] at this
  rw [← matrixIdentity_198]
  exact this.trans_le (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _))
theorem expSym_12 {A B : FlipCondition n ℤ} (hM : 0 < M) (hc : M.Coprime p) (h : SubfieldCoprimeCondition M (matrixInProof_10 p (isAlgebraicIff A)) (matrixInProof_10 p (isAlgebraicIff B))) : expSym M A B := fun i j => by
  obtain ⟨k, Z, e⟩ := eqvInProof_5 hM h
  have := congrFun (congrFun e i) j
  simp only [isAlgebraicIff, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.sub_apply] at this
  refine (Nat.isCoprime_iff_coprime.2 (hc.pow_right k)).dvd_of_dvd_mul_left ⟨Z i j, ?_⟩
  rw [Matrix.sub_apply]
  exact_mod_cast this
theorem aEqB_6 (hp : p.Prime) (h3 : 3 < p) (h : ∀ M, subringInProof p M → SubfieldCoprimeCondition M a b) : a = b := by
  refine sub_eq_zero.1 (Matrix.ext fun i j => funext fun q => norm_le_zero_iff.1 ?_)
  refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := q.1.1))) fun k => ?_
  refine (h (3 * q.1.1 ^ k) ⟨Nat.mul_pos three_pos (pow_pos q.1.2.pos k), dvd_mul_right _ _,
    Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three hp).2 h3.ne) (((Nat.coprime_primes q.1.2 hp).2 q.2).pow_left k)⟩
    i j q).trans ((oneDivisibility q (dvd_mul_left _ 3)).trans_eq ?_)
  rw [Nat.cast_pow, norm_pow]

end PureShimura.PadicFrobenius
