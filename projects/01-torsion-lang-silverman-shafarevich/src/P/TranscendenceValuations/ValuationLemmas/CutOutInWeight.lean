import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit.ValuationLemmas
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n : ℕ}

def idealMvPolynomial (z : Fin n → K) : Ideal (MvPolynomial (Fin n) K) := RingHom.ker (eval z)
def matrixZMod (z : Fin n → K) : MvPolynomial (Fin n) K →ₐ[K] Polynomial (MvPolynomial (Fin n) K) :=
  aeval fun i => Polynomial.C (C (z i)) + Polynomial.C (X i - C (z i)) * Polynomial.X
def ddImpl (u : Fin n → K) : MvPolynomial (Fin n) K →ₐ[K] Polynomial (MvPolynomial (Fin n) K) :=
  aeval fun i => Polynomial.C (X i) + Polynomial.C (C (u i)) * Polynomial.X
def box (n : ℕ) (K : Type) [Field K] (H : ℕ) : Submodule K (MvPolynomial (Fin n) K) := restrictDegree (Fin n) K H
def CutOutInWeightImpl (Z : Set (Fin n → K)) (δ : ℕ) : Prop :=
  {w : Fin n → K | ∀ f : MvPolynomial (Fin n) K, f.totalDegree ≤ δ → (∀ z ∈ Z, eval z f = 0) → eval w f = 0}.Finite

variable {z : Fin n → K} {P Q : MvPolynomial (Fin n) K}

theorem matrixZModEqP (z : Fin n → K) (P : MvPolynomial (Fin n) K) : (matrixZMod z P).eval 1 = P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [matrixZMod, Polynomial.algebraMap_apply, algebraMap_eq]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp => rw [map_mul, Polynomial.eval_mul, hp]; simp [matrixZMod]
theorem matrixZModEqEval_3 (z : Fin n → K) (P : MvPolynomial (Fin n) K) : (matrixZMod z P).coeff 0 = C (eval z P) := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  induction P using MvPolynomial.induction_on with
  | C a => simp [matrixZMod]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [matrixZMod] at hp
    simp only [map_mul, Polynomial.eval_mul, matrixZMod, aeval_X, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero, hp, eval_X]
theorem matrixZModEqP_2 (z : Fin n → K) (P : MvPolynomial (Fin n) K) :
    (matrixZMod z P).eval 1 = P := by
  have h : ((Polynomial.aeval (1 : MvPolynomial (Fin n) K)).restrictScalars K).comp (matrixZMod z) =
      AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [matrixZMod]
  have h' := congrArg (fun f => f P) h
  simpa [Polynomial.coe_aeval_eq_eval] using h'

theorem matrixZModEqEval_4 (z : Fin n → K) (P : MvPolynomial (Fin n) K) :
    (matrixZMod z P).coeff 0 = C (eval z P) := by
  have h : ((Polynomial.aeval (0 : MvPolynomial (Fin n) K)).restrictScalars K).comp (matrixZMod z) =
      (Algebra.ofId K (MvPolynomial (Fin n) K)).comp (aeval z) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [matrixZMod]
  have h' := congrArg (fun f => f P) h
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simpa [Polynomial.coe_aeval_eq_eval, MvPolynomial.coe_aeval_eq_eval] using h'

theorem matrixZModMemReesAlgebra (z : Fin n → K) (P : MvPolynomial (Fin n) K) :
    matrixZMod z P ∈ reesAlgebra (idealMvPolynomial z) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : matrixZMod z (C a) = algebraMap (MvPolynomial (Fin n) K) _ (C a) := by
      simp [matrixZMod]
    rw [h]
    exact Subalgebra.algebraMap_mem _ _
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    have hx : X i - C (z i) ∈ idealMvPolynomial z := by simp [idealMvPolynomial, RingHom.mem_ker]
    have h : matrixZMod z (X i) = algebraMap (MvPolynomial (Fin n) K) _ (C (z i)) +
        Polynomial.monomial 1 (X i - C (z i)) := by
      rw [matrixZMod, aeval_X, Polynomial.C_mul_X_eq_monomial]
      rfl
    rw [h]
    exact add_mem (Subalgebra.algebraMap_mem _ _)
      (reesAlgebra.monomial_mem.mpr (by simpa using hx))

theorem orderIffIdeal (M : ℕ) : P ∈ idealMvPolynomial z ^ M ↔ Polynomial.X ^ M ∣ matrixZMod z P := by
  constructor
  · intro h
    have hle : idealMvPolynomial z ≤ Ideal.comap (matrixZMod z) (Ideal.span {Polynomial.X}) := by
      intro p hp
      rw [Ideal.mem_comap, Ideal.mem_span_singleton, Polynomial.X_dvd_iff,
        matrixZModEqEval_4]
      have hp' : eval z p = 0 := hp
      simp [hp']
    have h2 : Ideal.map (matrixZMod z) (idealMvPolynomial z ^ M) ≤ Ideal.span {Polynomial.X ^ M} := by
      rw [Ideal.map_pow, ← Ideal.span_singleton_pow]
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hle) M
    exact Ideal.mem_span_singleton.mp (h2 (Ideal.mem_map_of_mem _ h))
  · intro h
    rw [Polynomial.X_pow_dvd_iff] at h
    have hr := matrixZModMemReesAlgebra z P
    rw [← matrixZModEqP_2 z P, Polynomial.eval_eq_sum_range]
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [one_pow, mul_one]
    by_cases hj : j < M
    · rw [h j hj]
      exact zero_mem _
    · exact Ideal.pow_le_pow_right (not_lt.mp hj) (hr j)
theorem qMemPow_3 (h : eval z P ≠ 0) {M : ℕ} (h' : P * Q ∈ idealMvPolynomial z ^ M) : Q ∈ idealMvPolynomial z ^ M := by
  rw [orderIffIdeal] at h' ⊢
  rw [map_mul] at h'
  refine Polynomial.prime_X.pow_dvd_of_dvd_mul_left M ?_ h'
  rw [Polynomial.X_dvd_iff, matrixZModEqEval_3]
  exact fun h0 => h (by simpa using h0)
theorem coeffEqP_5 (u : Fin n → K) (P : MvPolynomial (Fin n) K) :
    (ddImpl u P).coeff 0 = P := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  induction P using MvPolynomial.induction_on with
  | C a => simp [ddImpl, MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp => rw [map_mul, Polynomial.eval_mul, hp]; simp [ddImpl]

theorem coeffMemPow_6 (u : Fin n → K) (M : ℕ) :
    ∀ P ∈ idealMvPolynomial z ^ M, ∀ j : ℕ, (ddImpl u P).coeff j ∈ idealMvPolynomial z ^ (M - j) := by
  induction M with
  | zero => intro P _ j; simp
  | succ M ih =>
    intro P hP
    rw [pow_succ'] at hP
    refine Submodule.mul_induction_on hP ?_ ?_
    · intro p hp q hq j
      rw [map_mul, Polynomial.coeff_mul]
      refine Ideal.sum_mem _ fun x hx => ?_
      have hxj : x.1 + x.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      by_cases h0 : x.1 = 0
      · have h2 : x.2 = j := by omega
        rw [h0, coeffEqP_5,         h2]
        have hm : p * (ddImpl u q).coeff j ∈ idealMvPolynomial z ^ (M - j + 1) := by
          rw [pow_succ']; exact Ideal.mul_mem_mul hp (ih q hq j)
        exact Ideal.pow_le_pow_right (by omega) hm
      · exact Ideal.pow_le_pow_right (by omega) (Ideal.mul_mem_left _ _ (ih q hq x.2))
    · intro x y hx hy j
      rw [map_add, Polynomial.coeff_add]
      exact Ideal.add_mem _ (hx j) (hy j)

theorem coeffMemPow_7 {M : ℕ} (h : P ∈ idealMvPolynomial z ^ M) (u : Fin n → K) (j : ℕ) : (ddImpl u P).coeff j ∈ idealMvPolynomial z ^ (M - j) :=
  coeffMemPow_6 u M P h j
theorem coeffLeAdd_9 {p q : Polynomial (MvPolynomial (Fin n) K)} {a b : ℕ}
    (hp : ∀ j, (p.coeff j).totalDegree ≤ a) (hq : ∀ j, (q.coeff j).totalDegree ≤ b) (j : ℕ) :
    ((p * q).coeff j).totalDegree ≤ a + b := by
  rw [Polynomial.coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (totalDegree_mul _ _).trans (add_le_add (hp _) (hq _))

theorem polynomialNonpos (j : ℕ) :
    ((1 : Polynomial (MvPolynomial (Fin n) K)).coeff j).totalDegree ≤ 0 := by
  rw [Polynomial.coeff_one]
  split_ifs <;> simp

theorem coeffLeMul_11 {p : Polynomial (MvPolynomial (Fin n) K)} {a : ℕ}
    (hp : ∀ j, (p.coeff j).totalDegree ≤ a) (m j : ℕ) :
    ((p ^ m).coeff j).totalDegree ≤ m * a := by
  induction m generalizing j with
  | zero => simpa using polynomialNonpos j
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact coeffLeAdd_9 ih hp j

theorem coeffLeSum_4 (f : Fin n → Polynomial (MvPolynomial (Fin n) K)) (a : Fin n → ℕ)
    (hf : ∀ i j, ((f i).coeff j).totalDegree ≤ a i) (s : Finset (Fin n)) (j : ℕ) :
    ((∏ i ∈ s, f i).coeff j).totalDegree ≤ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simpa using polynomialNonpos j
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact coeffLeAdd_9 (hf i) ih j

theorem polynomialLeOne_8 (u : Fin n → K) (i : Fin n) (j : ℕ) :
    ((Polynomial.C (X i) + Polynomial.C (C (u i)) * Polynomial.X :
      Polynomial (MvPolynomial (Fin n) K)).coeff j).totalDegree ≤ 1 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
  split_ifs <;> simp_all [totalDegree_X]

theorem coeffLeTotalDegree_2 (u : Fin n → K) (P : MvPolynomial (Fin n) K) (j : ℕ) :
    ((ddImpl u P).coeff j).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [ddImpl, aeval_monomial, Finsupp.prod]
  refine (coeffLeAdd_9 (a := 0) (b := ∑ i ∈ s.support, s i * 1) ?_ ?_ j).trans ?_
  · intro k
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C]
    split_ifs <;> simp [MvPolynomial.algebraMap_eq]
  · exact coeffLeSum_4 _ (fun i => s i * 1) (fun i k => coeffLeMul_11 (polynomialLeOne_8 u i) (s i) k) _
  · simpa [Finsupp.sum] using le_totalDegree hs
theorem matrixZModEqEval_5 (z w : Fin n → K) (P : MvPolynomial (Fin n) K) :
    (matrixZMod z P).map (eval w) = (ddImpl (w - z) P).map (eval z) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [matrixZMod, ddImpl, Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, hp]
    congr 1
    simp [matrixZMod, ddImpl]
theorem evalNeZero_72 [Infinite K] {M : ℕ} (h : P ∉ idealMvPolynomial z ^ M) : ∃ u j, j < M ∧ eval z ((ddImpl u P).coeff j) ≠ 0 := by
  rw [orderIffIdeal, Polynomial.X_pow_dvd_iff] at h
  push Not at h
  obtain ⟨j, hj, hc⟩ := h
  have hex : ∃ w, eval w ((matrixZMod z P).coeff j) ≠ 0 := by
    by_contra hw
    push Not at hw
    exact hc (MvPolynomial.funext fun w => by simpa using hw w)
  obtain ⟨w, hw⟩ := hex
  refine ⟨w - z, j, hj, ?_⟩
  rw [← Polynomial.coeff_map, ← matrixZModEqEval_5, Polynomial.coeff_map]
  exact hw
theorem finiteDimensionalBox (H : ℕ) : FiniteDimensional K (box n K H) :=
  inferInstanceAs (Module.Finite K (restrictDegree (Fin n) K H))
def toFunLtSuccOfLe (n H : ℕ) : {f : Fin n →₀ ℕ | ∀ i, f i ≤ H} ≃ (Fin n → Fin (H + 1)) where
  toFun f i := ⟨f.1 i, Nat.lt_succ_of_le (f.2 i)⟩
  invFun g :=
    ⟨Finsupp.equivFunOnFinite.symm (fun i => (g i : ℕ)), fun i => Nat.le_of_lt_succ (g i).2⟩
  left_inv _ := Subtype.ext (Finsupp.ext fun _ => rfl)
  right_inv _ := funext fun _ => Fin.ext rfl

theorem finrankEqPow_3 (H : ℕ) : Module.finrank K (box n K H) = (H + 1) ^ n := by
  rw [box, restrictDegree, Module.finrank_eq_nat_card_basis (basisRestrictSupport K _),
    Nat.card_congr (toFunLtSuccOfLe n H)]
  simp [Nat.card_eq_fintype_card]
theorem mulMemBox_2 {H H' : ℕ} (h : P ∈ box n K H) (h' : Q ∈ box n K H') : P * Q ∈ box n K (H + H') := by
  classical
  simp only [box, mem_restrictDegree] at h h' ⊢
  intro s hs i
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul P Q hs)
  rw [Finsupp.add_apply]
  exact Nat.add_le_add (h a ha i) (h' b hb i)
theorem piFinsetGtIcc {H : ℕ} (h : P.totalDegree ≤ H) : P ∈ box n K H := by
  rw [box, mem_restrictDegree]
  intro s hs i
  refine le_trans ?_ (le_trans (le_totalDegree hs) h)
  by_cases hi : i ∈ s.support
  · exact Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.mp hi]
theorem boxInclusion {H H' : ℕ} (h : H ≤ H') : box n K H ≤ box n K H' := by
  intro p hp
  simp only [box, mem_restrictDegree] at hp ⊢
  intro s hs i
  exact (hp s hs i).trans h

theorem powMembership_68 (Z : Finset (Fin n → K)) (N : ℕ) (z : Fin n → K) :
    ∃ ε : MvPolynomial (Fin n) K, ε - 1 ∈ idealMvPolynomial z ^ N ∧ ∀ z' ∈ Z, z' ≠ z → ε ∈ idealMvPolynomial z' ^ N := by
  classical
  have hlinImpl : ∀ z' : Fin n → K, z' ≠ z →
      ∃ L : MvPolynomial (Fin n) K, eval z L = 1 ∧ eval z' L = 0 := by
    intro z' hNeInProof
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hNeInProof
    refine ⟨C ((z i - z' i)⁻¹) * (X i - C (z' i)), ?_, ?_⟩
    · simp [inv_mul_cancel₀ (sub_ne_zero.2 (Ne.symm hi))]
    · simp
  choose! L hL1Impl hL0Impl using hlinImpl
  set e : MvPolynomial (Fin n) K := (∏ z' ∈ Z.erase z, L z') ^ N with he
  have he1 : eval z e = 1 := by
    rw [he, map_pow, map_prod,
      Finset.prod_eq_one (fun z' hz' => hL1Impl z' (Finset.ne_of_mem_erase hz')), one_pow]
  have he0 : ∀ z' ∈ Z, z' ≠ z → e ∈ idealMvPolynomial z' ^ N := by
    intro z' hz' hNeInProof
    apply Ideal.pow_mem_pow
    rw [idealMvPolynomial, RingHom.mem_ker, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hNeInProof, hz'⟩) (hL0Impl z' hNeInProof)
  refine ⟨1 - (1 - e) ^ N, ?_, ?_⟩
  · have h1 : (1 - e) ∈ idealMvPolynomial z := by
      rw [idealMvPolynomial, RingHom.mem_ker]
      simp [he1]
    have h2 := Ideal.pow_mem_pow h1 N
    have h3 : 1 - (1 - e) ^ N - 1 = -((1 - e) ^ N) := by ring
    rw [h3]
    exact neg_mem h2
  · intro z' hz' hNeInProof
    have h3 : 1 - (1 - e) ^ N = e * ∑ i ∈ Finset.range N, (1 - e) ^ i := by
      rw [← mul_neg_geom_sum (1 - e) N]
      ring
    rw [h3]
    exact Ideal.mul_mem_right _ _ (he0 z' hz' hNeInProof)

theorem cEqZero_23 (z : Fin n → K) (N : ℕ) {ι : Type} [Fintype ι]
    (d : ι → (Fin n →₀ ℕ)) (hd : Function.Injective d) (hdegImpl : ∀ a, (d a).degree < N)
    (c : ι → K)
    (h : ∑ a, c a • aeval (fun i => X i - C (z i)) (monomial (d a) (1 : K)) ∈ idealMvPolynomial z ^ N) :
    c = 0 := by
  classical
  set T : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
    aeval fun i => X i + C (z i) with hT
  have logHeightLeFinrank : ∀ Q, eval 0 (T Q) = eval z Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [hT]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp]
      simp [hT]
  have h1 : Ideal.map T (idealMvPolynomial z) ≤ idealOfVars (Fin n) K := by
    rw [Ideal.map_le_iff_le_comap]
    intro P hP
    rw [Ideal.mem_comap, ← pow_one (idealOfVars (Fin n) K), mem_pow_idealOfVars_iff']
    intro x hx
    have hx0 : x = 0 := by
      rwa [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hx
    subst hx0
    have hP' : eval z P = 0 := RingHom.mem_ker.1 hP
    rw [← logHeightLeFinrank, MvPolynomial.eval_zero] at hP'
    simpa [MvPolynomial.constantCoeff_eq] using hP'
  have hTS : ∀ Q, T (aeval (fun i => X i - C (z i)) Q) = Q := by
    intro Q
    rw [← AlgHom.comp_apply]
    have hc : T.comp (aeval fun i => X i - C (z i)) = AlgHom.id K _ := by
      ext i
      simp [hT]
    rw [hc, AlgHom.id_apply]
  have hmem := Ideal.mem_map_of_mem T h
  rw [Ideal.map_pow] at hmem
  have hmem2Impl := Ideal.pow_right_mono h1 N hmem
  rw [mem_pow_idealOfVars_iff'] at hmem2Impl
  funext b
  have hb := hmem2Impl (d b) (hdegImpl b)
  rw [map_sum] at hb
  simp only [map_smul, hTS] at hb
  simpa [coeff_sum, coeff_monomial, hd.eq_iff] using hb

theorem zModEqComb (hn : 0 < n) (Z : Finset (Fin n → K)) (x : ℕ) : ∃ f : Z × (Fin n → Fin x) → MvPolynomial (Fin n) K,
    ∀ c : Z × (Fin n → Fin x) → K, (∀ z ∈ Z, ∑ a, c a • f a ∈ idealMvPolynomial z ^ (n * x)) → c = 0 := by
  classical
  choose ε hSubMemPow hε2 using fun z => powMembership_68 Z (n * x) z
  let d : (Fin n → Fin x) → (Fin n →₀ ℕ) :=
    fun α => Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)
  have hd : Function.Injective d := by
    intro α β h
    funext i
    have hi := congrArg (fun f : Fin n →₀ ℕ => f i) h
    exact Fin.ext (by simpa [d] using hi)
  have hdegImpl : ∀ α, (d α).degree < n * x := by
    intro α
    rw [Finsupp.degree_eq_sum]
    calc ∑ i, d α i < ∑ _i : Fin n, x :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
            (fun i _ => by simp [d])
      _ = n * x := by simp
  let A : (Fin n → K) → (Fin n → Fin x) → MvPolynomial (Fin n) K :=
    fun z α => aeval (fun i => X i - C (z i)) (monomial (d α) (1 : K))
  refine ⟨fun a => ε a.1 * A a.1 a.2, ?_⟩
  intro c hc
  funext a
  obtain ⟨⟨z, hz⟩, α⟩ := a
  have hS : ∑ β, c (⟨z, hz⟩, β) • A z β ∈ idealMvPolynomial z ^ (n * x) := by
    have hsum := hc z hz
    beta_reduce at hsum
    have hdiff : ∑ a : Z × (Fin n → Fin x), (c a • (ε a.1 * A a.1 a.2) -
        if a.1 = ⟨z, hz⟩ then c a • A a.1 a.2 else 0) ∈ idealMvPolynomial z ^ (n * x) := by
      refine Ideal.sum_mem _ fun a _ => ?_
      split_ifs with ha
      · have he : c a • (ε a.1 * A a.1 a.2) - c a • A a.1 a.2 =
            C (c a) * ((ε a.1 - 1) * A a.1 a.2) := by
          rw [sub_mul, one_mul, ← smul_sub, smul_eq_C_mul]
        rw [he]
        apply Ideal.mul_mem_left
        apply Ideal.mul_mem_right
        rw [ha]
        exact hSubMemPow z
      · rw [sub_zero, smul_eq_C_mul]
        apply Ideal.mul_mem_left
        apply Ideal.mul_mem_right
        exact hε2 a.1 z hz (fun e => ha (Subtype.ext e.symm))
    have heq : ∑ a : Z × (Fin n → Fin x), (if a.1 = ⟨z, hz⟩ then c a • A a.1 a.2 else 0) =
        ∑ β, c (⟨z, hz⟩, β) • A z β := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨z, hz⟩ : Z)]
      · simp
      · intro w _ hw
        simp [hw]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [← heq]
    have hsub := Ideal.sub_mem _ hsum hdiff
    rwa [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun a _ => sub_sub_cancel _ _)] at hsub
  have hloc := cEqZero_23 z (n * x) d hd hdegImpl (fun β => c (⟨z, hz⟩, β)) hS
  exact congrFun hloc α

theorem boxIffDegreeOf (p : MvPolynomial (Fin n) K) (H : ℕ) :
    p ∈ box n K H ↔ ∀ i, p.degreeOf i ≤ H := by
  simp only [box, mem_restrictDegree, degreeOf_le_iff]
  exact ⟨fun h i s hs => h s hs i, fun h s hs i => h i s hs⟩

theorem pMemBox {p : MvPolynomial (Fin n) K} {H : ℕ} (h : p.totalDegree ≤ H) :
    p ∈ box n K H :=
  (boxIffDegreeOf p H).mpr fun i => (degreeOf_le_totalDegree p i).trans h

theorem pMemBox_2 {p : MvPolynomial (Fin n) K} {H H' : ℕ} (hp : p ∈ box n K H) (h : H ≤ H') :
    p ∈ box n K H' :=
  (boxIffDegreeOf p H').mpr fun i => ((boxIffDegreeOf p H).mp hp i).trans h

theorem reduceIdentity {p q : MvPolynomial (Fin n) K} {H H' : ℕ} (hp : p ∈ box n K H)
    (hq : q ∈ box n K H') : p * q ∈ box n K (H + H') :=
  (boxIffDegreeOf _ _).mpr fun i => (degreeOf_mul_le i p q).trans
    (add_le_add ((boxIffDegreeOf p H).mp hp i) ((boxIffDegreeOf q H').mp hq i))

theorem boxMembership_5 [IsAlgClosed K] (a : Ideal (MvPolynomial (Fin n) K))
    (ha : (zeroLocus K a).Finite) : ∃ c, ∀ P, ∃ Q ∈ box n K c, P - Q ∈ a := by
  classical
  have hX : ∀ i, IsIntegral K (Ideal.Quotient.mkₐ K a (X i)) := by
    intro i
    let g : MvPolynomial (Fin n) K := ∏ w ∈ ha.toFinset, (X i - C (w i))
    have hg : g ∈ a.radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
      intro x hx
      simp only [g, map_prod, map_sub, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
      exact Finset.prod_eq_zero ((Set.Finite.mem_toFinset ha).mpr hx) (sub_self _)
    obtain ⟨e, he⟩ := hg
    let p : Polynomial K := (∏ w ∈ ha.toFinset, (Polynomial.X - Polynomial.C (w i))) ^ e
    refine ⟨p, (Polynomial.monic_prod_of_monic _ _ fun w _ => Polynomial.monic_X_sub_C _).pow e, ?_⟩
    rw [← Polynomial.aeval_def, Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    convert he using 1
    simp only [p, g, map_pow, map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      MvPolynomial.algebraMap_eq]
  have hint : ∀ q : MvPolynomial (Fin n) K, IsIntegral K (Ideal.Quotient.mkₐ K a q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      rw [show (C c : MvPolynomial (Fin n) K) = algebraMap K _ c by rw [MvPolynomial.algebraMap_eq],
        AlgHom.commutes]
      exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp => rw [map_mul]; exact hp.mul (hX i)
  have : Algebra.IsIntegral K (MvPolynomial (Fin n) K ⧸ a) :=
    ⟨fun x => by
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mkₐ_surjective K a x
      exact hint q⟩
  have : Algebra.FiniteType K (MvPolynomial (Fin n) K ⧸ a) :=
    Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective K a)
  have : Module.Finite K (MvPolynomial (Fin n) K ⧸ a) := Algebra.IsIntegral.finite
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K) (M := MvPolynomial (Fin n) K ⧸ a)
  choose L hL using fun x : MvPolynomial (Fin n) K ⧸ a => Ideal.Quotient.mk_surjective x
  refine ⟨s.sup fun x => (L x).totalDegree, fun P => ?_⟩
  have hP : Ideal.Quotient.mk a P ∈ Submodule.span K (s : Set (MvPolynomial (Fin n) K ⧸ a)) :=
    hs ▸ Submodule.mem_top
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hP
  refine ⟨∑ x ∈ s, f x • L x, Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _
    (pMemBox (Finset.le_sup (f := fun x => (L x).totalDegree) hx)), ?_⟩
  rw [← Ideal.Quotient.eq, ← hf, ← Ideal.Quotient.mkₐ_eq_mk K, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, Ideal.Quotient.mkₐ_eq_mk, hL]

theorem reduce [IsAlgClosed K] {Z : Set (Fin n → K)} {δ : ℕ} (h : CutOutInWeightImpl Z δ) : ∃ c, ∀ (M : ℕ) (P : MvPolynomial (Fin n) K),
    ∃ Q ∈ box n K (δ * M + c), ∀ z ∈ Z, P - Q ∈ idealMvPolynomial z ^ M := by
  classical
  let S : Set (MvPolynomial (Fin n) K) :=
    {f | f.totalDegree ≤ δ ∧ ∀ z ∈ Z, eval z f = 0}
  let a : Ideal (MvPolynomial (Fin n) K) := Ideal.span S
  have hloc : (zeroLocus K a).Finite := by
    refine h.subset fun w hw f hf hZImpl => ?_
    have := hw f (Ideal.subset_span ⟨hf, hZImpl⟩)
    simpa using this
  obtain ⟨c, hc⟩ := boxMembership_5 a hloc
  have key : ∀ (M : ℕ) (P : MvPolynomial (Fin n) K), ∃ Q ∈ box n K (δ * M + c), P - Q ∈ a ^ M := by
    intro M
    induction M with
    | zero => intro P; exact ⟨0, Submodule.zero_mem _, by simp⟩
    | succ M ih =>
      intro P
      choose R hR hPR using ih
      obtain ⟨LatticeSubmoduleCondition, hAevalGtElim, hSymbol_3⟩ := hc P
      obtain ⟨m, g, b, hsum⟩ := Submodule.mem_span_set'.mp hSymbol_3
      refine ⟨LatticeSubmoduleCondition + ∑ j, R (g j) * b j, Submodule.add_mem _ (pMemBox_2 hAevalGtElim (by omega))
        (Submodule.sum_mem _ fun j _ => pMemBox_2 (reduceIdentity (hR (g j))
          (pMemBox (b j).2.1)) (by rw [Nat.mul_succ]; omega)), ?_⟩
      have heq : P - (LatticeSubmoduleCondition + ∑ j, R (g j) * b j) = ∑ j, (g j - R (g j)) * b j := by
        rw [sub_add_eq_sub_sub, ← hsum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_eq_mul, sub_mul]
      rw [heq, pow_succ]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul (hPR _) (Ideal.subset_span (b j).2)
  refine ⟨c, fun M P => ?_⟩
  obtain ⟨Q, hQ, hPQ⟩ := key M P
  refine ⟨Q, hQ, fun z hz => Ideal.pow_right_mono ?_ M hPQ⟩
  refine Ideal.span_le.mpr fun f hf => ?_
  simp only [SetLike.mem_coe, idealMvPolynomial, RingHom.mem_ker]
  exact hf.2 z hz

theorem jumpImpl (hn : 0 < n) (Z : Finset (Fin n → K)) (x H : ℕ)
    (hH : ∀ P : MvPolynomial (Fin n) K, ∃ Q ∈ box n K H, ∀ z ∈ Z, P - Q ∈ idealMvPolynomial z ^ (n * x))
    (V V' : Submodule K (MvPolynomial (Fin n) K)) [FiniteDimensional K V] (hle : V' ≤ V)
    (hV' : ∀ P ∈ V', ∀ z ∈ Z, P ∈ idealMvPolynomial z ^ (n * x)) (Ψ : MvPolynomial (Fin n) K) (hΨ : ∀ z ∈ Z, eval z Ψ ≠ 0)
    (hV : ∀ Q ∈ box n K H, Ψ * Q ∈ V) : Module.finrank K V' + Z.card * x ^ n ≤ Module.finrank K V := by
  classical
  obtain ⟨f, hf⟩ := zModEqComb hn Z x
  choose q hMvPolynomialDivisibility hq using fun a => hH (f a)
  let L : (Z × (Fin n → Fin x) → K) →ₗ[K] MvPolynomial (Fin n) K :=
    (LinearMap.mulLeft K Ψ).comp (Fintype.linearCombination K q)
  have hLc : ∀ c, L c = Ψ * ∑ a, c a • q a := fun c => rfl
  have key : ∀ c, L c ∈ V' → c = 0 := by
    intro c hc
    apply hf c
    intro z hz
    have h1 : ∑ a, c a • q a ∈ idealMvPolynomial z ^ (n * x) :=
      qMemPow_3 (hΨ z hz) (by rw [← hLc]; exact hV' _ hc z hz)
    have h2 : ∑ a, c a • (f a - q a) ∈ idealMvPolynomial z ^ (n * x) :=
      Submodule.sum_mem _ fun a _ => Submodule.smul_of_tower_mem _ _ (hq a z hz)
    have h3 : ∑ a, c a • f a = ∑ a, c a • q a + ∑ a, c a • (f a - q a) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_sub, add_sub_cancel]
    rw [h3]
    exact Submodule.add_mem _ h1 h2
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    exact key c (hc ▸ V'.zero_mem)
  have hW : LinearMap.range L ≤ V := by
    intro p hp
    obtain ⟨c, rfl⟩ := LinearMap.mem_range.1 hp
    rw [hLc]
    exact hV _ (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hMvPolynomialDivisibility a))
  have hdisj : LinearMap.range L ⊓ V' = ⊥ := by
    rw [eq_bot_iff]
    intro p hp
    obtain ⟨hp1, hp2⟩ := Submodule.mem_inf.1 hp
    obtain ⟨c, rfl⟩ := LinearMap.mem_range.1 hp1
    rw [key c hp2, map_zero]
    exact (Submodule.mem_bot K).2 rfl
  have : FiniteDimensional K (LinearMap.range L) := Submodule.finiteDimensional_of_le hW
  have : FiniteDimensional K V' := Submodule.finiteDimensional_of_le hle
  have e := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range L) V'
  rw [hdisj, finrank_bot, add_zero, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_fintype_fun_eq_card] at e
  have hm := Submodule.finrank_mono (sup_le hW hle)
  have hcard : Fintype.card (Z × (Fin n → Fin x)) = Z.card * x ^ n := by
    simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  omega

theorem powBoundInProof_1709 (u v m : ℕ) : (u + v) ^ (m + 1) ≤ u ^ (m + 1) + (m + 1) * v * (u + v) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : u ^ (k + 1) ≤ (u + v) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
    calc (u + v) ^ (k + 1 + 1) = (u + v) * (u + v) ^ (k + 1) := by ring
      _ ≤ (u + v) * (u ^ (k + 1) + (k + 1) * v * (u + v) ^ k) := Nat.mul_le_mul_left _ ih
      _ = u ^ (k + 1 + 1) + v * u ^ (k + 1) + (k + 1) * v * (u + v) ^ (k + 1) := by ring
      _ ≤ u ^ (k + 1 + 1) + v * (u + v) ^ (k + 1) + (k + 1) * v * (u + v) ^ (k + 1) := by
        gcongr
      _ = u ^ (k + 1 + 1) + (k + 1 + 1) * v * (u + v) ^ (k + 1) := by ring

theorem mulLtPow_9 (n a x D c κ : ℕ) (hn : 0 < n) (hx : 0 < x) (hD : 0 < D)
    (hκ : κ = 4 * a ^ 2 * n ^ 2 * (5 * a * n) ^ (n - 1) + 1)
    (h : c * (κ * x) ^ n ≤ n * (2 * n * a * (x * D)) * (5 * a * n * κ * (x * D)) ^ (n - 1)) :
    2 * a * c < D ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hκ h ⊢
  have hValueNonneg_22 : 0 < κ := by rw [hκ]; exact Nat.succ_pos _
  have e1 : (m + 1) * (2 * (m + 1) * a * (x * D)) * (5 * a * (m + 1) * κ * (x * D)) ^ m
      = (2 * (m + 1) ^ 2 * a * (5 * a * (m + 1)) ^ m * D ^ (m + 1)) * (κ ^ m * x ^ (m + 1)) := by
    simp only [mul_pow]; ring
  have e2 : c * (κ * x) ^ (m + 1) = (c * κ) * (κ ^ m * x ^ (m + 1)) := by ring
  have hpos : 0 < κ ^ m * x ^ (m + 1) := by positivity
  rw [e1, e2] at h
  have h1 := Nat.le_of_mul_le_mul_right h hpos
  have h2 : 2 * a * c * κ ≤ 4 * a ^ 2 * (m + 1) ^ 2 * (5 * a * (m + 1)) ^ m * D ^ (m + 1) :=
    calc 2 * a * c * κ = 2 * a * (c * κ) := by ring
      _ ≤ 2 * a * (2 * (m + 1) ^ 2 * a * (5 * a * (m + 1)) ^ m * D ^ (m + 1)) :=
        Nat.mul_le_mul_left _ h1
      _ = 4 * a ^ 2 * (m + 1) ^ 2 * (5 * a * (m + 1)) ^ m * D ^ (m + 1) := by ring
  have h3 : 4 * a ^ 2 * (m + 1) ^ 2 * (5 * a * (m + 1)) ^ m * D ^ (m + 1) < D ^ (m + 1) * κ := by
    have := pow_pos hD (m + 1)
    rw [hκ]
    nlinarith
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h2 h3)

theorem mulMemOfReal (hn : 0 < n) (a : ℕ) (ha : 0 < a) : ∃ κ : ℕ, 0 < κ ∧ ∀ (K : Type) [Field K] (Φ : MvPolynomial (Fin n) K)
    (Z : Finset (Fin n → K)) (x D : ℕ), Φ ≠ 0 → 0 < x → 0 < D → Φ.totalDegree ≤ 2 * n * a * (x * D) →
    (∀ (M : ℕ) (P : MvPolynomial (Fin n) K), ∃ Q ∈ box n K (a * D * M + x * D), ∀ z ∈ Z, P - Q ∈ idealMvPolynomial z ^ M) →
    (∀ z ∈ Z, Φ ∈ idealMvPolynomial z ^ (n * (κ * x))) → 2 * a * Z.card < D ^ n := by
  refine ⟨4 * a ^ 2 * n ^ 2 * (5 * a * n) ^ (n - 1) + 1, by positivity, ?_⟩
  intro K _ Φ Z x D hΦ hx hD hdegImpl hred hmult
  set κ := 4 * a ^ 2 * n ^ 2 * (5 * a * n) ^ (n - 1) + 1 with hκ
  have hOneStrictBound_3 : 1 ≤ κ := by omega
  have hR : 0 < x * D := Nat.mul_pos hx hD
  have hH : ∀ P : MvPolynomial (Fin n) K, ∃ Q ∈ box n K ((a * n * κ + 1) * (x * D)),
      ∀ z ∈ Z, P - Q ∈ idealMvPolynomial z ^ (n * (κ * x)) := by
    intro P
    obtain ⟨Q, hQ, hZImpl⟩ := hred (n * (κ * x)) P
    have e : a * D * (n * (κ * x)) + x * D = (a * n * κ + 1) * (x * D) := by ring
    exact ⟨Q, e ▸ hQ, hZImpl⟩
  have := finiteDimensionalBox (K := K) (n := n) (2 * n * a * (x * D) + (a * n * κ + 1) * (x * D))
  have hinj : Function.Injective (LinearMap.mulLeft K Φ) := fun p q h =>
    mul_left_cancel₀ hΦ h
  have hj := jumpImpl hn Z (κ * x) ((a * n * κ + 1) * (x * D)) hH
    (box n K (2 * n * a * (x * D) + (a * n * κ + 1) * (x * D)))
    (Submodule.map (LinearMap.mulLeft K Φ) (box n K ((a * n * κ + 1) * (x * D))))
    (by
      rintro _ ⟨Q, hQ, rfl⟩
      exact mulMemBox_2 (piFinsetGtIcc hdegImpl) hQ)
    (by
      rintro _ ⟨Q, hQ, rfl⟩ z hz
      exact Ideal.mul_mem_right _ _ (hmult z hz))
    1 (by simp)
    (fun Q hQ => by rw [one_mul]; exact boxInclusion (Nat.le_add_left _ _) hQ)
  rw [← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _), finrankEqPow_3,
    finrankEqPow_3] at hj
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp := powBoundInProof_1709 ((a * n * κ + 1) * (x * D) + 1) (2 * n * a * (x * D)) m
  rw [← hm, show m = n - 1 by omega] at hp
  have hS : (a * n * κ + 1) * (x * D) + 1 + 2 * n * a * (x * D) ≤ 5 * a * n * κ * (x * D) := by
    have h1 : 1 ≤ a * n * κ := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h2 : x * D ≤ a * n * κ * (x * D) := Nat.le_mul_of_pos_left _ h1
    have h3 : n * a * (x * D) ≤ a * n * κ * (x * D) := by
      calc n * a * (x * D) = a * n * 1 * (x * D) := by ring
        _ ≤ a * n * κ * (x * D) := by gcongr
    nlinarith
  have hc : Z.card * (κ * x) ^ n
      ≤ n * (2 * n * a * (x * D)) * (5 * a * n * κ * (x * D)) ^ (n - 1) :=
    calc Z.card * (κ * x) ^ n
        ≤ n * (2 * n * a * (x * D))
          * ((a * n * κ + 1) * (x * D) + 1 + 2 * n * a * (x * D)) ^ (n - 1) := by
          have : 2 * n * a * (x * D) + (a * n * κ + 1) * (x * D) + 1
              = (a * n * κ + 1) * (x * D) + 1 + 2 * n * a * (x * D) := by ring
          rw [this] at hj
          omega
      _ ≤ n * (2 * n * a * (x * D)) * (5 * a * n * κ * (x * D)) ^ (n - 1) := by gcongr
  exact mulLtPow_9 n a x D Z.card κ hn hx hD hκ hc

theorem evalNeZero_60 [Infinite K] (W : Submodule K (MvPolynomial (Fin n) K))
    (S : Finset (Fin n → K)) (h : ∀ y ∈ S, ∃ w ∈ W, eval y w ≠ 0) :
    ∃ Ψ ∈ W, ∀ y ∈ S, eval y Ψ ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, W.zero_mem, by simp⟩
  | insert y0Impl S _ ih =>
    obtain ⟨hValueNonneg_93, hMemInsertOfMem_2, hXIdentity_4⟩ := ih fun y hy => h y (Finset.mem_insert_of_mem hy)
    obtain ⟨w, hWBound, hw⟩ := h y0Impl (Finset.mem_insert_self y0Impl S)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
      ((insert y0Impl S).image fun y => -(eval y hValueNonneg_93) / eval y w)
    refine ⟨hValueNonneg_93 + t • w, W.add_mem hMemInsertOfMem_2 (W.smul_mem t hWBound), fun y hy => ?_⟩
    rw [map_add, smul_eval]
    intro heq
    by_cases hy0 : eval y w = 0
    · rw [hy0, mul_zero, add_zero] at heq
      rcases Finset.mem_insert.mp hy with rfl | hyS
      · exact hw hy0
      · exact hXIdentity_4 y hyS heq
    · apply ht
      refine Finset.mem_image.mpr ⟨y, hy, ?_⟩
      rw [div_eq_iff hy0]
      linear_combination (-1 : K) * heq

theorem differentialEqAevalAeval (hn : 0 < n) (a : ℕ) (ha : 0 < a) : ∃ κ L : ℕ, ∀ (K : Type) [Field K] [Infinite K]
    (Φ : MvPolynomial (Fin n) K) (R : ℕ) (Z : ℕ → Finset (Fin n → K)) (x D : ℕ → ℕ), 0 < R →
    Φ.totalDegree ≤ 2 * n * a * R → (∀ i < L, κ * x i ≤ x (i + 1)) → (∀ i < L, x i * D i = R ∧
      D i ^ n ≤ a * (Z i).card ∧ (∀ z ∈ Z i, Φ ∈ idealMvPolynomial z ^ (2 * n * x i)) ∧
      ∀ (M : ℕ) (P : MvPolynomial (Fin n) K), ∃ Q ∈ box n K (a * D i * M + R), ∀ z ∈ Z i, P - Q ∈ idealMvPolynomial z ^ M) →
    Φ = 0 := by
  obtain ⟨κ, hκ, hExpBound_9⟩ := mulMemOfReal hn a ha
  refine ⟨κ, 2 * a * (3 * a * n + 2) ^ n + 1, ?_⟩
  intro K _ _ Φ R Z x D hR hΦ hx hZImpl
  classical
  by_contra mvPowerSeriesConstantCoeff_4
  set L := 2 * a * (3 * a * n + 2) ^ n + 1 with hL
  set N := (a * n + 1) * R with hN
  set B := 2 * n * a * R + N with hB
  let W : ℕ → Submodule K (MvPolynomial (Fin n) K) := fun s =>
    Submodule.span K {P | ∃ u j, j < s ∧ P = (ddImpl u Φ).coeff j}
  let V : ℕ → Submodule K (MvPolynomial (Fin n) K) := fun s => W s * box n K N
  have hBoxIdentity_15 : ∀ s, W s ≤ box n K (2 * n * a * R) := fun s => by
    refine Submodule.span_le.mpr ?_
    rintro P ⟨u, j, -, rfl⟩
    exact piFinsetGtIcc ((coeffLeTotalDegree_2 u Φ j).trans hΦ)
  have hBoxIdentity_16 : ∀ s, V s ≤ box n K B := fun s =>
    Submodule.mul_le.mpr fun p hp q hq => mulMemBox_2 (hBoxIdentity_15 s hp) hq
  have hMemRestrictDegree : ∀ s s', s ≤ s' → W s ≤ W s' := fun s s' h => by
    refine Submodule.span_mono ?_
    rintro P ⟨u, j, hj, e⟩
    exact ⟨u, j, lt_of_lt_of_le hj h, e⟩
  have hMonotoneOnEqVariationOnFromTo : ∀ s s', s ≤ s' → V s ≤ V s' := fun s s' h =>
    Submodule.mul_le.mpr fun p hp q hq => Submodule.mul_mem_mul (hMemRestrictDegree s s' h hp) hq
  have hCardinalIdentity : FiniteDimensional K (box n K B) := finiteDimensionalBox B
  have hFiniteDimensionalEqSubmodule : ∀ s, FiniteDimensional K (V s) := fun s =>
    Submodule.finiteDimensional_of_le (hBoxIdentity_16 s)
  have hpos : ∀ i < L, 0 < x i ∧ 0 < D i := fun i hi => by
    have e := (hZImpl i hi).1
    refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.pos_of_ne_zero fun h0 => ?_⟩
    · rw [h0, zero_mul] at e; omega
    · rw [h0, mul_zero] at e; omega
  have hstepImpl : ∀ i < L, 2 * a * Module.finrank K (V (n * x i)) + R ^ n
      ≤ 2 * a * Module.finrank K (V (n * x (i + 1))) := fun i hi => by
    obtain ⟨e, hcard, hmult, hred⟩ := hZImpl i hi
    obtain ⟨hx0, hD0⟩ := hpos i hi
    set submoduleInProof_690 := (Z i).filter fun z => Φ ∈ idealMvPolynomial z ^ (n * (κ * x i)) with filterInProof_61
    set Z' := (Z i).filter fun z => ¬ Φ ∈ idealMvPolynomial z ^ (n * (κ * x i)) with hZ'
    have hsplit : submoduleInProof_690.card + Z'.card = (Z i).card :=
      Finset.card_filter_add_card_filter_not _
    have hCardEqBy_131 : 2 * a * submoduleInProof_690.card < D i ^ n := by
      refine hExpBound_9 K Φ submoduleInProof_690 (x i) (D i) mvPowerSeriesConstantCoeff_4 hx0 hD0 (by rw [e]; exact hΦ) ?_ ?_
      · intro M P
        obtain ⟨Q, hQ, hAevalNePoint⟩ := hred M P
        refine ⟨Q, by rw [e]; exact hQ, fun z hz => hAevalNePoint z (Finset.mem_filter.mp hz).1⟩
      · intro z hz
        exact (Finset.mem_filter.mp hz).2
    have hD : D i ^ n < 2 * a * Z'.card := by
      have h1 : a * (Z i).card = a * submoduleInProof_690.card + a * Z'.card := by rw [← hsplit, mul_add]
      have h2 : 2 * a * submoduleInProof_690.card = 2 * (a * submoduleInProof_690.card) := by ring
      have h3 : 2 * a * Z'.card = 2 * (a * Z'.card) := by ring
      omega
    have idealAbsNorm_16 : R ^ n ≤ 2 * a * (Z'.card * x i ^ n) := by
      rw [← e, mul_pow]
      calc x i ^ n * D i ^ n ≤ x i ^ n * (2 * a * Z'.card) := Nat.mul_le_mul_left _ hD.le
        _ = 2 * a * (Z'.card * x i ^ n) := by ring
    have hle : n * x i ≤ n * (κ * x i) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hκ)
    have hH : ∀ P : MvPolynomial (Fin n) K, ∃ Q ∈ box n K N,
        ∀ z ∈ Z', P - Q ∈ idealMvPolynomial z ^ (n * x i) := by
      intro P
      obtain ⟨Q, hQ, hAevalNePoint⟩ := hred (n * x i) P
      have hdegImpl : a * D i * (n * x i) + R = N := by
        rw [hN, show a * D i * (n * x i) = a * n * (x i * D i) by ring, e]; ring
      exact ⟨Q, hdegImpl ▸ hQ, fun z hz => hAevalNePoint z (Finset.mem_filter.mp hz).1⟩
    have hV' : ∀ P ∈ V (n * x i), ∀ z ∈ Z', P ∈ idealMvPolynomial z ^ (n * x i) := by
      intro P hP z hz
      have hz' := (Finset.mem_filter.mp hz).1
      have hCommuteIdentity : W (n * x i) ≤ (idealMvPolynomial z ^ (n * x i)).restrictScalars K := by
        refine Submodule.span_le.mpr ?_
        rintro p ⟨u, j, hj, rfl⟩
        have h2 : 2 * n * x i = 2 * (n * x i) := by ring
        have hm := coeffMemPow_7 (hmult z hz') u j
        rw [h2] at hm
        exact Ideal.pow_le_pow_right (by omega) hm
      have hAevalEqInl : V (n * x i) ≤ (idealMvPolynomial z ^ (n * x i)).restrictScalars K :=
        Submodule.mul_le.mpr fun p hp q _ => Ideal.mul_mem_right q _ (hCommuteIdentity hp)
      exact hAevalEqInl hP
    obtain ⟨Ψ, hMemRestrictDegree_2, hΨ⟩ := evalNeZero_60 (W (n * (κ * x i))) Z' fun z hz => by
      obtain ⟨u, j, hj, hNeInProof⟩ := evalNeZero_72 (Finset.mem_filter.mp hz).2
      exact ⟨_, Submodule.subset_span ⟨u, j, hj, rfl⟩, hNeInProof⟩
    have := hFiniteDimensionalEqSubmodule (n * (κ * x i))
    have hj := jumpImpl hn Z' (x i) N hH (V (n * (κ * x i))) (V (n * x i))
      (hMonotoneOnEqVariationOnFromTo _ _ hle) hV' Ψ hΨ fun Q hQ => Submodule.mul_mem_mul hMemRestrictDegree_2 hQ
    have := hFiniteDimensionalEqSubmodule (n * x (i + 1))
    have hmono : Module.finrank K (V (n * (κ * x i))) ≤ Module.finrank K (V (n * x (i + 1))) :=
      Submodule.finrank_mono (hMonotoneOnEqVariationOnFromTo _ _ (Nat.mul_le_mul_left _ (hx i hi)))
    have h4 : 2 * a * (Module.finrank K (V (n * x i)) + Z'.card * x i ^ n)
        ≤ 2 * a * Module.finrank K (V (n * x (i + 1))) :=
      Nat.mul_le_mul_left _ (hj.trans hmono)
    rw [mul_add] at h4
    exact (Nat.add_le_add_left idealAbsNorm_16 _).trans h4
  have hind : ∀ k ≤ L, k * R ^ n ≤ 2 * a * Module.finrank K (V (n * x k)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstepImpl k (by omega)
      rw [add_mul, one_mul]
      exact (Nat.add_le_add_right h1 _).trans h2
  have hfin : L * R ^ n ≤ 2 * a * ((3 * a * n + 2) * R) ^ n := by
    refine (hind L le_rfl).trans (Nat.mul_le_mul_left _ ?_)
    have := hFiniteDimensionalEqSubmodule (n * x L)
    calc Module.finrank K (V (n * x L)) ≤ Module.finrank K (box n K B) :=
          Submodule.finrank_mono (hBoxIdentity_16 _)
      _ = (B + 1) ^ n := finrankEqPow_3 B
      _ ≤ ((3 * a * n + 2) * R) ^ n := by
          refine Nat.pow_le_pow_left ?_ n
          have : (3 * a * n + 2) * R = 2 * n * a * R + (a * n + 1) * R + R := by ring
          omega
  have hIdealEqPosOfNeZero : 0 < R ^ n := Nat.pow_pos hR
  rw [hL, mul_pow] at hfin
  have : (2 * a * (3 * a * n + 2) ^ n + 1) * R ^ n
      = 2 * a * ((3 * a * n + 2) ^ n * R ^ n) + R ^ n := by ring
  omega

theorem valueEqZero_22 (n a d : ℕ) (hd : 2 ≤ d) : ∃ L : ℕ, ∀ (K : Type) [Field K] [IsAlgClosed K] (Φ : MvPolynomial (Fin n) K) (N : ℕ)
    (Z : ℕ → Finset (Fin n → K)) (τ : ℕ → ℕ), 0 < N → Φ.totalDegree ≤ N →
    (∀ i ≤ L, d ^ (i * n) ≤ a * (Z i).card ∧ N ≤ a * τ i * d ^ i ∧ (∀ z ∈ Z i, Φ ∈ idealMvPolynomial z ^ τ i) ∧
      CutOutInWeightImpl (Z i : Set (Fin n → K)) (a * d ^ i)) → Φ = 0 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, ?_⟩
    intro K _ _ Φ N Z τ hN _ hZImpl
    obtain ⟨h1, h2, h3, -⟩ := hZImpl 0 le_rfl
    have hcard : (Z 0).card ≠ 0 := by
      intro h0
      rw [h0] at h1
      simp at h1
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcard)
    have hτ : τ 0 ≠ 0 := by
      intro h0
      rw [h0] at h2
      simp at h2
      omega
    have hmem : Φ ∈ idealMvPolynomial z := Ideal.pow_le_self hτ (h3 z hz)
    have logHeightLeFinrank : eval z Φ = 0 := hmem
    rw [Φ.eq_C_of_isEmpty] at logHeightLeFinrank ⊢
    simp only [eval_C] at logHeightLeFinrank
    rw [logHeightLeFinrank, map_zero]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · refine ⟨0, ?_⟩
    intro K _ _ Φ N Z τ _ _ hZImpl
    have h1 := (hZImpl 0 le_rfl).1
    simp at h1
  obtain ⟨κ, hLNonneg, hch⟩ := differentialEqAevalAeval hn a ha
  refine ⟨κ * hLNonneg, ?_⟩
  intro K _ _ Φ N Z τ hN hΦ hZImpl
  have hc : ∀ i, ∃ c : ℕ, i ≤ κ * hLNonneg → ∀ (M : ℕ) (P : MvPolynomial (Fin n) K),
      ∃ Q ∈ box n K (a * d ^ i * M + c), ∀ z ∈ Z i, P - Q ∈ idealMvPolynomial z ^ M := by
    intro i
    by_cases hi : i ≤ κ * hLNonneg
    · obtain ⟨c, hc⟩ := reduce (hZImpl i hi).2.2.2
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose c hc using hc
  set q := 1 + ∑ i ∈ Finset.range (κ * hLNonneg + 1), c i with hq
  set E := d ^ (κ * hLNonneg) with hE
  have hcqImpl : ∀ i ≤ κ * hLNonneg, c i ≤ q := by
    intro i hi
    have : c i ≤ ∑ i ∈ Finset.range (κ * hLNonneg + 1), c i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    omega
  have hd0Impl : 0 < d := by omega
  have hE0 : 0 < E := pow_pos hd0Impl _
  have hq0Impl : 0 < q := by omega
  have hκ : κ ≤ d ^ κ := (Nat.lt_pow_self (by omega)).le
  have hsplit : ∀ i ≤ hLNonneg, E = d ^ (κ * i) * d ^ (κ * (hLNonneg - i)) := by
    intro i hi
    rw [hE, ← pow_add, ← mul_add, Nat.add_sub_cancel' hi]
  have hj : ∀ i, κ * (hLNonneg - i) ≤ κ * hLNonneg := fun i => Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have key := hch K (Φ ^ (2 * n * a * E * q)) (E * q * N) (fun i => Z (κ * (hLNonneg - i)))
    (fun i => d ^ (κ * i) * q * N) (fun i => d ^ (κ * (hLNonneg - i))) (by positivity) ?_ ?_ ?_
  · exact pow_eq_zero_iff (by positivity) |>.mp key
  · calc (Φ ^ (2 * n * a * E * q)).totalDegree ≤ 2 * n * a * E * q * Φ.totalDegree :=
          totalDegree_pow _ _
      _ ≤ 2 * n * a * E * q * N := Nat.mul_le_mul_left _ hΦ
      _ = 2 * n * a * (E * q * N) := by ring
  · intro i _
    show κ * (d ^ (κ * i) * q * N) ≤ d ^ (κ * (i + 1)) * q * N
    calc κ * (d ^ (κ * i) * q * N) ≤ d ^ κ * (d ^ (κ * i) * q * N) := Nat.mul_le_mul_right _ hκ
      _ = d ^ (κ * (i + 1)) * q * N := by rw [show κ * (i + 1) = κ * i + κ by ring, pow_add]; ring
  · intro i hi
    have hiL : i ≤ hLNonneg := hi.le
    obtain ⟨h1, h2, h3, -⟩ := hZImpl _ (hj i)
    refine ⟨?_, ?_, ?_, ?_⟩
    · show d ^ (κ * i) * q * N * d ^ (κ * (hLNonneg - i)) = E * q * N
      rw [hsplit i hiL]
      ring
    · show (d ^ (κ * (hLNonneg - i))) ^ n ≤ a * (Z (κ * (hLNonneg - i))).card
      rw [← pow_mul]
      exact h1
    · intro z hz
      have hm : Φ ^ (2 * n * a * E * q) ∈ idealMvPolynomial z ^ (τ (κ * (hLNonneg - i)) * (2 * n * a * E * q)) := by
        rw [pow_mul]
        exact Ideal.pow_mem_pow (h3 z hz) _
      refine Ideal.pow_le_pow_right ?_ hm
      have hb : d ^ (κ * i) * N ≤ a * τ (κ * (hLNonneg - i)) * E := by
        calc d ^ (κ * i) * N ≤ d ^ (κ * i) * (a * τ (κ * (hLNonneg - i)) * d ^ (κ * (hLNonneg - i))) :=
              Nat.mul_le_mul_left _ h2
          _ = a * τ (κ * (hLNonneg - i)) * E := by rw [hsplit i hiL]; ring
      calc 2 * n * (d ^ (κ * i) * q * N) = 2 * n * q * (d ^ (κ * i) * N) := by ring
        _ ≤ 2 * n * q * (a * τ (κ * (hLNonneg - i)) * E) := Nat.mul_le_mul_left _ hb
        _ = τ (κ * (hLNonneg - i)) * (2 * n * a * E * q) := by ring
    · intro M P
      obtain ⟨Q, hQ, hAevalNePoint⟩ := hc _ (hj i) M P
      refine ⟨Q, boxInclusion ?_ hQ, hAevalNePoint⟩
      have h4 := hcqImpl _ (hj i)
      have h5 : q ≤ E * q * N := by
        calc q = 1 * q * 1 := by ring
          _ ≤ E * q * N := Nat.mul_le_mul (Nat.mul_le_mul_right _ hE0) hN
      show a * d ^ (κ * (hLNonneg - i)) * M + c (κ * (hLNonneg - i)) ≤ a * d ^ (κ * (hLNonneg - i)) * M + E * q * N
      omega

end
end ValuationHeightToolkit.ValuationLemmas
