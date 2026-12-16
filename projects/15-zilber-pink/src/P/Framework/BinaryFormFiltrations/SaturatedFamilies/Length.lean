module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TruncComapEq

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace ComapEqTruncTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι : Type} {q : ℕ}

abbrev lengthInProof (q r e : ℕ) : ℕ := (e + q - 1 - r) / q

private theorem injectiveMatrix_3 {j j' r r' : ℕ} (hr : r < q) (hr' : r' < q) :
    q * j + r = q * j' + r' ↔ j = j' ∧ r = r' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have hq : 0 < q := by omega
  have h1 := congrArg (· / q) h
  have h2 := congrArg (· % q) h
  simp only [Nat.mul_add_div hq, Nat.mul_add_mod, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr',
    Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr', add_zero] at h1 h2
  exact ⟨h1, h2⟩

theorem addIff_13 {r : ℕ} (hr : r < q) {e j : ℕ} : j < lengthInProof q r e ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, lengthInProof, Nat.le_div_iff_mul_le (by omega), add_mul, one_mul, mul_comm j]
  generalize q * j = m
  omega

theorem addIdentity_181 {r : ℕ} (hr : r < q) (e : ℕ) : lengthInProof q r (e + q) = lengthInProof q r e + 1 := by
  rw [lengthInProof, lengthInProof, ← Nat.add_div_right _ (by omega : 0 < q)]
  congr 1
  omega

theorem mulEqM {r : ℕ} (hr : r < q) (m : ℕ) : lengthInProof q r (q * m) = m := by
  rw [lengthInProof, show q * m + q - 1 - r =
      (q - 1 - r) + q * m by omega, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt (by omega), zero_add]

def comapDistinct (e : ℕ) (r : Fin q) (j : Fin (lengthInProof q r e)) : Fin e := ⟨q * j + r, (addIff_13 r.2).1 j.2⟩

theorem bijectiveGtComapDistinct (hq : 0 < q) (e : ℕ) :
    Function.Bijective fun p : Σ r : Fin q, Fin (lengthInProof q r e) => comapDistinct e p.1 p.2 := by
  refine ⟨fun ⟨r, j⟩ ⟨r', j'⟩ h => ?_, fun i => ?_⟩
  · obtain ⟨hj, hr⟩ := (injectiveMatrix_3 r.2 r'.2).1 (congrArg Fin.val h)
    obtain rfl : r = r' := Fin.ext hr
    obtain rfl : j = j' := Fin.ext hj
    rfl
  · have hi : q * (i / q) + i % q < e := by rw [Nat.div_add_mod]; exact i.2
    exact ⟨⟨⟨i % q, Nat.mod_lt _ hq⟩, ⟨i / q, (addIff_13 (Nat.mod_lt _ hq)).2 hi⟩⟩,
        Fin.ext (Nat.div_add_mod _ _)⟩

theorem icoEqExp (hq : 0 < q) (e : ℕ) : ∑ r : Fin q, lengthInProof q r e = e := by
  simpa using Fintype.card_congr (Equiv.ofBijective _ (bijectiveGtComapDistinct hq e))

private theorem len_eqImpl {r n : ℕ} (hr : r < q) (e : ℕ) (h : ∀ j, j < n ↔ q * j + r < e) : lengthInProof
    q r e = n :=
  le_antisymm (not_lt.1 fun hc => lt_irrefl n ((h n).2 ((addIff_13 hr).1 hc)))
    (not_lt.1 fun hc => lt_irrefl _ ((addIff_13 hr).2 ((h _).1 hc)))

theorem addIdentity_257 (hq : 0 < q) (r : Fin q) (e : ℕ) :
    (r = ⟨e % q, Nat.mod_lt _ hq⟩ → lengthInProof q r e = e / q ∧ lengthInProof q r (e + 1) = e / q + 1) ∧
      (r ≠ ⟨e % q, Nat.mod_lt _ hq⟩ → lengthInProof q r (e + 1) = lengthInProof q r e) := by
  have hd := Nat.div_add_mod e q
  have hm := Nat.mod_lt e hq
  refine ⟨fun h => ?_, fun h => len_eqImpl r.2 _ fun j => ?_⟩
  · subst h
    refine ⟨len_eqImpl hm e fun j => ?_, len_eqImpl hm (e + 1) fun j => ?_⟩ <;>
      constructor <;> intro hj <;> nlinarith
  · rw [addIff_13 r.2]
    refine ⟨fun hj => by omega, fun hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · exact hj
    · have hr : (r : ℕ) = e % q := by rw [← hj, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
      exact absurd (Fin.ext hr) h

theorem pullEqApprox (a : GradedFamily M) (e : ℕ) : a.pull q e = subInProof_55 (comapDistinct e) fun r : Fin q =>
    a (lengthInProof q r e) := by
  unfold GradedFamily.pull subInProof_55
  congr 1
  funext r
  congr 1
  ext j i
  simp only [comapEqValuation, selImpl, comapDistinct]
  by_cases h : (i : ℕ) = q * j + r <;> simp [h, Fin.ext_iff]

theorem pullEqSum_2 (hq : 0 < q) (a : GradedFamily M) (e : ℕ) : rank (a.pull q e) = ∑ r : Fin q,
    rank (a (lengthInProof q r e)) := by
  rw [pullEqApprox, sumIdentity_34 (bijectiveGtComapDistinct hq e)]

theorem pullBound (hq : 0 < q) {a a' : GradedFamily M} {e e' : ℕ} {t : Matrix (Fin e') (Fin e) K}
    (h : ∀ r' r : Fin q, (a (lengthInProof q r e)).map (t.submatrix (comapDistinct e' r') (comapDistinct e r)) ≤
        a' (lengthInProof q r' e')) :
    (a.pull q e).map t ≤ a'.pull q e' := by
  rw [pullEqApprox, pullEqApprox]
  exact iffAppLe _ fun r' => bBound_6 (bijectiveGtComapDistinct hq e) fun r => h r' r

theorem expandEqCoeff_2 {P : K[X]} (hP : P.natDegree < q) (u : K[X]) (j : ℕ) {r : ℕ} (hr : r < q) :
    (P * expand K q u).coeff (q * j + r) = P.coeff r * u.coeff j := by
  have hq : 0 < q := by omega
  rw [coeff_mul, Finset.sum_eq_single (r, q * j)]
  · rw [mul_comm q j, coeff_expand_mul hq]
  · rintro ⟨b, c⟩ hbc hNeInProof
    replace hbc : b + c = q * j + r := by simpa using hbc
    by_cases hb : b < q
    · rw [coeff_expand hq]
      split_ifs with hd
      · obtain ⟨d, rfl⟩ := hd
        obtain ⟨h1, h2⟩ := (injectiveMatrix_3 (j := d) (j' := j) hb hr).1 (by omega)
        exact absurd (by rw [h1, h2]) hNeInProof
      · exact mul_zero _
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  · intro h
    simp [add_comm] at h

theorem submatrixEqCoeff {f u : ι → K[X]} {P : K[X]} (hP : P.natDegree < q)
    (h : ∀ j, f j = P * expand K q (u j))
    (n : ℕ) (r : Fin q) : (detNeZero_2 f n).submatrix (comapDistinct n r) id = P.coeff r • detNeZero_2 u (lengthInProof q r n) := by
  ext j k
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, detNeZero_2, comapDistinct, id, h]
  exact expandEqCoeff_2 hP _ _ r.2

theorem submatrixEqCoeff_2 (hq : 0 < q) (k e e' : ℕ) (r' r : Fin q) :
    (polyMulMatrix (X ^ k : K[X]) e e').submatrix (comapDistinct e' r') (comapDistinct e r) =
      (X ^ ((k + r) % q) : K[X]).coeff r' • polyMulMatrix (X ^ ((k + r) / q)) (lengthInProof q r e)
          (lengthInProof q r' e') := by
  ext j' j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, polyMulMatrix, comapDistinct]
  have hd := Nat.div_add_mod (k + r) q
  rw [show (X ^ k * X ^ (q * (j : ℕ) + r) : K[X]) =
      X ^ ((k + r) % q) * expand K q (X ^ ((k + r) / q) * X ^ (j : ℕ)) by
    rw [map_mul, _root_.map_pow, _root_.map_pow, expand_X, ← pow_mul, ← pow_mul, ← pow_add,
        ← pow_add, ← pow_add]
    congr 1; omega]
  exact expandEqCoeff_2 (by rw [natDegree_X_pow]; exact Nat.mod_lt _ hq) _ _ r'.2

theorem expandEqCoeff (u : K[X]) (e e' : ℕ) (r' r : Fin q) :
    (polyMulMatrix (expand K q u) e e').submatrix (comapDistinct e' r') (comapDistinct e r) =
      (X ^ (r : ℕ) : K[X]).coeff r' • polyMulMatrix u (lengthInProof q r e) (lengthInProof q r' e') := by
  ext j' j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, polyMulMatrix, comapDistinct]
  rw [show expand K q u * X ^ (q * (j : ℕ) + r) = X ^ (r : ℕ) * expand K q (u * X ^ (j : ℕ)) by
    rw [map_mul, _root_.map_pow, expand_X, ← pow_mul, pow_add]; ring]
  exact expandEqCoeff_2 (by rw [natDegree_X_pow]; exact r.2) _ _ r'.2

variable {a : GradedFamily M}

theorem pullBound_4 (hq : 0 < q) (h : a.FamIsSaturatedCondition) {k e e' : ℕ} (hk : k + e ≤ e') :
    (a.pull q e).map (polyMulMatrix (X ^ k) e e') ≤ a.pull q e' := by
  refine pullBound hq fun r' r => ?_
  rw [submatrixEqCoeff_2 hq, coeff_X_pow]
  split_ifs with ht
  · rw [one_smul]
    refine eqZeroOrPosSubsingletonLe h fun j hj => ?_
    rw [natDegree_X_pow]
    refine (addIff_13 r'.2).2 ?_
    have h1 := (addIff_13 r.2).1 hj
    have hd := Nat.div_add_mod (k + r) q
    rw [ht, mul_add]
    omega
  · rw [zero_smul]
    refine xMembership_4.2 fun x hx => ?_
    obtain ⟨y, -, rfl⟩ := specIffTop.1 hx
    rw [arithmeticActionEqZero]
    exact zero_mem _

theorem pullInProof_11 (hq : 0 < q) (h : a.FamIsSaturatedCondition) : (a.pull q).FamIsSaturatedCondition := by
  intro α β e
  have hs : linearMulMatrix α β e = α • polyMulMatrix (X ^ 1 : K[X]) e (e + 1) + β • polyMulMatrix (X ^ 0 : K[X]) e
      (e + 1) := by
    ext i j
    simp only [linearMulMatrix, polyMulMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← pow_add,
        coeff_X_pow]
    split_ifs <;> simp_all <;> omega
  rw [hs]
  refine (addBound_21 _ _ _).trans (sup_le ?_ ?_) <;>
    exact (matrixLeS _ _ _).trans (pullBound_4 hq h (by omega))

theorem pullBound_5 (hq : 0 < q) {u : K[X]} (h : FamDegNatDegreeTruncData a u 1) (e : ℕ) :
    (a.pull q (e + q)).comap (polyMulMatrix (expand K q u) e (e + q)) ≤ a.pull q e := by
  rw [pullEqApprox, pullEqApprox]
  refine xMembership_4.2 fun x hx => (iffApp _).2 fun r => ?_
  have hx' := (iffApp _).1 (submoduleSystemIffArithmeticAction.1 hx) r
  show x ∘ comapDistinct e r ∈ (a (lengthInProof q r e)).1
  rw [← h.comap_eq _ _ (addIdentity_181 r.2 e), submoduleSystemIffArithmeticAction]
  convert hx' using 1
  rw [show arithmeticAction M.W (polyMulMatrix (expand K q u) e (e + q)) x ∘ comapDistinct (e + q) r =
      arithmeticAction M.W ((polyMulMatrix (expand K q u) e (e + q)).submatrix (comapDistinct (e + q) r) id) x from rfl,
    arithmeticActionIdentity_62 (bijectiveGtComapDistinct hq e), Finset.sum_eq_single r]
  · rw [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp, expandEqCoeff,
      coeff_X_pow]
    simp
  · intro r'' _ hNeInProof
    have hr : (r : ℕ) ≠ r'' := fun h => hNeInProof (Fin.ext h.symm)
    rw [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp, expandEqCoeff,
        coeff_X_pow]
    simp [hr]
  · intro h
    exact absurd (Finset.mem_univ r) h

theorem powEqExpand (Λ : Frobenius K) (α β : K) :
    (C α * X + C β) ^ Λ.q = expand K Λ.q (C (Λ.φ α) * X + C (Λ.φ β)) := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp [Λ.apply_eq_pow, Λ.q_pos.ne']
  have hφ : Λ.φ α ≠ 0 := (map_ne_zero Λ.φ).2 hα
  have h1 : α * (-β / α) = -β := by field_simp
  have h2 : Λ.φ α * (-Λ.φ β / Λ.φ α) = -Λ.φ β := by field_simp
  rw [show C α * X + C β = C α * (X - C (-β / α))
      by rw [mul_sub, ← C_mul, h1, C_neg, sub_neg_eq_add],
    mul_pow, Λ.poly, ← C_pow, ← Λ.apply_eq_pow α]
  simp only [map_add, map_mul, expand_C, expand_X, map_div₀, map_neg]
  rw [mul_sub, ← C_mul, h2, C_neg, sub_neg_eq_add]

theorem valueNeZero_107 (Λ : Frobenius K) {α β : K} (h : (α, β) ≠ 0) : (Λ.φ α, Λ.φ β) ≠ 0 := by
  simpa using h

theorem pullIsSaturated (Λ : Frobenius K) (h : a.IsSaturated) : (a.pull Λ.q).IsSaturated := by
  intro α β e hαβ
  have hq := Λ.q_pos
  have hm : (a.pull Λ.q).FamIsSaturatedCondition := pullInProof_11 hq (mkEqZeroBotLe h)
  refine le_antisymm ?_ (comapSubmoduleIff_3.1 (hm α β e))
  have hl := natDegreeLeOne α β
  have hT : polyMulMatrix ((C α * X + C β) ^ (Λ.q - 1)) (e + 1) (e + Λ.q) * linearMulMatrix α β e =
      polyMulMatrix (expand K Λ.q (C (Λ.φ α) * X + C (Λ.φ β))) e (e + Λ.q) := by
    rw [matrixIdentity_30, eIdentity_2 (p := C α * X + C β) _ (by omega),
        pow_sub_one_mul hq.ne', powEqExpand]
  refine le_trans ?_ (pullBound_5 hq (FamDegNatDegreeTruncData.natDegreeNeEval h (valueNeZero_107 Λ hαβ)) e)
  rw [← hT, ← comapEqV]
  refine monotoneSetoid _ (comapSubmoduleIff_3.1 (eqZeroOrPosSubsingletonLe hm fun j hj => ?_))
  have := natDegree_pow_le_of_le (Λ.q - 1) hl
  omega

end ComapEqTruncTheory
end BinaryForms
end ArithmeticProofFramework
