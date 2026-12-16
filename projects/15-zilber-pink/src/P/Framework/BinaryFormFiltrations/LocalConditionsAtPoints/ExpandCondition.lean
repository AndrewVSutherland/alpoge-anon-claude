module

public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.MaximalIdealMembership

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace submoduleInProof_28
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {q : ℕ}

def basisMonomialsConstr (K : Type) [Field K] (q r : ℕ) : K[X] →ₗ[K] K[X] :=
  (basisMonomials K).constr K fun i => if i % q = r then X ^ (i / q) else 0
def linearMapMulLeft_2 (K : Type) [Field K] (q r : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K (X ^ r) ∘ₗ (expand K q).toLinearMap

theorem expandIdentity_3 (r : ℕ) (f : K[X]) : linearMapMulLeft_2 K q r f = X ^ r * expand K q f := rfl

theorem powIdentity_387 (r i : ℕ) :
    basisMonomialsConstr K q r (X ^ i) = if i % q = r then X ^ (i / q) else 0 := by
  have h : (X ^ i : K[X]) = basisMonomials K i := by
    simp [coe_basisMonomials, monomial_one_right_eq_X_pow]
  rw [h, basisMonomialsConstr, Module.Basis.constr_basis]

theorem sEqT_4 {S T : K[X] →ₗ[K] K[X]} (h : ∀ i, S (X ^ i) = T (X ^ i)) : S = T :=
  (basisMonomials K).ext fun i => by
    simpa [coe_basisMonomials, monomial_one_right_eq_X_pow] using h i

theorem addIff_30 {r : ℕ} (hr : r < q) (i j : ℕ) :
    i = q * j + r ↔ i % q = r ∧ j = i / q := by
  rw [eq_comm (a := j), and_comm, Nat.div_mod_unique (by omega)]
  omega

theorem coeffIdentity_120 {r : ℕ} (hr : r < q) (f : K[X]) (j : ℕ) :
    (basisMonomialsConstr K q r f).coeff j = f.coeff (q * j + r) := by
  have key : (lcoeff K j).comp (basisMonomialsConstr K q r) = lcoeff K (q * j + r) :=
    (basisMonomials K).ext fun i => by
      simp only [coe_basisMonomials, monomial_one_right_eq_X_pow, LinearMap.comp_apply,
        lcoeff_apply, powIdentity_387]
      split_ifs with h <;> simp [coeff_X_pow, eq_comm (a := q * j + r), addIff_30 hr, h]
  exact LinearMap.congr_fun key f

theorem getIdentity {r : ℕ} (hr : r < q) (e : ℕ) : comapEqValuation K q r e = matrixInProof_279 (basisMonomialsConstr K q r) e _ := by
  funext j i
  show (if (i : ℕ) = q * j + r then 1 else 0) = (basisMonomialsConstr K q r (X ^ (i : ℕ))).coeff j
  rw [coeffIdentity_120 hr, coeff_X_pow]
  exact if_congr eq_comm rfl rfl

theorem addIff_16 {r : ℕ} (hr : r < q) (e j : ℕ) : j < (e + q - 1 - r) / q ↔ q * j + r < e := by
  have hq : 0 < q := by omega
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hq, Nat.add_mul, Nat.one_mul, Nat.mul_comm j q]
  omega

theorem degreeStrictBound_2 {r : ℕ} (hr : r < q) {f : K[X]} {e e' : ℕ} (hf : f.degree < e)
    (h : ∀ j, q * j + r < e → j < e') : (basisMonomialsConstr K q r f).degree < e' := by
  rw [degree_lt_iff_coeff_zero] at hf ⊢
  exact fun m hm => (coeffIdentity_120 hr f m).trans (hf _ (not_lt.1 fun h' => (h m h').not_ge hm))

theorem expandEqMul_3 (hq : 0 < q) (r : ℕ) (a f : K[X]) :
    basisMonomialsConstr K q r (expand K q a * f) = a * basisMonomialsConstr K q r f := by
  have key (k i : ℕ) : basisMonomialsConstr K q r (expand K q (X ^ k) * X ^ i) = X ^ k * basisMonomialsConstr K q r (X ^ i) := by
    rw [map_pow, expand_X, ← pow_mul, ← pow_add, powIdentity_387, powIdentity_387, Nat.mul_add_mod,
      Nat.mul_add_div hq]
    split_ifs <;> simp [pow_add]
  have h1 : ∀ i : ℕ, ∀ b, basisMonomialsConstr K q r (expand K q b * X ^ i) = b * basisMonomialsConstr K q r (X ^ i) :=
    fun i b => LinearMap.congr_fun (sEqT_4
      (S := basisMonomialsConstr K q r ∘ₗ LinearMap.mulRight K (X ^ i) ∘ₗ (expand K q).toLinearMap)
      (T := LinearMap.mulRight K (basisMonomialsConstr K q r (X ^ i)))
      fun k => by simpa [mul_comm] using key k i) b
  exact LinearMap.congr_fun (sEqT_4 (S := basisMonomialsConstr K q r ∘ₗ LinearMap.mulLeft K (expand K q a))
    (T := LinearMap.mulLeft K a ∘ₗ basisMonomialsConstr K q r) fun i => by simpa using h1 i a) f

theorem sumEqLinearMap (hq : 0 < q) :
    ∑ r : Fin q, linearMapMulLeft_2 K q r ∘ₗ basisMonomialsConstr K q r = LinearMap.id := by
  refine sEqT_4 fun i => ?_
  rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨i % q, Nat.mod_lt i hq⟩]
  · rw [LinearMap.comp_apply, powIdentity_387, ite_eq_left rfl, expandIdentity_3, map_pow, expand_X,
      ← pow_mul, ← pow_add, Nat.mod_add_div, LinearMap.id_apply]
  · exact fun b _ hb => by
      rw [LinearMap.comp_apply, powIdentity_387, ite_eq_right fun h => hb (Fin.ext h.symm), map_zero]
  · simp

theorem frameIff {a : GradedFamily M} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (a.pull q e).1 ↔ ∀ r : Fin q, arithmeticAction M.W (comapEqValuation K q r e) x ∈ (a _).1 := by
  change x ∈ (⨅ r : Fin q, (a _).comap (comapEqValuation K q r e)).1 ↔ _
  rw [← Finset.inf_univ_eq_iInf, SubmoduleSystem.Sub.infIdentity, Finset.inf_univ_eq_iInf, Submodule.mem_iInf]
  exact forall_congr' fun r => SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction

theorem sumIdentity_238 (hq : 0 < q) (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    matrixInProof_279 T e e' =
      ∑ r : Fin q, matrixInProof_279 (T ∘ₗ linearMapMulLeft_2 K q r) ((e + q - 1 - r) / q) e' * comapEqValuation K q r e := by
  have hT : T = ∑ r : Fin q, (T ∘ₗ linearMapMulLeft_2 K q r) ∘ₗ basisMonomialsConstr K q r := by
    refine LinearMap.ext fun f => ?_
    simpa using (congrArg T (LinearMap.congr_fun (sumEqLinearMap (K := K) hq) f)).symm
  nth_rw 1 [hT]
  rw [matrixIdentity_343]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [getIdentity r.2, matrixIdentity_164]
  exact fun i hi => degreeStrictBound_2 r.2 (degreeLtE_2 hi) fun j hj => (addIff_16 r.2 e j).2 hj

theorem pullBound (hq : 0 < q) {a : GradedFamily M} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ}
    {B : M.Sub (Fin e')}
    (h : ∀ r < q, (a ((e + q - 1 - r) / q)).map (matrixInProof_279 (T ∘ₗ linearMapMulLeft_2 K q r) _ e') ≤ B) :
    (a.pull q e).map (matrixInProof_279 T e e') ≤ B := by
  refine SubmoduleSystem.Sub.iffIffConst.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
  rw [sumIdentity_238 hq, arithmeticActionIdentity_44]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [arithmeticActionIdentity]
  exact SubmoduleSystem.Sub.iffIffConst.1 (h r r.2) (SubmoduleSystem.Sub.specIffTop.2 ⟨_, frameIff.1 hx r, rfl⟩)

theorem pullInProof_4 {a : GradedFamily M} {e : ℕ} {B : M.Sub (Fin e)}
    (h : ∀ r < q, B.map (matrixInProof_279 (basisMonomialsConstr K q r) e _) ≤ a ((e + q - 1 - r) / q)) :
    B ≤ a.pull q e := by
  refine SubmoduleSystem.Sub.iffIffConst.2 fun x hx => frameIff.2 fun r => ?_
  rw [getIdentity r.2]
  exact SubmoduleSystem.Sub.iffIffConst.1 (h r r.2) (SubmoduleSystem.Sub.specIffTop.2 ⟨x, hx, rfl⟩)

theorem pullBound_2 {a b : GradedFamily M} {e : ℕ} (h : ∀ r < q, a ((e + q - 1 - r) / q) ≤ b _) :
    a.pull q e ≤ b.pull q e :=
  iInf_mono fun r => SubmoduleSystem.Sub.monotoneSetoid _ (h r r.2)

private theorem pullBound_6 (hq : 0 < q) {a : GradedFamily M} (h : a.FamIsSaturatedCondition) (u : K[X]) {N e r m : ℕ}
    (hr : r < q) (hN : u.natDegree ≤ N) (hm : (e + N + q - 1 - r) / q ≤ m) :
    (a.pull q e).map (matrixInProof_279 (basisMonomialsConstr K q r ∘ₗ LinearMap.mulLeft K u) e m) ≤ a m := by
  refine pullBound hq _ fun s hs => ?_
  have hT : (basisMonomialsConstr K q r ∘ₗ LinearMap.mulLeft K u) ∘ₗ linearMapMulLeft_2 K q s =
      LinearMap.mulLeft K (basisMonomialsConstr K q r (u * X ^ s)) := by
    refine LinearMap.ext fun f => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, expandIdentity_3]
    rw [show u * (X ^ s * expand K q f) = expand K q f * (u * X ^ s) by ring,
      expandEqMul_3 hq, mul_comm]
  rw [hT, ← matrixIdentity_180]
  by_cases hvImpl : basisMonomialsConstr K q r (u * X ^ s) = 0
  · rw [hvImpl, show polyMulMatrix (0 : K[X]) _ _ = 0 by funext i j; simp [polyMulMatrix], SubmoduleSystem.Sub.matrixEqBot]
    exact bot_le
  refine rangeNatDegreeLe h (le_trans ?_ hm)
  have hc := leadingCoeff_ne_zero.2 hvImpl
  rw [← coeff_natDegree, coeffIdentity_120 hr] at hc
  have h1 : q * (basisMonomialsConstr K q r (u * X ^ s)).natDegree + r ≤ N + s := by
    by_contra hlt
    exact hc <| coeff_eq_zero_of_natDegree_lt <|
      (natDegree_mul_le.trans (Nat.add_le_add hN (natDegree_X_pow_le s))).trans_lt (by omega)
  have h2 := Nat.div_mul_le_self (e + q - 1 - s) q
  rw [Nat.le_div_iff_mul_le hq, Nat.add_mul, Nat.mul_comm (basisMonomialsConstr K q r (u * X ^ s)).natDegree]
  omega

theorem pullBound_3 (hq : 0 < q) {a : GradedFamily M} (h : a.FamIsSaturatedCondition) {u : K[X]} {e e' : ℕ}
    (he : e + u.natDegree ≤ e') : (a.pull q e).map (polyMulMatrix u e e') ≤ a.pull q e' := by
  refine pullInProof_4 fun r hr => ?_
  rw [matrixIdentity_180, matrixIdentity_367 _ _ _ fun i hi => by
    rw [LinearMap.mulLeft_apply]; exact degreeStrictBound le_rfl (degreeLtE_2 hi) he]
  exact pullBound_6 hq h u hr le_rfl (Nat.div_le_div_right (by omega))

def ExpandCondition (K : Type) [Field K] (q : ℕ) : Prop :=
  0 < q ∧ ∀ α β : K, (C α * X + C β) ^ q = expand K q (C (α ^ q) * X + C (β ^ q))

theorem pullIsSaturated (hq : ExpandCondition K q) {a : GradedFamily M} (h : a.IsSaturated) (hm : a.FamIsSaturatedCondition) : (a.pull q).IsSaturated := by
  intro α β e hαβ
  have hq0Impl := hq.1
  have hlinImpl : ∀ i < e, (LinearMap.mulLeft K (C α * X + C β) (X ^ i)).degree < (e + 1 : ℕ) :=
    fun i hi => by
      rw [LinearMap.mulLeft_apply]; exact degreeStrictBound natDegree_linear_le (degreeLtE_2 hi) le_rfl
  refine le_antisymm ?_ ?_
  · refine pullInProof_4 fun r hr => ?_
    have hNeInProof : (α ^ q, β ^ q) ≠ 0 := by simpa [hq0Impl.ne'] using hαβ
    rw [← h (α ^ q) (β ^ q) _ hNeInProof, ← SubmoduleSystem.Sub.comapSubmoduleIff, matrixIdentity_30, matrixIdentity_180,
      matrixIdentity_367 _ _ _ fun i hi =>
        degreeStrictBound_2 hr (degreeLtE_2 hi) fun j hj => (addIff_16 hr e j).2 hj]
    have hopImpl : LinearMap.mulLeft K (C (α ^ q) * X + C (β ^ q)) ∘ₗ basisMonomialsConstr K q r =
        (basisMonomialsConstr K q r ∘ₗ LinearMap.mulLeft K ((C α * X + C β) ^ (q - 1))) ∘ₗ
          LinearMap.mulLeft K (C α * X + C β) := by
      refine LinearMap.ext fun f => ?_
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hq0Impl, hq.2, expandEqMul_3 hq0Impl]
    rw [hopImpl, ← matrixIdentity_367 _ _ _ hlinImpl, ← matrixIdentity_180, ← matrixIdentity_30]
    refine le_trans (SubmoduleSystem.Sub.monoIdentity _ (SubmoduleSystem.Sub.comapSubmoduleIff.2 le_rfl))
      (pullBound_6 hq0Impl hm _ hr ((natDegree_pow_le_of_le _ natDegree_linear_le).trans_eq
        (Nat.mul_one _)) ?_)
    rw [show e + 1 + (q - 1) + q - 1 - r = (e + q - 1 - r) + q by omega, Nat.add_div_right _ hq0Impl]
  · rw [← SubmoduleSystem.Sub.comapSubmoduleIff, matrixIdentity_30]
    exact pullBound_3 hq0Impl hm (by have := natDegree_linear_le (a := α) (b := β); omega)

private theorem supportMonomialEqMatrix (hq : 0 < q) (p : K × K) (e : ℕ) :
    monomialRow p e = ∑ r : Fin q, (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - q * ((e + q - 1 - r) / q - 1))) •
      (monomialRow (p.1 ^ q, p.2 ^ q) ((e + q - 1 - r) / q) * comapEqValuation K q r e) := by
  funext u i
  have hr : (i : ℕ) % q < q := Nat.mod_lt _ hq
  rw [Matrix.sum_apply, Finset.sum_eq_single ⟨(i : ℕ) % q, hr⟩]
  · have hd := Nat.div_add_mod (i : ℕ) q
    have hi := i.isLt
    have hj : (i : ℕ) / q < (e + q - 1 - (i : ℕ) % q) / q := (addIff_16 hr e _).2 (by omega)
    have hn := (addIff_16 hr e ((e + q - 1 - (i : ℕ) % q) / q - 1)).1
      (Nat.sub_lt (Nat.zero_lt_of_lt hj) Nat.one_pos)
    have hle := Nat.mul_le_mul_left q (Nat.le_sub_one_of_lt hj)
    have E1Impl : (i : ℕ) % q + q * ((i : ℕ) / q) = i := by omega
    have E2 : e - 1 - (i : ℕ) % q - q * ((e + q - 1 - (i : ℕ) % q) / q - 1) +
        q * ((e + q - 1 - (i : ℕ) % q) / q - 1 - (i : ℕ) / q) = e - 1 - i := by
      rw [mul_tsub q ((e + q - 1 - (i : ℕ) % q) / q - 1) ((i : ℕ) / q)]
      omega
    rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨(i : ℕ) / q, hj⟩]
    · simp only [monomialRow, comapEqValuation, smul_eq_mul]
      rw [ite_eq_left (by omega), mul_one, ← pow_mul, ← pow_mul, mul_mul_mul_comm, ← pow_add,
        ← pow_add, E1Impl, E2]
    · refine fun j _ hj' => ?_
      simp only [comapEqValuation]
      rw [ite_eq_right fun h' => hj' (Fin.ext ((addIff_30 hr _ _).1 h').2), mul_zero]
    · simp
  · refine fun r _ hr' => ?_
    rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_zero fun j _ => ?_, smul_zero]
    simp only [comapEqValuation]
    rw [ite_eq_right fun h' => hr' (Fin.ext ((addIff_30 r.2 _ _).1 h').1.symm), mul_zero]
  · simp

theorem pullLeS (hq : 0 < q) {a : GradedFamily M} (p : K × K) (e : ℕ) {S : M.Sub Unit}
    (h : ∀ n, (a n).map (monomialRow (p.1 ^ q, p.2 ^ q) n) ≤ S) : (a.pull q e).map (monomialRow p e) ≤ S := by
  refine SubmoduleSystem.Sub.iffIffConst.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
  rw [supportMonomialEqMatrix hq, arithmeticActionIdentity_44]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [actIdentity, arithmeticActionIdentity]
  exact Submodule.smul_mem _ _ (SubmoduleSystem.Sub.iffIffConst.1 (h _) (SubmoduleSystem.Sub.specIffTop.2 ⟨_, frameIff.1 hx r, rfl⟩))

theorem famIdentity_3 (hq : 0 < q) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hg' : g'.det ≠ 0) (hl : rowPolynomial g' 0 ^ q = expand K q (rowPolynomial g 0)) {A : ℕ → M.Sub Unit}
    (hA : Monotone A) (e : ℕ) :
    maximalIdealMembership g' (fun j => A (j / q)) e = GradedFamily.pull q (maximalIdealMembership g A) e := by
  refine le_antisymm (pullInProof_4 fun r hr => ?_) ?_
  · refine matrixBound_27 g' hg _ (fun i => i / q) (fun i s h => hA h) fun i hi => ?_
    have hd := Nat.div_add_mod i q
    refine ⟨basisMonomialsConstr K q r (rowPolynomial g' 0 ^ (i % q) * rowPolynomial g' 1 ^ (e - 1 - i)), ?_, ?_⟩
    · refine degreeStrictBound_2 hr (e := e - q * (i / q))
        (degreeStrictBound (natDegreeLeN g' 0 _) (degreeLtSub g' hi) ?_) fun j hj => ?_
      · omega
      · have := (addIff_16 hr e (j + i / q)).2 (by rw [Nat.mul_add]; omega)
        omega
    · rw [← expandEqMul_3 hq, map_pow, ← hl, ← pow_mul, ← mul_assoc, ← pow_add, hd, linearIndependentMemSubmodule]
  · refine SubmoduleSystem.Sub.iffIffConst.2 fun x hx => ?_
    suffices arithmeticAction M.W (matrixInProof_279 LinearMap.id e e) x ∈ (maximalIdealMembership g' (fun j => A (j / q)) e).1 by
      rwa [matrixEqOne_23 (K := K), arithmeticActionEqEval] at this
    rw [sumIdentity_238 hq, arithmeticActionIdentity_44]
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [arithmeticActionIdentity, LinearMap.id_comp]
    refine SubmoduleSystem.Sub.iffIffConst.1 (matrixBound_27 g hg' _ (fun j => q * j) (fun j s h => hA ?_)
      fun j hj => ?_) (SubmoduleSystem.Sub.specIffTop.2 ⟨_, frameIff.1 hx r, rfl⟩)
    · exact (Nat.le_div_iff_mul_le hq).2 (by rw [Nat.mul_comm]; exact h)
    · have hn := (addIff_16 r.2 e ((e + q - 1 - r) / q - 1)).1
        (Nat.sub_lt (Nat.zero_lt_of_lt hj) Nat.one_pos)
      have hle := Nat.mul_le_mul_left q (Nat.le_sub_one_of_lt hj)
      have hdegImpl := Nat.mul_le_mul_right q (natDegreeLeN g 1 ((e + q - 1 - r) / q - 1 - j))
      refine ⟨X ^ (r : ℕ) * expand K q (rowPolynomial g 1 ^ ((e + q - 1 - r) / q - 1 - j)), ?_, ?_⟩
      · refine degreeStrictBound (natDegree_X_pow_le _) (e := q * ((e + q - 1 - r) / q - 1 - j) + 1)
          (degreeLtE ?_) ?_
        · rw [natDegree_expand, Nat.mul_comm q]
          omega
        · rw [mul_tsub]
          omega
      · rw [expandIdentity_3, linearIndependentMemSubmodule, map_mul, map_pow (expand K q) (rowPolynomial g 0), ← hl, ← pow_mul]
        ring

end submoduleInProof_28
end BinaryForms
end ArithmeticProofFramework
