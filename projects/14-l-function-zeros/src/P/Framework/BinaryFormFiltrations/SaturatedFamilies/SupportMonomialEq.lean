module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Frobenius
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.CountEqProd
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubEqTop

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
theorem matrixIdentity_35 (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    (symPowMatrix g e).map φ = symPowMatrix (g.map φ) e := ValInjValAddNatTheory.matrixIdentity_35 φ g e
theorem matrixIdentity_69 (φ : A →+* B) (p : A × A) (e : ℕ) : (monomialRow p e).map φ = monomialRow (φ p.1, φ p.2) e := by
  ext; simp [monomialRow]
theorem matrixIdentity_66 (φ : A →+* B) (q : A[X]) (e e' : ℕ) : (polyMulMatrix q e e').map φ = polyMulMatrix (q.map φ) e e' := by
  ext; simp only [Matrix.map_apply, polyMulMatrix, coeff_mul_X_pow', coeff_map]; split_ifs <;> simp
theorem matrixIdentity_130 (φ : A →+* B) (α β : A) (e : ℕ) : (linearMulMatrix α β e).map φ = linearMulMatrix (φ α) (φ β) e := by
  ext; simp only [Matrix.map_apply, linearMulMatrix]; split_ifs <;> simp
theorem matrixIdentity_30 (α β : A) (e : ℕ) : linearMulMatrix α β e = polyMulMatrix (C α * X + C β) e (e + 1) := by
  ext i j; simp [linearMulMatrix, polyMulMatrix, add_mul, mul_assoc, ← pow_succ', coeff_C_mul, coeff_X_pow]
theorem matrixEqOne_3 (e : ℕ) : symPowMatrix (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := ValInjValAddNatTheory.matrixEqOne_3 e
theorem matrixIdentity_16 (g γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    symPowMatrix (g * γ) e = symPowMatrix γ e * symPowMatrix g e := ValInjValAddNatTheory.matrixIdentity_16 g γ e
theorem matrixIdentity_38 (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : monomialRow p e * symPowMatrix γ e =
    monomialRow (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := ValInjValAddNatTheory.matrixIdentity_38 γ p e
end Ring
theorem matrixNeZero_2 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) : (symPowMatrix g e).det ≠ 0 :=
  ValInjValAddNatTheory.matrixNeZero_2 hg e
theorem matrixEqOne_2 (s : OnePoint K) : (toZeroMatrix s).det = 1 := by
  cases s <;> simp [toZeroMatrix, Matrix.det_fin_two]
theorem valueNeZero_4 (s : OnePoint K) : homogeneousCoords s ≠ 0 := by
  cases s <;> simp [homogeneousCoords, Prod.ext_iff]
theorem onePointAddNegEqZeroEq (s : OnePoint K) : onePointMatrix (toZeroMatrix s) = homogeneousCoords s ∨ onePointMatrix (toZeroMatrix s) = -homogeneousCoords s := by
  cases s <;> simp [onePointMatrix, toZeroMatrix, homogeneousCoords]
theorem matrixIff_5 (v s : OnePoint K) :
    toZeroMatrix v 0 0 * (homogeneousCoords s).1 + toZeroMatrix v 0 1 * (homogeneousCoords s).2 = 0 ↔ v = s := by
  cases v <;> cases s <;> simp [toZeroMatrix, homogeneousCoords, add_neg_eq_zero, eq_comm]
theorem cDistinct {p : K × K} (hp : p ≠ 0) : ∃ (s : OnePoint K) (c : K), c ≠ 0 ∧ p = c • homogeneousCoords s := by
  by_cases h : p.2 = 0
  · refine ⟨OnePoint.infty, p.1, fun h1 => hp (Prod.ext h1 h),
      Prod.ext (by simp [homogeneousCoords]) (by simp [homogeneousCoords, h])⟩
  · exact ⟨(p.1 / p.2 : K), p.2, h, Prod.ext (by simp [homogeneousCoords, mul_div_cancel₀ _ h]) (by simp [homogeneousCoords])⟩
theorem depIdentityEq [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) : ∃ c : K, c ≠ 0 ∧
    (γ 0 0 * (homogeneousCoords s).1 + γ 0 1 * (homogeneousCoords s).2, γ 1 0 * (homogeneousCoords s).1 + γ 1 1 * (homogeneousCoords s).2) = c • homogeneousCoords (γ • s) := by
  have hd := γ.det_ne_zero
  rw [Matrix.det_fin_two] at hd
  cases s with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    by_cases h : γ 1 0 = 0
    · exact ⟨γ 0 0, fun h0 => hd (by simp [h, h0]), by simp [h, homogeneousCoords]⟩
    · exact ⟨γ 1 0, h, by simp [h, homogeneousCoords, mul_div_cancel₀ _ h]⟩
  | coe a =>
    rw [OnePoint.smul_some_eq_ite]
    by_cases h : γ 1 0 * a + γ 1 1 = 0
    · refine ⟨γ 0 0 * a + γ 0 1, fun h0 => hd ?_, by simp [h, homogeneousCoords]⟩
      linear_combination γ 0 0 * h - γ 1 0 * h0
    · exact ⟨γ 1 0 * a + γ 1 1, h, by simp [h, homogeneousCoords, mul_div_cancel₀ _ h]⟩
private theorem xEqZero_34 {q : K[X]} (hq : q ≠ 0) {e m : ℕ} (hm : q.natDegree ≤ m) (x : Fin e → K)
    (hx : (polyMulMatrix q e (e + m)).mulVec x = 0) : x = 0 := by
  obtain ⟨f, hf, rfl⟩ := ValInjValAddNatTheory.degreeEqProdGt x
  rw [ValInjValAddNatTheory.matrixEqProdGt q hf] at hx
  have h0 : q * f = 0 := ValInjValAddNatTheory.fIdentity_4 (ValInjValAddNatTheory.degreeLtAdd hm hf)
    (by simp) (hx.trans (funext fun _ => by simp [ValInjValAddNatTheory.prodGt]))
  rw [(mul_eq_zero.1 h0).resolve_left hq]; funext; simp [ValInjValAddNatTheory.prodGt]
theorem submoduleSystemSub_5 {q : K[X]} (hq : q ≠ 0) (e m : ℕ) (hm : q.natDegree ≤ m) :
    SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) (polyMulMatrix q e (e + m)) ⊥ = ⊥ :=
  SubmoduleSystem.Sub.comapSubmoduleEqBot_4 (xEqZero_34 hq hm)
theorem submoduleSystemSub_2 {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) (monomialRow p (e + 1)) ⊥ = SubmoduleSystem.Sub.map (linearMulMatrix p.2 (-p.1) e) ⊤ := by
  have hl : C p.2 * X + C (-p.1) ≠ 0 := fun h => hp (Prod.ext (by simpa using congrArg (coeff · 0) h)
    (by simpa using congrArg (coeff · 1) h))
  have h0 : monomialRow p (e + 1) * linearMulMatrix p.2 (-p.1) e = 0 := by
    ext u j
    have e1 : ∀ i : Fin (e + 1), ((i : ℕ) = j + 1 ↔ i = j.succ) := fun i => by simp [Fin.ext_iff]
    have e2 : ∀ i : Fin (e + 1), ((i : ℕ) = j ↔ i = j.castSucc) := fun i => by simp [Fin.ext_iff]
    simp only [Matrix.mul_apply, monomialRow, linearMulMatrix, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, e1, e2,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.val_succ, Fin.val_castSucc, Matrix.zero_apply]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt j.2
    have a1 : e + 1 - 1 - (j + 1) = k := by omega
    have a2 : e + 1 - 1 - j = k + 1 := by omega
    rw [a1, a2]; ring
  have ht : Function.Surjective (monomialRow p (e + 1)).mulVec := by
    intro c
    by_cases h2 : p.2 = 0
    · have h1 : p.1 ≠ 0 := fun h1 => hp (Prod.ext h1 h2)
      exact ⟨Pi.single (Fin.last e) (c () / p.1 ^ e), funext fun ⟨⟩ => by simp [monomialRow]; field_simp⟩
    · exact ⟨Pi.single 0 (c () / p.2 ^ e), funext fun ⟨⟩ => by simp [monomialRow]; field_simp⟩
  have hs : ∀ y, (linearMulMatrix p.2 (-p.1) e).mulVec y = 0 → y = 0 := fun y hy =>
    xEqZero_34 hl natDegree_linear_le y (by rwa [matrixIdentity_30] at hy)
  exact SubmoduleSystem.Sub.comapSubmoduleEqTop_2 h0 (ValInjValAddNatTheory.xIdentity_61 h0 hs ht (by simp))
theorem matrixInProof_160 {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (matrixInProof_15 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ) (e : ℕ) :
    let J : Matrix (Σ v, Fin (q v)) (Fin (e + ∑ v, q v)) K := fun i j => matrixInProof_66 (g i.1) (q i.1) _ i.2 j
    SubmoduleSystem.Sub.map (M := M.toSubmoduleSystem) J ⊤ = ⊤ ∧
      SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) J ⊥ = SubmoduleSystem.Sub.map (polyMulMatrix (∏ v, rowPolynomial (g v) 0 ^ q v) e _) ⊤ := by
  intro J
  have hJImpl : ∀ x, J.mulVec x = 0 ↔ ∀ v, (matrixInProof_66 (g v) (q v) (e + ∑ w, q w)).mulVec x = 0 := fun x =>
    ⟨fun h v => funext fun i => congrFun h ⟨v, i⟩, fun h => funext fun ⟨v, i⟩ => congrFun (h v) i⟩
  have hex : ∀ x, J.mulVec x = 0 → ∃ y, (polyMulMatrix (∏ v, rowPolynomial (g v) 0 ^ q v) e (e + ∑ w, q w)).mulVec y = x := by
    intro x hx
    obtain ⟨f, hf, rfl⟩ := ValInjValAddNatTheory.degreeEqProdGt x
    obtain ⟨u, hu, rfl⟩ := ValInjValAddNatTheory.countEqProd hg q matrixInProof_15 hf ((hJImpl _).1 hx)
    exact ⟨_, ValInjValAddNatTheory.matrixEqProdGt _ hu _⟩
  have h0 : J * polyMulMatrix (∏ v, rowPolynomial (g v) 0 ^ q v) e (e + ∑ w, q w) = 0 := by
    ext r c
    obtain ⟨u, hu, hc⟩ := ValInjValAddNatTheory.degreeEqProdGt (Pi.single c (1 : K))
    have := congrFun ((hJImpl ((polyMulMatrix (∏ v, rowPolynomial (g v) 0 ^ q v) e _).mulVec (Pi.single c 1))).2 fun v => by
      rw [hc, ValInjValAddNatTheory.matrixEqProdGt _ hu]; exact ValInjValAddNatTheory.matrixEqZero_52 hg q hu v) r
    rw [Matrix.mulVec_mulVec] at this
    simpa [Matrix.mulVec_single] using this
  exact ⟨SubmoduleSystem.Sub.subEqTop_10 (ValInjValAddNatTheory.surjectiveMulVec_2 hex (by simp)),
    SubmoduleSystem.Sub.comapSubmoduleEqTop_2 h0 hex⟩

namespace Frobenius
variable (Λ : Frobenius K)
theorem sIdentity_5 (f : ℕ) (s : OnePoint K) : Λ.up f (Λ.down f s) = s := by
  cases s <;> simp [up, down, (Function.LeftInverse.iterate Λ.φ.apply_symm_apply f) _]
theorem sIdentity_7 (f : ℕ) (s : OnePoint K) : Λ.down f (Λ.up f s) = s := by
  cases s <;> simp [up, down, (Function.LeftInverse.iterate Λ.φ.symm_apply_apply f) _]
@[simp] theorem sIdentity_9 (s : OnePoint K) : Λ.down 0 s = s := by
  cases s <;> simp [down]
@[simp] theorem ackMembershipEqS (f : ℕ) (s : OnePoint K) : (ackMembership K).down f s = s := by
  cases s <;> simp [down, ackMembership]
theorem addIdentity_84 (f : ℕ) (s : OnePoint K) : Λ.up 1 (Λ.down (f + 1) s) = Λ.down f s := by
  have h : ∀ x, Λ.φ (Λ.φ.symm^[f] (Λ.φ.symm x)) = Λ.φ.symm^[f] x := fun x => by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', RingEquiv.apply_symm_apply]
  cases s <;> simp [up, down, h]
theorem inftyCommuteEq (f e : ℕ) (s : OnePoint K) : Λ.down f (Λ.up e s) = Λ.up e (Λ.down f s) := by
  have hc : Function.Commute Λ.φ.symm Λ.φ := fun x => by simp
  cases s <;> simp [up, down, (hc.iterate_iterate f e).eq]
theorem supportMonomialEq_2 (s : OnePoint K) : homogeneousCoords (Λ.up 1 s) = (Λ.φ (homogeneousCoords s).1, Λ.φ (homogeneousCoords s).2) := by
  cases s <;> simp [up, homogeneousCoords]
end Frobenius
end BinaryForms
end ArithmeticProofFramework
