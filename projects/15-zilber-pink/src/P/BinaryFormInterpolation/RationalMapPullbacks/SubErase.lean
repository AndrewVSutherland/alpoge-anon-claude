module

public import P.BinaryFormInterpolation.RationalMapPullbacks.SubmoduleSystemLeAdd
public import P.BinaryFormInterpolation.RationalMapPullbacks.EIdentity
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.CountEqProd

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ResidueGeometry BinaryForms DetFinTwoValSuccTheory

open Polynomial in
def subInProof_47 {A : ArithmeticGaussianGeometry} {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (s : Fin k → ℕ) : ℚ[X] :=
  ∏ v, (C (E.g v 0 0) * X + C (E.g v 0 1)) ^ s v

theorem submoduleSystemIdentity_6 {A : ArithmeticGaussianGeometry} {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) :
    SubmoduleSystem.Sub.comap (BinaryForms.polyMulMatrix (subInProof_47 E s) e (e + ∑ v, s v)) (subInProof_20 E s (n + 1) (e + ∑ v, s v)) =
      subInProof_20 E s n e := by
  classical
  have hinf : ∀ X : Fin k → A.M.Sub (Fin (e + ∑ v, s v)),
      SubmoduleSystem.Sub.comap (BinaryForms.polyMulMatrix (subInProof_47 E s) e (e + ∑ v, s v)) (⨅ v, X v) =
        ⨅ v, SubmoduleSystem.Sub.comap (BinaryForms.polyMulMatrix (subInProof_47 E s) e (e + ∑ v, s v)) (X v) := by
    intro X
    ext x
    show arithmeticAction A.M.W _ x ∈ (⨅ v, X v).1 ↔ x ∈ (⨅ v, SubmoduleSystem.Sub.comap _ (X v)).1
    rw [ComapEqTruncTheory.iffKeyInf, ComapEqTruncTheory.iffKeyInf]
    rfl
  unfold subInProof_20
  rw [hinf]
  congr 1
  funext v
  have elimNode : ∀ (a : ℤ) (e' : ℕ),
      subInProof_26 E v a e' = existsIdealMvPolynomial (E.g v) (fun j : ℕ => (E.z v).step ((a : ℝ) - (j : ℝ))) e' := fun _ _ => rfl
  rw [elimNode, elimNode]
  have hmono : ∀ a : ℤ, Monotone fun j : ℕ => (E.z v).step ((a : ℝ) - (j : ℝ)) := by
    intro a i j hij
    apply (E.z v).anti
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have hprodImpl : subInProof_47 E s =
      rowPolynomial (E.g v) 0 ^ s v * ∏ w ∈ Finset.univ.erase v, rowPolynomial (E.g w) 0 ^ s w :=
    (Finset.mul_prod_erase _ (fun w => rowPolynomial (E.g w) 0 ^ s w) (Finset.mem_univ v)).symm
  have hsum : ∑ w, s w = s v + ∑ w ∈ Finset.univ.erase v, s w :=
    (Finset.add_sum_erase _ s (Finset.mem_univ v)).symm
  have hp : (∏ w ∈ Finset.univ.erase v, rowPolynomial (E.g w) 0 ^ s w).natDegree + e ≤
      e + ∑ w ∈ Finset.univ.erase v, s w := by
    have h1 := Polynomial.natDegree_prod_le (Finset.univ.erase v) (fun w => rowPolynomial (E.g w) 0 ^ s w)
    have h2 : ∑ w ∈ Finset.univ.erase v, (rowPolynomial (E.g w) 0 ^ s w).natDegree ≤
        ∑ w ∈ Finset.univ.erase v, s w :=
      Finset.sum_le_sum fun w _ => ValInjValAddNatTheory.natDegreeLeN _ 0 _
    omega
  have hoff : ∀ w ∈ Finset.univ.erase v, E.g v 0 0 * E.g w 0 1 - E.g v 0 1 * E.g w 0 0 ≠ 0 := by
    intro w hw
    exact sub_ne_zero.mpr (E.pairwise_point_ne (Ne.symm (Finset.ne_of_mem_erase hw)))
  rw [hprodImpl, ← ComapEqTruncTheory.eIdentity_2 _ hp (e + ∑ w, s w), ← SubmoduleSystem.Sub.comapEqV,
    subEqE (E.det v) (s v) _ (e + ∑ w ∈ Finset.univ.erase v, s w) (e + ∑ w, s w)
      (by omega),
    eIdentity_9 (E.det v) (fun i j hij => hmono _ (Nat.add_le_add_right hij (s v))) E.g s
      (Finset.univ.erase v) hoff e _ rfl]
  congr 1
  funext j
  congr 1
  push_cast
  ring

theorem sumLeRange {A : ArithmeticGaussianGeometry} {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (subInProof_20 E s (n + 1) (e + ∑ v, s v)) ≤
      FiniteMassSubmoduleSystem.rank (subInProof_20 E s n e) + ∑ v, ∑ i ∈ Finset.range (s v),
        FiniteMassSubmoduleSystem.rank ((E.z v).step (((n + 1 : ℤ) : ℝ) * s v - i)) := by
  classical
  have H := matrixInProof_160 (M := A.M) E.g E.det E.pairwise_point_ne s e
  dsimp only at H
  obtain ⟨-, hJImpl⟩ := H
  have hq : (∏ v, rowPolynomial (E.g v) 0 ^ s v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (ValInjValAddNatTheory.matrixMatrixNeZero (E.det v))
  have hdegImpl : (∏ v, rowPolynomial (E.g v) 0 ^ s v).natDegree ≤ ∑ v, s v :=
    (Polynomial.natDegree_prod_le _ _).trans
      (Finset.sum_le_sum fun v _ => ValInjValAddNatTheory.natDegreeLeN _ 0 _)
  have ht := submoduleSystemSub_5 (M := A.M) hq e (∑ v, s v) hdegImpl
  have hlg := ComapEqTruncTheory.comapSubmoduleInfCommEq ht hJImpl (subInProof_20 E s (n + 1) (e + ∑ v, s v))
  have hc : SubmoduleSystem.Sub.comap (polyMulMatrix (∏ v, rowPolynomial (E.g v) 0 ^ s v) e (e + ∑ v, s v))
      (subInProof_20 E s (n + 1) (e + ∑ v, s v)) = subInProof_20 E s n e := submoduleSystemIdentity_6 E s n e
  rw [hlg, hc, add_comm]
  gcongr
  set U : Fin k → ℕ → A.M.Sub Unit :=
    fun v j => (E.z v).step ((((n + 1) * (s v : ℤ) : ℤ) : ℝ) - (j : ℝ)) with hU
  have hmono : ∀ v, Monotone (U v) := by
    intro v i j hij
    apply (E.z v).anti
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have hle : SubmoduleSystem.Sub.map (fun i j => matrixInProof_66 (E.g i.1) (s i.1) (e + ∑ v, s v) i.2 j)
      (subInProof_20 E s (n + 1) (e + ∑ v, s v)) ≤
      ComapEqTruncTheory.subInProof_55 (fun v (i : Fin (s v)) => (⟨v, i⟩ : Σ w, Fin (s w)))
        (fun v => maximalIdealMembership (U v) (s v)) := by
    apply ComapEqTruncTheory.iffAppLe
    intro v
    have hsub : (Matrix.submatrix (fun i j => matrixInProof_66 (E.g i.1) (s i.1) (e + ∑ v, s v) i.2 j)
        (fun i : Fin (s v) => (⟨v, i⟩ : Σ w, Fin (s w))) id) = matrixInProof_66 (E.g v) (s v) (e + ∑ v, s v) := by
      ext i j; rfl
    rw [hsub]
    have hF : IsUnit (symPowMatrix (E.g v) (e + ∑ v, s v)).det := (matrixNeZero_2 (E.det v) _).isUnit
    have matrixInProof_954 : matrixInProof_66 (E.g v) (s v) (e + ∑ v, s v) * symPowMatrix (E.g v) (e + ∑ v, s v) =
        trunc ℚ (s v) (e + ∑ v, s v) := by
      unfold matrixInProof_66
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hF, Matrix.mul_one]
    calc SubmoduleSystem.Sub.map (matrixInProof_66 (E.g v) (s v) (e + ∑ v, s v)) (subInProof_20 E s (n + 1) (e + ∑ v, s v))
        ≤ SubmoduleSystem.Sub.map (matrixInProof_66 (E.g v) (s v) (e + ∑ v, s v))
            (subInProof_26 E v ((n + 1) * s v) (e + ∑ v, s v)) := SubmoduleSystem.Sub.monoIdentity _ (iInf_le _ v)
      _ = SubmoduleSystem.Sub.map (trunc ℚ (s v) (e + ∑ v, s v)) (maximalIdealMembership (U v) (e + ∑ v, s v)) := by
          show SubmoduleSystem.Sub.map _ (SubmoduleSystem.Sub.map (symPowMatrix (E.g v) _) (maximalIdealMembership (U v) _)) = _
          rw [SubmoduleSystem.Sub.hIdentity, matrixInProof_954]
      _ ≤ maximalIdealMembership (U v) (s v) := truncBound (hmono v) _ _
  refine (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe hle).trans (le_of_eq ?_)
  rw [ComapEqTruncTheory.sumIdentity_34 (f := fun v (i : Fin (s v)) => (⟨v, i⟩ : Σ w, Fin (s w))) Function.bijective_id]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold maximalIdealMembership
  rw [BinaryForms.sumIdentity_7, Fin.sum_univ_eq_sum_range (fun i => FiniteMassSubmoduleSystem.rank (U v i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hU]
  congr 2
  push_cast
  ring

theorem sumBound_131 {A : ArithmeticGaussianGeometry} {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}
    (hW : PrimeNeZeroCondition_2 E s W) (hk : 1 ≤ k) (n : ℤ) :
    FiniteMassSubmoduleSystem.rank (subInProof_20 E s n (2 * ∑ v, s v + 1)) ≤ (2 * ∑ v, s v + 1) * FiniteMassSubmoduleSystem.rank (W (n - 3)) := by
  classical
  have hstepImpl : ∀ (v : Fin k) (m : ℤ) (i : ℕ), i < s v →
      FiniteMassSubmoduleSystem.rank ((E.z v).step ((m : ℝ) * s v - i)) ≤ FiniteMassSubmoduleSystem.rank (W (m - 2)) := by
    intro v m i hi
    apply FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe
    have h1 : (E.z v).step ((m : ℝ) * s v - i) ≤ (E.z v).step (((m - 1 : ℤ) : ℝ) * s v) := by
      apply (E.z v).anti
      have : (i : ℝ) ≤ s v := by exact_mod_cast hi.le
      push_cast
      nlinarith
    have h2 := hW.ge v (m - 1)
    rw [show m - 1 - 1 = m - 2 by ring] at h2
    exact h1.trans h2
  have hsum : ∀ m : ℤ, n - 1 ≤ m →
      ∑ v, ∑ i ∈ Finset.range (s v), FiniteMassSubmoduleSystem.rank ((E.z v).step ((m : ℝ) * s v - i)) ≤
        (∑ v, (s v : ℝ)) * FiniteMassSubmoduleSystem.rank (W (n - 3)) := by
    intro m hm
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    calc ∑ i ∈ Finset.range (s v), FiniteMassSubmoduleSystem.rank ((E.z v).step ((m : ℝ) * s v - i))
        ≤ ∑ i ∈ Finset.range (s v), FiniteMassSubmoduleSystem.rank (W (n - 3)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          refine (hstepImpl v m i (Finset.mem_range.mp hi)).trans (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (hW.anti (by omega)))
      _ = (s v : ℝ) * FiniteMassSubmoduleSystem.rank (W (n - 3)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hbot : FiniteMassSubmoduleSystem.rank (subInProof_20 E s (n - 2) 1) ≤ FiniteMassSubmoduleSystem.rank (W (n - 3)) := by
    let v0 : Fin k := ⟨0, hk⟩
    have hle : subInProof_20 E s (n - 2) 1 ≤ subInProof_26 E v0 ((n - 2) * s v0) 1 := iInf_le _ v0
    refine (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe hle).trans ?_
    unfold subInProof_26
    rw [ComapEqTruncTheory.subInfBotEq (ComapEqTruncTheory.comapSubmoduleEqBot_2 (matrixNeZero_2 (E.det v0) 1)), BinaryForms.sumIdentity_7,
      Fin.sum_univ_one]
    apply FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe
    have h2 := hW.ge v0 (n - 2)
    rw [show n - 2 - 1 = n - 3 by ring] at h2
    convert h2 using 2
    push_cast
    simp
  have h1 := sumLeRange E s (n - 1) (∑ v, s v + 1)
  have h2 := sumLeRange E s (n - 2) 1
  rw [show n - 1 + 1 = n by ring] at h1
  rw [show n - 2 + 1 = n - 1 by ring, show 1 + ∑ v, s v = ∑ v, s v + 1 by ring] at h2
  rw [show 2 * ∑ v, s v + 1 = ∑ v, s v + 1 + ∑ v, s v by ring]
  have h3 := hsum n (by omega)
  have h4 := hsum (n - 1) le_rfl
  push_cast at h1 h2 h3 h4 ⊢
  nlinarith

end ZeroFreeHalfPlane
