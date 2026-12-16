import P.NumberFieldHouses.EffectiveCurveHeights.MapRingHomIrreducible
import P.NumberFieldHouses.EffectiveCurveHeights.EvalWittVector

noncomputable section
namespace Arithmetic.IntegralPoints
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SigDepTheory (elimInrDep_2 wittVectorEqAevalIdentity renameMemSubmoduleDep finsuppIdentity_5)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)
open D (notAlgebraicIndependent arithmeticInProof_34 renameDep qMemDep_2 depBound prodMemDep qMemSubmoduleDep_9 submoduleDepMembership_4 depIdentity_25 renameMemDep_2
  wittVector_86 renameDepIdentity_2 renameDepMemSubmoduleDep renameDepEqGrpOver)

namespace UniformBoundsAlgebraicNumbers
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ} {R : Type} [CommRing R]

def evalWittVector_10 (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R) (i : Fin d) :
    Pt p (Fin 2) (idealMvPowerSeries K fun _ : Fin 5 => 2) :=
  fun q => eval₂ (WittVector.map C) (aevalIdentity p notAlgebraicIndependent K) (MvPolynomial.map (σ i) (ρ q))

def evalWittVector_9 (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R) :
    Pt p (Fin 2 × Fin d) (idealMvPowerSeries K fun _ : Fin 5 × Fin d => 2) :=
  fun q => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => aevalIdentity p (arithmeticInProof_34 d) K (l, q.2)) (ρ q.1)

theorem renameDepIdentity (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R) (i : Fin d) :
    Pt.map (renameDep K i : idealMvPowerSeries K notAlgebraicIndependent →+* idealMvPowerSeries K (arithmeticInProof_34 d)) (evalWittVector_10 σ ρ i) = fun j => evalWittVector_9 σ ρ (j, i) := by
  funext j
  simp only [Pt.map, evalWittVector_10, evalWittVector_9]
  rw [eval₂_comp_left, eval₂_map, wittVector_86]
  congr 1
  funext l
  exact wittVectorEqAevalIdentity (φ := fun l : Fin 5 => (l, i)) (naturalInProof_37 := notAlgebraicIndependent) (dep := arithmeticInProof_34 d) (fun _ => rfl) l

theorem submoduleBound_60 (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R) (i : Fin d) {k k' : ℕ} (hk : k ≤ k') :
    (submoduleInProof_15 p K 2 k (evalWittVector_10 σ ρ i)).map (renameDep K i).toLinearMap ≤ submoduleInProof_15 p K 2 k' (evalWittVector_9 σ ρ) := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  have hk' : (k : ℝ) ≤ k' := by exact_mod_cast hk
  refine Submodule.mem_map.2 ⟨rename (elimInrDep_2 (fun j : Fin 2 => (j, i)) (naturalInProof_37 := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨renameMemDep_2 (ω := 1) _ _ hA'.1, renameMemSubmoduleDep (ω := 1) _ (qMemDep_2 hA'.2 hk')⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [subfieldIdentity, renameDepIdentity]
  exact (DFunLike.congr_fun (depIdentity_25 (naturalInProof_37 := fun _ : Fin 2 => 2) (dep := fun _ : Fin 2 × Fin d => 2)
    (fun j : Fin 2 => (j, i)) (fun _ => rfl) (evalWittVector_9 σ ρ)) A).symm

theorem renameDepMemSubmodule (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R)
    (n k primeWittVector_2 : ℕ) (hk : primeWittVector_2 ≤ k) (i : Fin d) {P : idealMvPowerSeries K notAlgebraicIndependent}
    (hP : P ∈ (Submodule.span K {grpOver p notAlgebraicIndependent K (X 0) ^ (n + 1)} ⊔ submoduleInProof_15 p K 2 primeWittVector_2 (evalWittVector_10 σ ρ i)) *
      submoduleDep p notAlgebraicIndependent K 1 primeWittVector_2) :
    renameDep K i P ∈ Submodule.span K {grpOver p (arithmeticInProof_34 d) K (X (0, i)) ^ (n + 1)} * submoduleDep p (arithmeticInProof_34 d) K 1 primeWittVector_2 ⊔
      submoduleInProof_15 p K 2 k (evalWittVector_9 σ ρ) * submoduleDep p (arithmeticInProof_34 d) K 1 primeWittVector_2 := by
  rw [← Submodule.sup_mul]
  have h1 : Submodule.span K {grpOver p notAlgebraicIndependent K (X 0) ^ (n + 1)} ⊔ submoduleInProof_15 p K 2 primeWittVector_2 (evalWittVector_10 σ ρ i) ≤
      (Submodule.span K {grpOver p (arithmeticInProof_34 d) K (X (0, i)) ^ (n + 1)} ⊔ submoduleInProof_15 p K 2 k (evalWittVector_9 σ ρ)).comap
        (renameDep K i).toLinearMap := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow, renameDepEqGrpOver]
      exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    · exact (Submodule.map_le_iff_le_comap.1 (submoduleBound_60 σ ρ i hk)).trans
        (Submodule.comap_mono le_sup_right)
  have h2 : (Submodule.span K {grpOver p notAlgebraicIndependent K (X 0) ^ (n + 1)} ⊔ submoduleInProof_15 p K 2 primeWittVector_2 (evalWittVector_10 σ ρ i)) *
      submoduleDep p notAlgebraicIndependent K 1 primeWittVector_2 ≤ ((Submodule.span K {grpOver p (arithmeticInProof_34 d) K (X (0, i)) ^ (n + 1)} ⊔
        submoduleInProof_15 p K 2 k (evalWittVector_9 σ ρ)) * submoduleDep p (arithmeticInProof_34 d) K 1 primeWittVector_2).comap (renameDep K i).toLinearMap :=
    Submodule.mul_le.2 fun u hu v hvImpl => by
      rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
      exact Submodule.mul_mem_mul (h1 hu) (renameDepMemSubmoduleDep (ω := 1) i hvImpl)
  exact h2 hP

end UniformBoundsAlgebraicNumbers
open UniformBoundsAlgebraicNumbers

theorem existsIntermediateField {d k p n c : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p))) (ρ : Fin 2 → MvPolynomial (Fin 5) R) (z : Fin 5 → R) (ω : Fin 5 → ℝ)
    {realInProof_74 : ℝ} (hτ : 0 ≤ realInProof_74) (coreInProof : n + 1 ≤ c) (hk : 2 * d * c ≤ k)
    (hP : ∀ i, ∃ P : idealMvPowerSeries (PrimeFieldClosure p) notAlgebraicIndependent, P ∈ submoduleDep p notAlgebraicIndependent (PrimeFieldClosure p) 1 c ∧ P ∈ submoduleDep p notAlgebraicIndependent (PrimeFieldClosure p) ω n ∧
      P ∈ (Submodule.span (PrimeFieldClosure p) {grpOver p notAlgebraicIndependent (PrimeFieldClosure p) (X 0) ^ (n + 1)} ⊔ submoduleInProof_15 p (PrimeFieldClosure p) 2 c (evalWittVector_10 σ ρ i)) *
        submoduleDep p notAlgebraicIndependent (PrimeFieldClosure p) 1 c ∧
      ev (PrimeFieldClosure p) notAlgebraicIndependent (fun l => σ i (z l)) P ≠ 0) :
    ∃ TwoFamGenSymData ∈ null (ι := Fin 5 × Fin d) (κ := Fin 2 × Fin d) (φ := Unit) p (PrimeFieldClosure p) 2 k (evalWittVector_9 σ ρ)
        (fun q => realInProof_74 * ω q.1) (fun _ => d * n * realInProof_74) (fun _ _ => (∏ i, grpOver p _ _ (X ((0 : Fin 5), i))) ^ (n + 1)) 1,
      ev (PrimeFieldClosure p) (fun _ : Fin 5 × Fin d => 2) (fun q => σ q.2 (z q.1)) TwoFamGenSymData ≠ 0 := by
  classical
  choose P hP1 hP2 hdimLe modularGroup using hP
  have hMulEqBy_72 : (d : ℝ) * c ≤ k := by
    have : d * c ≤ k := (Nat.mul_le_mul_right c (by omega : d ≤ 2 * d)).trans hk
    exact_mod_cast this
  have hMulEqBy_108 : (d : ℝ) * (2 * c) ≤ k := by
    have : d * (2 * c) ≤ k := by rw [← mul_assoc, mul_comm d 2]; exact hk
    exact_mod_cast this
  refine ⟨∏ i, renameDep (PrimeFieldClosure p) i (P i), ?_, ?_⟩
  · have hdegImpl : ∏ i, renameDep (PrimeFieldClosure p) i (P i) ∈ submoduleDep p (arithmeticInProof_34 d) (PrimeFieldClosure p) 1 k := by
      refine qMemDep_2 (prodMemDep _ _ (fun _ => (c : ℝ)) fun i _ => renameDepMemSubmoduleDep (ω := 1) i (hP1 i)) ?_
      simpa using hMulEqBy_72
    have hwt : ∏ i, renameDep (PrimeFieldClosure p) i (P i) ∈
        submoduleDep p (arithmeticInProof_34 d) (PrimeFieldClosure p) (fun q => realInProof_74 * ω q.1) (d * n * realInProof_74) := by
      refine qMemDep_2 (prodMemDep _ _ (fun _ => realInProof_74 * (n : ℝ)) fun i _ =>
        renameDepMemSubmoduleDep (ω := fun q => realInProof_74 * ω q.1) i (qMemSubmoduleDep_9 hτ (hP2 i))) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by ring)
    have hmainImpl : ∏ i, renameDep (PrimeFieldClosure p) i (P i) ∈
        (Submodule.span (PrimeFieldClosure p) {(∏ i : Fin d, grpOver p (arithmeticInProof_34 d) (PrimeFieldClosure p) (X (0, i))) ^ (n + 1)} ⊔
          submoduleInProof_15 p (PrimeFieldClosure p) 2 k (evalWittVector_9 σ ρ)) * submoduleDep p (arithmeticInProof_34 d) (PrimeFieldClosure p) 1 k := by
      have hA : ∀ i : Fin d, Submodule.span (PrimeFieldClosure p) {grpOver p (arithmeticInProof_34 d) (PrimeFieldClosure p) (X (0, i)) ^ (n + 1)} ≤
          submoduleDep p (arithmeticInProof_34 d) (PrimeFieldClosure p) 1 ((n + 1 : ℕ) : ℝ) := by
        intro i
        rw [Submodule.span_le, Set.singleton_subset_iff]
        have hx : grpOver p (arithmeticInProof_34 d) (PrimeFieldClosure p) (X (0, i)) ∈ submoduleDep p (arithmeticInProof_34 d) (PrimeFieldClosure p) 1 ((1 : ℕ) : ℝ) :=
          SigDepTheory.qMemSubmoduleDep (grpOverMemSubmoduleDep (fun _ => by norm_num) (isHomogeneous_X _ _))
        simpa using powMemDep hx (n + 1)
      have hy := fun i : Fin d => renameDepMemSubmodule σ ρ n k c
        ((Nat.le_mul_of_pos_left c (by have := i.pos; omega : 0 < 2 * d)).trans hk) i (hdimLe i)
      have hc : ∀ i : Fin d, renameDep (PrimeFieldClosure p) i (P i) ∈ submoduleDep p (arithmeticInProof_34 d) (PrimeFieldClosure p) 1 (c : ℝ) :=
        fun i => renameDepMemSubmoduleDep (ω := 1) i (hP1 i)
      have h0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
      have hAddBound_15 : ((n + 1 : ℕ) : ℝ) + c ≤ 2 * c := by
        have : ((n + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast coreInProof
        linarith
      have key := (submoduleDepMembership_4 _ _ _ hAddBound_15 (by linarith : (c : ℝ) ≤ 2 * c)
        (by linarith : (c : ℝ) ≤ 2 * c) hA hy hc Finset.univ).2
      rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
      exact SetLike.le_def.1 (sup_le
        (Submodule.mul_le.2 fun u hu v hvImpl => Submodule.mul_mem_mul (Submodule.mem_sup_left hu) (depBound hMulEqBy_72 hvImpl))
        (Submodule.mul_le.2 fun u hu v hvImpl => Submodule.mul_mem_mul (Submodule.mem_sup_right hu)
          (depBound hMulEqBy_108 hvImpl))) key
    simp only [null, bot_sup_eq, sup_bot_eq]
    exact Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hdegImpl, hwt⟩, Submodule.mem_iInf _ |>.2 fun _ => hmainImpl⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [renameDepIdentity_2]; exact modularGroup i


theorem keyMvPolynomial_3 : MatrixZModMapRingHomCondition := by
  intro a N R S _ _ φ G m0 q
  have key : mvPolynomialInProof_125 a N (G.map (Polynomial.mapRingHom φ)) = MvPolynomial.map φ (mvPolynomialInProof_125 a N G) := by
    unfold mvPolynomialInProof_125
    rw [Polynomial.sum_eq_of_subset (p := G.map (Polynomial.mapRingHom φ)) _ (fun _ => by simp)
      (Polynomial.support_map_subset _ _), Polynomial.sum_def, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom,
      Polynomial.sum_eq_of_subset (p := (G.coeff i).map φ) _ (fun _ => by simp) (Polynomial.support_map_subset _ _),
      Polynomial.sum_def, map_sum]
    exact Finset.sum_congr rfl fun j _ => by simp
  fin_cases q
  · simp only [matrixZMod, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [key, map_rename]
  · simp [matrixZMod]

end Arithmetic.IntegralPoints
