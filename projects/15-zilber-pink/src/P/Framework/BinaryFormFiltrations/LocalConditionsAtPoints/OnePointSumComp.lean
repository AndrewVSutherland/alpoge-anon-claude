module
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SubmoduleIdentity

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
namespace SubVecMulTheory
open RadialMetricAction IsCompleteCAT0 BinaryForms SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

abbrev subInProof_112 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R q : ℕ) : M.Sub (MatrixCoeffCarrier q) :=
  submoduleIdentity q (submoduleInProof_28.maximalIdealMembership g fun j => z.step (R - j))

theorem rangeIdentity_145 {e : ℕ} {A : M.Sub (Fin e)} {a : ℕ → ℝ} (h : rank A = ∑ j ∈ Finset.range e, a j) :
    subInProof_50 A = ∑ j ∈ Finset.range e, (M.mass - a j) := by
  rw [subInProof_50, h, rank_top_eq_card_mul_mass, Fintype.card_fin, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

theorem mulIdentity_666 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : IsIntegerStepWithin z R) {q : ℕ}
    (hq : 2 * R ≤ q) : subInProof_50 (subInProof_112 g z R q) = q * onePoint_11 z R - onePoint_10 z R := by
  refine (submoduleIdentityEqRange _ _).trans ((Finset.sum_congr rfl fun d _ => rangeIdentity_145 ?_).trans (rangeEqMul hz hq))
  rw [submoduleInProof_28.maximalIdealMembership, ComapEqTruncTheory.subInfBotEq (ComapEqTruncTheory.comapSubmoduleEqBot_2 (matrixNeZero_2 hg _)), sumIdentity_7,
    Fin.sum_univ_eq_sum_range (fun j => rank (z.step (R - j)))]

variable [Infinite K]

theorem sumIdentity_236 {k : ℕ} (D : Data M k) {s : K × K} (hs : s ≠ 0) {q : ℕ} (hq : 2 * D.sumR ≤ q) :
    ∑ v, subInProof_50 (subInProof_112 (D.g v) (D.z v) (D.R v) q) - subInProof_50 (⨅ v, subInProof_112 (D.g v) (D.z v) (D.R v) q) =
      onePoint_10 (D.saturatedFiltration.fiber s) D.sumR - ∑ v, onePoint_10 (D.z v) (D.R v) := by
  have hR v : 2 * D.R v ≤ q :=
    (Nat.mul_le_mul_left 2 (Finset.single_le_sum (by simp) (Finset.mem_univ v))).trans hq
  rw [Finset.sum_congr rfl fun v _ => mulIdentity_666 (D.det v) (D.int v) (hR v), submoduleIdentityIdentity, submoduleIdentityEqRange]
  simp only [show ∀ e, (⨅ v, submoduleInProof_28.maximalIdealMembership (D.g v) (fun j => (D.z v).step (D.R v - j)) e) = D.sections e from fun _ => rfl]
  rw [Finset.sum_congr rfl fun d _ => rangeIdentity_145 (D.rangeIdentity_12 hs (d + 1)), rangeEqMul (D.onePointInfty hs) hq]
  rw [show onePoint_11 (D.saturatedFiltration.fiber s) D.sumR = ∑ v, onePoint_11 (D.z v) (D.R v) by simp only [onePoint_11, D.sumIdentity_3 hs, Data.sumR,
    Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_mul], Finset.sum_sub_distrib, Finset.mul_sum]
  ring

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

omit [Infinite K] in
theorem cardEqAdd_11 : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])

theorem matrixEqOnePoint {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, IsIntegerStepWithin (y t) R) {q : ℕ}
    (hq : 2 * ((p + 1) * R) ≤ q) :
    ∑ t, subInProof_50 (subInProof_112 (toZeroMatrix (onePointEmbedding p t)) (y t) R q) - subInProof_50 (⨅ t, subInProof_112 (toZeroMatrix (onePointEmbedding p t)) (y t) R q) =
      onePoint_10 (onePointData (onePoint_7 p K) (onePoint_6 p y) R OnePoint.infty) ((p + 1) * R) - ∑ t, onePoint_10 (y t) R := by
  classical
  let σ : OnePoint (ZMod p) ≃ ↥(onePoint_7 p K) := Equiv.ofBijective
    (fun t => ⟨onePointEmbedding p t, Finset.mem_map_of_mem _ (Finset.mem_univ t)⟩)
    ⟨fun t t' h => (onePointEmbedding p).injective (congrArg Subtype.val h), fun w => by
      obtain ⟨t, -, ht⟩ := Finset.mem_map.1 w.2
      exact ⟨t, Subtype.ext ht⟩⟩
  let e : Fin (onePoint_7 p K).card ≃ OnePoint (ZMod p) := (onePoint_7 p K).equivFin.symm.trans σ.symm
  have he v : ((onePoint_7 p K).equivFin.symm v).1 = onePointEmbedding p (e v) := (congrArg Subtype.val (σ.apply_symm_apply _)).symm
  set D := dataOfPoints (onePoint_7 p K) (onePoint_6 p y) R with hD
  have hg v : D.g v = toZeroMatrix (onePointEmbedding p (e v)) := by simp only [D, dataOfPoints, he]
  have hz v : D.z v = y (e v) := by
    simp only [D, dataOfPoints, he, onePoint_6, Function.leftInverse_invFun (onePointEmbedding p).injective (e v), (hy (e v)).zIdentity]
  have hR v : D.R v = R := rfl
  have hCardLeR : D.sumR = (p + 1) * R := by
    change ∑ _ : Fin (onePoint_7 p K).card, R = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, onePoint_7, Finset.card_map, Finset.card_univ,
      cardEqAdd_11]
  have key := sumIdentity_236 D (valueNeZero_4 (OnePoint.infty : OnePoint K)) (q := q) (by rw [hCardLeR]; exact hq)
  simp only [hg, hz, hR, hCardLeR] at key
  rw [onePointData, ← hD]
  convert key using 2 <;> try exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  · exact congrArg subInProof_50 (e.iInf_comp (g := fun t => subInProof_112 (toZeroMatrix (onePointEmbedding p t)) (y t) R q)).symm
  · push_cast; ring

end SubVecMulTheory
end ArithmeticProofFramework.ResidueGeometry
