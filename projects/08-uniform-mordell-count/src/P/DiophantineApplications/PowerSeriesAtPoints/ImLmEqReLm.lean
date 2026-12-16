module

public import P.DiophantineApplications.CurveFunctionFields.BasisDerivation
public import P.DiophantineApplications.CurveFunctionFields.HspanLinearMap
public import P.DiophantineApplications.PowerSeriesAtPoints.ResidualByPow

@[expose] public section

noncomputable section
namespace Corollaries.Curves
namespace MulEqLinearIndependentSmulTheory

open Polynomial IntermediateField Module

section Dual

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : MatrixIsSymmHermiteHermiteData k K)

theorem aevalEqAlgebraMap_26 (q : k[X]) :
    aeval 𝓑.t q = algebraMap k⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen k 𝓑.t) q) := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem traceEqAeval_23 (l a j : Fin (𝓑.m + 1)) :
    (Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.dual a * 𝓑.ω j) : K) = aeval 𝓑.t (𝓑.table l j a) := by
  have h : 𝓑.ω l * 𝓑.dual a * 𝓑.ω j = ∑ b, 𝓑.dual a * (aeval 𝓑.t (𝓑.table l j b) * 𝓑.ω b) := by
    rw [← Finset.mul_sum, ← 𝓑.mul_eq]
    ring
  rw [h, map_sum, IntermediateField.coe_sum]
  simp_rw [NumberFieldIsIntegralCondition.traceEqAeval_6, mul_comm (𝓑.dual a), 𝓑.traceEqRepr]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem dualEqAeval (l a : Fin (𝓑.m + 1)) :
    𝓑.ω l * 𝓑.dual a = ∑ j, aeval 𝓑.t (𝓑.table l j a) * 𝓑.dual j := by
  conv_lhs => rw [← ArithmeticCondition_120.traceEqS 𝓑 (𝓑.ω l * 𝓑.dual a)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply, traceEqAeval_23]

theorem traceEqAeval_10 (j : Fin (𝓑.m + 1)) :
    (Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω j) : K) = ∑ l, aeval 𝓑.t (𝓑.table l j l) := by
  rw [Algebra.trace_eq_matrix_trace 𝓑.ω, Matrix.trace, IntermediateField.coe_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, mul_comm, 𝓑.mul_eq]
  simp_rw [aevalEqAlgebraMap_26 𝓑, ← Algebra.smul_def]
  rw [Basis.repr_sum_self, IntermediateField.algebraMap_apply]

theorem dualEqOne : ∑ l, 𝓑.ω l * 𝓑.dual l = 1 := by
  rw [← ArithmeticCondition_120.traceEqS 𝓑 (∑ l, 𝓑.ω l * 𝓑.dual l),
    ← ArithmeticCondition_120.traceEqS 𝓑 1]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  apply Subtype.ext
  rw [one_mul, traceEqAeval_10, Finset.sum_mul, map_sum, IntermediateField.coe_sum]
  exact Finset.sum_congr rfl fun l _ => traceEqAeval_23 𝓑 l l j

end Dual

section BotStepLinesCases

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : MatrixIsSymmHermiteHermiteData k K) {L A : Type} [Field L] [Algebra k L]
  [CommRing A] [Algebra k A] [Algebra L A] [IsScalarTower k L A] (φ : K →ₐ[k] A)

def gramEqDet (a : Fin (𝓑.m + 1) → L[X]) : A := ∑ l, aeval (φ 𝓑.t) (a l) * φ (𝓑.ω l)

def mulEq (a b : Fin (𝓑.m + 1) → L[X]) (c : Fin (𝓑.m + 1)) : L[X] :=
  ∑ l, ∑ l', a l * b l' * (𝓑.table l l' c).map (algebraMap k L)

theorem mvPolynomialIdentity_18 (q : k[X]) : φ (aeval 𝓑.t q) = aeval (φ 𝓑.t) (q.map (algebraMap k L)) := by
  rw [← aeval_algHom_apply, aeval_map_algebraMap]

omit [Algebra k L] [IsScalarTower k L A] in
theorem addIdentity_7 (a b : Fin (𝓑.m + 1) → L[X]) : gramEqDet 𝓑 φ (a + b) = gramEqDet 𝓑 φ a + gramEqDet 𝓑 φ b := by
  simp [gramEqDet, add_mul, Finset.sum_add_distrib]

omit [Algebra k L] [IsScalarTower k L A] in
theorem mulEqAlgebraMap_3 (c : L) (a : Fin (𝓑.m + 1) → L[X]) :
    gramEqDet 𝓑 φ (fun l => C c * a l) = algebraMap L A c * gramEqDet 𝓑 φ a := by
  simp [gramEqDet, Finset.mul_sum, mul_assoc]

omit [Algebra k L] [IsScalarTower k L A] in
theorem finsuppIdentity_3 (q : L[X]) :
    gramEqDet 𝓑 φ (fun l => if l = 0 then q else 0) = aeval (φ 𝓑.t) q := by
  rw [gramEqDet, Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
  simp [𝓑.hOneIdentity_2]

omit [Algebra k L] [IsScalarTower k L A] in
theorem algebraMapIdentity_97 (c : L) :
    gramEqDet 𝓑 φ (fun l => if l = 0 then C c else 0) = algebraMap L A c := by
  rw [finsuppIdentity_3, aeval_C]

omit [Algebra k L] [IsScalarTower k L A] in
theorem flatMemGt_2 (a b : Fin (𝓑.m + 1) → L[X]) : gramEqDet 𝓑 φ (a - b) = gramEqDet 𝓑 φ a - gramEqDet 𝓑 φ b := by
  rw [eq_sub_iff_add_eq, ← addIdentity_7, sub_add_cancel]

theorem mulIdentity_139 (a b : Fin (𝓑.m + 1) → L[X]) :
    gramEqDet 𝓑 φ a * gramEqDet 𝓑 φ b = gramEqDet 𝓑 φ (mulEq 𝓑 a b) := by
  have h : ∀ l l', φ (𝓑.ω l) * φ (𝓑.ω l') =
      ∑ c, aeval (φ 𝓑.t) ((𝓑.table l l' c).map (algebraMap k L)) * φ (𝓑.ω c) := by
    intro l l'
    rw [← map_mul, 𝓑.mul_eq, map_sum]
    simp [aeval_algHom_apply]
  have hr : gramEqDet 𝓑 φ (mulEq 𝓑 a b) = ∑ l, ∑ l', ∑ c, aeval (φ 𝓑.t) (a l) * aeval (φ 𝓑.t) (b l') *
      aeval (φ 𝓑.t) ((𝓑.table l l' c).map (algebraMap k L)) * φ (𝓑.ω c) := by
    simp only [gramEqDet, mulEq, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
  rw [hr, gramEqDet, gramEqDet, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  rw [show aeval (φ 𝓑.t) (a l) * φ (𝓑.ω l) * (aeval (φ 𝓑.t) (b l') * φ (𝓑.ω l')) =
    aeval (φ 𝓑.t) (a l) * aeval (φ 𝓑.t) (b l') * (φ (𝓑.ω l) * φ (𝓑.ω l')) by ring, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

end BotStepLinesCases

section EtaleCoordinates_2

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {ι : Type} [DecidableEq ι]
  {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)} (Y : EtaleCoordinatesCoordConstPrimesData P)

omit [DecidableEq ι] in
theorem linearIndependentGtPow_16 (𝓑 : MatrixIsSymmHermiteHermiteData k K) (N : ℕ) :
    LinearIndependent k (fun q : Fin N × Fin (𝓑.m + 1) => 𝓑.t ^ (q.1 : ℕ) * 𝓑.ω q.2) := by
  have h1 : LinearIndependent k (fun j : Fin N => AdjoinSimple.gen k 𝓑.t ^ (j : ℕ)) :=
    (ArithmeticCondition_120.linearIndependentGtAdjoinSimple 𝓑.transcendental).comp _ Fin.val_injective
  have h := linearIndependent_smul h1 𝓑.ω.linearIndependent
  convert h using 1
  funext q
  simp [Algebra.smul_def]

theorem aEqZero_33 {a : Fin (𝓑.m + 1) → P.L[X]} (h : gramEqDet 𝓑 Y.y a = 0) : a = 0 := by
  set N := Finset.univ.sup (fun l => (a l).natDegree) + 1
  have hN : ∀ l, (a l).natDegree < N := fun l => Nat.lt_succ_of_le (Finset.le_sup (f := fun l => (a l).natDegree) (Finset.mem_univ l))
  let g := fun q : Fin N × Fin (𝓑.m + 1) => 𝓑.t ^ (q.1 : ℕ) * 𝓑.ω q.2
  let e : Fin (N * (𝓑.m + 1)) ≃ Fin N × Fin (𝓑.m + 1) := finProdFinEquiv.symm
  have hli := Y.independent _ (g ∘ e) ((linearIndependentGtPow_16 𝓑 N).comp e e.injective)
  have linearIndependentInProof_54 : LinearIndependent P.L (Y.y ∘ g) := by
    have := hli.comp e.symm e.symm.injective
    simpa [Function.comp_def] using this
  have hsum : gramEqDet 𝓑 Y.y a = ∑ q : Fin N × Fin (𝓑.m + 1), (a q.2).coeff q.1 • (Y.y ∘ g) q := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, gramEqDet]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [aeval_eq_sum_range' (hN l), Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [g]
  have hc := Fintype.linearIndependent_iff.1 linearIndependentInProof_54 (fun q => (a q.2).coeff q.1) (by rw [← hsum, h])
  funext l
  ext j
  simp only [Pi.zero_apply, coeff_zero]
  by_cases hj : j < N
  · exact hc (⟨j, hj⟩, l)
  · exact coeff_eq_zero_of_natDegree_lt (by have := hN l; omega)

theorem injectiveInProof_82 {a b : Fin (𝓑.m + 1) → P.L[X]} (h : gramEqDet 𝓑 Y.y a = gramEqDet 𝓑 Y.y b) : a = b :=
  sub_eq_zero.1 (aEqZero_33 Y (by rw [flatMemGt_2, h, sub_self]))

theorem mvPolynomialNeZero {q : P.L[X]} (hq : q ≠ 0) : aeval (Y.y 𝓑.t) q ≠ 0 := by
  intro h
  have := congrFun (aEqZero_33 Y (by rw [finsuppIdentity_3]; exact h)) 0
  simp at this
  exact hq this

def subalgebraInProof_17 : Subalgebra P.L Y.E where
  carrier := {f | ∃ a, gramEqDet 𝓑 Y.y a = f}
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨mulEq 𝓑 a b, (mulIdentity_139 𝓑 Y.y a b).symm⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, addIdentity_7 𝓑 Y.y a b⟩
  algebraMap_mem' c := ⟨_, algebraMapIdentity_97 𝓑 Y.y c⟩

theorem fIdentity_64 {f : Y.E} : f ∈ subalgebraInProof_17 Y ↔ ∃ a : Fin (𝓑.m + 1) → P.L[X], gramEqDet 𝓑 Y.y a = f := Iff.rfl

def imLmEqReLm (f : subalgebraInProof_17 Y) : Fin (𝓑.m + 1) → P.L[X] := Classical.choose f.2

theorem fIdentity_24 (f : subalgebraInProof_17 Y) : gramEqDet 𝓑 Y.y (imLmEqReLm Y f) = f := Classical.choose_spec f.2

theorem yIdentity_19 {f : subalgebraInProof_17 Y} {a : Fin (𝓑.m + 1) → P.L[X]} (h : gramEqDet 𝓑 Y.y a = f) : imLmEqReLm Y f = a :=
  injectiveInProof_82 Y ((fIdentity_24 Y f).trans h.symm)

theorem aevalMemAdjoin (q : P.L[X]) : aeval (Y.y 𝓑.t) q ∈ subalgebraInProof_17 Y := ⟨_, finsuppIdentity_3 𝓑 Y.y q⟩

theorem subalgebraMembership_8 (l : Fin (𝓑.m + 1)) : Y.y (𝓑.ω l) ∈ subalgebraInProof_17 Y :=
  ⟨fun j => if j = l then 1 else 0, by rw [gramEqDet, Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]; simp⟩

end EtaleCoordinates_2

end MulEqLinearIndependentSmulTheory
end Corollaries.Curves
