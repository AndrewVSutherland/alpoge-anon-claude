import P.FixedDegreeWittMethod.CharacteristicPElimination.MatrixIdentityBound

noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace PrimeCharPCondition_35
open Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory Arithmetic.WittVectorMethod.IntegerPointTransfer

variable {p : ℕ} [Fact p.Prime]

theorem totalDegreeMembership {ι : Type} {n : ℕ} (hn : 0 < n) (F : MvPolynomial ι (PrimeFieldClosure p)) :
    grpOver p (fun _ : ι => n) (PrimeFieldClosure p) F ∈ submoduleDep p _ (PrimeFieldClosure p) 1 F.totalDegree := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using grpOverMemSubmoduleDep_2 (p := p) (K := PrimeFieldClosure p) m F 1 1 zero_le_one (fun _ _ => le_rfl)

theorem coeffEqSub {α : Type} {n : ℕ} (hn : 0 < n) (P : MvPolynomial α (WittVectorSubfieldCarrier p)) :
    (mvPolynomialWittVector p (PrimeFieldClosure p) (aevalIdentity p (fun _ : α => n) (PrimeFieldClosure p)) P).coeff 0 ^ p ^ (n - 1) =
      grpOver p (fun _ : α => n) (PrimeFieldClosure p) (map (wittVector_25 (PrimeFieldClosure p) (n - 1)) P) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := wittVectorEqGrpOver (p := p) (K := PrimeFieldClosure p) m (id : α → α) P
  rw [rename_id, wittVectorEqCoeff_3] at h
  rw [Nat.add_sub_cancel]
  exact h

theorem inrMemEval {α β κ : Type} {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (den : MvPolynomial α (WittVectorSubfieldCarrier p))
    (num : β → MvPolynomial α (WittVectorSubfieldCarrier p)) (ρ : κ → MvPolynomial α (WittVectorSubfieldCarrier p)) :
    grpOver p (fun _ : (α ⊕ β) ⊕ Bool => n) (PrimeFieldClosure p) (X (.inr true)) -
            (1 + grpOver p (fun _ : (α ⊕ β) ⊕ Bool => n) (PrimeFieldClosure p) (X (.inr false)) *
              grpOver p (fun _ : (α ⊕ β) ⊕ Bool => n) (PrimeFieldClosure p)
                (rename (Sum.inl ∘ Sum.inl) (map (wittVector_25 (PrimeFieldClosure p) (n - 1)) den))) ∈
      submoduleInProof_15 p (PrimeFieldClosure p) n k (fun i => eval₂ (WittVector.map C) (aevalIdentity p (fun _ : (α ⊕ β) ⊕ Bool => n) (PrimeFieldClosure p))
        (mvPolynomialInProof_88 den num ρ i)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := grpOverMemEval (p := p) (K := PrimeFieldClosure p) m k hk (mvPolynomialInProof_88 den num ρ) (fun _ => id) none
  simp only [mvPolynomialInProof_88, rename_id, map_sub, map_add, map_one, map_mul, map_X, map_rename] at h
  rw [Nat.add_sub_cancel]
  exact h

theorem split {R : Type} [CommRing R] (B S C U w D : R) (E g : ℕ) (h1 : (1 - U) * S = 1 - U ^ g)
    (h2 : 1 - (1 - U ^ g) ^ E = U ^ g * C) :
    B = D ^ E * B * (S ^ E * w ^ E) + ((1 - U) ^ E - (w * D) ^ E) * (S ^ E * B) + U ^ g * (C * B) := by
  have hMemFilterIdentity_3 : (1 - U) ^ E * S ^ E = (1 - U ^ g) ^ E := by rw [← mul_pow, h1]
  linear_combination (-B) * hMemFilterIdentity_3 + B * h2

end PrimeCharPCondition_35

namespace DataImpl
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : DataImpl p α β κ)

open Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory Arithmetic.WittVectorMethod.IntegerPointTransfer PrimeCharPCondition_35 in
theorem bMemDataAt {j E K : ℕ} (hj : j % 3 ≠ 1) (hE : E ≤ D.c) (hK : K ≤ 2 * D.c ^ 2)
    {B : MatrixCoeffCarrier (PrimeFieldClosure p) D.n ((α ⊕ β) ⊕ Bool)} (hB : B ∈ submoduleDep p _ (PrimeFieldClosure p) 1 D.c) (hBMemSubmoduleDep : B ∈ submoduleDep p _ (PrimeFieldClosure p) D.τ D.c)
    (h : D.mvPolynomialElimInr D.subfieldInProof_12 ^ E * B ∈ (D.dataAt j ⊔ D.submoduleSubfield_9) * submoduleDep p _ (PrimeFieldClosure p) 1 K) :
    B ∈ D.dataAt (j + 1) := by
  classical
  have hc4Impl := D.lenOneLePowLe
  have hTotalDegreeLePow := D.powBoundInProof_287
  have hNBound_5 : D.N + 1 ≤ D.c := by
    have h0 := D.addBound_59
    have h1 : D.N + 1 ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.matrixIdentityLen + D.n * D.N + D.N + 1 := by omega
    exact h1.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos D.t)).trans h0)
  have hn := D.nStrictBound
  have hk1Impl : 1 ≤ D.k' := by nlinarith
  have hRenameId : (4 : ℝ) ≤ D.c := by exact_mod_cast hc4Impl
  have hPowIdentity_116 : 4 * (D.c : ℝ) ^ 2 ≤ D.k' := by exact_mod_cast hTotalDegreeLePow
  have hAlgebraMapMembership : (E : ℝ) ≤ D.c := by exact_mod_cast hE
  have hMulDistinct_2 : (K : ℝ) ≤ 2 * (D.c : ℝ) ^ 2 := by exact_mod_cast hK
  have realInProof_33 : (D.N : ℝ) + 1 ≤ D.c := by exact_mod_cast hNBound_5
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have inlInr : (0 : ℝ) ≤ D.N := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  set IsUltrametricDistFderivIdentity := grpOver p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (PrimeFieldClosure p) (X (.inr true)) with hUbImpl
  set differentiableOnIdentity := grpOver p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (PrimeFieldClosure p) (X (.inr false)) with hab
  set g := D.c + 1 with hg
  set S := ∑ i ∈ Finset.range g, IsUltrametricDistFderivIdentity ^ i with hS
  set C := ∑ i ∈ Finset.range E, (1 - IsUltrametricDistFderivIdentity ^ g) ^ i with hC
  have hDb : D.mvPolynomialElimInr D.subfieldInProof_12 = grpOver p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (PrimeFieldClosure p)
      (rename (Sum.inl ∘ Sum.inl) (map (wittVector_25 (PrimeFieldClosure p) (D.n - 1)) D.den)) := by
    rw [mvPolynomialElimInr, subfieldInProof_12, coeffEqSub hn]
    exact (D.primeCharP_2 _ (Sum.inl_injective.comp Sum.inl_injective)).2.2.2.1 _
  have hrel : IsUltrametricDistFderivIdentity - (1 + differentiableOnIdentity * D.mvPolynomialElimInr D.subfieldInProof_12) ∈ D.submoduleSubfield_9 := by
    rw [hDb]
    exact inrMemEval hn hk1Impl D.den D.num D.ρ
  have hX1 : ∀ l, grpOver p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (PrimeFieldClosure p) (X l) ∈ submoduleDep p _ (PrimeFieldClosure p) 1 1 := fun l => by
    simpa using totalDegreeMembership (p := p) hn (X l : MvPolynomial ((α ⊕ β) ⊕ Bool) (PrimeFieldClosure p))
  have hDN : D.mvPolynomialElimInr D.subfieldInProof_12 ∈ submoduleDep p _ (PrimeFieldClosure p) 1 D.N := by
    rw [hDb]
    refine depBound_5 ?_ (totalDegreeMembership hn _)
    exact_mod_cast (totalDegree_rename_le _ _).trans ((mvPolynomialLeTotalDegree _ D.den).trans D.hDenLeN)
  have hUg : IsUltrametricDistFderivIdentity ^ g ∈ submoduleDep p _ (PrimeFieldClosure p) 1 g := by
    simpa using powMemDep (hX1 (.inr true)) g
  have hAddIdentity_10 : S ∈ submoduleDep p _ (PrimeFieldClosure p) 1 g := by
    refine Submodule.sum_mem _ fun i hi => depBound_5 ?_ (powMemDep (hX1 (.inr true)) i)
    have : (i : ℝ) ≤ g := by exact_mod_cast (Finset.mem_range.1 hi).le
    linarith
  have hExpSymNonneg : C ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (E * g) := by
    have hY : 1 - IsUltrametricDistFderivIdentity ^ g ∈ submoduleDep p _ (PrimeFieldClosure p) 1 g := sub_mem (depMembership_2 (by positivity)) hUg
    refine Submodule.sum_mem _ fun i hi => depBound_5 ?_ (powMemDep hY i)
    have : (i : ℝ) ≤ E := by exact_mod_cast (Finset.mem_range.1 hi).le
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h1U : 1 - IsUltrametricDistFderivIdentity ∈ submoduleDep p _ (PrimeFieldClosure p) 1 D.c :=
    sub_mem (depMembership_2 (by positivity)) (depBound_5 (by linarith) (hX1 _))
  have hDerivativeEqPos : -differentiableOnIdentity * D.mvPolynomialElimInr D.subfieldInProof_12 ∈ submoduleDep p _ (PrimeFieldClosure p) 1 D.c :=
    depBound_5 (by linarith) (mulMemDep (neg_mem (hX1 (.inr false))) hDN)
  have hMulBound_24 : ((g : ℕ) : ℝ) = D.c + 1 := by rw [hg]; push_cast; ring
  have e1 : (1 - IsUltrametricDistFderivIdentity) * S = 1 - IsUltrametricDistFderivIdentity ^ g := by
    have := geom_sum_mul IsUltrametricDistFderivIdentity g
    linear_combination (-1 : MatrixCoeffCarrier (PrimeFieldClosure p) D.n ((α ⊕ β) ⊕ Bool)) * this
  have e2 : 1 - (1 - IsUltrametricDistFderivIdentity ^ g) ^ E = IsUltrametricDistFderivIdentity ^ g * C := by
    have := geom_sum_mul (1 - IsUltrametricDistFderivIdentity ^ g) E
    rw [← hC] at this
    linear_combination this
  have hplImpl : D.surjectiveIffValuation j = .inr true := by simp [surjectiveIffValuation, hj]
  have hex : D.eeInProof j = D.c + 1 := by simp [eeInProof, hj]
  have hbdImpl : D.bound j = D.c := by simp [bound, hj]
  unfold dataAt submoduleSubfield_6
  refine Arithmetic.WittVectorMethod.IntegerPointTransfer.xMemArithmetic (depBound_5 ?_ hB) (by rw [hbdImpl]; exact hBMemSubmoduleDep) fun _ => ?_
  · have : (D.c : ℝ) ≤ 4 * (D.c : ℝ) ^ 2 := by nlinarith
    linarith
  show B ∈ (Submodule.span (PrimeFieldClosure p) {grpOver p _ (PrimeFieldClosure p) (X (D.surjectiveIffValuation j)) ^ D.eeInProof j} ⊔ D.submoduleSubfield_9 ⊔ D.dataAt j) *
    submoduleDep p _ (PrimeFieldClosure p) 1 D.k'
  rw [hplImpl, hex, split B S C IsUltrametricDistFderivIdentity (-differentiableOnIdentity) (D.mvPolynomialElimInr D.subfieldInProof_12) E g e1 e2]
  refine add_mem (add_mem ?_ ?_) ?_
  ·
    have h3 := mulMemDep_2 h (mulMemDep (powMemDep hAddIdentity_10 E) (powMemDep (neg_mem (hX1 (.inr false))) E))
    refine xMemDep (sup_le le_sup_right (le_sup_right.trans le_sup_left)) ?_ h3
    rw [hMulBound_24]
    nlinarith
  ·
    have hxy : (1 - IsUltrametricDistFderivIdentity) - -differentiableOnIdentity * D.mvPolynomialElimInr D.subfieldInProof_12 ∈ D.submoduleSubfield_9 := by
      have := neg_mem hrel
      convert this using 1
      ring
    have h3 := mulMemDep_2 (powMemDep_3 (by positivity) h1U hDerivativeEqPos hxy E) (mulMemDep (powMemDep hAddIdentity_10 E) hB)
    refine xMemDep (le_sup_right.trans le_sup_left) ?_ h3
    rw [hMulBound_24]
    nlinarith
  ·
    have hCB := mulMemDep hExpSymNonneg hB
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _))) (depBound_5 ?_ hCB)
    rw [hMulBound_24]
    nlinarith

end DataImpl
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
