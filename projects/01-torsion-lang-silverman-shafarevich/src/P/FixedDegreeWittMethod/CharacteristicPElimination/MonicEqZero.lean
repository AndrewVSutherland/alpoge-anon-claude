import P.FixedDegreeWittMethod.CharacteristicPElimination.MatrixIdentityBound

noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace DataImpl
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : DataImpl p α β κ)

private abbrev rangeEqTop : Option α → WittVector p D.Field := fun o => o.elim D.wittVector_50 D.denInProof_2

private theorem idealIdentity_10 (b : ℝ) : D.isUnitGtElim b = submoduleInProof_17 p (PrimeFieldClosure p) D.n (rangeEqTop D) b := rfl

theorem iSupMonoLe {a b : ℝ} (h : a ≤ b) : D.isUnitGtElim a ≤ D.isUnitGtElim b :=
  (D.monotoneWittVector p (PrimeFieldClosure p) D.n (Option α) D.Field (rangeEqTop D)).1 h

theorem mvPolynomialMemIdeal : (1 : D.Field) ∈ D.isUnitGtElim 0 :=
  (D.monotoneWittVector p (PrimeFieldClosure p) D.n (Option α) D.Field (rangeEqTop D)).2.1

theorem idealBound_5 (a b : ℝ) : D.isUnitGtElim a * D.isUnitGtElim b ≤ D.isUnitGtElim (a + b) :=
  Submodule.mul_le.2 fun y hy z hz => (D.monotoneWittVector p (PrimeFieldClosure p) D.n (Option α) D.Field (rangeEqTop D)).2.2.1 a b y z hy hz

section OfEquivEquivCondition
open Arithmetic.V.UniformlyEncardCondition (OfEquivEquivCondition)
variable {η S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] {x : η → WittVector p S}

private theorem subfieldInProof_88 {c c' : ℝ} {a : WittVector p S} (h : OfEquivEquivCondition p (PrimeFieldClosure p) D.n x c a) (hc : c ≤ c') :
    OfEquivEquivCondition p (PrimeFieldClosure p) D.n x c' a := fun j hj =>
  (D.monotoneWittVector p (PrimeFieldClosure p) D.n η S x).1 (by gcongr) (h j hj)

private theorem wittVectorAlgebraMap_2 (w : WittVector p (PrimeFieldClosure p)) :
    OfEquivEquivCondition p (PrimeFieldClosure p) D.n x 0 (WittVector.map (algebraMap (PrimeFieldClosure p) S) w) := fun j _ => by
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one, zero_mul, zero_div]
  exact Submodule.smul_mem _ _ (D.monotoneWittVector p (PrimeFieldClosure p) D.n η S x).2.1

private theorem cardMembership_2 {σ : Type} (y : σ → WittVector p S) (hy : ∀ a, OfEquivEquivCondition p (PrimeFieldClosure p) D.n x 1 (y a))
    (m : σ → ℕ) (s : Finset σ) : OfEquivEquivCondition p (PrimeFieldClosure p) D.n x (∑ i ∈ s, m i : ℕ) (∏ i ∈ s, y i ^ m i) := by
  classical
  have L := D.monotoneWittVector p (PrimeFieldClosure p) D.n η S x
  induction s using Finset.induction_on with
  | empty => simpa using L.2.2.2.2.1 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    refine L.2.2.2.2.2.2.1 _ _ _ _ ?_ ih
    clear ih
    induction m i with
    | zero => simpa using L.2.2.2.2.1 1
    | succ e he =>
      rw [pow_succ]
      exact L.2.2.2.2.2.2.1 e 1 _ _ he (by exact_mod_cast hy i)

private theorem subfieldInProof_58 {σ : Type} [Fintype σ] (y : σ → WittVector p S)
    (hy : ∀ a, OfEquivEquivCondition p (PrimeFieldClosure p) D.n x 1 (y a)) {M : ℕ} (P : MvPolynomial σ (WittVectorSubfieldCarrier p)) (hP : P.totalDegree ≤ M) :
    OfEquivEquivCondition p (PrimeFieldClosure p) D.n x M (mvPolynomialWittVector p (PrimeFieldClosure p) y P) := by
  have L := D.monotoneWittVector p (PrimeFieldClosure p) D.n η S x
  rw [mvPolynomialWittVector, coe_eval₂Hom, eval₂_eq']
  refine Finset.sum_induction _ (OfEquivEquivCondition p (PrimeFieldClosure p) D.n x M) (fun a b ha hb => (L.2.2.2.2.2.1 M a b ha hb).1)
    (subfieldInProof_88 D (by simpa using L.2.2.2.2.1 0) (Nat.cast_nonneg M)) fun d hd => ?_
  have hdegImpl : (∑ i, d i : ℕ) ≤ M := by
    have := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hP
  have := L.2.2.2.2.2.2.1 0 _ _ _ (by exact_mod_cast wittVectorAlgebraMap_2 D (P.coeff d)) (cardMembership_2 D y hy d Finset.univ)
  exact subfieldInProof_88 D this (by exact_mod_cast (zero_add _).le.trans hdegImpl)

end OfEquivEquivCondition

open Arithmetic.V.UniformlyEncardCondition (OfEquivEquivCondition) in
theorem addMembership_6 {b : ℕ} {A : MatrixCoeffCarrier (PrimeFieldClosure p) D.n (α ⊕ β)} (hA : A ∈ submoduleDep p _ (PrimeFieldClosure p) 1 b) :
    D.subfieldInProof_22 A ∈ D.isUnitGtElim ((D.N + 1) * b : ℕ) := by
  have L := D.monotoneWittVector p (PrimeFieldClosure p) D.n (Option α) D.Field (rangeEqTop D)
  have transcendentalAlgebraMap_9 : ∀ a, OfEquivEquivCondition p (PrimeFieldClosure p) D.n (rangeEqTop D) 1 (D.denInProof_2 a) := fun a => L.2.2.2.1 (some a)
  have hptImpl : ∀ l, OfEquivEquivCondition p (PrimeFieldClosure p) D.n (rangeEqTop D) (D.N + 1 : ℕ) (D.valuationIdentity_4 l) := by
    rintro (a | l)
    · exact subfieldInProof_88 D (transcendentalAlgebraMap_9 a) (by exact_mod_cast Nat.le_add_left 1 D.N)
    · have h := L.2.2.2.2.2.2.1 1 D.N _ _ (by exact_mod_cast L.2.2.2.1 none)
        (subfieldInProof_58 D D.denInProof_2 transcendentalAlgebraMap_9 (D.num l) (D.num_le l))
      rw [add_comm] at h
      exact h
  have h := L.2.2.2.2.2.2.2 (α ⊕ β) D.valuationIdentity_4 (D.N + 1) b hptImpl (Submodule.mem_map_of_mem hA)
  rw [idealIdentity_10, Nat.cast_mul]
  exact h

open Arithmetic.V.UniformlyEncardCondition (OfEquivEquivCondition) in
theorem mulBoundInProof_45 : D.evalEqZero_4 ≤ D.isUnitGtElim (D.N * D.k : ℕ) := by
  have L := D.monotoneWittVector p (PrimeFieldClosure p) D.n (Option α) D.Field (rangeEqTop D)
  have hr : ∀ i, OfEquivEquivCondition p (PrimeFieldClosure p) D.n (rangeEqTop D) D.N (mvPolynomialWittVector p (PrimeFieldClosure p) D.denInProof_2 (D.ρ i)) := fun i =>
    subfieldInProof_58 D D.denInProof_2 (fun a => L.2.2.2.1 (some a)) (D.ρ i) (D.hTotalDegreeLeN i)
  refine (Submodule.map_mono inf_le_right).trans ?_
  rw [idealIdentity_10]
  push_cast
  exact L.2.2.2.2.2.2.2 κ _ D.N D.k hr

private theorem subfieldIdentity {ι S S' : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] [CommRing S'] [Algebra (PrimeFieldClosure p) S']
    (f : S →ₐ[PrimeFieldClosure p] S') (z : Pt p ι S) (Q : MatrixCoeffCarrier (PrimeFieldClosure p) D.n ι) :
    f (ev (PrimeFieldClosure p) _ z Q) = ev (PrimeFieldClosure p) _ (fun l => WittVector.map f.toRingHom (z l)) Q := by
  unfold ev
  rw [← AlgHom.comp_apply, comp_aeval]
  simp [WittVector.map_coeff]

private theorem wittVectorEqSubfield {σ S S' : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] [CommRing S'] [Algebra (PrimeFieldClosure p) S']
    (f : S →ₐ[PrimeFieldClosure p] S') (z : σ → WittVector p S) (P : MvPolynomial σ (WittVectorSubfieldCarrier p)) :
    WittVector.map f.toRingHom (mvPolynomialWittVector p (PrimeFieldClosure p) z P) =
      mvPolynomialWittVector p (PrimeFieldClosure p) (fun a => WittVector.map f.toRingHom (z a)) P := by
  unfold mvPolynomialWittVector
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  congr 2
  refine RingHom.ext fun w => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]

open Arithmetic.V.UniformlyEncardCondition (OfEquivEquivCondition) in
theorem monicEqZero {y : D.Field} (hy : y ∈ D.evalEqZero_4) (hk : D.k ≤ D.k') :
    ∃ Z : MatrixCoeffCarrier (PrimeFieldClosure p) D.n α, Z ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (D.N * D.k : ℕ) ∧ algebraMap _ D.Field Z = y ∧
      D.mvPolynomialElimInr Z ∈ D.submoduleSubfield_9 := by
  obtain ⟨G, hG, rfl⟩ := hy
  set r : Pt p κ (MatrixCoeffCarrier (PrimeFieldClosure p) D.n α) := fun i => mvPolynomialWittVector p (PrimeFieldClosure p) (aevalIdentity p _ (PrimeFieldClosure p)) (D.ρ i) with hr
  refine ⟨ev (PrimeFieldClosure p) _ r G, ?_, ?_, ?_⟩
  · have L := D.monotoneWittVector p (PrimeFieldClosure p) D.n α (MatrixCoeffCarrier (PrimeFieldClosure p) D.n α) (aevalIdentity p _ (PrimeFieldClosure p))
    have hinImpl : ∀ i, OfEquivEquivCondition p (PrimeFieldClosure p) D.n (aevalIdentity p _ (PrimeFieldClosure p)) D.N (r i) := fun i =>
      subfieldInProof_58 D _ (fun a => L.2.2.2.1 a) (D.ρ i) (D.hTotalDegreeLeN i)
    obtain ⟨Z, hZImpl, he⟩ := L.2.2.2.2.2.2.2 κ r D.N D.k hinImpl (Submodule.mem_map_of_mem hG.2)
    have heImpl : ev (PrimeFieldClosure p) _ r G = Z := by simpa [depEqQ] using he.symm
    rw [heImpl, Nat.cast_mul]
    exact hZImpl
  · have h := subfieldIdentity D (IsScalarTower.toAlgHom (PrimeFieldClosure p) (MatrixCoeffCarrier (PrimeFieldClosure p) D.n α) D.Field) r G
    rw [IsScalarTower.coe_toAlgHom'] at h
    rw [h]
    show ev (PrimeFieldClosure p) _ _ G = ev (PrimeFieldClosure p) _ (fun i => mvPolynomialWittVector p (PrimeFieldClosure p) D.denInProof_2 (D.ρ i)) G
    congr 2
    funext i
    exact wittVectorEqSubfield _ _ (D.ρ i)
  · have hinj : Function.Injective fun a : α => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool) := fun a b h => by
      simpa using h
    have hinjImpl : Function.Injective fun i : κ => (some (Sum.inr i) : Option (β ⊕ κ)) := fun a b h => by
      simpa using h
    have hEqImpl : ∀ i, Arithmetic.WittVectorMethod.Core.rowInProof D.n (WittVector.map (pull p (PrimeFieldClosure p) D.n fun a : α => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool)).toRingHom
        (r i)) (D.valueEqZero_46 (some (.inr i))) := fun i j _ => by
      congr 1
      simp only [hr, valueEqZero_46, mvPolynomialInProof_88, mvPolynomialWittVector, coe_eval₂Hom, eval₂_rename, MvPolynomial.algebraMap_eq]
      exact Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory.wittVectorEqEval D.n _ id (D.ρ i)
    have h := (D.primeCharP_2 _ hinj).2.2.2.2 _ r D.valueEqZero_46 D.k hinjImpl hEqImpl
    exact Arithmetic.WittVectorMethod.IntegerPointTransfer.unfoldSubmoduleLe hk _ (h (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hG)))

end DataImpl
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
