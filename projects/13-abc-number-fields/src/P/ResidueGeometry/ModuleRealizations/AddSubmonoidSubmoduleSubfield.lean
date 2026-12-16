import P.ResidueGeometry.ModuleRealizations.SubmoduleSubfieldSubfield
import P.ResidueGeometry.ModuleRealizations.SubmoduleSubfieldZMod

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec)
open Matrix

namespace PrimeSubmoduleSubfieldCondition

variable {p : ℕ} [Fact p.Prime]

def cardBound {B : Type} [Fintype B] (ν : B → ℕ) (x : B → WittVectorSubfieldCarrier p) : IsUnitRealZMODConditionCarrier p :=
  Finsupp.mapDomain ν (Finsupp.equivFunOnFinite.symm x)

def DifferentiableOnIccCondition {B : Type} [Fintype B] (ν : B → ℕ) (C : Set (IsUnitRealZMODConditionCarrier p))
    (M : Matrix B B (WittVectorSubfieldCarrier p)) : Prop :=
  ∀ x : B → WittVectorSubfieldCarrier p, cardBound ν x ∈ C → cardBound ν (M *ᵥ x) ∈ C

variable {B : Type} [Fintype B] {ν : B → ℕ}

theorem cardBoundIdentity (hν : ν.Injective) (x : B → WittVectorSubfieldCarrier p) (b : B) : cardBound ν x (ν b) = x b := by
  rw [cardBound, Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hν.injOn (Set.mem_univ b)]
  simp

theorem cardBoundEqZero (x : B → WittVectorSubfieldCarrier p) {l : ℕ} (hl : l ∉ Set.range ν) : cardBound ν x l = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ hl

theorem cardBoundEqZero_2 (x : B → WittVectorSubfieldCarrier p) {l : ℕ} (hl : ∀ b, ν b ≠ l) : cardBound ν x l = 0 :=
  cardBoundEqZero x (by rintro ⟨b, rfl⟩; exact hl b rfl)

theorem cardBoundIdentity_4 (hν : ν.Injective) {w : IsUnitRealZMODConditionCarrier p} {x : B → WittVectorSubfieldCarrier p} (h : ∀ b, w (ν b) = x b)
    (h' : ∀ l ∉ Set.range ν, w l = 0) : w = cardBound ν x := by
  ext l
  by_cases hl : l ∈ Set.range ν
  · obtain ⟨b, rfl⟩ := hl
    rw [h, cardBoundIdentity hν]
  · rw [h' l hl, cardBoundEqZero x hl]

theorem mvPolynomialIdentity_54 {m : ℕ} (a : VectorModPow p m) (l : ℕ) : mvPolynomialInProof_30 a l = ((a l).val : WittVectorSubfieldCarrier p) := by
  simp [mvPolynomialInProof_30]

theorem finsuppIdentity_52 {m : ℕ} (l : ℕ) (c : ZMod (p ^ (m + 1))) :
    mvPolynomialInProof_30 (Finsupp.single l c) = Finsupp.single l (c.val : WittVectorSubfieldCarrier p) := by
  ext k
  rw [mvPolynomialIdentity_54]
  by_cases h : l = k <;> simp [h]

theorem finsuppIdentity_55 {m : ℕ} (l : ℕ) : mvPolynomialInProof_30 (basisVec l : VectorModPow p m) = Finsupp.single l 1 := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  rw [finsuppIdentity_52, ZMod.val_one, Nat.cast_one]

theorem submoduleEqErase_3 {m : ℕ} (j : ℕ) (u : VectorModPow p m) (w : IsUnitRealZMODConditionCarrier p) :
    sumMvPolynomial (submoduleInProof_42 j u) w = w + w j • mvPolynomialInProof_30 (u.erase j) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  have key : ∀ l, mvPolynomialInProof_30 ((submoduleInProof_42 j u).1 (basisVec l)) =
      Finsupp.single l 1 + if l = j then mvPolynomialInProof_30 (u.erase j) else 0 := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · simp only [submoduleEqErase_2, ↓reduceIte]
      ext k
      rw [mvPolynomialIdentity_54, Finsupp.add_apply, Finsupp.add_apply, mvPolynomialIdentity_54]
      rcases eq_or_ne k l with rfl | hk
      · simp [ZMod.val_one]
      · simp [Ne.symm hk]
    · simp only [submoduleIdentity_25 u hl, hl, ↓reduceIte, add_zero, finsuppIdentity_55]
  unfold sumMvPolynomial
  simp_rw [key, smul_add, smul_ite, smul_zero, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [Finsupp.sum_add, Finsupp.sum_single, Finsupp.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, zero_smul]

theorem powDvdZMod {m : ℕ} (c : ℤ) :
    (p : WittVectorSubfieldCarrier p) ^ (m + 1) ∣ (((c : ZMod (p ^ (m + 1))).val : ℕ) : WittVectorSubfieldCarrier p) - (c : WittVectorSubfieldCarrier p) := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h : ((p ^ (m + 1) : ℕ) : ℤ) ∣ ((c : ZMod (p ^ (m + 1))).val : ℤ) - c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sub_self]
  simpa using (Int.castRingHom (WittVectorSubfieldCarrier p)).map_dvd h

omit [Fact p.Prime] in
theorem submoduleIdentity_31 {m j f : ℕ} {u : VectorModPow p m} (hu : u f = 0) : valuationStrictBound (submoduleInProof_42 j u) (hyp 1 f) = hyp 1 f :=
  submoduleLinearEquivEq fun v => by
    rw [subgroupZModIff, subgroupZModIff, submoduleEqErase, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_apply]
    split_ifs <;> simp [hu]

theorem transvectionEqAdd [DecidableEq B] (a b : B) (c : WittVectorSubfieldCarrier p) (x : B → WittVectorSubfieldCarrier p) (k : B) :
    (transvection a b c *ᵥ x) k = x k + if k = a then c * x b else 0 := by
  rw [transvection, add_mulVec, one_mulVec, Pi.add_apply, single_mulVec, Function.update_apply,
      Pi.zero_apply]

variable {m : ℕ} {F : Finset ℕ} {C : Set (IsUnitRealZMODConditionCarrier p)}

theorem hcongRange (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : IsUnitRealZMODConditionCarrier p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) →
        v.RealZMODCondition (m + 1) v' → v' ∈ C)
    {g h : Matrix B B (WittVectorSubfieldCarrier p)} (hgh : ∀ a b, (p : WittVectorSubfieldCarrier p) ^ (m + 1) ∣ g a b - h a b)
    (hg : DifferentiableOnIccCondition ν C g) :
    DifferentiableOnIccCondition ν C h := by
  intro x hx
  refine hcong _ _ (hg x hx) (fun f hf => cardBoundEqZero_2 _ (hF f hf))
    (fun f hf => cardBoundEqZero_2 _ (hF f hf)) fun l => ?_
  by_cases hl : l ∈ Set.range ν
  · obtain ⟨k, rfl⟩ := hl
    rw [cardBoundIdentity hν, cardBoundIdentity hν]
    simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
    exact Finset.dvd_sum fun c _ => (hgh k c).mul_right _
  · rw [cardBoundEqZero _ hl, cardBoundEqZero _ hl, sub_zero]
    exact dvd_zero _

theorem matrixTransvection [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : IsUnitRealZMODConditionCarrier p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) →
        v.RealZMODCondition (m + 1) v' → v' ∈ C)
    (homogeneousComponentMemMove : ∀ (g : stableGLModPow p m) (v : IsUnitRealZMODConditionCarrier p), v ∈ C → (∀ f ∈ F, v f = 0) →
      (∀ f ∈ F, g.1 (basisVec f) = basisVec f ∧ valuationStrictBound g (hyp 1 f) = hyp 1 f) → sumMvPolynomial g v ∈ C)
    {a b : B} (hab : a ≠ b) (c : ℤ) : DifferentiableOnIccCondition ν C (transvection a b (c : WittVectorSubfieldCarrier p)) := by
  intro x hx
  have hNeInProof : ν a ≠ ν b := hν.ne hab
  have hvan : ∀ f ∈ F, cardBound ν x f = 0 := fun f hf => cardBoundEqZero_2 _ (hF f hf)
  have hm := homogeneousComponentMemMove (submoduleInProof_42 (ν b) (Finsupp.single (ν a) (c : ZMod (p ^ (m + 1))))) _ hx hvan fun f hf =>
    ⟨submoduleIdentity_25 _ (hF f hf b).symm, submoduleIdentity_31 (Finsupp.single_eq_of_ne (hF f hf a).symm)⟩
  rw [submoduleEqErase_3, Finsupp.erase_single_ne hNeInProof.symm, finsuppIdentity_52, cardBoundIdentity hν] at hm
  refine hcong _ _ hm (fun f hf => ?_) (fun f hf => cardBoundEqZero_2 _ (hF f hf))
      fun l => ?_
  · simp [hvan f hf, Finsupp.single_eq_of_ne (hF f hf a).symm]
  · by_cases hl : l ∈ Set.range ν
    · obtain ⟨k, rfl⟩ := hl
      rw [cardBoundIdentity hν, transvectionEqAdd, Finsupp.add_apply, cardBoundIdentity hν,
          Finsupp.smul_apply]
      by_cases hk : k = a
      · subst hk
        rw [Finsupp.single_eq_same]
        simp only [↓reduceIte]
        rw [smul_eq_mul, add_sub_add_left_eq_sub, mul_comm (c : WittVectorSubfieldCarrier p),
          ← mul_sub]
        exact (powDvdZMod c).mul_left _
      · simp [Finsupp.single_eq_of_ne (hν.ne hk), hk]
    · have hla : l ≠ ν a := fun h => hl ⟨a, h.symm⟩
      rw [Finsupp.add_apply, cardBoundEqZero _ hl, cardBoundEqZero _ hl,
          Finsupp.smul_apply,
        Finsupp.single_eq_of_ne hla]
      simp

theorem diagonalUpdate [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (evalEqNatDegree : ∀ (a : ℕ) (t : (PrimeFieldClosure p)ˣ) (v : IsUnitRealZMODConditionCarrier p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
      v.update a (WittVector.teichmuller p (t : PrimeFieldClosure p) * v a) ∈ C) (a : B) (t : (PrimeFieldClosure p)ˣ) :
    DifferentiableOnIccCondition ν C (diagonal (Function.update 1 a (WittVector.teichmuller p (t : PrimeFieldClosure p)))) := by
  intro x hx
  have hs := evalEqNatDegree (ν a) t _ hx (fun f hf => cardBoundEqZero_2 _ (hF f hf)) fun h =>
      hF _ h a rfl
  convert hs using 1
  symm
  refine cardBoundIdentity_4 hν (fun k => ?_) fun l hl => ?_
  · rw [Finsupp.update_apply, mulVec_diagonal, cardBoundIdentity hν, cardBoundIdentity hν]
    by_cases hk : k = a
    · subst hk
      simp
    · simp [hν.ne hk, Function.update_of_ne hk]
  · have hla : l ≠ ν a := by rintro rfl; exact hl ⟨a, rfl⟩
    simp [Finsupp.update_apply, hla, cardBoundEqZero _ hl]

end PrimeSubmoduleSubfieldCondition

open PrimeSubmoduleSubfieldCondition in
theorem hclosureHcong : PrimeSubmoduleSubfieldCondition := by
  intro hIndepGt_3 hclosureImpl p _ m F C hint hcong homogeneousComponentMemMove evalEqNatDegree v hvImpl hFInProof_2
  classical
  obtain ⟨e, he⟩ := Infinite.exists_notMem_finset (F ∪ v.support)
  have heF : e ∉ F := fun h => he (Finset.mem_union_left _ h)
  have logHeightLeFinrank : v e = 0 := Finsupp.notMem_support_iff.1 fun h => he (Finset.mem_union_right _ h)
  let ν : Option v.support → ℕ := fun o => o.elim e Subtype.val
  have hν : ν.Injective := by
    rintro (_ | ⟨a, ha⟩) (_ | ⟨b, hb⟩) h
    · rfl
    · exact (Finsupp.mem_support_iff.1 hb ((show b = e from h.symm) ▸ logHeightLeFinrank)).elim
    · exact (Finsupp.mem_support_iff.1 ha ((show a = e from h) ▸ logHeightLeFinrank)).elim
    · exact congrArg some (Subtype.ext h)
  have hF : ∀ f ∈ F, ∀ b, ν b ≠ f := by
    rintro f hf (_ | ⟨a, ha⟩) rfl
    · exact heF hf
    · exact Finsupp.mem_support_iff.1 ha (hFInProof_2 _ hf)
  let w : Matrix Unit v.support (WittVectorSubfieldCarrier p) := fun _ l => v l
  have hw : OrthonormalCondition w := by
    obtain ⟨analyticAtInProof, hAlgebraMapNeZero⟩ := hvImpl
    rw [OrthonormalCondition, linearIndependent_unique_iff]
    intro h
    have h0 := congrFun h ⟨analyticAtInProof, Finsupp.mem_support_iff.2 hAlgebraMapNeZero.ne_zero⟩
    exact (hAlgebraMapNeZero.map WittVector.constantCoeff).ne_zero
        (by simpa [WittVector.constantCoeff_apply, w] using h0)
  obtain ⟨i, g, hg, mulLeAdd⟩ := hclosureImpl p v.support Unit w hw
  have hQ := (hIndepGt_3 p (m + 1) (Option v.support) (DifferentiableOnIccCondition ν C)
    (fun a b c hab => matrixTransvection hν hF hcong homogeneousComponentMemMove hab c)
        (fun a t => diagonalUpdate hν hF evalEqNatDegree a t)
    (fun x hx => by rwa [one_mulVec]) (fun g h hg hh x
        hx => by rw [← mulVec_mulVec]; exact hg _ (hh x hx))
    (fun g h hgh hg => hcongRange hν hF hcong hgh hg)).2 gᵀ (by rw [det_transpose, hg])
  set r : Option v.support := some (i ())
  have hbasis : cardBound ν (Pi.single r 1) ∈ C := by
    have hmem := hint (basisVec (ν r)) ⟨finsuppDomLCongr p m 0 (ν r), by simp [ResidueGeometry.column, equivIdentity]⟩
      fun f hf => Finsupp.single_eq_of_ne (hF f hf r).symm
    rw [finsuppIdentity_55] at hmem
    convert hmem using 1
    symm
    refine cardBoundIdentity_4 hν (fun k => ?_) fun l hl => ?_
    · by_cases hk : k = r
      · subst hk
        simp
      · rw [Finsupp.single_eq_of_ne (hν.ne hk), Pi.single_eq_of_ne hk]
    · exact Finsupp.single_eq_of_ne fun h => hl ⟨r, h.symm⟩
  convert hQ _ hbasis using 1
  rw [mulVec_single_one]
  refine cardBoundIdentity_4 hν (fun k => ?_) fun l hl => ?_
  · rcases k with _ | l
    · simp [ν, logHeightLeFinrank, r, (mulLeAdd ()).1]
    · simp [ν, r, (mulLeAdd ()).2, w]
  · by_contra h
    exact hl ⟨some ⟨l, Finsupp.mem_support_iff.2 h⟩, rfl⟩

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace PrimeNeZeroCondition_30

variable {p m : ℕ} [Fact p.Prime]

open Classical in
def rootSharpMordellConjecture_3 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (L : VectorModPow p m → MatrixZModCondition M) (D : ℕ) : VectorModPow p m → List (VectorModPow p m × PrimeFieldClosure p) →
    (mvPolynomialMatrix M)ˣ
  | _, [] => 1
  | v, l :: u => if h : l.2 = 0 then rootSharpMordellConjecture_3 L D v u else
      ((L v).tor p D (Units.mk0 _ h))⁻¹ * (L (v + l.1)).tor p D (Units.mk0 _ h) * rootSharpMordellConjecture_3 L D
          (v + l.1) u

variable {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ)

theorem indicatorIdentity_9 (D : ℕ) (v : VectorModPow p m) (u : List (VectorModPow p m × PrimeFieldClosure p)) : X.maxLeRange D v u =
    rootSharpMordellConjecture_3 X.mvPolynomialInProof_3 D v u := by
  induction u generalizing v with
  | nil => rfl
  | cons l u ih => simp only [SubfieldActSubgroupZModModulesData.maxLeRange, rootSharpMordellConjecture_3, ih]

theorem unitsIdentity_7 {M M' : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {Φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem} (hΦ : FiniteMassSubmoduleSystem.SubAppCondition Φ)
    (L : VectorModPow p m → MatrixZModCondition M)
    (D : ℕ) (v : VectorModPow p m) (u : List (VectorModPow p m × PrimeFieldClosure p)) :
    Units.map (appIdentitySub Φ).toMonoidHom (rootSharpMordellConjecture_3 L D v u) = rootSharpMordellConjecture_3 (fun w => MatrixZModCondition.map hΦ (L w)) D v u := by
  induction u generalizing v with
  | nil => exact map_one _
  | cons l u ih =>
    simp only [rootSharpMordellConjecture_3]
    split_ifs
    · exact ih v
    · rw [map_mul, map_mul, map_inv, MatrixZModCondition.unitsEqTor, MatrixZModCondition.unitsEqTor, ih]

theorem nilConsMem {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (L L' : VectorModPow p m → MatrixZModCondition M) (g : stableGLModPow p m)
    (P : AddSubmonoid (VectorModPow p m))
    (hL : ∀ w ∈ P, L w = L' (g.1 w)) (D : ℕ) (u : List (VectorModPow p m × PrimeFieldClosure p)) (hu : ∀ l ∈ u, l.1 ∈ P) :
    ∀ v ∈ P, rootSharpMordellConjecture_3 L D v u = rootSharpMordellConjecture_3 L' D (g.1 v) (u.map fun l => (g.1 l.1, l.2)) := by
  induction u with
  | nil => intro v _; rfl
  | cons l u ih =>
    intro v hvImpl
    have ih := ih fun l hl => hu l (List.mem_cons_of_mem _ hl)
    have hl := add_mem hvImpl (hu l List.mem_cons_self)
    simp only [List.map_cons, rootSharpMordellConjecture_3]
    split_ifs
    · exact ih v hvImpl
    · rw [hL v hvImpl, hL _ hl, ih _ hl, map_add]

theorem mapListSumMapMapGt (g : stableGLModPow p m) (u : List (VectorModPow p m × PrimeFieldClosure p)) : supportLeUniv (u.map fun l => (g.1 l.1, l.2)) =
    g.1 (supportLeUniv u) := by
  rw [supportLeUniv, supportLeUniv, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  by_cases h : l.2 = 0 <;> simp [h]

theorem pMembership_4 {P : AddSubmonoid (VectorModPow p m)} {u : List (VectorModPow p m × PrimeFieldClosure p)} (h : ∀ l ∈ u, l.1 ∈ P) :
    supportLeUniv u ∈ P := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [zero_mem _, h l hl]

theorem mvPolynomialIdentity_48 (D : ℕ) (u : List (VectorModPow p m × PrimeFieldClosure p)) : X.finrankEqSubmodule D u =
    subgroupSub (X.maxLeRange D 0 u) • (X.mvPolynomialInProof_3 (supportLeUniv u)).up := by
  have h := X.submoduleEqSubgroupSub D 0 u
  rwa [submoduleEqZ, map_one, one_smul, zero_add] at h

theorem isHomogeneousEqMvPolynomial {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {Φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem} (hΦ : FiniteMassSubmoduleSystem.SubAppCondition Φ) (D : ℕ)
    (u : List (VectorModPow p m × PrimeFieldClosure p)) :
    isHomogeneousInProof hΦ (X.finrankEqSubmodule D u) = subgroupSub (rootSharpMordellConjecture_3 (fun w => MatrixZModCondition.map hΦ (X.mvPolynomialInProof_3 w)) D 0 u) •
        (MatrixZModCondition.map hΦ (X.mvPolynomialInProof_3 (supportLeUniv u))).up := by
  rw [mvPolynomialIdentity_48, isHomogeneousEqSubgroupSub, indicatorIdentity_9, unitsIdentity_7]
  rfl

theorem actIdentity_4 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {Φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem} (hΦ : FiniteMassSubmoduleSystem.SubAppCondition Φ) (g : stableGLModPow p m)
    (x : Ω.F) :
    isHomogeneousInProof hΦ (X.a g • x) = isHomogeneousInProof ((X.act.coneStep g).comp hΦ) x :=
  L2Filtration.ext (funext fun _ => rfl)

theorem isHomogeneousIdentity_2 {M M' M'' : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {Φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem} {Ψ : M'.toSubmoduleSystem.Hom M''.toSubmoduleSystem}
    (hΦ : FiniteMassSubmoduleSystem.SubAppCondition Φ) (hΨ : FiniteMassSubmoduleSystem.SubAppCondition Ψ) (x : M.F) : isHomogeneousInProof (hΦ.comp hΨ) x =
        isHomogeneousInProof hΨ (isHomogeneousInProof hΦ x) :=
  L2Filtration.ext (funext fun _ => rfl)

omit [Fact p.Prime] in
theorem wIdentity_18 {s : stableGLModPow p m} {i : ℕ} (hs : EquivSwapCondition s i) {w : VectorModPow p m} (h0 : w 0 = 0) (hi : w i = 0) :
    s.1 w = w := by
  conv_lhs => rw [← Finsupp.sum_single w]
  conv_rhs => rw [← Finsupp.sum_single w]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hw := Finsupp.mem_support_iff.1 hl
  have hAlgebraMapNeZero : l ≠ 0 := by rintro rfl; exact hw h0
  have hli : l ≠ i := by rintro rfl; exact hw hi
  have e := hs l
  rw [Equiv.swap_apply_of_ne_of_ne hAlgebraMapNeZero hli] at e
  rw [← Finsupp.smul_single_one, map_smul]
  exact congrArg _ e

theorem mulIdentityMulOneEq {s : stableGLModPow p m} {i : ℕ} (hs : EquivSwapCondition s i) : valuationStrictBound s (hyp 1 0) = hyp 1 i := by
  rw [mulIdentity_72, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, (hs l).symm⟩
    exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_right 0 i)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, ?_⟩
    · exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_left 0 i)
    · change s.1 (basisVec _) = basisVec l
      rw [hs, Equiv.swap_apply_self]

theorem isHomogeneousEqAevalIdentity {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ)
    (z : subringInProof_5 p m → M.F)
    (hz : ∀ N, ModulesCondition N → isHomogeneousInProof hφ (X.ζ N) = z N) {s : stableGLModPow p m} {i : ℕ} (hs : EquivSwapCondition s i) {w : VectorModPow p m}
    (h0 : w 0 = 0) (hi : w i = 0) :
    isHomogeneousInProof ((X.act.coneStep s).comp hφ) (X.mvPolynomialInProof_3 w).up = z (aevalIdentity_2 (basisVec i + w)) ∧
      isHomogeneousInProof ((X.act.coneStep s).comp hφ) (X.mvPolynomialInProof_3 w).totalDegreeIffEval = z (hyp 1 i) := by
  constructor
  · change isHomogeneousInProof _ (X.ζ (aevalIdentity_2 (basisVec 0 + w.erase 0))) = _
    rw [← actIdentity_4, X.zModSubfieldEq s (.inl (Submodule.fg_span_singleton _)), spanIdentity_21, Set.image_singleton,
        map_add,
      Finsupp.erase_of_notMem_support (by simpa using h0), wIdentity_18 hs h0 hi, hs,
          Equiv.swap_apply_left]
    exact hz _ (.inl (Submodule.fg_span_singleton _))
  · change isHomogeneousInProof _ (X.ζ (hyp 1 0)) = _
    rw [← actIdentity_4, X.zModSubfieldEq s (.inr (SupportedIUnionMemFrangeTheory.subgroupZMod_11 0)), mulIdentityMulOneEq hs]
    exact hz _ (.inr (SupportedIUnionMemFrangeTheory.subgroupZMod_11 i))

omit [Fact p.Prime] in
theorem addIdentity_300 (ι : ℕ ↪ ℕ) (a b : VectorModPow p m) : isHomogeneousIdentity ι (a + b) = isHomogeneousIdentity ι a + isHomogeneousIdentity ι b := by
  funext ω
  simp [isHomogeneousIdentity, ResidueGeometry.linearForm, Finsupp.sum_add_index', add_mul]

def addSubmonoidSubmoduleSubfield (h : subgroupEquiv) (g : stableGLModPow p m) (ι : ℕ ↪ ℕ) (i : ℕ) : AddSubmonoid (VectorModPow p m) where
  carrier := {w | w 0 = 0 ∧ w i = 0 ∧ g.1 w 0 = 0 ∧ g.1 w i = 0 ∧ moveVar h (isHomogeneousIdentity ι w) = isHomogeneousIdentity ι (g.1 w)}
  add_mem' := by
    rintro a b ⟨a0, algebraicIndependentElim, swapApplyEqIff_4, swapApplyEqIff_3, ha⟩ ⟨b0Impl, bi, swapApplyEqIff_2, swapApplyEqIff_5, hb⟩
    refine ⟨by simp [a0, b0Impl], by simp [algebraicIndependentElim, bi], by simp [swapApplyEqIff_4, swapApplyEqIff_2], by simp [swapApplyEqIff_3, swapApplyEqIff_5], ?_⟩
    rw [map_add, addIdentity_300, addIdentity_300, ← ha, ← hb]
    rfl
  zero_mem' := by
    refine ⟨rfl, rfl, by simp, by simp, ?_⟩
    simp only [map_zero]
    funext ω
    simp [isHomogeneousIdentity, ResidueGeometry.linearForm]

end PrimeNeZeroCondition_30

open PrimeNeZeroCondition_30 in
theorem lamAct : PrimeNeZeroCondition_30 := by
  intro hHZ lamInProof_118 p _ _ W _ D S U lam m hU hUI epInProof_3 ι Ω κ X φ hφ zetaInProof_5 h g s i E u hs hi0Impl hu heiImpl hfix
  let K := (X.act.coneStep s).comp hφ
  have hu' : ∀ l ∈ u, l.1 ∈ addSubmonoidSubmoduleSubfield h g ι i := hu
  have hL : ∀ w ∈ addSubmonoidSubmoduleSubfield h g ι i, MatrixZModCondition.map (K.comp (W.rank_act h)) (X.mvPolynomialInProof_3 w) =
      MatrixZModCondition.map K (X.mvPolynomialInProof_3 (g.1 w)) := by
    rintro w ⟨h0, hi, hg0, hgi, hvImpl⟩
    obtain ⟨up, totalDegreeIffEval⟩ := isHomogeneousEqAevalIdentity X hφ _ zetaInProof_5 hs h0 hi
    obtain ⟨up', hAddEqCastLe⟩ := isHomogeneousEqAevalIdentity X hφ _ zetaInProof_5 hs hg0 hgi
    refine MatrixZModCondition.ext ?_ ?_
    · change isHomogeneousInProof (K.comp (W.rank_act h)) (X.mvPolynomialInProof_3 w).up = isHomogeneousInProof K (X.mvPolynomialInProof_3 (g.1 w)).up
      rw [isHomogeneousIdentity_2 K (W.rank_act h), up, up']
      have e := lamInProof_118 p W D S U lam m hU hUI epInProof_3 ι h (basisVec i + w) (basisVec i + g.1 w) (m + 1)
        (isUnitOneDFunLike (l := i) (by simp [hi])) (isUnitOneDFunLike (l := i) (by simp [hgi])) le_rfl
        (by rw [addIdentity_300, addIdentity_300, ← hvImpl]; exact congrArg (· + moveVar h (isHomogeneousIdentity ι w)) heiImpl)
      rwa [addEqSpan, addEqSpan] at e
    · change isHomogeneousInProof (K.comp (W.rank_act h)) (X.mvPolynomialInProof_3 w).totalDegreeIffEval = isHomogeneousInProof K (X.mvPolynomialInProof_3 (g.1 w)).totalDegreeIffEval
      rw [isHomogeneousIdentity_2 K (W.rank_act h), totalDegreeIffEval, hAddEqCastLe]
      exact hfix _ (hHZ p W D S U lam m ι i hU hUI epInProof_3).2
  rw [actIdentity_4, actIdentity_4, show h • isHomogeneousInProof K (X.finrankEqSubmodule E u) = isHomogeneousInProof (K.comp (W.rank_act h)) (X.finrankEqSubmodule E u) from
    L2Filtration.ext (funext fun _ => rfl), isHomogeneousEqMvPolynomial, isHomogeneousEqMvPolynomial,
        nilConsMem _ (fun w => MatrixZModCondition.map K (X.mvPolynomialInProof_3 w)) g _ hL E u hu' 0
    (zero_mem _), map_zero,
    mapListSumMapMapGt, hL _ (pMembership_4 hu')]

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end

end
