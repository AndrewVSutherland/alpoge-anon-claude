import P.NumberFieldAbc.WittAuxiliaryPolynomials.Count
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction2

section

noncomputable section
namespace Arithmetic.WittVectorMethod.CharPAuxiliary
open WittVectorDegrees

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : MulCompatibleAddSubgroups S} {α m : ℕ} {γ δ : ℤ}
  {a b : WittVector p S}

omit [Fact p.Prime] in
theorem CoeffCondition_6.mulLeMulOfNonnegRightGcongr (hΦ : Monotone Φ.F) (ha : CoeffCondition_6 p Φ α γ m a) {j : ℕ} (hj : j ≤ m) :
    AnalyticAtCondition Φ (γ + α * j) j a := fun i hi =>
  hΦ (mul_le_mul_of_nonneg_right (by gcongr) (by positivity)) (ha i (hi.trans hj))

omit [Fact p.Prime] in
theorem CoeffCondition_6.mono (hΦ : Monotone Φ.F) (ha : CoeffCondition_6 p Φ α γ m a) (h : γ ≤ δ) :
    CoeffCondition_6 p Φ α δ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (ha j hj)

theorem CoeffCondition_6.aevalIff : CoeffCondition_6 p Φ α γ m (0 : WittVector p S) := fun j _ => by
  rw [WittVector.zero_coeff]
  exact zero_mem _

theorem CoeffCondition_6.add (hΦ : Monotone Φ.F) (ha : CoeffCondition_6 p Φ α γ m a) (hb : CoeffCondition_6 p Φ α γ m b) :
    CoeffCondition_6 p Φ α γ m (a + b) :=
  fun j hj => (AnalyticAtCondition.add (ha.mulLeMulOfNonnegRightGcongr hΦ hj) (hb.mulLeMulOfNonnegRightGcongr hΦ hj)) j le_rfl

theorem CoeffCondition_6.existsCharZeroIsAlgClosed (hΦ : Monotone Φ.F) (ha : CoeffCondition_6 p Φ α γ m a) : CoeffCondition_6 p Φ α γ m (-a) :=
  fun j hj => (AnalyticAtCondition.existsCharZeroIsAlgClosed (ha.mulLeMulOfNonnegRightGcongr hΦ hj)) j le_rfl

theorem CoeffCondition_6.mprInProof (hΦ : Monotone Φ.F) {ι : Type} {t : Finset ι} {c : ι → WittVector p S}
    (h : ∀ i ∈ t, CoeffCondition_6 p Φ α γ m (c i)) : CoeffCondition_6 p Φ α γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact CoeffCondition_6.aevalIff
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hΦ
        (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

omit [Fact p.Prime] in
theorem CoeffCondition_6.coeffCondition_11 (hΦ : Monotone Φ.F) (ha : AnalyticAtCondition Φ γ m a) : CoeffCondition_6 p Φ α γ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by positivity))
    (ha j hj)

omit [Fact p.Prime] in
theorem CoeffCondition_6.coeffCondition_14 (hΦ : Monotone Φ.F) (ha : AnalyticAtCondition Φ γ m a) (h0 : a.coeff 0 = 0) :
    CoeffCondition_6 p Φ α (γ - α) m a := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [h0]
    exact zero_mem _
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha j hj)
    have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj0
    have hα : (0 : ℤ) ≤ α := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hα]

theorem CoeffCondition_6.wittVector_6 {i : ℕ} {x : S} (hx : x ∈ Φ.F ((γ + α * i) * (p : ℤ) ^ i)) :
    CoeffCondition_6 p Φ α γ m (ToIMulGeomSumTheory.wittVector_6 p i x) := by
  intro j _
  rw [ToIMulGeomSumTheory.wittVectorIdentity_18]
  split_ifs with h
  · subst h
    exact hx
  · exact zero_mem _

theorem CoeffCondition_6.congr (ha : CoeffCondition_6 p Φ α γ m a)
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) : CoeffCondition_6 p Φ α γ m b := by
  intro j hj
  have := congrArg (fun x => x.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h
  simp only [WittVector.coeff_truncate] at this
  rw [← this]
  exact ha j hj

theorem CoeffCondition_6.mul [CharP S p] (hΦ : Monotone Φ.F) (ha : CoeffCondition_6 p Φ α γ m a)
    (hb : CoeffCondition_6 p Φ α δ m b) :
    CoeffCondition_6 p Φ α (γ + δ) m (a * b) := by
  refine CoeffCondition_6.congr (a := (∑ i ∈ Finset.range (m + 1), ToIMulGeomSumTheory.wittVector_6 p i (a.coeff i)) *
    (∑ i ∈ Finset.range (m + 1), ToIMulGeomSumTheory.wittVector_6 p i (b.coeff i))) ?_ ?_
  · rw [Finset.sum_mul_sum]
    refine CoeffCondition_6.mprInProof hΦ fun i hi => CoeffCondition_6.mprInProof hΦ fun l hl => ?_
    rw [ToIMulGeomSumTheory.wittVectorIdentity_34]
    apply CoeffCondition_6.wittVector_6
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hl' : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 := Φ.pow (ha i hi') (p ^ l)
    have h2 := Φ.pow (hb l hl') (p ^ i)
    convert Φ.mul h1 h2 using 2
    push_cast
    ring
  · rw [map_mul, map_mul, ← ToIMulGeomSumTheory.wittVectorIdentity_28, ← ToIMulGeomSumTheory.wittVectorIdentity_28]

def addSubgroupWittVector (hΦ : Monotone Φ.F) (α : ℕ) (γ : ℤ) (m : ℕ) : AddSubgroup (WittVector p S) where
  carrier := {a | CoeffCondition_6 p Φ α γ m a}
  add_mem' ha hb := CoeffCondition_6.add hΦ ha hb
  zero_mem' := CoeffCondition_6.aevalIff
  neg_mem' ha := CoeffCondition_6.existsCharZeroIsAlgClosed hΦ ha

def wittVector_92 [CharP S p] (hΦ : Monotone Φ.F) (α m : ℕ) : MulCompatibleAddSubgroups (WittVector p S) where
  F γ := addSubgroupWittVector hΦ α γ m
  one := by
    show CoeffCondition_6 p Φ α 0 m 1
    exact CoeffCondition_6.coeffCondition_11 hΦ AnalyticAtCondition.ackMembership
  mul {x y u v} hu hvImpl := by
    show CoeffCondition_6 p Φ α (x + y) m (u * v)
    exact CoeffCondition_6.mul hΦ hu hvImpl

theorem coeffEqWittVector_3 (j : ℕ) (a b : WittVector p S) :
    (a + b).coeff j - a.coeff j - b.coeff j
      = (WittVector.select (· < j) a + WittVector.select (· < j) b).coeff j := by
  classical
  let P : ℕ → Prop := fun l => l < j
  have selImpl : ∀ (Q : ℕ → Prop) [DecidablePred Q] (x : WittVector p S) (l : ℕ),
      (WittVector.select Q x).coeff l = if Q l then x.coeff l else 0 := by
    intro Q _ x l
    simp [WittVector.select]
  set c := WittVector.select P a + WittVector.select P b with hc
  set a2 := WittVector.select (fun i => ¬P i) a
  set b2Impl := WittVector.select (fun i => ¬P i) b
  set c2 := WittVector.select (fun i => ¬P i) c
  have hi : ∀ (x : WittVector p S), ∀ l < j, (WittVector.select (fun i => ¬P i) x).coeff l = 0 := by
    intro x l hl
    rw [selImpl]
    simp [P, hl]
  have e : a + b = WittVector.select P c + (c2 + (a2 + b2Impl)) := by
    have singleIdentity : WittVector.select P a + a2 = a := WittVector.select_add_select_not P a
    have evalIdentity : WittVector.select P b + b2Impl = b := WittVector.select_add_select_not P b
    rw [← add_assoc, WittVector.select_add_select_not, hc]
    linear_combination -singleIdentity - evalIdentity
  have hab := subsemiringDep.coeffIdentity_17 (hi a) (hi b)
  have hcab := subsemiringDep.coeffIdentity_17 (x := c2) (hi c) hab.1
  rw [e, WittVector.coeff_add_of_disjoint j, hcab.2, hab.2]
  · rw [selImpl]
    simp only [P, lt_irrefl, ↓reduceIte]
    have h1 : c2.coeff j = c.coeff j := by rw [selImpl]; simp [P]
    have h2 : a2.coeff j = a.coeff j := by rw [selImpl]; simp [P]
    have h3 : b2Impl.coeff j = b.coeff j := by rw [selImpl]; simp [P]
    rw [h1, h2, h3]
    ring
  · intro l
    by_cases hl : l < j
    · exact Or.inr (hcab.1 l hl)
    · left
      rw [selImpl]
      simp [P, hl]

omit [Fact p.Prime] in
theorem CoeffCondition_6.wittVectorStrictBound (hΦ : Monotone Φ.F) (ha : CoeffCondition_6 p Φ α γ m a) {j : ℕ} (hj : j ≤ m) :
    AnalyticAtCondition Φ (γ - α + α * j) j (WittVector.select (· < j) a) := by
  intro l hl
  have selImpl : (WittVector.select (· < j) a).coeff l = if l < j then a.coeff l else 0 := by
    simp [WittVector.select]
  rw [selImpl]
  split_ifs with h
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha l (hl.trans hj))
    have h1 : (l : ℤ) + 1 ≤ j := by exact_mod_cast h
    have hα : (0 : ℤ) ≤ α := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hα]
  · exact zero_mem _

theorem CoeffCondition_6.coeffMemPow_3 (hΦ : Monotone Φ.F) (ha : CoeffCondition_6 p Φ α γ m a)
    (hb : CoeffCondition_6 p Φ α γ m b) {j : ℕ}
    (hj : j ≤ m) : (a + b).coeff j - a.coeff j - b.coeff j ∈ Φ.F
        ((γ - α + α * j) * (p : ℤ) ^ j) := by
  rw [coeffEqWittVector_3]
  exact (AnalyticAtCondition.add (ha.wittVectorStrictBound hΦ hj) (hb.wittVectorStrictBound hΦ hj)) j le_rfl

theorem CoeffCondition_6.coeffMembership_4 (hΦ : Monotone Φ.F) {ι : Type} (t : Finset ι) (c : ι → WittVector p S)
    (h : ∀ i ∈ t, CoeffCondition_6 p Φ α γ m (c i)) {j : ℕ} (hj : j ≤ m) :
    (∑ i ∈ t, c i).coeff j - ∑ i ∈ t, (c i).coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, WittVector.zero_coeff, sub_self]
    exact zero_mem _
  | insert i t hi ih =>
    have hmem : ∀ l ∈ t, CoeffCondition_6 p Φ α γ m (c l) := fun l hl => h l (Finset.mem_insert_of_mem hl)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have e : (c i + ∑ l ∈ t, c l).coeff j - ((c i).coeff j + ∑ l ∈ t, (c l).coeff j)
        = ((c i + ∑ l ∈ t, c l).coeff j - (c i).coeff j - (∑ l ∈ t, c l).coeff j)
          + ((∑ l ∈ t, c l).coeff j - ∑ l ∈ t, (c l).coeff j) := by ring
    rw [e]
    exact add_mem (CoeffCondition_6.coeffMemPow_3 hΦ (h i (Finset.mem_insert_self _ _)) (CoeffCondition_6.mprInProof hΦ hmem) hj)
      (ih hmem)

end Arithmetic.WittVectorMethod.CharPAuxiliary

theorem Arithmetic.WittVectorMethod.CharPAuxiliary.primeArithmetic : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.WittVectorMethod.CharPAuxiliary.CharPMonotoneCondition p := by
  intro p _ S _ _ Φ α m hΦ
  refine ⟨⟨wittVector_92 hΦ α m, fun γ δ h a ha => CoeffCondition_6.mono hΦ ha h, fun γ a => Iff.rfl⟩,
    fun γ a ha => ⟨CoeffCondition_6.coeffCondition_11 hΦ ha, fun h0 => CoeffCondition_6.coeffCondition_14 hΦ ha h0⟩,
    fun γ ι t c hc j _ hjm => CoeffCondition_6.coeffMembership_4 hΦ t c hc hjm⟩

end

end

section

noncomputable section

namespace Arithmetic.WittVectorMethod.CharPAuxiliary

namespace ArithmeticSubmoduleMatrixCondition_3

open MvPolynomial WittVectorDegrees

section wittVector_124

def stepTerminationBy {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S) (j : ℕ) : S :=
  step (fun k => if _h : k < j then stepTerminationBy step k else 0) j
termination_by j

theorem stepIdentity_26 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S)
    (hstepImpl : ∀ e e' j, (∀ k < j, e k = e' k) → step e j = step e' j) (j : ℕ) :
    stepTerminationBy step j = step (stepTerminationBy step) j := by
  rw [stepTerminationBy]
  exact hstepImpl _ _ _ fun k hk => by simp [hk]

end wittVector_124

section Degree

variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem pderivEqZero {σ Λ : Type} [CommRing Λ] (i : σ) (Q : MvPolynomial σ Λ) :
    (pderiv i Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hb))
  have e := tsub_add_cancel_of_le (tsub_le_self : b - Finsupp.single i 1 ≤ b)
  conv_rhs => rw [← e]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_left _ _

end Degree

section Basic

theorem subsemiringDepEqCoeff {p : ℕ} {S : Type} [CommRing S] (j n : ℕ) (a : WittVector p S) :
    (subsemiringDep.algebraicIndependentEqZero j a).coeff n = if n ≤ j then a.coeff n else 0 := rfl

end Basic

section Witt

variable (p : ℕ) {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R]

variable {s : ℕ}

variable [Fact p.Prime] {H g : ℕ} {Φ : TotalDegreeTopCondition K R s H} {y : R} {ξ : Fin s → R}

end Witt

end ArithmeticSubmoduleMatrixCondition_3

end Arithmetic.WittVectorMethod.CharPAuxiliary

end

end

section

noncomputable section
namespace Arithmetic.WittVectorMethod.CharPAuxiliary.MvPowerSeriesCondition
open MvPolynomial WittVectorDegrees ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.WittVectorMethod.CharPAuxiliary

section Weight
variable {p : ℕ}

theorem finsuppEqInl {σ : Type} [Fintype σ] (w : σ → ℕ) (b : σ →₀ ℕ) :
    Finsupp.weight w b = ∑ v, b v * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [smul_eq_mul]

theorem finsuppBound_3 {σ : Type} [Fintype σ] {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (b : σ →₀ ℕ) :
    Finsupp.weight w b ≤ Finsupp.weight w' b := by
  rw [finsuppEqInl, finsuppEqInl]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

theorem unfoldLeMulOfPosLeftLe {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : mvPolynomialWittVector_3 p i v ≤ analyticAtMatrix p v := by
  unfold mvPolynomialWittVector_3 analyticAtMatrix
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _

variable [Fact p.Prime]

theorem finsuppBound_8 {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) (v : Fin s × Fin m) :
    b v ≤ Finsupp.weight (analyticAtMatrix p) b := by
  have hvImpl : 0 < analyticAtMatrix p v := by
    unfold analyticAtMatrix
    exact Nat.mul_pos (Nat.succ_pos _) (pow_pos (Fact.out : p.Prime).pos _)
  rw [finsuppEqInl]
  calc b v ≤ b v * analyticAtMatrix p v := Nat.le_mul_of_pos_right _ hvImpl
    _ ≤ ∑ u, b u * analyticAtMatrix p u :=
      Finset.single_le_sum (f := fun u => b u * analyticAtMatrix p u) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ v)

theorem finsuppBound_2 (s m N : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ N}.Finite := by
  refine (Set.finite_range fun f : Fin s × Fin m → Fin (N + 1) =>
    Finsupp.equivFunOnFinite.symm fun v => (f v : ℕ)).subset fun b hb => ?_
  refine ⟨fun v => ⟨b v, Nat.lt_succ_of_le ((finsuppBound_8 b v).trans hb)⟩, ?_⟩
  ext v
  simp

end Weight

section Shell
variable (p : ℕ) [Fact p.Prime] {s m : ℕ} (l : ℕ)

end Shell

section Degree
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalDegreeTopCondition K R s H)

end Degree

section Edge
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R]
  [Algebra K R]
  {s H : ℕ} (Φ : TotalDegreeTopCondition K R s H)

end Edge

section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R]
  [Algebra K R]
  {s H g m : ℕ} {Φ : TotalDegreeTopCondition K R s H} {B : Type} [DecidableEq B] (𝒯 : RootParFinrankBoundJacData p K Φ g B)
  (η : B → Fin m → mvPolynomialWittVector_2 R s m) (N : ℕ)

end Frames

section EqnsCarrier
variable {s m : ℕ}

variable (K : Type) [Field K]

end EqnsCarrier

section Arithmetic

end Arithmetic

end Arithmetic.WittVectorMethod.CharPAuxiliary.MvPowerSeriesCondition

end

end

section

namespace Arithmetic.WittVectorMethod.CharPAuxiliary

theorem finrankBound_34 {K U R ι : Type} [Field K] [AddCommGroup U] [Module K U]
    [Module.Finite K U] [AddCommGroup R] [Module K R] [DecidableEq ι] (st : ι → ℕ)
    (f : ι → U →ₗ[K] R) (W : ι → Submodule K R) (hW : ∀ n, Module.Finite K (W n))
    (hf : ∀ n u, (∀ n', st n' < st n → f n' u = 0) → f n u ∈ W n) (s : Finset ι) :
    (∀ n ∈ s, ∀ n', st n' < st n → n' ∈ s) →
      Module.finrank K U ≤
        Module.finrank K ↥(⨅ n ∈ s, LinearMap.ker (f n)) + ∑ n ∈ s, Module.finrank K (W n) := by
  induction s using Finset.induction_on_max_value st with
  | empty =>
    intro _
    have htop : (⨅ n ∈ (∅ : Finset ι), LinearMap.ker (f n)) = ⊤ :=
      le_antisymm le_top (le_iInf fun n => le_iInf fun h => by simp at h)
    rw [htop, finrank_top]
    exact Nat.le_add_right _ _
  | insert a s ha hmax ih =>
    intro hclImpl
    have hcl' : ∀ n ∈ s, ∀ n', st n' < st n → n' ∈ s := by
      intro n hn n' hlt
      rcases Finset.mem_insert.mp (hclImpl n (Finset.mem_insert_of_mem hn) n' hlt) with h | h
      · subst h; exact absurd (hmax n hn) (not_le.mpr hlt)
      · exact h
    have key := ih hcl'
    have hinImpl : ∀ u ∈ ⨅ n ∈ s, LinearMap.ker (f n), f a u ∈ W a := by
      intro u hu
      refine hf a u fun n' hlt => ?_
      rcases Finset.mem_insert.mp (hclImpl a (Finset.mem_insert_self a s) n' hlt) with h | h
      · subst h; exact absurd hlt (lt_irrefl _)
      · simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hu
        exact hu n' h
    haveI := hW a
    let ψ := f a ∘ₗ (⨅ n ∈ s, LinearMap.ker (f n)).subtype
    have hrange : Module.finrank K (LinearMap.range ψ) ≤ Module.finrank K (W a) := by
      apply Submodule.finrank_mono
      rintro _ ⟨u, rfl⟩
      exact hinImpl u u.2
    have hkerImpl : (LinearMap.ker ψ).map (⨅ n ∈ s, LinearMap.ker (f n)).subtype =
        ⨅ n ∈ insert a s, LinearMap.ker (f n) := by
      rw [LinearMap.ker_comp, Submodule.map_comap_subtype, Finset.iInf_insert]
      exact inf_comm _ _
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    have hk : Module.finrank K (LinearMap.ker ψ) =
        Module.finrank K ↥(⨅ n ∈ insert a s, LinearMap.ker (f n)) := by
      rw [← hkerImpl, Submodule.finrank_map_subtype_eq]
    rw [Finset.sum_insert ha]
    omega

theorem finrankBoundUniv : ∀ (K : Type) [Field K], SubmoduleFinrankCondition_5 K := by
  intro K _ U R ι _ _ _ _ _ _ st f W hW hf hlt
  classical
  have h := finrankBound_34 st f W hW hf Finset.univ
    (fun _ _ _ _ => Finset.mem_univ _)
  have hpos : 0 < Module.finrank K ↥(⨅ n ∈ (Finset.univ : Finset ι), LinearMap.ker (f n)) := by
    omega
  obtain ⟨⟨u, hu⟩, hNeInProof⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  refine ⟨u, fun h0 => hNeInProof (Subtype.ext h0), fun n => ?_⟩
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hu
  exact hu n (Finset.mem_univ n)

end Arithmetic.WittVectorMethod.CharPAuxiliary

end
