import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SubNegS
import P.InvariantKernelsAndNorms.FundamentalDomains.CanonicalHeightsBaseCondition
set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.dualNumber
open Matrix Set PureShimura.ChevalleyGroups.Jm
open IsNilpotent (exp)
variable {n : ℕ} {K : Type} [Field K] [CharZero K] {A : submoduleInProof_29 n K} {g g' ω ω' ε : FlipCondition n K} {h s x y : MatrixMvPolynomialCondition n K} {c d : Fin n → ℤ}
variable (A) in
def subringMvPolynomial_2 : Subalgebra K (FlipCondition n K) := .centralizer K (range A)
theorem mvPolynomialIff_2 : ω ∈ subringMvPolynomial_2 A ↔ ∀ x, A x * ω = ω * A x := forall_mem_range
theorem castHomEqPolynomial (w : ω ∈ subringMvPolynomial_2 A) (x y) : A x *ᵥ ω *ᵥ y = ω *ᵥ A x *ᵥ y := by rw [mulVec_mulVec, mvPolynomialIff_2.1 w, mulVec_mulVec]
theorem submoduleInProof_19.polynomialEqCastHom (l : submoduleInProof_19 A) (w : ω ∈ subringMvPolynomial_2 A) (x) : A (ω *ᵥ x) = ω * A x := Matrix.ext_of_mulVec_single fun b => by
  rw [l.alt, castHomEqPolynomial w, ← mulVec_neg, ← l.alt, mulVec_mulVec]
theorem submoduleInProof_19.mulIdentity_40 (l : submoduleInProof_19 A) (w : ω ∈ subringMvPolynomial_2 A) (w' : ω' ∈ subringMvPolynomial_2 A) (x) : ω *ᵥ ω' *ᵥ x = ω' *ᵥ ω *ᵥ x := sub_eq_zero.1 (l.inj (by
  rw [map_sub, l.polynomialEqCastHom w, ← mvPolynomialIff_2.1 w, l.polynomialEqCastHom w', l.polynomialEqCastHom w', l.polynomialEqCastHom w, mul_assoc, mvPolynomialIff_2.1 w, sub_self]))
theorem gMemSubring_2 (e : totalDegreeEqElim K c * g = g * totalDegreeEqElim K c) : g ∈ subringInProof_5 K c {0} := fun a b f => by
  have := existsNeZeroInjective e a b
  rw [totalDegreeEqElim, diagonal_mul, mul_diagonal] at this
  exact (mul_eq_zero.1 (show ((c a - c b : ℤ) : K) * g a b = 0 by push_cast; linear_combination this)).resolve_left (Int.cast_ne_zero.2 f)
theorem submoduleIff_56 {k : ℤ} : y ∈ submoduleInProof_32 K c {k} ↔ totalDegreeEqElim K c *ᵥ y = (k : K) • y := ⟨fun a => funext fun b => by
    rw [totalDegreeEqElim, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases f : c b = k
    · rw [f]
    · rw [a b f, mul_zero, mul_zero], fun e b f => by
  have := congrFun e b
  rw [totalDegreeEqElim, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at this
  exact (mul_eq_mul_right_iff.1 this).resolve_left fun z => f (Int.cast_injective z)⟩
theorem isNilpotentInProof_18 (r : KillKillData A d) {k : ℤ} (a : y ∈ submoduleInProof_32 K d {k}) (e : k ≠ 0) : IsNilpotent (A y) :=
  e.lt_or_gt.elim (fun c => isNilpotentInProof_13 (subringMembership_62 r fun b f => a b fun z => f (lt_of_eq_of_lt z c))) fun c =>
    isNilpotentInProof_13 (d := -d) (subringMembership_62 (fun i a b z => by simp only [Pi.neg_apply, r i a b z, neg_add]) fun b f => a b fun z =>
      f (neg_neg_of_pos (lt_of_lt_of_eq c z.symm)))
theorem submoduleInProof_19.ringHomEqSupport (l : submoduleInProof_19 A) (r : KillKillData A c) : ∃ s, A s = totalDegreeEqElim K c := (l.valuationBound_6 fun x => by
  rw [singleIdentity_29 x, singleIdentity_29, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Matrix.ext fun a b => ?_
  simp only [totalDegreeEqElim, mulVec_diagonal, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases z : A (Pi.single i 1) a b = 0
  · simp [z]
  · rw [r i a b z]; push_cast; ring).imp fun _ => Eq.symm
abbrev TotalDegreeValuationSubringCondition (B : FlipCondition n K) : Prop := ⨆ i : ℤ, Module.End.eigenspace B.mulVecLin i = ⊤
theorem eqTopIffOneMulVec {B : FlipCondition n K} (e : g * g' = 1) (f : g * totalDegreeEqElim K c = B * g) : TotalDegreeValuationSubringCondition B := eq_top_iff.2 fun v _ => by
  rw [← one_mulVec v, ← e, ← mulVec_mulVec, pi_eq_sum_univ' (g' *ᵥ v), mulVec_sum]
  refine sum_mem fun b _ => Submodule.mem_iSup_of_mem (c b) (Module.End.mem_eigenspace_iff.2 ?_)
  rw [mulVecLin_apply, mulVec_mulVec, ← f, ← mulVec_mulVec, mulVec_smul, totalDegreeEqElim, diagonalEqSingle, smul_comm, mulVec_smul]
theorem low {E X Y : FlipCondition n K} (z : IsNilpotent E) (r1 : E * X = X * E + Y) (r2 : E * Y = Y * E - (2 : K) • E) {v w : MatrixMvPolynomialCondition n K} (k i : ℕ)
    (p : 0 < k + i) (a : E *ᵥ v = 0) (b : Y *ᵥ v = -((k : K) • v)) (e : E ^ i *ᵥ w = v) : v = 0 := by
  have : ∀ j : ℕ, ∃ w, E ^ (i + j) *ᵥ w = v := fun j => by
    induction j with
    | zero => exact ⟨w, e⟩
    | succ j ih =>
      obtain ⟨w, hw⟩ := ih
      have := congrArg (· *ᵥ w) (powIdentity_106 r1 r2 (i + j))
      have a' : E ^ (i + j + 1) *ᵥ w = 0 := by rw [pow_succ', ← mulVec_mulVec, hw, a]
      simp only [sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, a', hw, mulVec_zero, b] at this
      have q : (i + j + 1 : K) ≠ 0 := by exact_mod_cast (i + j).succ_ne_zero
      have q' : (k + i + j : K) ≠ 0 := by exact_mod_cast (show k + i + j ≠ 0 by omega)
      refine ⟨(-((i + j + 1) * (k + i + j) : K)⁻¹) • X *ᵥ w, ?_⟩
      rw [mulVec_smul, ← add_assoc, this]
      match_scalars; field_simp; ring
  obtain ⟨j, hj⟩ := z
  obtain ⟨w, hw⟩ := this j
  rw [← hw, pow_add, hj, mul_zero, zero_mulVec]
variable (A d) in
def matrixInProof_16 : AddSubgroup (Fin n → ℤ) where
  carrier := {c | KillKillData A c ∧ ∀ a, d a = 0 → c a = 0}
  zero_mem' := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  add_mem' := fun p q => ⟨fun i a b z => by simp only [Pi.add_apply, p.1 i a b z, q.1 i a b z]; ring, fun a z => by simp [p.2 a z, q.2 a z]⟩
  neg_mem' := fun p => ⟨fun i a b z => by simp only [Pi.neg_apply, p.1 i a b z, neg_add], fun a z => by simp [p.2 a z]⟩
variable (A h) in
def subgroupInProof_8 (s : MatrixMvPolynomialCondition n K) : Prop := TotalDegreeValuationSubringCondition (A s) ∧ ∀ b, A h *ᵥ b = 0 → A s *ᵥ b = 0
variable (A d) in
def submoduleInProof_3 (χ : (Fin n → ℤ) → ℤ) : Submodule K (MatrixMvPolynomialCondition n K) := ⨅ c ∈ matrixInProof_16 A d, submoduleInProof_32 K c {χ c}
variable {χ χ' finiteIndexInProof_45 : (Fin n → ℤ) → ℤ}
theorem addLeN : y ∈ submoduleInProof_3 A d χ ↔ ∀ c ∈ matrixInProof_16 A d, y ∈ submoduleInProof_32 K c {χ c} := by simp only [submoduleInProof_3, Submodule.mem_iInf]
theorem submoduleMembership_16 (a : x ∈ submoduleInProof_3 A d χ) (b : y ∈ submoduleInProof_3 A d χ') (e : ∀ c ∈ matrixInProof_16 A d, χ c + χ' c = finiteIndexInProof_45 c) : A x *ᵥ y ∈ submoduleInProof_3 A d finiteIndexInProof_45 :=
  addLeN.2 fun c p => valuationLtOne_49 (subringMembership_62 p.1 (addLeN.1 a c p)) (addLeN.1 b c p) (by rintro _ rfl _ rfl; exact e c p)
theorem singleMemSubmodule_8 (a) : (Pi.single a 1 : MatrixMvPolynomialCondition n K) ∈ submoduleInProof_3 A d (· a) := addLeN.2 fun _ _ => singleMemSubmodule_9 rfl
theorem submoduleMembership_108 (k : ∀ c ∈ matrixInProof_16 A d, g ∈ subringInProof_5 K c {0}) (b : y ∈ submoduleInProof_3 A d χ) : g *ᵥ y ∈ submoduleInProof_3 A d χ :=
  addLeN.2 fun c p => valuationLtOne_49 (k c p) (addLeN.1 b c p) (by rintro _ rfl _ rfl; exact zero_add _)
theorem submoduleInProof_19.subringMembership_38 (l : submoduleInProof_19 A) (w : ω ∈ subringMvPolynomial_2 A) (r : KillKillData A c) : ω ∈ subringInProof_5 K c {0} := let ⟨s, e⟩ := l.ringHomEqSupport r; gMemSubring_2 (e ▸ mvPolynomialIff_2.1 w s)
variable (A) in
def submoduleInProof_69 : Submonoid (FlipCondition n K) := .closure {g | ∃ z, IsNilpotent (A z) ∧ g = exp (A z)}
theorem expMemSubmodule_3 (z : IsNilpotent (A x)) (t : K) : exp (t • A x) ∈ submoduleInProof_69 A := Submonoid.subset_closure ⟨t • x, by
  rw [map_smul]; exact ⟨z.smul t, rfl⟩⟩
theorem submonoidClosureInduction_3 {P : FlipCondition n K → Prop} (o : P 1) (r : ∀ z, IsNilpotent (A z) → P (exp (A z))) (m : ∀ a b, P a → P b → P (a * b)) (k : g ∈ submoduleInProof_69 A) :
    P g := Submonoid.closure_induction (motive := fun g _ => P g) (by rintro _ ⟨z, a, rfl⟩; exact r z a) o (fun a b _ _ => m a b) k
theorem mulEqOne_46 (k : g ∈ submoduleInProof_69 A) : ∃ g' ∈ submoduleInProof_69 A, g * g' = 1 := submonoidClosureInduction_3 (P := fun g => ∃ g' ∈ submoduleInProof_69 A, g * g' = 1) ⟨1, one_mem _, one_mul _⟩
  (fun z a => ⟨_, expMemSubmodule_3 a (-1), by rw [neg_one_smul, a.exp_mul_exp_neg_self]⟩)
  (fun a b ⟨_, p, q⟩ ⟨_, r, t⟩ => ⟨_, mul_mem r p, by rw [mul_assoc, ← mul_assoc b, t, one_mul, q]⟩) k
theorem commuteInProof_29 (k : g ∈ submoduleInProof_69 A) (w : ω ∈ subringMvPolynomial_2 A) : Commute ω g :=
  submonoidClosureInduction_3 (.one_right _) (fun z _ => isNilpotentIdentity_2 (mvPolynomialIff_2.1 w z).symm) (fun _ _ => .mul_right) k
theorem submoduleInProof_19.evalGtIdentity (l : submoduleInProof_19 A) (k : g ∈ submoduleInProof_69 A) : MvPolynomialIsHomogeneousCondition A g := submonoidClosureInduction_3 (fun x => by simp) (fun _ => l.hexpImpl) (fun _ _ => MvPolynomialIsHomogeneousCondition.mul) k
theorem MvPolynomialIsHomogeneousCondition.evalGtIdentity (a : MvPolynomialIsHomogeneousCondition A g) (e : g * g' = 1) {u} (k : u ∈ submoduleInProof_69 A) : ∃ v ∈ submoduleInProof_69 A, g * u = v * g :=
  submonoidClosureInduction_3 (P := fun u => ∃ v ∈ submoduleInProof_69 A, g * u = v * g) ⟨1, one_mem _, by simp⟩
    (fun z b => ⟨_, Submonoid.subset_closure ⟨_, b.imp fun _ => a.aevalEqZero_2 e, rfl⟩, a.cexp e b⟩)
    (fun _ _ ⟨y, y1Impl, y2⟩ ⟨z, z1Impl, z2Impl⟩ => ⟨y * z, mul_mem y1Impl z1Impl, by rw [← mul_assoc, y2, mul_assoc, z2Impl, mul_assoc]⟩) k
def rankLeMinpoly (t : K) (c : Fin n → ℤ) : FlipCondition n K := diagonal fun a => t ^ c a
theorem addEqPrimes {t : K} (t0 : t ≠ 0) (c c' : Fin n → ℤ) : rankLeMinpoly t c * rankLeMinpoly t c' = rankLeMinpoly t (c + c') := by simp [rankLeMinpoly, zpow_add₀ t0]
theorem oneIdentity_151 (t : K) : rankLeMinpoly t (0 : Fin n → ℤ) = 1 := by simp [rankLeMinpoly]
variable (A h d ε) in
structure submoduleAddSubmonoid : Prop extends submoduleInProof_19 A where
  grImpl : A h = totalDegreeEqElim K d
  cenImpl : ε ∈ subringMvPolynomial_2 A
  idem : ε * ε = ε
  fix : ε *ᵥ h = h
  detIdentity_2 : ∀ ω ∈ subringMvPolynomial_2 A, ∀ y, ε *ᵥ y = y → y ≠ 0 → ω *ᵥ y = 0 → ω * ε = 0
  oneLtLog : ∀ b, ε *ᵥ b = b → A h *ᵥ b = 0 → b ∈ Submodule.span K {v | ∃ ω ∈ subringMvPolynomial_2 A, ∃ s, subgroupInProof_8 A h s ∧ v = ω *ᵥ s}
  singleEqDiagonal : ∀ s, subgroupInProof_8 A h s → ∃ c, A s = totalDegreeEqElim K c
variable (σ : submoduleAddSubmonoid A ε h d)
include σ
theorem submoduleAddSubmonoid.ddImpl : d ∈ matrixInProof_16 A d := ⟨σ.tosubmoduleInProof_19.comapInProof σ.grImpl, fun _ => id⟩
theorem submoduleAddSubmonoid.aevalIff : A h *ᵥ y = 0 ↔ y ∈ submoduleInProof_32 K d {0} := by rw [submoduleIff_56, σ.grImpl, Int.cast_zero, zero_smul]
theorem submoduleAddSubmonoid.ringHomEqSupport (k : subgroupInProof_8 A h s) : ∃ c ∈ matrixInProof_16 A d, A s = totalDegreeEqElim K c := by
  obtain ⟨c, e⟩ := σ.singleEqDiagonal s k
  refine ⟨c, ⟨σ.tosubmoduleInProof_19.comapInProof e, fun a z => ?_⟩, e⟩
  simpa [e, totalDegreeEqElim] using congrFun (k.2 (Pi.single a 1) (σ.aevalIff.2 (singleMemSubmodule_9 z))) a
theorem submoduleAddSubmonoid.valuationLtIsAlgebraic (k : c ∈ matrixInProof_16 A d) : ∃ s, subgroupInProof_8 A h s ∧ A s = totalDegreeEqElim K c := by
  obtain ⟨s, e⟩ := σ.tosubmoduleInProof_19.ringHomEqSupport k.1
  refine ⟨s, ⟨eqTopIffOneMulVec (one_mul 1) (by rw [e, one_mul, mul_one]), fun b z => ?_⟩, e⟩
  rw [e, submoduleIff_56.1 (show b ∈ submoduleInProof_32 K c {0} from fun a f => σ.aevalIff.1 z a fun y => f (k.2 a y)), Int.cast_zero, zero_smul]
theorem submoduleAddSubmonoid.inlEqOne (a : y ∈ submoduleInProof_3 A d χ) (e : χ d ≠ 0) : ε *ᵥ y = y := smul_right_injective _ (Int.cast_ne_zero (α := K).2 e) (by
  have := submoduleIff_56.1 (addLeN.1 a d σ.ddImpl)
  show (χ d : K) • ε *ᵥ y = (χ d : K) • y
  rw [← mulVec_smul, ← this, mulVec_mulVec, ← σ.grImpl, ← σ.tosubmoduleInProof_19.polynomialEqCastHom σ.cenImpl, σ.fix])
theorem submoduleAddSubmonoid.arithmeticActionImpl (χ) (a : ε *ᵥ x = x) (b : x ∈ submoduleInProof_3 A d 0) : (∀ y, A h *ᵥ y = 0 → A x *ᵥ y = 0) ∧
    ∃ φ ∈ subringMvPolynomial_2 A, (∀ y ∈ submoduleInProof_3 A d χ, A x *ᵥ y = φ *ᵥ y) ∧ ∀ y ∈ submoduleInProof_3 A d (-χ), A x *ᵥ y = -(φ *ᵥ y) := by
  refine Submodule.span_induction (p := fun x _ => (∀ y, A h *ᵥ y = 0 → A x *ᵥ y = 0) ∧
    ∃ φ ∈ subringMvPolynomial_2 A, (∀ y ∈ submoduleInProof_3 A d χ, A x *ᵥ y = φ *ᵥ y) ∧ ∀ y ∈ submoduleInProof_3 A d (-χ), A x *ᵥ y = -(φ *ᵥ y)) ?_ ⟨by simp, 0, zero_mem _, by simp⟩
    (fun x x' _ _ ⟨p, φ, p1, p2, p3Impl⟩ ⟨q, ψ, q1Impl, q2Impl, q3Impl⟩ => ⟨fun y z => by rw [map_add, add_mulVec, p y z, q y z, add_zero], _, add_mem p1 q1Impl,
      fun y z => by rw [map_add, add_mulVec, add_mulVec, p2 y z, q2Impl y z], fun y z => by
        rw [map_add, add_mulVec, add_mulVec, p3Impl y z, q3Impl y z, neg_add]⟩)
    (fun t x _ ⟨p, φ, p1, p2, p3Impl⟩ => ⟨fun y z => by rw [map_smul, smul_mulVec, p y z, smul_zero], _, Subalgebra.smul_mem _ p1 t,
      fun y z => by rw [map_smul, smul_mulVec, smul_mulVec, p2 y z], fun y z => by rw [map_smul, smul_mulVec, smul_mulVec, p3Impl y z, smul_neg]⟩)
    (σ.oneLtLog x a (σ.aevalIff.2 (addLeN.1 b d σ.ddImpl)))
  rintro _ ⟨ω, w, s, k, rfl⟩
  obtain ⟨c, p, e⟩ := σ.ringHomEqSupport k
  simp only [σ.tosubmoduleInProof_19.polynomialEqCastHom w, ← mulVec_mulVec]
  exact ⟨fun y z => by rw [k.2 y z, mulVec_zero], _, Subalgebra.smul_mem _ w (χ c), fun y z => by
    rw [e, submoduleIff_56.1 (addLeN.1 z c p), mulVec_smul, smul_mulVec], fun y z => by
    rw [e, submoduleIff_56.1 (addLeN.1 z c p), mulVec_smul, smul_mulVec, Pi.neg_apply, Int.cast_neg, neg_smul]⟩
theorem submoduleAddSubmonoid.pNeNatDegree (ex : InvariantKernel.CharZeroIsNilpotentCondition) {t : K} (t0 : t ≠ 0) {a} (f : d a ≠ 0) : (∀ x ∈ submoduleInProof_3 A d (· a), ∃ φ ∈ subringMvPolynomial_2 A, x = φ *ᵥ Pi.single a 1) ∧
    ∃ η ∈ matrixInProof_16 A d, η a = 2 ∧ rankLeMinpoly t η ∈ submoduleInProof_69 A ∧ ∀ c ∈ matrixInProof_16 A d, 2 * ∑ b, η b * c b = c a * ∑ b, η b * η b := by
  classical
  have l := σ.tosubmoduleInProof_19
  have x1 := singleMemSubmodule_8 (A := A) (d := d) a
  have x0 : (Pi.single a 1 : MatrixMvPolynomialCondition n K) ≠ 0 := by simp
  have casesZero := isNilpotentSingle σ.ddImpl.1 f
  obtain ⟨y, y1Impl, y2⟩ : ∃ y ∈ submoduleInProof_3 A d (-(· a)), A (Pi.single a 1) *ᵥ A (Pi.single a 1) *ᵥ y = -((2 : K) • (Pi.single a 1 : MatrixMvPolynomialCondition n K)) := by
    obtain ⟨z, hz⟩ := l.sNeMass casesZero
    refine ⟨-((2 : K) • (adjoinEqTop K fun b => ∀ c ∈ matrixInProof_16 A d, c b = -c a) *ᵥ z), neg_mem (Submodule.smul_mem _ _ (addLeN.2 fun c p b q => ?_)), ?_⟩
    · rw [adjoinEqTop, mulVec_diagonal, if_neg fun r => q (r c p), zero_mul]
    have : A (Pi.single a 1) * A (Pi.single a 1) * (adjoinEqTop K fun b => ∀ c ∈ matrixInProof_16 A d, c b = -c a) = (adjoinEqTop K fun b => ∀ c ∈ matrixInProof_16 A d, c b = c a) * (A (Pi.single a 1) * A (Pi.single a 1)) :=
      Matrix.ext fun s r => by
        rw [adjoinEqTop, adjoinEqTop, mul_diagonal, diagonal_mul, mul_comm]
        by_cases z : (A (Pi.single a 1) * A (Pi.single a 1)) s r = 0
        · rw [z, mul_zero, mul_zero]
        refine congrArg (· * _) (if_congr (forall₂_congr fun c p => ?_) rfl rfl)
        have : c s - c r = c a + c a := by_contra fun q => z (mulMemNonunits (S'' := {c a + c a}) (subringMembership_62 p.1 (singleMemSubmodule_9 (S := {c a}) rfl))
          (subringMembership_62 p.1 (singleMemSubmodule_9 (S := {c a}) rfl)) (by rintro _ rfl _ rfl; rfl) s r q)
        omega
    rw [mulVec_neg, mulVec_neg, mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec, this, ← mulVec_mulVec, ← mulVec_mulVec, hz, adjoinEqTop, diagonalEqSingle,
      if_pos fun _ _ => rfl, one_smul]
  generalize (Pi.single a 1 : MatrixMvPolynomialCondition n K) = x at *
  have ny := isNilpotentInProof_18 σ.ddImpl.1 (addLeN.1 y1Impl d σ.ddImpl) (neg_ne_zero.2 f)
  have eyImpl := σ.inlEqOne y1Impl (neg_ne_zero.2 f)
  have tendstoGtAtTop := l.colIdentity x y
  have r1 := l.alt y x
  obtain ⟨p0, φ, p1, p2, p3Impl⟩ := σ.arithmeticActionImpl (· a) (x := A x *ᵥ y) (by rw [← castHomEqPolynomial σ.cenImpl, eyImpl]) (submoduleMembership_16 x1 y1Impl fun _ _ => add_neg_cancel _)
  have tr := l.fderivIdentity x y
  generalize A x *ᵥ y = H at *
  have hx : A H *ᵥ x = (2 : K) • x := by rw [l.alt, y2, neg_neg]
  have primrecGtPair : ∀ v, ε *ᵥ v = v → φ *ᵥ v = (2 : K) • v := fun v e => by
    have := congrArg (· *ᵥ v) (σ.detIdentity_2 (φ - (2 : K) • 1) (sub_mem p1 (Subalgebra.smul_mem _ (one_mem _) _)) x (σ.inlEqOne x1 f) x0 (by
      rw [sub_mulVec, ← p2 x x1, hx, smul_mulVec, one_mulVec, sub_self]))
    simpa only [← mulVec_mulVec, e, sub_mulVec, smul_mulVec, one_mulVec, zero_mulVec, sub_eq_zero] using this
  have hy : A H *ᵥ y = -((2 : K) • y) := by rw [p3Impl y y1Impl, primrecGtPair y eyImpl]
  have r2 : A H * A y - A y * A H = -((2 : K) • A y) := by rw [← l.colIdentity, hy, map_neg, map_smul]
  obtain ⟨q1Impl, q2Impl⟩ := (ex K n _ _ _ casesZero ny tendstoGtAtTop.symm).2 (by rw [← l.colIdentity, hx, map_smul]) r2
  obtain ⟨η, e1, e2⟩ := σ.ringHomEqSupport ⟨q1Impl, p0⟩
  have derivationRatFunc_2 : ∀ c ∈ matrixInProof_16 A d, totalDegreeEqElim K c *ᵥ x = (c a : K) • x := fun c p => submoduleIff_56.1 (addLeN.1 x1 c p)
  have e3Impl : η a = 2 := Int.cast_injective (α := K) (smul_left_injective K x0 (((derivationRatFunc_2 η e1).symm.trans (e2 ▸ hx)).trans (by simp)))
  refine ⟨fun x' w1Impl => ?_, η, e1, e3Impl, ?_, ?_⟩
  · obtain ⟨-, ψ, s1, -, s3Impl⟩ := σ.arithmeticActionImpl (· a) (x := A y *ᵥ x') (by rw [← castHomEqPolynomial σ.cenImpl, σ.inlEqOne w1Impl f]) (submoduleMembership_16 y1Impl w1Impl fun _ _ => neg_add_cancel _)
    have w2Impl := add_mem w1Impl (Submodule.smul_mem _ (2 : K)⁻¹ (submoduleMembership_108 (fun c p => l.subringMembership_38 s1 p.1) x1))
    have lw := @low n K _ _ (A y) (A x) (-A H) ny (by rw [tendstoGtAtTop]; abel) (by rw [mul_neg, neg_mul]; linear_combination (norm := abel1) r2)
    have z := lw (w := x' + (2 : K)⁻¹ • ψ *ᵥ x) 0 1 one_pos (by
      rw [l.alt, mulVec_add, mulVec_smul, castHomEqPolynomial s1, r1, map_add, map_smul, l.polynomialEqCastHom s1, map_neg, add_mulVec, s3Impl y y1Impl, smul_mulVec,
        ← mulVec_mulVec, neg_mulVec, hy, neg_neg, mulVec_smul, inv_smul_smul₀ two_ne_zero, neg_add_cancel, neg_zero]) (by
      rw [neg_mulVec, p0 _ (σ.aevalIff.2 (addLeN.1 (submoduleMembership_16 (finiteIndexInProof_45 := 0) y1Impl w2Impl fun _ _ => neg_add_cancel _) d σ.ddImpl)), Nat.cast_zero, zero_smul])
      (congrArg (· *ᵥ _) (pow_one _))
    have := lw 2 0 two_pos z (by rw [neg_mulVec, p2 _ w2Impl, primrecGtPair _ (σ.inlEqOne w2Impl f), Nat.cast_ofNat]) (by rw [pow_zero, one_mulVec])
    exact ⟨_, neg_mem (Subalgebra.smul_mem _ s1 (2 : K)⁻¹), by rw [neg_mulVec, smul_mulVec]; exact eq_neg_of_add_eq_zero_left this⟩
  · have m := expMemSubmodule_3 casesZero (-1)
    have m' := expMemSubmodule_3 ny 1
    rw [neg_one_smul] at m
    rw [one_smul] at m'
    convert mul_mem (mul_mem (mul_mem (expMemSubmodule_3 casesZero t) (expMemSubmodule_3 ny (-t⁻¹))) (expMemSubmodule_3 casesZero t)) (mul_mem (mul_mem m m') m) using 1
    exact Matrix.ext_of_mulVec_single fun b => (diagonalEqSingle _ _).trans (q2Impl t (η b) _ t0 (by rw [e2, totalDegreeEqElim, diagonalEqSingle])).symm
  have k : ∀ c ∈ matrixInProof_16 A d, ((∑ b, η b * c b : ℤ) : K) = c a * (A y * A x).trace := fun c p => by
    obtain ⟨s, -, e⟩ := σ.valuationLtIsAlgebraic p
    have := tr s
    rw [l.alt x, e, e2, derivationRatFunc_2 c p, map_neg, map_smul, mul_neg, trace_neg, neg_neg, mul_smul_comm, trace_smul, totalDegreeEqElim, totalDegreeEqElim, diagonal_mul_diagonal,
      trace_diagonal] at this
    push_cast; exact this
  exact fun c p => Int.cast_injective (α := K) (by rw [Int.cast_mul, Int.cast_mul, k c p, k η e1, e3Impl]; ring)
omit σ in
theorem inlBound (D : AddSubgroup (Fin n → ℤ)) (η : Fin n → Fin n → ℤ) (m : ∀ a, η a ∈ D)
    (f : ∀ c ∈ D, ∀ a, 2 * ∑ b, η a b * c b = c a * ∑ b, η a b * η a b ∧ (∑ b, η a b * η a b = 0 → c a = 0)) (N : ℕ) :
    ∃ C : ℤ, ∀ c ∈ D, ∃ k : Fin n → ℤ, N ≠ 0 → ∀ b, -C ≤ c b - N * (2 * (∑ a, k a • η a) b) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun b => ∑ a, 2 * N * |η a b|
  refine ⟨C, fun c p => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin n → ℚ, ∀ a, r a * (∑ b, η a b * η a b : ℤ) = c a := ⟨fun a => c a / (∑ b, η a b * η a b : ℤ), fun a =>
    div_mul_cancel_of_imp fun z => Int.cast_eq_zero.2 ((f c p a).2 (Int.cast_eq_zero.1 z))⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin n → ℚ, ∀ b, δ b = c b - ∑ a, 2 * r a * η a b := ⟨_, fun _ => rfl⟩
  have o : ∀ e : Fin n → ℚ, ∑ b, δ b * e b = ∑ b, c b * e b - ∑ a, r a * (2 * ∑ b, η a b * e b) := fun e => by
    simp only [hδ, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc, mul_left_comm]
  have oneMemPow : ∀ e ∈ D, ∑ b, (e b : ℚ) * δ b = 0 := fun e q => by
    rw [Finset.sum_congr rfl fun b _ => mul_comm _ (δ b), o, sub_eq_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := congrArg (Int.cast : ℤ → ℚ) (f e q a).1
    have t := hr a
    push_cast at this t
    rw [this, ← t]; ring
  have powBoundInProof := o δ
  simp only [oneMemPow c p, oneMemPow _ (m _), mul_zero, Finset.sum_const_zero, sub_zero] at powBoundInProof
  refine ⟨fun a => ⌊r a / N⌋, fun inlInr_2 b => (neg_le_neg (hC b)).trans ((Int.cast_le (R := ℚ)).1 ?_)⟩
  have submoduleMatrix : (0 : ℚ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero inlInr_2)
  have e := hδ b
  rw [(Finset.sum_mul_self_eq_zero_iff _ _).1 powBoundInProof b (Finset.mem_univ b), eq_comm, sub_eq_zero] at e
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [e, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 := (le_div_iff₀ submoduleMatrix).1 (Int.floor_le (r a / N))
  have h2 := (div_lt_iff₀ submoduleMatrix).1 (Int.lt_floor_add_one (r a / N))
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (neg_le_iff_add_nonneg.1 (neg_abs_le (η a b : ℚ))), mul_nonneg (sub_nonneg.2 h2.le) (abs_nonneg (η a b : ℚ))]

end PureShimura.SpecialClosureComplexity.dualNumber
