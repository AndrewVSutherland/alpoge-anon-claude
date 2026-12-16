import P.PadicFrobeniusMethod.FrobeniusEigenvalues.Subalgebra
import P.PureShimuraVarieties.AdelicGaloisAction.StarMemSInf

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.SplitTorusWeights
open Matrix PureShimura.L PureShimura.ChevalleyGroups PureShimura.LT.A
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Decompositions (subMemSubmodule logBound_4 StdIsUnitSepKaData)
variable {n N l l₀ : ℕ}

section
variable {L : LieLattice n} {π : FlipCondition n ℂ} {x : MatrixMvPolynomialCondition n ℂ}
def subalgebraInProof_5 (L : LieLattice n) (π : FlipCondition n ℂ) : Prop := ∀ y, Commute π (ad L ℂ y)
def IsComplToBilinCondition (L : LieLattice n) (W : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)) : Prop := ∀ x, ∀ y ∈ W, B L x y ∈ W
theorem subalgebraInProof_5.r (h : subalgebraInProof_5 L π) (x y) : π *ᵥ B L x y = B L x (π *ᵥ y) := by rw [fderivIdentityEvalEq, fderivIdentityEvalEq, mulVec_mulVec, mulVec_mulVec, (h x).eq]
theorem subalgebraInProof_5.natDegreeEqQ (h : subalgebraInProof_5 L π) (x y) : π *ᵥ B L x y = B L (π *ᵥ x) y := by rw [evalEqCoeff_2 x, mulVec_neg, h.r, ← evalEqCoeff_2]
variable (k : (isKillingDistinct L ℂ).det ≠ 0)
include k
theorem vEqZero_5 (h : ∀ z, z ⬝ᵥ isKillingDistinct L ℂ *ᵥ x = 0) : x = 0 :=
  eq_zero_of_mulVec_eq_zero k (funext fun i => (single_one_dotProduct i _).symm.trans (h _))
theorem sq0Impl (h : ∀ z y, B L x (B L z (B L x y)) = 0) : x = 0 := vEqZero_5 k fun z => (traceIdentity _ _).trans
  (isNilpotent_trace_of_isNilpotent ⟨2, ext_iff_mulVec.2 fun y => by
    rw [sq, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact (congrArg (B L z) (h z y)).trans (map_zero _)⟩).eq_zero
theorem subalgebraInProof_5.aevalIff (h : subalgebraInProof_5 L π) (e : π * π = 0) : π = 0 := ext_iff_mulVec.2 fun x => (sq0Impl k fun z y => by
  rw [← h.natDegreeEqQ x y, ← h.r, ← h.r, ← h.natDegreeEqQ, mulVec_mulVec, e, zero_mulVec]).trans (zero_mulVec x).symm
theorem continuousLinearMapProj {W : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} (w : IsComplToBilinCondition L W) : ∃ π, subalgebraInProof_5 L π ∧ (∀ x, π *ᵥ x ∈ W) ∧ (∀ y ∈ W, π *ᵥ y = y) ∧
    ∀ y, (∀ z ∈ W, B L y z = 0) → π *ᵥ y = 0 := by
  have o : ∀ {y}, y ∈ (toBilin' (isKillingDistinct L ℂ)).orthogonal W ↔ ∀ z ∈ W, z ⬝ᵥ isKillingDistinct L ℂ *ᵥ y = 0 := by
    simp only [LinearMap.BilinForm.mem_orthogonal_iff, toBilin'_apply', implies_true]
  have powBoundInProof : IsComplToBilinCondition L ((toBilin' (isKillingDistinct L ℂ)).orthogonal W) := fun x y m => o.2 fun z u => by
    rw [fderivIdentityEvalEq, ← neg_eq_zero, ← vecMulTransposeDotProductMulVecEq]; exact o.1 m _ (w x z u)
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (isKillingDistinct L ℂ)) (W := W) fun a b e => by
    rwa [toBilin'_apply', traceIdentityTraceMulCommEq, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun x a b => sq0Impl k fun z y => vEqZero_5 k fun v => by
      rw [evalEqCoeff_2 x, mulVec_neg, dotProduct_neg, fderivIdentityEvalEq, ← vecMulTransposeDotProductMulVecEq, ← fderivIdentityEvalEq, evalEqCoeff_2 _ v]
      exact o.1 b _ (neg_mem (w _ _ (w _ _ (evalEqCoeff_2 x y ▸ neg_mem (w y x a))))))
  have p : ∀ x, LinearMap.toMatrix' (W.projection _ c) *ᵥ x = W.projection _ c x := fun x => LinearMap.toMatrix'_mulVec _ _
  have p1 : ∀ y ∈ W, W.projection _ c y = y := fun y m => Submodule.projection_apply_left c ⟨y, m⟩
  have p2 : ∀ y ∈ (toBilin' (isKillingDistinct L ℂ)).orthogonal W, W.projection _ c y = 0 := fun y m => Submodule.projection_apply_right c ⟨y, m⟩
  have d : subalgebraInProof_5 L (LinearMap.toMatrix' (W.projection _ c)) := fun x => ext_iff_mulVec.2 fun y => by
    obtain ⟨u, v, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl c y
    rw [← mulVec_mulVec, ← mulVec_mulVec, p, p, ← fderivIdentityEvalEq, ← fderivIdentityEvalEq, map_add, map_add, map_add, p1 _ u.2, p2 _ v.2, p1 _ (w _ _ u.2),
      p2 _ (powBoundInProof _ _ v.2), add_zero, add_zero]
  refine ⟨_, d, fun x => p x ▸ Submodule.projection_apply_mem c x, fun y m => (p y).trans (p1 y m), fun y e => sq0Impl k fun z v => ?_⟩
  rw [← d.natDegreeEqQ, d.r, e _ (p _ ▸ Submodule.projection_apply_mem c _)]
end

variable {H : SingleSubmoduleSpanCoprimeData N l} {H₀ : SingleSubmoduleSpanCoprimeData n l₀} {x x' : MatrixMvPolynomialCondition N ℂ} {i i' : Fin N} {j j' : Fin n}
abbrev evalIdentity (i : Fin N) : MatrixMvPolynomialCondition N ℂ := Pi.single i 1
abbrev MatrixConditionCondition (H : SingleSubmoduleSpanCoprimeData N l) := submoduleInProof_108 H ℂ {0}
def coeffGt (H : SingleSubmoduleSpanCoprimeData N l) (i : Fin N) : MatrixMvPolynomialCondition N ℂ →ₗ[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ i i).comp (matrixInProof_14 H.L ℂ)
def LstSubgroupCondition (H : SingleSubmoduleSpanCoprimeData N l) (ν : Fin l → ℤ) (h : MatrixMvPolynomialCondition N ℂ) : Prop := h ∈ MatrixConditionCondition H ∧ ∀ i, coeffGt H i h = (H.wt i ⬝ᵥ ν : ℤ)
theorem filterIff_4 : coeffGt H i x = ad H.L ℂ x i i := rfl
theorem evalIdentityNeZero_3 : evalIdentity i ≠ 0 := fun e => by simpa using congrFun e i
theorem diagonalIdentity_3 (h : x ∈ MatrixConditionCondition H) : ad H.L ℂ x = diagonal (coeffGt H · x) := Matrix.ext fun a b => by
  by_cases e : a = b
  · rw [e, diagonal_apply_eq, filterIff_4]
  · rw [diagonal_apply_ne _ e, diagonalIdentity_10 h, diagonal_apply_ne _ e]
theorem coeffGtIdentity (h : x ∈ MatrixConditionCondition H) (v i) : B H.L x v i = coeffGt H i x * v i := by rw [fderivIdentityEvalEq, diagonalIdentity_3 h, mulVec_diagonal]
theorem evalIdentityEqCoeffGt (h : x ∈ MatrixConditionCondition H) (i) : B H.L x (evalIdentity i) = coeffGt H i x • evalIdentity i := by rw [fderivIdentityEvalEq, diagonalIdentity_3 h, Decompositions.diagonalEqSingle]
theorem prodZpowProdCommGt {R : Type} [CommRing R] (u : Fin l₀ → Rˣ) (V : Matrix (Fin l) (Fin l₀) ℤ) (w) : subMemSubmodule (fun k => subMemSubmodule u (V k)) w = subMemSubmodule u (w ᵥ* V) := by
  simp only [subMemSubmodule, ← Finset.prod_zpow]
  exact Finset.prod_comm.trans (Finset.prod_congr rfl fun k _ => Decompositions.powIdentity_27 (fun a => V a k) w (u k))
section
variable (σ : Std H)
include σ
theorem mvPolynomialInProof_10 : StdIsUnitSepData H ℂ ∧ StdIsUnitSepKaData H ℂ := let ⟨c, _, h⟩ := σ.existsIsUnitFactorial; h c le_rfl ℂ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
theorem detBound : (isKillingDistinct H.L ℂ).det ≠ 0 := (mvPolynomialInProof_10 σ).1.isKillingDistinct.ne_zero
theorem oneLeAbsPolynomial (h : x ∈ MatrixConditionCondition H) : ∃ t : Fin l → ℂ, ∀ i, coeffGt H i x = ∑ k, H.wt i k * t k :=
  (σ.existsBaseDiagonalIdentity h).imp fun t e i => by rw [filterIff_4, e, ringHomEqSupport, diagonal_apply_eq]; rfl
theorem coeffGtEqZero (h : x ∈ MatrixConditionCondition H) (e : H.wt i = 0) : coeffGt H i x = 0 := by obtain ⟨t, u⟩ := oneLeAbsPolynomial σ h; simp [u, e]
theorem coeffGtIdentity_5 (h : x ∈ MatrixConditionCondition H) (e : H.wt i = H.wt i') : coeffGt H i x = coeffGt H i' x := by obtain ⟨t, u⟩ := oneLeAbsPolynomial σ h; simp [u, e]
theorem scaleRootsPolynomial (h : x ∈ MatrixConditionCondition H) (e : H.wt i + H.wt i' = 0) : coeffGt H i' x = -coeffGt H i x := by
  obtain ⟨t, u⟩ := oneLeAbsPolynomial σ h; simp [u, eq_neg_of_add_eq_zero_right e]
theorem existsMvPolynomialValuationBound (ν) : ∃ h, LstSubgroupCondition H ν h := by
  obtain ⟨y, e⟩ := (mvPolynomialInProof_10 σ).1.valuationBound_6 (singleIdentity_22 (fun k => (ν k : ℂ)))
  exact ⟨y, fun _ => (mvPolynomialInProof_10 σ).1.valueEqZero_7 (e ▸ submoduleMembership_24 _), fun i => by simp [filterIff_4, ← e, ringHomEqSupport, dotProduct]⟩
theorem idealMemAdjoin : ∃ h ∈ MatrixConditionCondition H, (∀ a, H.wt a ≠ 0 → coeffGt H a h ≠ 0) ∧ ∀ a b, coeffGt H a h = coeffGt H b h → H.wt a = H.wt b := by
  obtain ⟨h, d, e, m, a, b⟩ := (mvPolynomialInProof_10 σ).1.idealMemAdjoin
  have : ∀ a, coeffGt H a h = d a := fun a => by rw [filterIff_4, e, diagonal_apply_eq]
  exact ⟨h, m, fun i u => this i ▸ (a i u).ne_zero, fun i j u => by_contra fun f => (b i j f).ne_zero (by rw [← this, ← this, u, sub_self])⟩
theorem xEqZero_39 (h : x ∈ MatrixConditionCondition H) (e : ∀ i k, H.wt i = Pi.single k 1 → coeffGt H i x = 0) : x = 0 := by
  obtain ⟨t, u⟩ := oneLeAbsPolynomial σ h
  have : ∀ k, t k = 0 := fun k => by obtain ⟨i, f⟩ := σ.base.1 k; simpa [u, f, Pi.single_apply] using e i k f
  exact (mvPolynomialInProof_10 σ).1.inj (by simp [diagonalIdentity_3 h, u, this])
theorem valueEqZero_151 (h : x ∈ MatrixConditionCondition H) (h' : x' ∈ MatrixConditionCondition H) : B H.L x x' = 0 := funext fun i => (coeffGtIdentity h _ _).trans
  ((em (H.wt i = 0)).elim (fun e => mul_eq_zero_of_left (coeffGtEqZero σ h e) _) fun e => mul_eq_zero_of_right _ (h' i e))
theorem xMembership_18 (e : ∀ h ∈ MatrixConditionCondition H, B H.L h x = 0) : x ∈ MatrixConditionCondition H := fun i f => by
  obtain ⟨h, m, a, -⟩ := idealMemAdjoin σ
  exact (mul_eq_zero.1 ((coeffGtIdentity m _ _).symm.trans (congrFun (e h m) i))).resolve_left (a i f)
theorem coeffGtIdentity_4 (h : x ∈ MatrixConditionCondition H) (e : ∀ i, ∃ z : ℤ, coeffGt H i x = z) : ∃ ν, ∀ i, coeffGt H i x = (H.wt i ⬝ᵥ ν : ℤ) := by
  obtain ⟨t, u⟩ := oneLeAbsPolynomial σ h
  choose s f using σ.base.1
  choose z g using e
  have : ∀ k, t k = z (s k) := fun k => by simpa [u, f, Pi.single_apply] using g (s k)
  exact ⟨z ∘ s, fun i => by simp [u, this, dotProduct]⟩
theorem baseSubmoduleEq {ν ν'} (e : ∀ i, H.wt i ⬝ᵥ ν = H.wt i ⬝ᵥ ν') : ν = ν' := funext fun k => by
  obtain ⟨i, f⟩ := σ.base.1 k; simpa [f] using e i
theorem evalIdentityMemW {W : Submodule ℂ (MatrixMvPolynomialCondition N ℂ)} (w : ∀ h ∈ MatrixConditionCondition H, ∀ y ∈ W, B H.L h y ∈ W) (m : x ∈ W) (e : x i ≠ 0) (r : H.wt i ≠ 0) :
    evalIdentity i ∈ W := by
  obtain ⟨h, c, -, a⟩ := idealMemAdjoin σ
  have k : ∀ s : Finset (Fin N), (fun a => (∏ b ∈ s, (coeffGt H a h - coeffGt H b h)) * x a) ∈ W := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using m
    | insert b s u ih =>
      convert sub_mem (w h c _ ih) (W.smul_mem (coeffGt H b h) ih) using 1
      exact funext fun a => by simp only [Finset.prod_insert u, Pi.sub_apply, coeffGtIdentity c, Pi.smul_apply, smul_eq_mul]; ring
  refine (W.smul_mem_iff (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun b u => sub_ne_zero.2 fun f =>
    (Finset.mem_erase.1 u).1 (H.one _ _ (a i b f) r).symm : ∏ b ∈ Finset.univ.erase i, (coeffGt H i h - coeffGt H b h) ≠ 0) e)).1 ?_
  convert k (Finset.univ.erase i) using 1
  refine funext fun b => (em (b = i)).elim (fun f => by simp [f]) fun f => ?_
  rw [Finset.prod_eq_zero (f := fun c => coeffGt H b h - coeffGt H c h) (i := b) (by simpa using f) (sub_self _)]; simp [f]
variable {π : FlipCondition N ℂ}
theorem subalgebraInProof_5.aevalIdentity_13 (h : subalgebraInProof_5 H.L π) (e : ∀ i, H.wt i ≠ 0 → π *ᵥ evalIdentity i = 0) : π = 0 := Matrix.ext fun a b => by
  have : π *ᵥ evalIdentity b = 0 := (em (H.wt b = 0)).elim (fun f => by
    have c : π *ᵥ evalIdentity b ∈ MatrixConditionCondition H := xMembership_18 σ fun y m => by rw [← h.r, valueEqZero_151 σ m (singleMemSubmodule_3 (S := {0}) f), mulVec_zero]
    refine xEqZero_39 σ c fun i k g => (smul_eq_zero.1 ?_).resolve_right (evalIdentityNeZero_3 (i := i))
    rw [← evalIdentityEqCoeffGt c, ← h.natDegreeEqQ, h.r, e i (g ▸ fun z => by simpa using congrFun z k), map_zero]) (e b)
  simpa using congrFun this a
theorem subalgebraInProof_5.scalarColumnImage (h : subalgebraInProof_5 H.L π) (e : H.wt i ≠ 0) : π *ᵥ evalIdentity i = π i i • evalIdentity i := Decompositions.scalarColumnImage fun a f => by_contra fun g => by
  obtain ⟨y, m, -, u⟩ := idealMemAdjoin σ
  have := congrFun₂ (h y).eq a i
  rw [diagonalIdentity_3 m, mul_diagonal, diagonal_mul, mul_comm] at this
  exact f (H.one _ _ (u _ _ (mul_right_cancel₀ g this)) e).symm
theorem evalIdentityIdentity_24 {m ν} (c : EvalDistinctExpSymCondition H i i' m ν) (a : LstSubgroupCondition H ν x) : B H.L (evalIdentity i) (evalIdentity i') = ((m : ℂ) / 2) • x :=
  sub_eq_zero.1 ((mvPolynomialInProof_10 σ).1.inj (Matrix.ext fun b d => by
    have := congrArg (Int.cast : ℤ → ℂ) (congrFun₂ c.colIdentity b d)
    rw [subIdentity, fderivIdentityEvalEq, mulIdentity_3, matrixMapSmulEq, diagonalIdentity_3 a.1, derivativeEqCoeff, derivativeEqCoeff]
    simp only [Matrix.smul_apply, Matrix.sub_apply, mul_apply, diagonal_apply, smul_eq_mul, map_apply, a.2, Matrix.zero_apply] at this ⊢
    push_cast at this
    linear_combination this / 2))
theorem diagonalEqLogBound {d : Fin N → ℂ} (h : MvPolynomialIsHomogeneousCondition H.L (diagonal d)) (e : ∀ i, d i ≠ 0) : ∃ u, diagonal d = logBound_4 H u :=
  (Decompositions.coeffIff.1 ((mvPolynomialInProof_10 σ).2.tor (A := ⊤) h (g' := diagonal fun i => (d i)⁻¹) (by simp [e]) (diagonalMemSubmodule (S := {0}) rfl d) fun _ => trivial)).imp fun _ a => a.2
end

variable (H H₀) in
structure MatrixStdSurjectiveProjectionData (Q : Matrix (Fin N) (Fin n) ℂ) : Prop where
  σ : Std H
  σ₀ : Std H₀
  hm : ∀ x, Q * ad H₀.L ℂ x = ad H.L ℂ (Q *ᵥ x) * Q
  surjectiveMulVec : Function.Surjective Q.mulVec
  aevalIff_3 : ∀ x ∈ MatrixConditionCondition H₀, Q *ᵥ x ∈ MatrixConditionCondition H
variable (H H₀) in
def arithmeticRoth (Q : Matrix (Fin N) (Fin n) ℂ) (V : Matrix (Fin l) (Fin l₀) ℤ) : Prop := ∀ i j, Q i j ≠ 0 → H₀.wt j = H.wt i ᵥ* V
variable {Q Q' : Matrix (Fin N) (Fin n) ℂ} {V : Matrix (Fin l) (Fin l₀) ℤ} {y : MatrixMvPolynomialCondition n ℂ}
theorem arithmeticRoth.inlIdentity_2 (w : arithmeticRoth H H₀ Q V) (e : Q i j ≠ 0) (ν) : H₀.wt j ⬝ᵥ ν = H.wt i ⬝ᵥ V *ᵥ ν := by rw [w i j e, dotProduct_mulVec]
theorem mvPolynomialEqInr {d : Fin N → ℂ} {d₀ : Fin n → ℂ} : Q * diagonal d₀ = diagonal d * Q ↔ ∀ i j, Q i j ≠ 0 → d₀ j = d i :=
  ⟨fun h i j e => mul_left_cancel₀ e (by simpa [mul_comm] using congrFun₂ h i j), fun h => Matrix.ext fun i j => by
    by_cases e : Q i j = 0
    · simp [e]
    · simp [h i j e, mul_comm]⟩
theorem xIdentity_222 (hm : ∀ x, Q * ad H₀.L ℂ x = ad H.L ℂ (Q *ᵥ x) * Q) (surjectiveMulVec : Function.Surjective Q.mulVec) (m : y ∈ MatrixConditionCondition H₀) (σ₀ : Std H₀)
    (r : ∀ a, H₀.wt a ≠ 0 → coeffGt H₀ a y ≠ 0) {d} (e : ad H.L ℂ (Q *ᵥ y) = diagonal d) (z : ∀ i, H.wt i = 0 → d i = 0) (h : x ∈ MatrixConditionCondition H) :
    ∃ y ∈ MatrixConditionCondition H₀, Q *ᵥ y = x := by
  have k := (mvPolynomialEqInr (Q := Q) (d₀ := (coeffGt H₀ · y)) (d := d)).1 (by rw [← e, ← diagonalIdentity_3 m, hm])
  obtain ⟨v, rfl⟩ := surjectiveMulVec x
  refine ⟨fun j => if H₀.wt j = 0 then v j else 0, fun j f => if_neg f, funext fun i => ?_⟩
  by_cases f : d i = 0
  · simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => (em (Q i j = 0)).elim (fun g => by simp [g]) fun g => ?_
    rw [if_pos (by_contra fun u => r j u ((k i j g).trans f))]
  · rw [h i (mt (z i) f)]
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => (em (Q i j = 0)).elim (fun g => by simp [g]) fun g => ?_
    rw [if_neg fun u => f ((k i j g).symm.trans (coeffGtEqZero σ₀ m u)), mul_zero]
theorem mulEqSurjective (hm : ∀ x, Q * ad H₀.L ℂ x = ad H.L ℂ (Q *ᵥ x) * Q) (surjectiveMulVec : Function.Surjective Q.mulVec) {g : FlipCondition N ℂ} (a : Lie.IsUnitCondition H.L g) :
    (∀ x, g * Q * ad H₀.L ℂ x = ad H.L ℂ ((g * Q) *ᵥ x) * (g * Q)) ∧ Function.Surjective (g * Q).mulVec :=
  ⟨fun x => by rw [Matrix.mul_assoc, hm, ← Matrix.mul_assoc, a.2, mulVec_mulVec, Matrix.mul_assoc], fun v => by
    obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 a.1 v
    obtain ⟨w, rfl⟩ := surjectiveMulVec w
    exact ⟨w, (mulVec_mulVec _ _ _).symm⟩⟩
theorem arithmeticRoth.logBound_4 (w : arithmeticRoth H H₀ Q V) (u : Fin l₀ → ℂˣ) : Q * logBound_4 H₀ u = logBound_4 H (fun k => subMemSubmodule u (V k)) * Q :=
  mvPolynomialEqInr.2 fun i j e => by rw [prodZpowProdCommGt, w i j e]
namespace MatrixStdSurjectiveProjectionData
variable (q : MatrixStdSurjectiveProjectionData H H₀ Q)
include q
theorem colIdentity (x y) : Q *ᵥ B H₀.L x y = B H.L (Q *ᵥ x) (Q *ᵥ y) := by rw [fderivIdentityEvalEq, fderivIdentityEvalEq, mulVec_mulVec, q.hm, ← mulVec_mulVec]
theorem existsNeZeroInjective (m : y ∈ MatrixConditionCondition H₀) (e : Q i j ≠ 0) : coeffGt H₀ j y = coeffGt H i (Q *ᵥ y) :=
  (mvPolynomialEqInr (d₀ := (coeffGt H₀ · y)) (d := (coeffGt H · (Q *ᵥ y)))).1 (by rw [← diagonalIdentity_3 m, ← diagonalIdentity_3 (q.aevalIff_3 y m), q.hm]) i j e
theorem xIdentity_159 (h : x ∈ MatrixConditionCondition H) : ∃ y ∈ MatrixConditionCondition H₀, Q *ᵥ y = x :=
  let ⟨y, m, r, _⟩ := idealMemAdjoin q.σ₀
  xIdentity_222 q.hm q.surjectiveMulVec m q.σ₀ r (diagonalIdentity_3 (q.aevalIff_3 y m)) (fun _ => coeffGtEqZero q.σ (q.aevalIff_3 y m)) h
theorem row (i) : ∃ j, Q i j ≠ 0 := by
  obtain ⟨v, e⟩ := q.surjectiveMulVec (evalIdentity i)
  by_contra! f
  simpa [mulVec, dotProduct, f] using congrFun e i
theorem xIdentityCountableEq (e : Q i j ≠ 0) (e' : Q i' j' ≠ 0) (f : H₀.wt j = H₀.wt j') : H.wt i = H.wt i' := by
  obtain ⟨x, m, -, r⟩ := idealMemAdjoin q.σ
  obtain ⟨y, u, rfl⟩ := q.xIdentity_159 m
  exact r _ _ (by rw [← q.existsNeZeroInjective u e, ← q.existsNeZeroInjective u e', coeffGtIdentity_5 q.σ₀ u f])
theorem countableInProof (e : Q i j ≠ 0) (f : H.wt i ≠ 0) : H₀.wt j ≠ 0 := fun g => e (by simpa using q.aevalIff_3 _ (singleMemSubmodule_3 (S := {0}) g) i f)
theorem castInjectiveSingleGt {s : Fin l → Fin N} {t : Fin l → Fin n} (f : ∀ k, H.wt (s k) = Pi.single k 1) (g : ∀ k, Q (s k) (t k) ≠ 0) :
    arithmeticRoth H H₀ Q (of fun k => H₀.wt (t k)) := fun i j e => funext fun a => Int.cast_injective (α := ℂ) (by
  obtain ⟨y, m, u⟩ := existsMvPolynomialValuationBound q.σ₀ (Pi.single a 1)
  obtain ⟨c, v⟩ := oneLeAbsPolynomial q.σ (q.aevalIff_3 y m)
  have : ∀ k, c k = H₀.wt (t k) a := fun k => by simpa [u, v, f, Pi.single_apply, eq_comm] using q.existsNeZeroInjective m (g k)
  simpa [u, v, this, vecMul, dotProduct, Pi.single_apply] using q.existsNeZeroInjective m e)
theorem sigmaInProof : ∃ V, arithmeticRoth H H₀ Q V := by
  choose s f using q.σ.base.1
  choose t g using q.row
  exact ⟨_, q.castInjectiveSingleGt f fun k => g (s k)⟩
theorem valueNeZero_45 (e : Q i j ≠ 0) (f : H₀.wt j ≠ 0) : H.wt i ≠ 0 := fun g => let ⟨_, w⟩ := q.sigmaInProof; f (by rw [w i j e, g, zero_vecMul])
theorem scalarColumnImage (e : Q i j ≠ 0) (f : H.wt i ≠ 0) : Q *ᵥ evalIdentity j = Q i j • evalIdentity i := funext fun a => by
  by_cases g : a = i
  · simp [g]
  · simpa [g] using not_not.1 fun u : Q a j ≠ 0 => g (H.one _ _ (q.xIdentityCountableEq e u rfl) f).symm
theorem topInProof (e : Q i j ≠ 0) (f : H.wt i ≠ 0) (a : H.wt i + H.wt i' = 0) (b : H₀.wt j + H₀.wt j' = 0) : Q i' j' ≠ 0 := by
  obtain ⟨V, w⟩ := q.sigmaInProof
  obtain ⟨c, u⟩ := q.row i'
  rwa [H₀.one j' c (by rw [w _ _ u, eq_neg_of_add_eq_zero_right a, eq_neg_of_add_eq_zero_right b, w _ _ e, neg_vecMul])
    (Decompositions.valueNeZero_30 b (q.countableInProof e f))]
theorem mulIdentity_50 {Ψ g} (h : g ∈ U H₀ (⊤ : Subring ℂ) Ψ) : ∃ g' ∈ G H ⊤ (⊤ : Subring ℂ), Q * g = g' * Q := by
  refine Decompositions.submonoidClosureLe (P := fun g => ∃ g' ∈ G H ⊤ (⊤ : Subring ℂ), Q * g = g' * Q) ⟨1, one_mem _, by simp⟩ (fun j a _ c _ => ?_)
    (fun g g' ⟨a, b, c⟩ ⟨d, e, f⟩ => ⟨_, mul_mem b e, by rw [← Matrix.mul_assoc, c, Matrix.mul_assoc, f, Matrix.mul_assoc]⟩) h
  by_cases! e : ∀ i, Q i j = 0
  · have : Q * ad H₀.L ℂ (evalIdentity j) = 0 := by rw [q.hm, show Q *ᵥ evalIdentity j = 0 from funext fun i => by simp [e], valueEqZero, Matrix.zero_mul]
    exact ⟨1, one_mem _, by simp [ChevalleyGroups.x, Matrix.mul_add, sq, ← Matrix.mul_assoc, this]⟩
  obtain ⟨i, e⟩ := e
  have := q.hm (evalIdentity j)
  rw [q.scalarColumnImage e (q.valueNeZero_45 e a), matrixMapSmulEq, Matrix.smul_mul] at this
  refine ⟨_, leSupRightMvPolynomialMem (q.valueNeZero_45 e a) (AddSubgroup.mem_top _) (a := Q i j * c) (Subring.mem_top _), ?_⟩
  simp only [ChevalleyGroups.x, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, sq, ← Matrix.mul_assoc, this, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.mul_assoc _ Q, this, Matrix.mul_smul, ← Matrix.mul_assoc]
  module
theorem freeAlgebraLePow : ∃ S : Matrix (Fin n) (Fin N) ℂ, Q * S = 1 ∧ subalgebraInProof_5 H₀.L (S * Q) := by
  obtain ⟨π, a, b, c, -⟩ := continuousLinearMapProj (detBound q.σ₀) (W := LinearMap.ker Q.mulVecLin) fun x y m => show Q *ᵥ _ = 0 by
    rw [q.colIdentity, show Q *ᵥ y = 0 from m, map_zero]
  obtain ⟨S, e⟩ := mulVec_surjective_iff_exists_right_inverse.1 q.surjectiveMulVec
  have z : Q * π = 0 := ext_iff_mulVec.2 fun x => by rw [← mulVec_mulVec, zero_mulVec]; exact b x
  have z' : π * (1 - S * Q) = 1 - S * Q := ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec]
    exact c _ (show Q *ᵥ _ = 0 by rw [mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, e]; simp)
  refine ⟨(1 - π) * S, by rw [← Matrix.mul_assoc, Matrix.mul_sub, z, sub_zero, Matrix.mul_one, e], ?_⟩
  rw [show (1 - π) * S * Q = 1 - π by rw [Matrix.mul_assoc]; linear_combination (norm := noncomm_ring) z']
  exact fun y => (Commute.one_left _).sub_left (a y)
theorem lift (w : arithmeticRoth H H₀ Q V) (ν) : ∃ measureInProof_22, V *ᵥ measureInProof_22 = ν ∧ (∀ j, Q *ᵥ evalIdentity j = 0 → H₀.wt j ⬝ᵥ measureInProof_22 = 0) ∧
    ∃ y, LstSubgroupCondition H₀ measureInProof_22 y ∧ ∀ z, Q *ᵥ z = 0 → B H₀.L y z = 0 := by
  obtain ⟨S, e, c⟩ := q.freeAlgebraLePow
  obtain ⟨h, m, u⟩ := existsMvPolynomialValuationBound q.σ ν
  obtain ⟨y, m', rfl⟩ := q.xIdentity_159 m
  have prodEqMul : (S * Q) *ᵥ y ∈ MatrixConditionCondition H₀ := xMembership_18 q.σ₀ fun z a => by rw [← c.r, valueEqZero_151 q.σ₀ a m', mulVec_zero]
  have z : ∀ z, Q *ᵥ z = 0 → B H₀.L ((S * Q) *ᵥ y) z = 0 := fun z a => by rw [← c.natDegreeEqQ, c.r, ← mulVec_mulVec, a, mulVec_zero, map_zero]
  have z1Impl : ∀ j, Q *ᵥ evalIdentity j = 0 → coeffGt H₀ j ((S * Q) *ᵥ y) = 0 := fun j a =>
    (smul_eq_zero.1 ((evalIdentityEqCoeffGt prodEqMul j).symm.trans (z _ a))).resolve_right evalIdentityNeZero_3
  have z2Impl : ∀ i j, Q i j ≠ 0 → coeffGt H₀ j ((S * Q) *ᵥ y) = (H.wt i ⬝ᵥ ν : ℤ) := fun i j a => by
    rw [q.existsNeZeroInjective prodEqMul a, mulVec_mulVec, ← Matrix.mul_assoc, e, Matrix.one_mul, u]
  obtain ⟨measureInProof_22, f⟩ := coeffGtIdentity_4 q.σ₀ prodEqMul fun j => (em (∃ i, Q i j ≠ 0)).elim (fun ⟨i, a⟩ => ⟨_, z2Impl i j a⟩) fun a =>
    ⟨0, (z1Impl j (funext fun i => by simpa using not_exists.1 a i)).trans Int.cast_zero.symm⟩
  refine ⟨measureInProof_22, baseSubmoduleEq q.σ fun i => ?_, fun j a => Int.cast_eq_zero.1 ((f j).symm.trans (z1Impl j a)), _, ⟨prodEqMul, f⟩, z⟩
  obtain ⟨j, a⟩ := q.row i
  exact (w.inlIdentity_2 a _).symm.trans (Int.cast_injective ((f j).symm.trans (z2Impl i j a)))
theorem toPIdentity (q' : MatrixStdSurjectiveProjectionData H H₀ Q') {s : Fin l → Fin N} {t : Fin l → Fin n} (f : ∀ k, H.wt (s k) = Pi.single k 1)
    (g : ∀ k, Q (s k) (t k) = 1) (g' : ∀ k, Q' (s k) (t k) = 1) : Q = Q' := by
  have w := q.castInjectiveSingleGt f fun k => g k ▸ one_ne_zero
  have w' := q'.castInjectiveSingleGt f fun k => g' k ▸ one_ne_zero
  have c : ∀ y ∈ MatrixConditionCondition H₀, Q *ᵥ y = Q' *ᵥ y := fun y m => sub_eq_zero.1 (xEqZero_39 q.σ (sub_mem (q.aevalIff_3 y m) (q'.aevalIff_3 y m)) fun i k a => by
    rw [H.one i (s k) (a.trans (f k).symm) (a ▸ fun z => by simpa using congrFun z k), map_sub, ← q.existsNeZeroInjective m (g k ▸ one_ne_zero),
      ← q'.existsNeZeroInjective m (g' k ▸ one_ne_zero), sub_self])
  choose r u using q.row
  have k : ∀ i j, H.wt i ≠ 0 → Q i j ≠ 0 ∨ Q' i j ≠ 0 → r i = j := fun i j a b =>
    H₀.one _ _ ((w _ _ (u i)).trans (b.elim (w i j) (w' i j)).symm) (q.countableInProof (u i) a)
  have e : diagonal (fun i => if H.wt i = 0 then 1 else Q' i (r i) / Q i (r i)) * Q = Q' := Matrix.ext fun i j => by
    rw [diagonal_mul]
    split_ifs with a
    · by_cases b : H₀.wt j = 0
      · simpa using congrFun (c _ (singleMemSubmodule_3 (S := {0}) b)) i
      · rw [not_not.1 fun z => q.valueNeZero_45 z b a, not_not.1 fun z => q'.valueNeZero_45 z b a, mul_zero]
    · by_cases b : r i = j
      · rw [← b, div_mul_cancel₀ _ (u i)]
      · rw [not_not.1 fun z => b (k i j a (.inl z)), not_not.1 fun z => b (k i j a (.inr z)), mul_zero]
  obtain ⟨v, a⟩ := diagonalEqLogBound q.σ (d := fun i => if H.wt i = 0 then 1 else Q' i (r i) / Q i (r i)) (fun x => ext_iff_mulVec.2 fun y => by
    obtain ⟨x, rfl⟩ := q.surjectiveMulVec x
    obtain ⟨y, rfl⟩ := q.surjectiveMulVec y
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← fderivIdentityEvalEq, ← fderivIdentityEvalEq, ← q.colIdentity, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, e, q'.colIdentity]) fun i z => by
      obtain ⟨j, b⟩ := q'.row i
      exact b (by rw [← e, diagonal_mul, z, zero_mul])
  obtain rfl : v = 1 := funext fun k => Units.ext (by
    have := congrFun₂ e (s k) (t k)
    rwa [a, logBound_4, diagonal_mul, g, g', mul_one, f, Decompositions.singleIdentity_13] at this)
  rw [← e, a, Decompositions.oneIdentity_18, Matrix.one_mul]
theorem mul {g : FlipCondition N ℂ} (a : Lie.IsUnitCondition H.L g) (b : g ∈ intermediateFieldAlgebraicClosure H ℂ {0}) : MatrixStdSurjectiveProjectionData H H₀ (g * Q) :=
  ⟨q.σ, q.σ₀, (mulEqSurjective q.hm q.surjectiveMulVec a).1, (mulEqSurjective q.hm q.surjectiveMulVec a).2, fun x m => mulVec_mulVec x g Q ▸ b _ (q.aevalIff_3 x m)⟩
theorem ringHomBound_2 {m m₀ ν measureInProof_22 h h₀} (e : Q i j ≠ 0) (c : EvalDistinctExpSymCondition H i i' m ν) (c₀ : EvalDistinctExpSymCondition H₀ j j' m₀ measureInProof_22) (a : LstSubgroupCondition H ν h) (a₀ : LstSubgroupCondition H₀ measureInProof_22 h₀) :
    Q *ᵥ h₀ = h := by
  have k := q.colIdentity (evalIdentity j) (evalIdentity j')
  rw [q.scalarColumnImage e c.differentiableAtGtIntegral, q.scalarColumnImage (q.topInProof e c.differentiableAtGtIntegral c.topInProof c₀.topInProof) c.valueNeZero_32, evalIdentityIdentity_24 q.σ₀ c₀ a₀, map_smul, map_smul, LinearMap.smul_apply, evalIdentityIdentity_24 q.σ c a,
    mulVec_smul, smul_smul, smul_smul] at k
  have k2Impl := congrArg (coeffGt H i) k
  rw [map_smul, map_smul, ← q.existsNeZeroInjective a₀.1 e, a.2, a₀.2, c.two, c₀.two] at k2Impl
  rw [← smul_left_injective ℂ (by norm_num) k2Impl] at k
  exact smul_right_injective _ (div_ne_zero (Int.cast_ne_zero.2 c₀.ne) two_ne_zero) k
theorem evalEqFderiv {m m₀ ν measureInProof_22} (w : arithmeticRoth H H₀ Q V) (e : Q i j ≠ 0) (c : EvalDistinctExpSymCondition H i i' m ν) (c₀ : EvalDistinctExpSymCondition H₀ j j' m₀ measureInProof_22) : V *ᵥ measureInProof_22 = ν :=
  baseSubmoduleEq q.σ fun a => Int.cast_injective (α := ℂ) (by
    obtain ⟨h, u⟩ := existsMvPolynomialValuationBound q.σ ν
    obtain ⟨h₀, u₀⟩ := existsMvPolynomialValuationBound q.σ₀ measureInProof_22
    obtain ⟨b, f⟩ := q.row a
    rw [← w.inlIdentity_2 f, ← u₀.2, q.existsNeZeroInjective u₀.1 f, q.ringHomBound_2 e c c₀ u u₀, u.2])
end MatrixStdSurjectiveProjectionData
theorem existsSubring_16 (nil : ForAllDataCharZeroCondition) (σ : Std H) (σ₀ : Std H₀) (hm : ∀ x, Q * ad H₀.L ℂ x = ad H.L ℂ (Q *ᵥ x) * Q)
    (surjectiveMulVec : Function.Surjective Q.mulVec) : ∃ k ∈ G H ⊤ (⊤ : Subring ℂ), MatrixStdSurjectiveProjectionData H H₀ (k * Q) := by
  obtain ⟨y, m, u⟩ := existsMvPolynomialValuationBound σ₀ 1
  obtain ⟨k, a, ν, e⟩ := (nil N l H σ).choose_spec.2 ⊤ ℂ (Q *ᵥ y) (eq_top_iff.2 fun v _ => by
    obtain ⟨w, rfl⟩ := surjectiveMulVec v
    rw [pi_eq_sum_univ' w, mulVec_sum]
    refine sum_mem fun j _ => Submodule.mem_iSup_of_mem (H₀.wt j ⬝ᵥ 1) (Module.End.mem_eigenspace_iff.2 ?_)
    rw [toLin'_apply, mulVec_mulVec, ← hm, ← mulVec_mulVec, ← fderivIdentityEvalEq, map_smul, evalIdentityEqCoeffGt m, u, smul_comm, mulVec_smul])
  rw [valuationIdentityIdentity_5 (mvPolynomialInProof_10 σ).1.two] at a
  obtain ⟨h1, h2⟩ := mulEqSurjective hm surjectiveMulVec ((mvPolynomialInProof_10 σ).1.lieInProof_4 a)
  rw [mulVec_mulVec] at e
  refine ⟨k, a, σ, σ₀, h1, h2, fun x b => xMembership_18 σ fun h c => ?_⟩
  obtain ⟨z, d, rfl⟩ := xIdentity_222 h1 h2 m σ₀ (fun a f => u a ▸ Int.cast_ne_zero.2 (Decompositions.baseElim (Λ := ⊤) σ₀ a f trivial)) e (fun i f => by simp [f]) c
  rw [fderivIdentityEvalEq, mulVec_mulVec x, ← h1, ← mulVec_mulVec, ← fderivIdentityEvalEq, valueEqZero_151 σ₀ d b, mulVec_zero]

theorem subalgebraEqEvalIdentity (i) (a : ℂ) (v) : ChevalleyGroups.x H i a *ᵥ v = v + a • B H.L (evalIdentity i) v + (a ^ 2 / 2) • B H.L (evalIdentity i) (B H.L (evalIdentity i) v) := by
  simp [ChevalleyGroups.x, add_mulVec, smul_mulVec, fderivIdentityEvalEq, sq, div_eq_inv_mul]
variable (H) in
structure StdProjectionData (s : Finset (Fin N)) (op : Fin N → Fin N) (m : Fin N → ℤ) (ν : Fin N → Fin l → ℤ) (h : Fin N → MatrixMvPolynomialCondition N ℂ) : Prop where
  σ : Std H
  arithmeticActionIdentity_3 : ∀ o, H.wt o ≠ 0 → EvalDistinctExpSymCondition H o (op o) (m o) (ν o)
  co : ∀ o, LstSubgroupCondition H (ν o) (h o)
  rtImpl : ∀ o ∈ s, H.wt o ≠ 0
  killingFormEqZero : ∀ o ∈ s, ∀ o' ∈ s, o ≠ o' → ∀ a b v, a = o ∨ a = op o → b = o' ∨ b = op o' → B H.L (evalIdentity a) (B H.L (evalIdentity b) v) = 0
namespace StdProjectionData
variable {s op m ν h o o' a} (r : StdProjectionData H s op m ν h) (u : o ∈ s) (u' : o' ∈ s) (d : o ≠ o')
include r u
theorem matrixEqZero_4 : (m o : ℂ) / 2 ≠ 0 := div_ne_zero (Int.cast_ne_zero.2 (r.arithmeticActionIdentity_3 o (r.rtImpl o u)).ne) two_ne_zero
theorem efImpl : B H.L (evalIdentity o) (evalIdentity (op o)) = ((m o : ℂ) / 2) • h o := evalIdentityIdentity_24 r.σ (r.arithmeticActionIdentity_3 o (r.rtImpl o u)) (r.co o)
theorem submoduleGt_4 : B H.L (evalIdentity o) (h o) = -(2 : ℂ) • evalIdentity o := by rw [evalEqCoeff_2, evalIdentityEqCoeffGt (r.co o).1, (r.co o).2, (r.arithmeticActionIdentity_3 o (r.rtImpl o u)).two]; simp
theorem baseSuppIdentity : B H.L (evalIdentity (op o)) (h o) = (2 : ℂ) • evalIdentity (op o) := by rw [evalEqCoeff_2, evalIdentityEqCoeffGt (r.co o).1, (r.co o).2, (r.arithmeticActionIdentity_3 o (r.rtImpl o u)).j2Impl]; simp
include u' d
theorem k3 (e : a = o ∨ a = op o) : B H.L (evalIdentity a) (h o') = 0 ∧ B H.L (evalIdentity a) (evalIdentity o') = 0 ∧ B H.L (evalIdentity a) (evalIdentity (op o')) = 0 := by
  have h1 := r.killingFormEqZero o u o' u' d a _ (evalIdentity (op o')) e (.inl rfl)
  have h2 := r.killingFormEqZero o u o' u' d a _ (h o') e (.inl rfl)
  have h3 := r.killingFormEqZero o u o' u' d a _ (h o') e (.inr rfl)
  rw [r.efImpl u', map_smul] at h1
  rw [r.submoduleGt_4 u', map_smul] at h2
  rw [r.baseSuppIdentity u', map_smul] at h3
  exact ⟨(smul_eq_zero.1 h1).resolve_left (r.matrixEqZero_4 u'), (smul_eq_zero.1 h2).resolve_left (by norm_num), (smul_eq_zero.1 h3).resolve_left two_ne_zero⟩
theorem inlIdentity_2 : H.wt o ⬝ᵥ ν o' = 0 := by
  have := (r.k3 u u' d (.inl rfl)).1
  rw [evalEqCoeff_2, evalIdentityEqCoeffGt (r.co _).1, (r.co _).2, neg_eq_zero] at this
  exact Int.cast_eq_zero.1 ((smul_eq_zero.1 this).resolve_right evalIdentityNeZero_3)
theorem ackMembership (b) : H.wt b ⬝ᵥ ν o = 0 ∨ H.wt b ⬝ᵥ ν o' = 0 := by
  have k : ∀ a, a = o ∨ a = op o → B H.L (evalIdentity a) (B H.L (B H.L (evalIdentity o') (evalIdentity (op o'))) (evalIdentity b)) = 0 := fun a e => by
    rw [← sub_eq_iff_eq_add.2 (evalInProof _ _ _), map_sub, r.killingFormEqZero o u o' u' d a _ _ e (.inl rfl), r.killingFormEqZero o u o' u' d a _ _ e (.inr rfl), sub_self]
  have := evalInProof (L := H.L) (evalIdentity o) (evalIdentity (op o)) (B H.L (B H.L (evalIdentity o') (evalIdentity (op o'))) (evalIdentity b))
  rw [k _ (.inl rfl), k _ (.inr rfl), r.efImpl u, r.efImpl u'] at this
  simpa [evalIdentityEqCoeffGt (r.co _).1, (r.co _).2, (r.arithmeticActionIdentity_3 o (r.rtImpl o u)).ne, (r.arithmeticActionIdentity_3 o' (r.rtImpl o' u')).ne, or_comm] using this.symm
omit u u' d in
theorem aevalIdentity_12 {A : Subring ℂ} {Ψ} (x y z : Fin N → ℂ) (p : ∀ o ∈ s, H.wt o ∈ Ψ ∧ H.wt (op o) ∈ Ψ ∧ z o ≠ 0 ∧ z o + x o ≠ 0 ∧
    z o ^ 2 = x o ^ 2 + m o / 2 * y o * y (op o) ∧ -y o / (2 * z o) ∈ A ∧ y (op o) / (z o + x o) ∈ A) : ∃ g ∈ U H A Ψ, ∀ v ∈ MatrixConditionCondition H,
      g *ᵥ v = v + ∑ o ∈ s, (coeffGt H o v / 2) • ((z o)⁻¹ • (x o • h o + y o • evalIdentity o + y (op o) • evalIdentity (op o)) - h o) := by
  suffices ∀ t ⊆ s, ∃ g ∈ U H A Ψ, ∀ v ∈ MatrixConditionCondition H,
      g *ᵥ v = v + ∑ o ∈ t, (coeffGt H o v / 2) • ((z o)⁻¹ • (x o • h o + y o • evalIdentity o + y (op o) • evalIdentity (op o)) - h o) from this s le_rfl
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun _ => ⟨1, one_mem _, by simp⟩
  | insert o t b ih =>
    intro le
    obtain ⟨u, le⟩ := Finset.insert_subset_iff.1 le
    obtain ⟨g, g1, g2⟩ := ih le
    obtain ⟨p1, p2, p3Impl, primrecGtPair, primrecGt, mulVecAddMulVecSmul, baseInProof⟩ := p o u
    have c := r.arithmeticActionIdentity_3 o (r.rtImpl o u)
    have f : ∀ v, B H.L (evalIdentity o) v = 0 → B H.L (evalIdentity (op o)) v = 0 →
        ChevalleyGroups.x H (op o) (y (op o) / (z o + x o)) *ᵥ ChevalleyGroups.x H o (-y o / (2 * z o)) *ᵥ v = v := fun v a b => by simp [subalgebraEqEvalIdentity, a, b]
    refine ⟨_, mul_mem (submonoidSubsetClosureMem_2 c.valueNeZero_32 p2 baseInProof) (mul_mem (submonoidSubsetClosureMem_2 c.differentiableAtGtIntegral p1 mulVecAddMulVecSmul) g1), fun v w => ?_⟩
    have f1 := f (v - (coeffGt H o v / 2) • h o) (by rw [map_sub, map_smul, r.submoduleGt_4 u, evalEqCoeff_2, evalIdentityEqCoeffGt w]; module)
      (by rw [map_sub, map_smul, r.baseSuppIdentity u, evalEqCoeff_2, evalIdentityEqCoeffGt w, scaleRootsPolynomial r.σ w c.topInProof]; module)
    have k : ∀ a, a = o ∨ a = op o → B H.L (evalIdentity a) (∑ o ∈ t, (coeffGt H o v / 2) •
        ((z o)⁻¹ • (x o • h o + y o • evalIdentity o + y (op o) • evalIdentity (op o)) - h o)) = 0 := fun a e => by
      rw [map_sum]
      exact Finset.sum_eq_zero fun o' w => by
        obtain ⟨k1Impl, k2Impl, k3⟩ := r.k3 u (le w) (fun q => b (q ▸ w)) e
        simp [k1Impl, k2Impl, k3]
    have f3Impl : ChevalleyGroups.x H (op o) (y (op o) / (z o + x o)) *ᵥ ChevalleyGroups.x H o (-y o / (2 * z o)) *ᵥ h o =
        (z o)⁻¹ • (x o • h o + y o • evalIdentity o + y (op o) • evalIdentity (op o)) := by
      simp only [subalgebraEqEvalIdentity, r.submoduleGt_4 u, r.baseSuppIdentity u, evalEqCoeff_2 (evalIdentity (op o)) (evalIdentity o), r.efImpl u, map_add, map_smul, map_neg, fderivIdentity_5, smul_zero, add_zero]
      match_scalars
      · field_simp; linear_combination 2 * primrecGt
      · field_simp
      · field_simp; linear_combination 2 * y (op o) * primrecGt
    rw [← mulVec_mulVec, ← mulVec_mulVec, g2 v w, mulVec_add, mulVec_add, f _ (k _ (.inl rfl)) (k _ (.inr rfl)), Finset.sum_insert b, ← f3Impl]
    rw [mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul] at f1
    linear_combination (norm := module) f1
end StdProjectionData

end PureShimura.PadicEtaleCharts.SplitTorusWeights
