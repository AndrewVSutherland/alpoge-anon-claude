module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.TagKroneckerMap

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatHyperfilterLeAtTopTheory

variable {A : Type} [Fintype A] (F : Flat)

omit [Fintype A] in
theorem evalIffIdentity (e : mvPolynomialMatrix A) (a b : ℝ) : (e.evalIff a).evalIff b = e.evalIff (b * a) := by
  simp only [mvPolynomialMatrix.evalIff, smul_smul, mul_assoc]

omit [Fintype A] in
theorem onePointIdentity_2 (e : mvPolynomialMatrix A) : e.up 0 = e := by
  simp only [mvPolynomialMatrix.up, add_zero]

omit [Fintype A] in
theorem evalIffIdentity_14 (e : mvPolynomialMatrix A) (c t : ℝ) : (e.up c).evalIff t = (e.evalIff t).up (t * c) := by
  simp only [mvPolynomialMatrix.evalIff, mvPolynomialMatrix.up, mul_add]
  rfl

theorem evalIffIdentity_6 (t : ℝ) : (mvPolynomialMatrix.subInProof_9 A).evalIff t = mvPolynomialMatrix.subInProof_9 A := by
  simp only [mvPolynomialMatrix.subInProof_9, mvPolynomialMatrix.evalIff, smul_zero, mul_zero]

theorem idealMembershipEqZero : (mvPolynomialMatrix.subInProof_9 A).idealMembership = 0 := by
  simp only [mvPolynomialMatrix.idealMembership, mvPolynomialMatrix.subInProof_9, norm_zero, ciSup_const]

theorem productSubmodulesIdentity {P : Type} [Fintype P] {B : P → Type} (e : ∀ p, mvPolynomialMatrix (B p)) (c : P → ℝ) :
    (mvPolynomialMatrix.productSubmodules fun p => (e p).up (c p)) = (mvPolynomialMatrix.productSubmodules e).up (∑ p, c p) := by
  simp only [mvPolynomialMatrix.productSubmodules, mvPolynomialMatrix.up, sum_add_distrib]
  rfl

theorem valueNeZero_43 [Nonempty A] : ∃ ω, (mvPolynomialMatrix.subInProof_9 A).T ω ≠ 0 :=
  ⟨Classical.arbitrary A, fun h => one_ne_zero (α := ℚ) <| by
    have := congrFun h fun _ => Classical.arbitrary A
    simp only [mvPolynomialMatrix.subInProof_9, ite_true] at this
    exact this⟩

theorem valueNeZero_156 (s : ℝ) {u : mvPolynomialMatrix A} (hu : ∃ ω, u.T ω ≠ 0) :
    (evalEqZero s (mvPolynomialMatrix.subInProof_9 A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  intro h0
  have := congrFun h0 (Sum.rec (fun _ => ω) x)
  simp only [evalEqZero, integralIdentityIdentity_2, kroneckerMapTraceEnd.up, mvPolynomialMatrix.subInProof_9] at this
  classical
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true] at this
  exact hx this

theorem evalIffIdentity_11 (s t : ℝ) (τ u : mvPolynomialMatrix A) :
    evalEqZero (t * s) (τ.evalIff t) (u.evalIff t) = (evalEqZero s τ u).evalIff t := by
  unfold evalEqZero integralIdentityIdentity_2 kroneckerMapTraceEnd.up kroneckerMapTraceEnd.evalIff kroneckerMapTraceEnd.leftInvSourceEq mvPolynomialMatrix.evalIff
  congr 1
  · funext v
    rcases v with l | l
    · ext i
      fin_cases i <;> simp
    · rfl
  · funext v
    rcases v <;> rfl
  · dsimp only
    ring

theorem evalIffEqZMod (hF : F.IsPositivelyHomogeneous) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (τ u : mvPolynomialMatrix A) :
    (evalEqZero (t * s) (τ.evalIff t) (u.evalIff t)).zMod_7 F = t * (evalEqZero s τ u).zMod_7 F := by
  rw [evalIffIdentity_11, kroneckerMapTraceEnd.evalIffEqZMod_2 F hF _ ht]

theorem zModIdentity_86 (s c : ℝ) (τ u : mvPolynomialMatrix A) :
    (evalEqZero s (τ.up c) u).zMod_7 F = (evalEqZero s τ u).zMod_7 F + c := by
  rw [← kroneckerMapTraceEnd.zModIdentity_21]
  congr 1
  unfold evalEqZero integralIdentityIdentity_2 kroneckerMapTraceEnd.up mvPolynomialMatrix.up
  congr 1
  dsimp only
  ring

theorem evalIffEqMvPolynomial (hF : F.IsPositivelyHomogeneous) {t : ℝ} (ht : 0 ≤ t) (τ : mvPolynomialMatrix A) :
    (τ.evalIff t).mvPolynomialInProof_4 F = t * τ.mvPolynomialInProof_4 F := by
  simpa only [mvPolynomialMatrix.mvPolynomialInProof_4, mul_zero, evalIffIdentity_6] using evalIffEqZMod F hF 0 ht τ (mvPolynomialMatrix.subInProof_9 A)

theorem mvPolynomialIdentity_114 (c : ℝ) (τ : mvPolynomialMatrix A) : (τ.up c).mvPolynomialInProof_4 F = τ.mvPolynomialInProof_4 F + c :=
  zModIdentity_86 F 0 c τ (mvPolynomialMatrix.subInProof_9 A)

theorem expIdentity_7 {a : kroneckerMapTraceEnd} (h : a.T ≠ 0) (G : ℝ) : a.ex F G = Real.exp (a.zMod_7 F / G) :=
  kroneckerMapTraceEnd.expIdentity_20 F G h

theorem zModEqZero_6 [Nonempty A] {s : ℝ} (hs : 0 ≤ s) :
    (evalEqZero s (mvPolynomialMatrix.subInProof_9 A) (mvPolynomialMatrix.subInProof_9 A)).zMod_7 F = 0 := by
  have h := oneIdentity_13 (A := A) F hs 1
  rwa [expIdentity_7 F (valueNeZero_156 s (valueNeZero_43 (A := A))), Real.exp_eq_one_iff, div_one] at h

theorem zModBound_11 (s : ℝ) {τ u : mvPolynomialMatrix A} (h : (evalEqZero s τ u).T ≠ 0) (hu : ∃ ω, u.T ω ≠ 0)
    (hτ : (evalEqZero 0 τ (mvPolynomialMatrix.subInProof_9 A)).T ≠ 0) :
    (evalEqZero s τ u).zMod_7 F ≤ (evalEqZero s (mvPolynomialMatrix.subInProof_9 A) u).zMod_7 F + τ.mvPolynomialInProof_4 F := by
  refine (kroneckerMapTraceEnd.ZXCondition.zModBound F (zXConditionShift_2 s τ u) h).trans_eq ?_
  rw [kroneckerMapTraceEnd.submatrixIdentity_7 F (b := (evalEqZero 0 τ _).shift !₂[0, s]) (valueNeZero_156 s hu) hτ,
    kroneckerMapTraceEnd.shiftEqZMod F _ hτ]
  rfl

private theorem zModBound_33 (a : kroneckerMapTraceEnd) (h0 : a.T ≠ 0) (y y' : a.V → EuclideanPlane) (w w' : ∀ v, a.X v → ℝ)
    (c c' : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (a.leftInvSourceEq (s • y + t • y') (s • w + t • w') (s * c + t * c')).zMod_7 F ≤
      s * (a.leftInvSourceEq y w c).zMod_7 F + t * (a.leftInvSourceEq y' w' c').zMod_7 F := by
  have := (sSupGt F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at this
  show (polynomialGNonneg F.toTensorValuation (s • y + t • y')).sSupInProof_2 a.T (s • w + t • w') + (s * c + t * c') ≤
    s * ((polynomialGNonneg F.toTensorValuation y).sSupInProof_2 a.T w + c) + t * ((polynomialGNonneg F.toTensorValuation y').sSupInProof_2 a.T w' + c')
  linarith

private theorem eqUpdateIffEq (a : kroneckerMapTraceEnd) {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
    a.leftInvSourceEq y w c = a.leftInvSourceEq y' w' c' := by
  subst hy hw hc
  rfl

theorem evalIffBound_3 {τ u : mvPolynomialMatrix A} (h : (evalEqZero 0 τ u).T ≠ 0) (s s' a a' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (evalEqZero ((1 - θ) * s + θ * s') τ (u.evalIff ((1 - θ) * a + θ * a'))).zMod_7 F ≤
      (1 - θ) * (evalEqZero s τ (u.evalIff a)).zMod_7 F + θ * (evalEqZero s' τ (u.evalIff a')).zMod_7 F := by
  refine (congrArg (kroneckerMapTraceEnd.zMod_7 F) ?_).trans_le <| zModBound_33 F (evalEqZero 0 τ u) h
    (evalEqZero s τ (u.evalIff a)).y (evalEqZero s' τ (u.evalIff a')).y (evalEqZero s τ (u.evalIff a)).wt
    (evalEqZero s' τ (u.evalIff a')).wt (evalEqZero s τ (u.evalIff a)).finsuppStrictBound (evalEqZero s' τ (u.evalIff a')).finsuppStrictBound
    (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
  refine eqUpdateIffEq (evalEqZero 0 τ u) ?_ ?_ ?_
  · funext v
    rcases v with l | l
    · change τ.d l + !₂[0, (1 - θ) * s + θ * s'] =
        (1 - θ) • (τ.d l + !₂[0, s]) + θ • (τ.d l + !₂[0, s'])
      ext i
      fin_cases i <;> simp <;> ring
    · change ((1 - θ) * a + θ * a') • u.d l = (1 - θ) • (a • u.d l) + θ • (a' • u.d l)
      rw [smul_smul, smul_smul, add_smul]
  · funext v x
    rcases v with l | l
    · change τ.wt l x = (1 - θ) * τ.wt l x + θ * τ.wt l x
      ring
    · change ((1 - θ) * a + θ * a') * u.wt l x = (1 - θ) * (a * u.wt l x) + θ * (a' * u.wt l x)
      ring
  · dsimp only [evalEqZero, integralIdentityIdentity_2, kroneckerMapTraceEnd.up, mvPolynomialMatrix.evalIff]
    ring

end ArithmeticProofFramework.FlatRealization.FlatHyperfilterLeAtTopTheory
