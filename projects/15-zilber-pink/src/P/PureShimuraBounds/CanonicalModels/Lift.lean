import P.InvariantKernelsAndNorms.TraceFormEmbeddings.OfRealHasDerivAt

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.MatrixPosDefCondition
open Matrix Complex PureShimura.L PureShimura.InvariantKernel PureShimura.InvariantKernel.A Filter Topology
open NormedSpace (exp)
open W (subgroupInProof_4)
open AutomorphicForms (StarCastGtCondition cardEqT kroneckerMapEqTrace BasisAevalIdentityCondition)
open AutomorphicForms.P (renameEqCoeff E mvPolynomialEqSum)
open N (IsUnitCondition ComapIdentitySubmoduleCondition)
open Z.submonoidCondition (ofRealInProof ofRealInProof_2 detMulMulVecMulVec)

section
variable {n : ℕ} {P A B : FlipCondition n ℂ}
theorem linearMapEqDet (p : P * P = P) (b : P * B * P = B * P) : (renameEqCoeff P (A * B)).det = (renameEqCoeff P A).det * (renameEqCoeff P B).det := by
  rw [← det_mul, ← AutomorphicForms.P.mulEqLinearMap p]
  exact congrArg det (AutomorphicForms.P.addSubCancelAevalElimEq (by simp only [mul_assoc] at b ⊢; rw [b]))
theorem pNeNatDegree {μ : ℂ} : μ ∈ A.charpoly.roots ↔ ∃ v ≠ 0, A *ᵥ v = μ • v := by
  rw [Polynomial.mem_roots A.charpoly_monic.ne_zero, Polynomial.IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  simp only [sub_mulVec, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm (b := A *ᵥ _)]
theorem mulVecMulVecMulAddNe (p : P * P = P) (a : P * A * P = A * P) {μ : ℂ} (m : μ ∈ (renameEqCoeff P A).charpoly.roots) :
    μ = 1 ∨ ∃ v ≠ 0, P *ᵥ v = v ∧ A *ᵥ v = μ • v := by
  obtain ⟨v, v0, e⟩ := pNeNatDegree.1 m
  have k := congrArg (P *ᵥ ·) e
  simp only [renameEqCoeff, a, mulVec_mulVec, mul_add, mul_sub, ← mul_assoc, p, mul_one, sub_self, add_zero, mulVec_smul] at k
  rw [renameEqCoeff, a, add_mulVec, k, sub_mulVec, one_mulVec] at e
  refine (smul_eq_zero.1 (show (μ - 1) • (P *ᵥ v - v) = 0 by linear_combination (norm := module) e)).imp sub_eq_zero.1 fun f => ?_
  rw [← mulVec_mulVec, sub_eq_zero.1 f] at k
  exact ⟨v, v0, sub_eq_zero.1 f, k⟩
theorem detMemS (S : Submonoid ℂ) (p : P * P = P) (a : P * A * P = A * P) (h : ∀ μ v, v ≠ 0 → A *ᵥ v = μ • v → μ ∈ S) :
    (renameEqCoeff P A).det ∈ S := by
  rw [det_eq_prod_roots_charpoly]
  exact multiset_prod_mem _ fun μ m => (mulVecMulVecMulAddNe p a m).elim (· ▸ one_mem S) fun ⟨v, v0, _, e⟩ => h μ v v0 e
end
theorem vMemW {H : Dt} {P : FlipCondition H.n ℝ → Prop} (o : P 1) (m : ∀ g x, P g → P (g * exp (ad H.L ℝ x))) {g : FlipCondition H.n ℝ} (hg : g ∈ subgroupInProof_4 H) :
    P g := by
  refine (isPreconnected_connectedComponentIn.induction₂' (fun a b => P a → P b) (fun a ha => ?_) (fun _ _ _ _ _ _ p r => r ∘ p)
    oneMemSubgroup hg) o
  have u := (connectedComponentInSubsetIsClosed ha).1.1
  have c : Tendsto (a⁻¹ * ·) (𝓝[subgroupInProof_4 H] a) (𝓝 1) :=
    ((continuous_const.matrix_mul continuous_id).tendsto' a 1 (nonsing_inv_mul a u)).mono_left nhdsWithin_le_nhds
  filter_upwards [c.eventually (isOpenMemTarget univ_mem), self_mem_nhdsWithin] with b k hb
  obtain ⟨x, -, e⟩ := k (connectedComponentInSubsetIsClosed (mulMemSubgroup (subgroupMembership ha) hb)).1
  obtain rfl : a * exp (ad H.L ℝ x) = b := by rw [e, mul_nonsing_inv_cancel_left _ _ u]
  exact ⟨m a x, fun p => by simpa only [mul_assoc, matrixMapNegEq, expEqOne_2, mul_one] using m _ (-x) p⟩

variable {H D : Dt} {φ : Matrix (Fin D.n) (Fin H.n) ℝ} {z : MatrixMvPolynomialCondition D.n ℝ} {q : ℝ} {x y : MatrixMvPolynomialCondition H.n ℝ} {a b : ℕ} {g k : FlipCondition D.n ℝ}
  {g' k' : FlipCondition H.n ℝ}
def SubalgebraInsertCondition (D : Dt) {m : ℕ} (φ : Matrix (Fin D.n) (Fin m) ℂ) (P : FlipCondition D.n ℂ) : Prop :=
  P * P = P ∧ ∀ Z, P * ad D.L ℂ (φ *ᵥ Z) * P = ad D.L ℂ (φ *ᵥ Z) * P
structure Lift (H D : Dt) (φ : Matrix (Fin D.n) (Fin H.n) ℝ) (z : MatrixMvPolynomialCondition D.n ℝ) (a b : ℕ) (g : FlipCondition D.n ℝ) (g' : FlipCondition H.n ℝ) : Prop where
  aevalMemSubmodule : StarCastGtCondition D g ∧ StarCastGtCondition H g'
  submoduleInProof_59 : g * φ = φ * g' ∧ g *ᵥ z = z
  j : ∀ y ∈ H.X, mvPolynomialInProof_22 D g (φ *ᵥ y + z) ^ b = mvPolynomialInProof_22 H g' y ^ a
  st : ∀ P, SubalgebraInsertCondition D (φ.map ofReal) P → P * g.map ofReal * P = g.map ofReal * P ∧ (renameEqCoeff P (g.map ofReal)).det = 1
  cm : ∀ T, GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.subalgebraMatrix D T → g * T = T * g
theorem arithmeticActionBij (i : g * φ = φ * g' ∧ g *ᵥ z = z) (y : MatrixMvPolynomialCondition H.n ℝ) : g *ᵥ (φ *ᵥ y + z) = φ *ᵥ g' *ᵥ y + z := by
  rw [mulVec_add, mulVecMulVecCharZeroEq i.1, i.2]
namespace matrixInProof_97
variable (h : matrixInProof_97 H D φ z q)
include h
theorem mul (l : Lift H D φ z a b g g') (m : Lift H D φ z a b k k') : Lift H D φ z a b (g * k) (g' * k') where
  aevalMemSubmodule := ⟨detMulMulVecMulVec l.aevalMemSubmodule.1 m.aevalMemSubmodule.1, detMulMulVecMulVec l.aevalMemSubmodule.2 m.aevalMemSubmodule.2⟩
  submoduleInProof_59 := ⟨subalgebraInProof_34 l.submoduleInProof_59.1 m.submoduleInProof_59.1, by rw [← mulVec_mulVec, m.submoduleInProof_59.2, l.submoduleInProof_59.2]⟩
  j y hy := by
    rw [mvPolynomialInProof_22, mvPolynomialInProof_22, ofRealIdentity_7, ofRealIdentity_7, castGtIdentity_4 m.aevalMemSubmodule.1 (h.mem y hy), castGtIdentity_4 m.aevalMemSubmodule.2 hy, mul_pow, mul_pow, m.j y hy, arithmeticActionBij m.submoduleInProof_59]
    exact congrArg (· * _) (l.j _ (m.aevalMemSubmodule.2.2 y hy))
  st P p := by
    rw [ofRealIdentity_7, linearMapEqDet p.1 (m.st P p).1, (m.st P p).2, (l.st P p).2, mul_assoc, mul_assoc, ← (m.st P p).1]
    exact ⟨by simp only [← mul_assoc, (l.st P p).1], mul_one _⟩
  cm T t := by rw [mul_assoc, m.cm T t, ← mul_assoc, l.cm T t, mul_assoc]
theorem ex (x : MatrixMvPolynomialCondition H.n ℝ) : exp (ad D.L ℝ (φ *ᵥ x)) * φ = φ * exp (ad H.L ℝ x) ∧ exp (ad D.L ℝ (φ *ᵥ x)) *ᵥ z = z :=
  ⟨expMemS (subalgebraInProof_22 φ) (h.hom x), funext fun i => by
    have : _ * _ = _ * _ := expMemS (subalgebraInProof_22 (replicateCol (Fin 1) z)) (A := ad D.L ℝ (φ *ᵥ x)) (B := 0)
      (show _ * _ = _ * _ from Matrix.ext fun i j => (congrFun (h.adjoinEqA x) i).trans (by simp))
    rw [NormedSpace.exp_zero, Matrix.mul_one] at this
    exact congrFun (congrFun this i) 0⟩
variable (cn : BasisAevalIdentityCondition) (bs : D.y₀ = φ *ᵥ H.y₀ + z) (differentiableOnIdentity : b * q = a)
include cn bs differentiableOnIdentity
theorem liftExp_2 (x : MatrixMvPolynomialCondition H.n ℝ) : Lift H D φ z a b (exp (ad D.L ℝ (φ *ᵥ x))) (exp (ad H.L ℝ x)) := by
  have d := expGt_26 (ad D.L ℝ (φ *ᵥ x))
  have d' := expGt_26 (ad H.L ℝ x)
  rw [← comapIdentityEqOfRealHom] at d d'
  rw [comapIdentityEqOfReal] at d
  refine ⟨⟨expMembership_2 D _, expMembership_2 H _⟩, h.ex x, fun y hy => ?_, fun P p => ?_, fun T t => expMemS (subalgebraInProof_22 T) (t _)⟩
  · simpa only [one_smul, mvPolynomialInProof_22] using h.aevalIff_8 cn bs differentiableOnIdentity d d' hy fun t _ => by
      rw [← matrixMapSmulEq, ← matrixMapSmulEq, ← mulVec_smul]
      exact ⟨ofRealInProof (expMembership_2 D _).1, ofRealInProof (expMembership_2 H _).1, _, ofRealInProof_2 (expMembership_2 H _) hy,
        arithmeticActionBij (h.ex (t • x)) y ▸ ofRealInProof_2 (expMembership_2 D _) (h.mem y hy)⟩
  let S : Subalgebra ℝ (FlipCondition D.n ℝ × FlipCondition D.n ℝ) :=
    { carrier := {M | P * M.1.map ofReal * P = M.1.map ofReal * P}
      mul_mem' := fun {M N} (u : _ = _) (v : _ = _) => show P * (M.1 * N.1).map _ * P = (M.1 * N.1).map _ * P by
        rw [ofRealIdentity_7, mul_assoc, mul_assoc, ← v]; simp only [← mul_assoc, u]
      add_mem' := fun {M N} (u : _ = _) (v : _ = _) => show P * (M.1 + N.1).map _ * P = (M.1 + N.1).map _ * P by
        rw [Matrix.map_add _ ofReal_add, mul_add, add_mul, add_mul, u, v]
      algebraMap_mem' := fun c => show P * (diagonal fun _ => c).map _ * P = (diagonal fun _ => c).map _ * P by
        rw [diagonal_map ofReal_zero, ← smul_one_eq_diagonal]; simp [p.1] }
  have s : ∀ t : ℝ, _ * _ = _ * _ := fun t => expMemS S (A := t • ad D.L ℝ (φ *ᵥ x)) (B := t • 0) (S.smul_mem (x := (ad D.L ℝ (φ *ᵥ x), 0))
    (show _ * _ = _ * _ by rw [← comapIdentityEqOfRealHom, comapIdentityEqOfReal]; exact p.2 _) t)
  have t := hasDerivAtGtDet d (show P * 1 * P = P by rw [mul_one, p.1])
  replace t := t.congr_deriv (perfectFieldResidueField (((traceLinearMap _ ℂ ℂ).comp ((LinearMap.mulRight ℂ P).comp ((LinearMap.mulLeft ℂ P).comp
    (LinearMap.mulRight ℂ 1)))).comp ((matrixInProof_14 D.L ℂ).comp (φ.map ofReal).mulVecLin)) (fun u v => by
      change trace (P * (ad D.L ℂ (_ *ᵥ _) * 1) * P) = 0
      rw [← mulVecMulVecCharZeroEq (h.ofRealIdentity_20 u).1, mulIdentity_3, mul_one, mul_sub, sub_mul, trace_sub, mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← p.2,
        ← p.2 u, sub_eq_zero]
      simp only [← mul_assoc]
      rw [trace_mul_comm _ P, trace_mul_comm _ P]
      simp only [← mul_assoc, p.1]
      rw [mul_assoc, trace_mul_comm, ← mul_assoc]) (comapIdentity x))
  simp only [mul_one] at t
  have := coeffEqSupport (ψ := fun t => (renameEqCoeff P ((exp (t • ad D.L ℝ (φ *ᵥ x))).map ofReal)).det) fun u _ => ⟨_, t, fun v =>
    (congrArg (fun M => (renameEqCoeff P M).det) (d.2.1 v u)).trans (linearMapEqDet p.1 (s u))⟩
  exact ⟨by simpa only [one_smul] using s 1, by simpa [renameEqCoeff, p.1] using this⟩
theorem lift (m : g' ∈ subgroupInProof_4 H) : ∃ g, Lift H D φ z a b g g' :=
  vMemW (P := fun g' => ∃ g, Lift H D φ z a b g g') ⟨_, by simpa only [valueEqZero, NormedSpace.exp_zero] using h.liftExp_2 cn bs differentiableOnIdentity 0⟩
    (fun _ x ⟨_, l⟩ => ⟨_, h.mul l (h.liftExp_2 cn bs differentiableOnIdentity x)⟩) m
theorem cardEqT (hy : y ∈ H.X) : cardEqT D (φ *ᵥ y + z) ^ b = cardEqT H y ^ a := by
  obtain ⟨v, -, rfl, -⟩ := vIdentity_3 mvPolynomialEqSum hy
  have l := h.liftExp_2 cn bs differentiableOnIdentity v
  have p := mvPolynomialIdentity_37 l.aevalMemSubmodule.1 (h.mem _ mvPolynomialEqSum)
  have r := mvPolynomialIdentity_37 l.aevalMemSubmodule.2 mvPolynomialEqSum
  rw [arithmeticActionBij l.submoduleInProof_59, AutomorphicForms.cardEqT.eq_1 D (φ *ᵥ H.y₀ + z), ← bs, castGtEqOne_2 cn mvPolynomialEqSum, bs, norm_one] at p
  rw [AutomorphicForms.cardEqT.eq_1 H H.y₀, castGtEqOne_2 cn mvPolynomialEqSum, norm_one] at r
  rw [eq_inv_of_mul_eq_one_right p, eq_inv_of_mul_eq_one_right r, inv_pow, inv_pow, pow_right_comm, ← norm_pow, l.j _ mvPolynomialEqSum,
    norm_pow, pow_right_comm]
end matrixInProof_97
end PureShimura.FixedLocusForms.MatrixPosDefCondition
