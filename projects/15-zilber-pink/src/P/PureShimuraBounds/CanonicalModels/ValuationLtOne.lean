import P.PureShimuraBounds.CanonicalModels.Row
import P.PureShimuraBounds.CanonicalModels.ExistsIsHomogeneousMatrix
import P.PureShimuraBounds.CanonicalModels.PowBound

set_option autoImplicit false
set_option synthInstance.maxSize 9999
namespace PureShimuraBounds.CanonicalModels.IsHomogeneousMaxSizeTheory
open PureShimura PureShimuraBounds.K Matrix MvPolynomial Filter Topology AlgebraicCoordinates.K
open W (existsFderivContDiff aevalIff_2)
open MaxSizeSynthInstanceTheory (hom)
variable {D : Dt} {κ : Type} {M w r Z Δ d₀ : ℕ} {β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ} {cd : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D) → ℂ} {y₀ : MatrixMvPolynomialCondition D.n ℝ}
  {η : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {𝒞 : MatrixMvPolynomialCondition D.n ℝ → Prop}
theorem totalDegreeEqAeval [Fintype κ] (c : subalgebraInProof_5 D β cd) (z : ContainsSpecialLinearImpl Z) {V : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} (isHomogeneousIdentity : ∀ i, D.subringInProof_4 M w (V · i)) (I₀ : Fin (existsFderivContDiff D + 1) → κ)
    (m₀ : y₀ ∈ D.X) (n₀ : W.pderivDivisibility D β (fun x => V x ∘ I₀) y₀ ≠ 0) (hd : d₀ = (existsFderivContDiff D + 1) * (Δ * (w * (existsFderivContDiff D + 1) + 1) ^ existsFderivContDiff D + 1))
    (l : existsFderivContDiff D + 1 + 1 ≤ Z ∧ d₀ ≤ Z ∧ w ≤ Z)
    (dim : ∀ k n (f : _ → Fin n → ℂ), (∀ i, D.subringInProof_4 M k (f · i)) → StarIdentityConstantCoeffCondition D f → n ≤ Δ * (k + 1) ^ existsFderivContDiff D)
    (s : ∀ k ≤ w * d₀, ∀ u, D.subringInProof_4 M k u → (∀ y, 𝒞 y → u y = 0) → ∀ y ∈ D.X, u y = 0)
    (v : ∀ y, 𝒞 y → y ∈ D.X ∧ ∃ t : ℂ, t ≠ 0 ∧ ∀ i, IsAlgebraicSubringCondition Z (t * V y i)) :
    ∃ k ≤ Fintype.card κ * (w * d₀), ∃ G, D.subringInProof_4 M k G ∧ (∃ x ∈ D.X, G x ≠ 0) ∧ ∀ y, 𝒞 y → ∀ J, ∃ a b : ℂ, (IsAlgebraicSubringCondition (A 7 Z) a ∧ IsAlgebraicSubringCondition (A 7 Z) b) ∧
      b * W.pderivDivisibility D β (fun x => V x ∘ J) y ^ w = a * W.pderivDivisibility D β (fun x => V x ∘ I₀) y ^ w ∧ (G y ≠ 0 → b ≠ 0) := by
  classical
  choose! t t0 t1 using fun y h => (v y h).2
  obtain ⟨p, p0, p1⟩ : ∃ p : κ → Option (Fin (existsFderivContDiff D + 1)) → κ, (∀ i, p i none = i) ∧ ∀ i l, p i (some l) = I₀ l :=
    ⟨fun i o => o.elim i I₀, fun _ => rfl, fun _ _ => rfl⟩
  have zeroLocusGt : Fintype.card (Option (Fin (existsFderivContDiff D + 1))) ≤ Z := by simpa using l.1
  have k : ∀ i, ∃ d ≤ d₀, ∃ Q : MvPolynomial _ ℂ, Q.IsHomogeneous d ∧ matrixInProof_9 (A 4 Z) Q ∧ (∀ x ∈ D.X, eval (fun o => V x (p i o)) Q = 0) ∧
      ∃ x ∈ D.X, eval (fun o => V x (p i o)) (pderiv none Q) ≠ 0 := fun i => by
    obtain ⟨P, a1, a2, a3⟩ := countImpl (Δ := Δ) (w := w) (fun (x : D.X) o => V x (p i o)) fun j m P a b =>
      dim _ m (fun x k => eval (fun o => V x (p i o)) (P k)) (fun k => subringGtMvPolynomial (fun o => isHomogeneousIdentity _) (a k)) b
    have e0 : ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ P.IsHomogeneous d₀ ∧ ∀ x ∈ D.X, eval (fun o => V x (p i o)) P = 0 :=
      ⟨P, a1, hd ▸ a2, fun x m => a3 ⟨x, m⟩⟩
    have ex : ∃ d, ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ P.IsHomogeneous d ∧ ∀ x ∈ D.X, eval (fun o => V x (p i o)) P = 0 := ⟨d₀, e0⟩
    have le := Nat.find_min' ex e0
    obtain ⟨P, a1, a2, a3⟩ := Nat.find_spec ex
    obtain ⟨Q, q1Impl, q2Impl, q3Impl, q4Impl⟩ := pMembership z zeroLocusGt (le.trans l.2.1) (x := fun (y : {y // 𝒞 y}) o => t y * V y (p i o)) (fun y o => t1 y y.2 _) a2 a1
      fun y => (hom a2 _ _).trans (mul_eq_zero_of_right _ (a3 y (v y y.2).1))
    have q5 := s _ (Nat.mul_le_mul_left w le) _ (subringGtMvPolynomial (u := fun x o => V x (p i o)) (fun o => isHomogeneousIdentity _) q2Impl) fun y h =>
      (mul_eq_zero.1 ((hom q2Impl _ _).symm.trans (q4Impl ⟨y, h⟩))).resolve_left (pow_ne_zero _ (t0 y h))
    exact ⟨_, le, Q, q2Impl, q3Impl, q5, evalNeZero_24 c (u := fun x o => V x (p i o)) (fun o => (isHomogeneousIdentity _).1.1) q2Impl q1Impl q5
      (fun j a T b e => by_contra fun n => Nat.find_min ex a ⟨T, n, b, e⟩) m₀ (by simp only [p1]; exact n₀)⟩
  choose d d1 Q q1Impl q2Impl q3Impl q4Impl using k
  have fg := fun i => subringGtMvPolynomial (u := fun x o => V x (p i o)) (fun o => isHomogeneousIdentity _) ((q1Impl i).pderiv (i := none))
  obtain ⟨x, x1, x2Impl⟩ := c.matrixVandermondeEq _ fun i => (fg i).1.1
  refine ⟨_, Finset.sum_le_card_nsmul _ _ _ fun i _ => Nat.mul_le_mul_left w ((Nat.sub_le _ 1).trans (d1 i)), _,
    subringGtInl Finset.univ fun i _ => fg i, ⟨x, x1, Finset.prod_ne_zero_iff.2 fun i _ e => (q4Impl i).elim fun u h => h.2 (x2Impl i e u h.1)⟩,
      fun y h J => ?_⟩
  have al : ∀ i o, IsAlgebraicSubringCondition (A 6 Z) (eval (fun o => t y * V y (p i o)) (pderiv o (Q i))) := fun i o =>
    impOfNatLe (aevalInProof_7 (Z := A 5 Z) ((sAImpl z).factorialBoundIdentity 5) (zeroLocusGt.trans (CanonicalModels.rBound_3 5 Z)) (AckLeAckLtAckRightTheory.matrixInProof_46 (aevalEqPderiv (Z := A 4 Z) ((sAImpl z).factorialBoundIdentity 4) (q2Impl i) o) (addIdentity_20 1 4 Z).le)
      fun o => impOfNatLe (t1 y h _) (CanonicalModels.rBound_3 5 Z)) (addIdentity_20 1 5 Z).le
  have addLePow_2 := CanonicalModels.rBound_3 6 Z
  refine ⟨_, _, ⟨addIdentity_20 1 6 Z ▸ detInProof_6 (Z := A 6 Z) ((sAImpl z).factorialBoundIdentity 6) (by omega) (l.2.2.trans addLePow_2)
    (a := of fun i k => eval (fun o => t y * V y (p (J i) o)) (pderiv (some k) (Q (J i)))) fun i k => al _ _,
      addIdentity_20 1 6 Z ▸ mulIdentityCardGt_4 (Z := A 6 Z) ((sAImpl z).factorialBoundIdentity 6) (by omega) (l.2.2.trans addLePow_2) fun i => al (J i) none⟩, ?_, fun g =>
        pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => ?_)⟩
  · rw [← mul_pow, ← mul_pow]
    refine congrArg (· ^ w) (detIdentity_26 (ρ := fun k => row β (V · (I₀ k)) y) (ρ' := fun i => row β (V · (J i)) y) fun i => ?_)
    have := mvPolynomialDistinct_3 c (u := fun x o => V x (p (J i) o)) (fun o => (isHomogeneousIdentity _).1.1) (q1Impl _) (q3Impl _) (v y h).1
    simp only [Fintype.sum_option, p0, p1] at this
    simp only [hom (q1Impl _).pderiv, mul_smul, ← Finset.smul_sum, ← smul_add, this, smul_zero]
  · rw [zero_sub, hom (q1Impl _).pderiv]
    exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (t0 y h)) (Finset.prod_ne_zero_iff.1 g _ (Finset.mem_univ _)))
theorem valuationLtOne_7 (z : ContainsSpecialLinearImpl Z) {r' a : ℕ} {η₁ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {η' : MatrixMvPolynomialCondition D.n ℝ → Fin r' → ℂ} (p : 0 < a) (l : a ≤ Z ∧ r' ≤ Z)
    (h : TotalDegreeMatrixCondition D (IsAlgebraicSubringCondition Z) 1 η' fun y i => η y i ^ a) (h' : TotalDegreeMatrixCondition D (IsAlgebraicSubringCondition Z) 1 η' fun y i => η₁ y i ^ a) : ∃ k : ℂ, k ≠ 0 ∧ ∀ y ∈ D.X, expAevalIdentity Z (η' y) →
      ∃ s : ℂ, s ≠ 0 ∧ (∀ i, IsAlgebraicSubringCondition (A 3 Z) (s * η y i)) ∧ ∀ i, IsAlgebraicSubringCondition (A 3 Z) (s * (k * η₁ y i)) := by
  obtain ⟨t, P, t0, e⟩ := h
  obtain ⟨t', P', t1, e'⟩ := h'
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (t / t') p
  refine ⟨k, fun u => div_ne_zero t0 t1 (by rw [← hk, u, zero_pow p.ne']), fun y m ⟨_, σ, s0, s1⟩ => ?_⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (σ / t) p
  have al : ∀ (T : MvPolynomial (Fin r') ℂ) (u : ℂ), T.IsHomogeneous 1 → (∀ μ, IsAlgebraicSubringCondition Z (T.coeff μ)) → u ^ a = σ * eval (η' y) T →
      IsAlgebraicSubringCondition (A 3 Z) u := fun T u a b e => addIdentity_20 2 1 Z ▸ polynomialMonomial (Z := A 1 Z) ((sAImpl z).factorialBoundIdentity 1) p (l.1.trans (CanonicalModels.rBound_3 1 Z)) (aevalInProof_7 z (by simpa using l.2)
        ⟨a.totalDegree_le.trans (le_trans (by decide) z), b⟩ s1) (by rw [hom a, pow_one, e])
  refine ⟨s, fun u => div_ne_zero s0 t0 (by rw [← hs, u, zero_pow p.ne']), fun i => al _ _ (e i).1 (e i).2.1 ?_,
    fun i => al _ _ (e' i).1 (e' i).2.1 ?_⟩
  · rw [mul_pow, hs, show η y i ^ a = _ from (e i).2.2 y m]; field_simp
  · rw [mul_pow, mul_pow, hs, hk, show η₁ y i ^ a = _ from (e' i).2.2 y m]; field_simp
end PureShimuraBounds.CanonicalModels.IsHomogeneousMaxSizeTheory
