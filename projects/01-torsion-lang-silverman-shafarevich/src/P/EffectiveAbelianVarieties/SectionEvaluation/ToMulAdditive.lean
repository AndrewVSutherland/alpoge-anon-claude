import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.ToOverIsMonHom
import P.EffectiveAbelianVarieties.SectionEvaluation.NonemptyOfIsPushforward
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P.DerivationIsTranscendenceBasisDual
open CategoryTheory AlgebraicGeometry AlgebraicNumberSetting Additive
open Arithmetic.AbelianHeights (AbelianVariety)
open Arithmetic.AbelianHeights.AbelianVariety (sectionValue)
section
variable {R R' : Type} [Field R] [Field R'] {Y : Scheme} (P : Spec (.of R) ⟶ Y) {U : Y.Opens}
theorem sectionValueIdentity_10 (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : sectionValue P U s = ev P h s := by
  unfold sectionValue
  rw [dif_pos h, schemeIdentity_8]
theorem sectionValueEqZero (h : ¬ ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : sectionValue P U s = 0 := by
  unfold sectionValue
  rw [dif_neg h]
theorem sectionValueIdentity_2 (ψ : R →+* R') (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : sectionValue (Spec.map (CommRingCat.ofHom ψ) ≫ P) U s = ψ (sectionValue P U s) := by
  rw [sectionValueIdentity_10 _ ((specIffTop P ψ).2 h), sectionValueIdentity_10 _ h, aevalIdentity_11 P ψ h]
theorem sectionValueIffBasicOpen (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : sectionValue P U s ≠ 0 ↔ ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s := by
  rw [sectionValueIdentity_10 P h]
  exact valueNeZero_13 P h s
theorem sectionValueIffTop (π : Y ⟶ Spec (.of R')) {m n : ℕ} (σ : Fin m → Γ(Y, U)) (p : (Fin n → Fin m) → R') : ∃ O ≤ U, ∀ (R : Type) [Field R] (e : R' →+* R) (P : Spec (.of R) ⟶ Y),
    P ≫ π = Spec.map (CommRingCat.ofHom e) → ⊤ ≤ P ⁻¹ᵁ U → (∑ w, e (p w) * ∏ s, sectionValue P U (σ (w s)) ≠ 0 ↔ ⊤ ≤ P ⁻¹ᵁ O) := by
  obtain ⟨κ, hκ⟩ := coeffEqSupport π U
  refine ⟨Y.basicOpen (∑ w, κ (p w) * ∏ s, σ (w s)), Y.basicOpen_le _, fun R _ e P w h => ?_⟩
  rw [← valueNeZero_13 P h]
  simp only [map_sum, map_mul, map_prod, hκ R e P h w, sectionValueIdentity_10 P h]
end
variable {K : Ground} {A : AbelianVariety K} {m : ℕ} (c : Embedding A m) {R : Type} [Field R] {e : K →+* R}
def mvPolynomialInProof_9 (P : A.points e) (j : Fin m) : Fin m → R := fun i => sectionValue (toMul P).left _ (c.s j i)
theorem ackMembership {P : A.points e} {j : Fin m} (h : SubalgebraCondition P (c.U j)) : mvPolynomialInProof_9 c P j j = 1 := by
  unfold mvPolynomialInProof_9
  rw [c.self, sectionValueIdentity_10 _ h, map_one]
theorem evalIffAeval {P : A.points e} {i j : Fin m} (h : SubalgebraCondition P (c.U i)) (h' : SubalgebraCondition P (c.U j)) : ∃ a : R, a ≠ 0 ∧ mvPolynomialInProof_9 c P j = a • mvPolynomialInProof_9 c P i :=
  ⟨mvPolynomialInProof_9 c P j i, left_ne_zero_of_mul_eq_one ((c.mul R e P i j j h h').symm.trans (ackMembership c h')), funext fun k => c.mul R e P i j k h h'⟩
theorem subalgebraCondition_9 {P : A.points e} {i j : Fin m} (h : SubalgebraCondition P (c.U j)) (n : mvPolynomialInProof_9 c P j i ≠ 0) : SubalgebraCondition P (c.U i) :=
  mono (toMul P).left ((c.inf i j).ge.trans inf_le_right) ((sectionValueIffBasicOpen (toMul P).left h (c.s j i)).1 n)
theorem subalgebraCondition (P : RationalPointInProof A) (U : A.toOver.left.Opens) : SubalgebraCondition (A := A) (i := algebraMap K Q) (up A P) U ↔ SubalgebraCondition P U := specIffTop (toMul P).left (algebraMap K Q)
theorem mvPolynomialInProof_401 {P : RationalPointInProof A} {j : Fin m} (h : SubalgebraCondition P (c.U j)) : mvPolynomialInProof_9 (e := algebraMap K Q) c (up A P) j = algebraMap K Q ∘ mvPolynomialInProof_9 c P j :=
  funext fun i => sectionValueIdentity_2 (toMul P).left (algebraMap K Q) h (c.s j i)
theorem matrixMembership_7 (s : DualCondition K) (P : MatrixMvPolynomialMatrixZeroLocus A) (U : A.toOver.left.Opens) : SubalgebraCondition (A := A) (i := algebraMap K Q) (s • P : MatrixMvPolynomialMatrixZeroLocus A) U ↔ SubalgebraCondition (A := A) (i := algebraMap K Q) P U :=
  specIffTop P.xIdentity_2 (s.1 : Q →+* Q)
theorem algebraMapMvPolynomial_8 (s : DualCondition K) {P : MatrixMvPolynomialMatrixZeroLocus A} {j : Fin m} (h : SubalgebraCondition (A := A) (i := algebraMap K Q) P (c.U j)) :
    mvPolynomialInProof_9 (e := algebraMap K Q) c (s • P : MatrixMvPolynomialMatrixZeroLocus A) j = s.1 ∘ mvPolynomialInProof_9 (e := algebraMap K Q) c P j :=
  funext fun i => sectionValueIdentity_2 P.xIdentity_2 (s.1 : Q →+* Q) h (c.s j i)
theorem inj {P P' : A.points e} {i j : Fin m} (h : SubalgebraCondition P (c.U i)) (h' : SubalgebraCondition P' (c.U j)) {a : R} (q : mvPolynomialInProof_9 c P i = a • mvPolynomialInProof_9 c P' j) : P = P' := by
  have u := subalgebraCondition_9 c h' (right_ne_zero_of_mul_eq_one ((congrFun q i).symm.trans (ackMembership c h)))
  obtain ⟨b, -, r⟩ := evalIffAeval c u h'
  rw [r, smul_smul] at q
  have t := congrFun q i
  rw [Pi.smul_apply, ackMembership c h, ackMembership c u, smul_eq_mul, mul_one] at t
  rw [← t, one_smul] at q
  exact c.inj R e P P' i h u (congrFun q)
theorem natDegreeIdentity (j : Fin m) {n : ℕ} (p : (Fin n → Fin m) → K) : ∃ O ≤ c.U j, ∀ (R : Type) [Field R] (e : K →+* R) (P : A.points e), SubalgebraCondition P (c.U j) →
    (∑ w, e (p w) * ∏ s, mvPolynomialInProof_9 c P j (w s) ≠ 0 ↔ SubalgebraCondition P O) := by
  obtain ⟨O, l, h⟩ := sectionValueIffTop A.toOver.hom (c.s j) p
  exact ⟨O, l, fun R _ e P => h R e (toMul P).left (Over.w (toMul P))⟩
end CanonicalHeights.P.DerivationIsTranscendenceBasisDual

open CanonicalHeights.P.DerivationIsTranscendenceBasisDual in
theorem CanonicalHeights.P.isTranscendenceBasisEqTrdeg (he : CanonicalHeights.supportMonomial_2) : CanonicalHeights.ElimInrInjectiveCondition := by
  intro K _ A m c
  refine ⟨?_, fun P P' q => ?_, fun y hy => ?_⟩
  · choose j hj using fun P : MatrixMvPolynomialMatrixZeroLocus A => evalEqFderiv P.xIdentity_2 c.cover
    exact ⟨fun P => mvPolynomialInProof_9 (e := algebraMap K Q) c P (j P), fun P => ⟨j P, hj P, rfl⟩⟩
  · obtain ⟨j, h⟩ : ∃ j, SubalgebraCondition P (c.U j) := evalEqFderiv (Additive.toMul P).left c.cover
    have h' : SubalgebraCondition P' (c.U j) := (subalgebraCondition P' _).1 ((congrArg (fun Z : MatrixMvPolynomialMatrixZeroLocus A => SubalgebraCondition (A := A) (i := algebraMap K Q) Z (c.U j)) q).mp ((subalgebraCondition P _).2 h))
    have := (mvPolynomialInProof_401 c h).symm.trans ((congrArg (fun Z : MatrixMvPolynomialMatrixZeroLocus A => mvPolynomialInProof_9 (e := algebraMap K Q) c Z j) q).trans (mvPolynomialInProof_401 c h'))
    exact c.inj _ _ P P' j h h' fun i => (algebraMap K Q).injective (congrFun this i)
  replace hy : ∀ P : MatrixMvPolynomialMatrixZeroLocus A, ∃ j, SubalgebraCondition (A := A) (i := algebraMap K Q) P (c.U j) ∧ y P = mvPolynomialInProof_9 (e := algebraMap K Q) c P j := hy
  choose j measurableGtMvPolynomial argInProof using hy
  refine ⟨fun P z => one_ne_zero ((DerivationIsTranscendenceBasisDual.ackMembership c (measurableGtMvPolynomial P)).symm.trans (congrFun ((argInProof P).symm.trans z) _)), fun P P' ⟨a, _, q⟩ => ?_, fun s P => ?_, fun P => ?_,
    fun S hS P n p h => ?_⟩
  · exact inj c (measurableGtMvPolynomial P) (measurableGtMvPolynomial P') ((argInProof P).symm.trans (q.trans (congrArg (a • ·) (argInProof P'))))
  · obtain ⟨a, a0, q⟩ := evalIffAeval c ((matrixMembership_7 s P _).2 (measurableGtMvPolynomial P)) (measurableGtMvPolynomial (s • P))
    exact ⟨a, a0, (argInProof _).trans (q.trans (congrArg (a • ·) ((algebraMapMvPolynomial_8 c s (measurableGtMvPolynomial P)).trans (congrArg (s.1 ∘ ·) (argInProof P).symm))))⟩
  · have h := (subalgebraCondition P _).1 (measurableGtMvPolynomial (up A P))
    have e1 : y (up A P) = algebraMap K Q ∘ mvPolynomialInProof_9 c P (j (up A P)) := (argInProof _).trans (mvPolynomialInProof_401 c h)
    have e2 := submoduleEqTop (mvPolynomialInProof_9 c P) (j (up A P)) fun i => (em (SubalgebraCondition P (c.U i))).elim (fun u => .inr (evalIffAeval c h u))
      fun u => .inl (funext fun k => sectionValueEqZero (Additive.toMul P).left u (c.s i k))
    rw [e1, he, ← e2]
    unfold Embedding.height mvPolynomialInProof_9
    first | rfl | congr!
  · refine evalEqUniv_2 (K := K) p _ fun φ => by_contra fun z => ?_
    rw [argInProof] at z
    obtain ⟨O, l, hO⟩ := natDegreeIdentity c (j P) fun w => φ (p w)
    obtain ⟨a, mvPolynomialInlIdentityMem, subInProof_48⟩ := hS O (nonempty_of_isPushforward P.xIdentity_2 ((hO Q (algebraMap K Q) P (measurableGtMvPolynomial P)).1 z))
    have evalFderiv : SubalgebraCondition a (c.U (j P)) := mono (Additive.toMul a).left l subInProof_48
    obtain ⟨t, t0, q⟩ := evalIffAeval c ((subalgebraCondition a _).2 evalFderiv) (measurableGtMvPolynomial (up A a))
    have e1 : y (up A a) = t • (algebraMap K Q ∘ mvPolynomialInProof_9 c a (j P)) := (argInProof _).trans (q.trans (congrArg (t • ·) (mvPolynomialInProof_401 c evalFderiv)))
    have := h _ ⟨a, mvPolynomialInlIdentityMem, rfl⟩
    rw [e1] at this
    exact (hO K (RingHom.id K) a evalFderiv).2 subInProof_48 (zMemRange p t0 this φ)
