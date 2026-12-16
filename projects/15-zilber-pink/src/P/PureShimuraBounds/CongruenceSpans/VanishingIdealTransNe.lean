import P.PureShimuraBounds.CongruenceSpans.SubmonoidAbsoluteValue
import P.PureShimuraBounds.CongruenceSpans.GeneralPosition
import P.IntegralShimuraModels.AutomorphicGradedModel.BijSec
import P.PureShimuraBounds.CongruenceSpans.DifferentialRatFunc

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.AndMaxSizeTheory
open Polynomial PureShimuraBounds.K AckLeAckLtAckRightTheory PureShimura PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate PureShimura.HeckeFrobenius
open PureShimura.GradedRingModels.subgroupInProof hiding X ext
open PureShimura.AutomorphicModel.B (aevalEqDiagonal)
section
variable {κ A B : Type} [Fintype κ] [CommRing A] [CommRing B] (e : κ → ℕ) (v : κ → A)
def idealSpan : A[X] := ∑ i, monomial (e i) (v i)
theorem idealSpanIdentity_43 (φ : A →+* B) {s : B} {u : κ → B} (h : ∀ i, φ (v i) = s * u i) : (idealSpan e v).map φ = C s * idealSpan e u := by
  simp only [idealSpan, Polynomial.map_sum, map_monomial, h, Finset.mul_sum, C_mul_monomial]
variable {e} (k : Function.Injective e)
include k
theorem idealSpanIdentity_32 (i : κ) : (idealSpan e v).coeff (e i) = v i := by classical simp [idealSpan, coeff_monomial, k.eq_iff]
theorem idealSpanIffValuation {v : κ → A} (h : ∃ i, v i ≠ 0) : idealSpan e v ≠ 0 := fun z => h.elim fun i n => n (by rw [← idealSpanIdentity_32 v k i, z, coeff_zero])
end
variable {T T' : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (m' : T'.AlgebraicNumbersMatrixIntermediate) (L : matrixInProof_25 T T') (e : m.κ → ℕ) {ξ : T'.X} {R n : ℕ}
theorem matrixInProof_761 (g : GeneralPositionImpl ξ) {f j} (h : ∀ s : ℂˣ, T'.ev (s • ξ) f = s.1 ^ j * T'.ev ξ f) : T'.matrixInProof_16 j f := by
  have : T'.gam f = monomial j f := map_injective (T'.ev ξ : T'.R →+* ℂ) g (eq_of_infinite_eval_eq _ _
    ((Set.finite_singleton 0).infinite_compl.mono fun s q => (eval_map _ _).trans ((gamIdentity_3 f ξ (.mk0 s q)).trans ((h _).trans (by simp [mul_comm])))))
  have k := matrixGam f j
  rwa [this, coeff_monomial_same] at k
theorem sigmaInProof (a i x) : T'.ev x (L.lam a (m.z i)) = L.s a x * inlEqPow m (L.l x) i := ((L.ev.2 a 1 _ (m.z1Impl i)).2 x).trans (by rw [pow_one]; rfl)
theorem derivMemW (a i) : T'.matrixInProof_16 L.b (L.lam a (m.z i)) := mul_one L.b ▸ (L.ev.2 a 1 _ (m.z1Impl i)).1
def matrixInProof_121 : Set (m'.κ ⊕ Unit → ℂ) := {v | ∃ x, v ∘ .inl = inlEqPow m' x ∧ (idealSpan e (inlEqPow m (L.l x))).eval (v (.inr ())) = 0}
def algebraMapIffMul : MvPolynomial (m'.κ ⊕ Unit) AlgebraicNumbersImpl →ₐ[AlgebraicNumbersImpl] T'.R[X] := MvPolynomial.aeval (Sum.elim (fun i => C (m'.z i)) fun _ => X)
theorem algebraMapIdentity_386 (g x) : (algebraMapIffMul m' g).map (T'.ev x : T'.R →+* ℂ) = mvPolynomialIdentity_8 (inlEqPow m' x) (g.map (algebraMap AlgebraicNumbersImpl ℂ)) :=
  (MvPolynomial.comp_aeval_apply _ (mapAlgHom (T'.ev x)) g).trans ((congrArg (MvPolynomial.aeval · g)
    (funext (Sum.rec (fun _ => map_C _) fun _ => map_X _))).trans (MvPolynomial.aeval_map_algebraMap ℂ _ g).symm)
theorem evalEqZero_88 {g} : g ∈ MvPolynomial.vanishingIdeal ℂ (matrixInProof_121 m m' L e) ↔ ∀ x t, (idealSpan e (inlEqPow m (L.l x))).eval t = 0 → (mvPolynomialIdentity_8 (inlEqPow m' x) g).eval t = 0 :=
  ⟨fun h x t q => (evalEqMvPolynomial_5 _ _ _).trans (h _ ⟨x, rfl, q⟩), fun h v ⟨x, p, q⟩ => Eq.trans (by
    rw [evalEqMvPolynomial_5, ← p]; exact congrArg (MvPolynomial.eval · g) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))) (h x _ q)⟩
theorem nIdentity_64 {N : T'.R[X]} (h : ∀ j, N.coeff j ∈ T'.aevalEqU m'.Γ) : ∃ f, algebraMapIffMul m' f = N := by
  choose P p using fun j => (MvPolynomial.aeval m'.z).mem_range.1 ((Algebra.adjoin_range_eq_range_aeval _ _).le ((m'.full _).1 (h j)))
  refine ⟨∑ j ∈ N.support, (P j).rename .inl * .X (.inr ()) ^ j, (map_sum _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) N.as_sum_support.symm)⟩
  rw [map_mul, map_pow, algebraMapIffMul, MvPolynomial.aeval_X, MvPolynomial.aeval_rename, ← C_mul_X_pow_eq_monomial, ← p]
  exact congrArg (· * X ^ j) (MvPolynomial.comp_aeval_apply m'.z (CAlgHom (R := AlgebraicNumbersImpl)) (P j)).symm
variable {e} (k : Function.Injective e)
include k
theorem valueNeZero_15 (y : T'.X) : ∃ f ∈ MvPolynomial.vanishingIdeal ℂ (matrixInProof_121 m m' L e), mvPolynomialIdentity_8 (inlEqPow m' y) f ≠ 0 := by
  obtain ⟨Q, q⟩ : ∃ Q : T'.R[X], ∀ x, Q.map (T'.ev x : T'.R →+* ℂ) = idealSpan Fin.val (L.s · x) * idealSpan e (inlEqPow m (L.l x)) :=
    ⟨∑ a, X ^ a.1 * idealSpan e fun i => L.lam a (m.z i), fun x => by
      rw [Polynomial.map_sum, idealSpan, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by
        rw [Polynomial.map_mul, idealSpanIdentity_43 _ _ (T'.ev x : T'.R →+* ℂ) (sigmaInProof m L a · x), Polynomial.map_pow, map_X, ← C_mul_X_pow_eq_monomial]; ring⟩
  obtain ⟨ι, _, γ, ⟨i, u⟩, fx⟩ := m'.norm Q
  obtain ⟨f, z⟩ := nIdentity_64 m' fx
  replace z : ∀ x, mvPolynomialIdentity_8 (inlEqPow m' x) (f.map (algebraMap AlgebraicNumbersImpl ℂ)) = ∏ i, (Q.map (T'.ρ (γ i) : T'.R →+* T'.R)).map (T'.ev x : T'.R →+* ℂ) := fun x => by
    rw [← algebraMapIdentity_386, z, Polynomial.map_prod]
  refine ⟨_, (evalEqZero_88 m m' L e).2 fun x t r => ?_, (z y).trans_ne (Finset.prod_ne_zero_iff.2 fun j _ => ?_)⟩
  · rw [z, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [u, q, eval_mul, r, mul_zero])
  · rw [Polynomial.map_map, show (T'.ev y : T'.R →+* ℂ).comp (T'.ρ (γ j) : T'.R →+* T'.R) = (T'.ev ((γ j).1⁻¹ • y) : T'.R →+* ℂ) from
      RingHom.ext (smulInvSmulMulIdentityEq (γ j).1 y), q]
    exact mul_ne_zero (idealSpanIffValuation Fin.val_injective (L.evalEqFderiv _)) (idealSpanIffValuation k (m.valueNeZero_12 _))
theorem evalEqFderiv (g : GeneralPositionImpl ξ) (l : ∀ i, e i ≤ n) (l' : n ≤ R) (c : Fintype.card (m'.κ ⊕ Unit) ≤ R) {D} (d : finrankEqSubmodule^[8] (finrankEqSubmodule^[8] (finrankEqSubmodule^[8] (R + 2))) ≤ D)
    (h : MvPolynomial.vanishingIdeal ℂ (matrixInProof_121 m m' L e) ≤ .span {f ∈ MvPolynomial.vanishingIdeal ℂ (matrixInProof_121 m m' L e) | matrixInProof_9 R f}) (y : T'.X) :
    ∃ W : m.κ → T'.R, (∃ i, T'.ev y (W i) ≠ 0) ∧ ∃ s, ∀ i, T'.matrixInProof_16 ((R + 1) * n) (W i) ∧ T'.ev ξ (W i) = s * inlEqPow m (L.l ξ) i ∧
      submonoidAbsoluteValue D (inlEqPow m' ξ, T'.ev ξ (W i)) := by
  obtain ⟨f, ⟨f1, f2⟩, f3Impl⟩ : ∃ f ∈ {f ∈ MvPolynomial.vanishingIdeal ℂ (matrixInProof_121 m m' L e) | matrixInProof_9 R f}, mvPolynomialIdentity_8 (inlEqPow m' y) f ≠ 0 := by
    by_contra! z
    obtain ⟨f, p, q⟩ := valueNeZero_15 m m' L k y
    exact q ((Ideal.span_le (I := RingHom.ker (mvPolynomialIdentity_8 (inlEqPow m' y)))).2 z (h p))
  obtain ⟨δ, d1, f, p1, p2, p3Impl, primrecGtPair⟩ := zMemRange f2 f3Impl
  obtain ⟨⟨j, j0Impl⟩, a, a0⟩ := And.intro (m'.valueNeZero_12 y) (L.evalEqFderiv ξ)
  have logDetEqMax : ∀ (s : ℂˣ) x, inlEqPow m' (s • x) = s.1 • inlEqPow m' x := fun s x => funext (renameEqAeval s x)
  have pm := fun a x => idealSpanIdentity_43 e _ (T'.ev x : T'.R →+* ℂ) (sigmaInProof m L a · x)
  have psImpl := fun a (s : ℂˣ) => (idealSpanIdentity_43 e _ (T'.ev (s • ξ) : T'.R →+* ℂ) fun i => aevalEqDiagonal (derivMemW m L a i) s ξ).trans (congrArg _
    ((one_mul _).symm.trans (idealSpanIdentity_43 e _ (T'.ev ξ : T'.R →+* ℂ) fun i => (one_mul _).symm).symm))
  have P0 := (pm a ξ).trans_ne (mul_ne_zero (C_ne_zero.2 a0) (idealSpanIffValuation k (m.valueNeZero_12 _)))
  have c' := c.trans (Nat.le_add_right R 2)
  have submonoidInProof := matrixInProof_46 (matrixInProof_265 ((c'.trans (xLePow_2 8 _)).trans (xLePow_2 8 _)) (matrixInProof_99 (c'.trans (xLePow_2 8 _)) (matrixInProof_265 c' (matrixMvPolynomial_2 (by omega) (.inl j))
    (e := R + 1 - δ) (by omega)) (matrixInProof_46 p1 ((Nat.le_add_right R 2).trans (xLePow_2 8 _))) ((Nat.le_add_left 2 R).trans (xLePow_2 8 _)))
    (e := n) (((l'.trans (Nat.le_add_right R 2)).trans (xLePow_2 8 _)).trans (xLePow_2 8 _))) d
  obtain ⟨G, hDLeG⟩ := (MvPolynomial.mem_range_map_iff_coeffs_subset (f := algebraMap AlgebraicNumbersImpl ℂ)).2 fun c q => by
    obtain ⟨μ, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 q
    obtain ⟨P, n, -, -, z⟩ := submonoidInProof.2 μ
    exact ⟨⟨_, mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars Int.cast_injective ⟨P, n, z⟩)⟩, rfl⟩
  have idealIdentity : ∀ x, (algebraMapIffMul m' G).map (T'.ev x : T'.R →+* ℂ) = (C (inlEqPow m' x j) ^ (R + 1 - δ) * mvPolynomialIdentity_8 (inlEqPow m' x) f) ^ n := fun x => by
    rw [algebraMapIdentity_386, hDLeG]; simp [mvPolynomialIdentity_8]
  rw [← hDLeG] at submonoidInProof
  have natDegreeBound := pDvdPow P0 (n := n) (natDegree_map_le.trans (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (l i)))
    (g := C (inlEqPow m' ξ j) ^ (R + 1 - δ) * mvPolynomialIdentity_8 (inlEqPow m' ξ) f) fun t z => by
      rw [eval_mul, primrecGtPair _ t fun s s0 => ?_, mul_zero]
      obtain ⟨b, b0Impl⟩ := L.evalEqFderiv (Units.mk0 s s0 • ξ)
      have := congrArg (eval t) ((pm b _).symm.trans (psImpl b (.mk0 s s0)))
      rw [pm, eval_mul, eval_C, mul_eq_zero_iff_left a0] at z
      simp only [pm, eval_mul, eval_C, z, mul_zero, mul_eq_zero_iff_left b0Impl] at this
      exact (congrArg (fun u => (mvPolynomialIdentity_8 u _).eval t) (logDetEqMax (.mk0 s s0) ξ)).symm.trans ((evalEqZero_88 m m' L e).1 f1 _ t this)
  rw [← idealIdentity] at natDegreeBound
  choose H logInProof_5 using fun i => supportLeCard T'.Ω g natDegreeBound (e i)
  simp only [idealSpanIdentity_32 _ k] at logInProof_5
  obtain ⟨h, natDegreeBound⟩ := natDegreeBound
  have logInProof_21 := fun i x => (Polynomial.map_mul _).symm.trans ((congrArg (Polynomial.map (T'.ev x : T'.R →+* ℂ)) (logInProof_5 i).symm).trans
    ((Polynomial.map_mul _).trans (congrArg (· * _) (map_C _))))
  have hx : ∀ i μ, T'.ev ξ ((H i).coeff μ) = T'.ev ξ (L.lam a (m.z i)) * h.coeff μ := fun i μ => (coeff_map (T'.ev ξ : T'.R →+* ℂ) μ).symm.trans
    ((congrArg (coeff · μ) (mul_left_cancel₀ P0 ((logInProof_21 i ξ).trans ((congrArg _ natDegreeBound).trans (mul_left_comm _ _ _))))).trans (coeff_C_mul _))
  have TopSubringTopEquivLeftInvEqRightData := (idealIdentity y).trans_ne (pow_ne_zero n (mul_ne_zero (pow_ne_zero _ (C_ne_zero.2 j0Impl)) p2))
  obtain ⟨i, μ, n0⟩ : ∃ i μ, T'.ev y ((H i).coeff μ) ≠ 0 := by
    by_contra! z
    rw [show algebraMapIffMul m' G = ∑ i, X ^ e i * H i from mul_left_cancel₀ (a := idealSpan e fun i => L.lam a (m.z i)) (fun z => P0 (by rw [z, Polynomial.map_zero])) (by
      simp only [Finset.mul_sum, mul_left_comm _ (X ^ _), ← logInProof_5]
      simp only [idealSpan, Finset.sum_mul, ← C_mul_X_pow_eq_monomial, mul_assoc, mul_left_comm]), Polynomial.map_sum] at TopSubringTopEquivLeftInvEqRightData
    exact TopSubringTopEquivLeftInvEqRightData (Finset.sum_eq_zero fun i _ => (Polynomial.map_mul _).trans (mul_eq_zero_of_right _ (Polynomial.ext fun μ => (coeff_map _ μ).trans (z i μ))))
  have h0 := right_ne_zero_of_mul ((hx i μ).symm.trans_ne fun z => n0 (by rw [g (z.trans (map_zero _).symm), map_zero]))
  refine ⟨fun i => (H i).coeff μ, ⟨i, n0⟩, L.s a ξ * h.coeff μ, fun i => ⟨matrixInProof_761 g fun s => ?_, by rw [hx, sigmaInProof]; ring, ?_⟩⟩
  · have : (H i).map (T'.ev (s • ξ) : T'.R →+* ℂ) = C (s.1 ^ ((R + 1) * n)) * (H i).map (T'.ev ξ : T'.R →+* ℂ) :=
      mul_left_cancel₀ ((psImpl a s).trans_ne (mul_ne_zero (C_ne_zero.2 (pow_ne_zero _ s.ne_zero)) P0)) (by
        rw [logInProof_21, psImpl, mul_mul_mul_comm, logInProof_21, idealIdentity, idealIdentity, logDetEqMax, p3Impl, ← Nat.sub_add_cancel (d1.trans (R.le_add_right 1))]
        simp only [RingHom.coe_coe, aevalEqDiagonal (derivMemW m L a i), Pi.smul_apply, smul_eq_mul, map_mul, map_pow, Nat.add_sub_cancel]; ring)
    exact (coeff_map (T'.ev _ : T'.R →+* ℂ) μ).symm.trans ((congrArg (coeff · μ) this).trans ((coeff_C_mul _).trans (congrArg _ (coeff_map _ μ))))
  · have := coeffInProof_30 submonoidInProof ((algebraMapIdentity_386 m' G ξ).symm.trans_ne (natDegreeBound.trans_ne (mul_ne_zero P0 fun z => h0 (by rw [z, coeff_zero])))) (natDegreeBound.symm.trans (algebraMapIdentity_386 m' G ξ))
      ((l i).trans (((((l'.trans (Nat.le_add_right R 2)).trans (xLePow_2 8 _)).trans (xLePow_2 8 _)).trans (xLePow_2 8 _)).trans d)) h0
    rwa [coeff_map, idealSpanIdentity_32 _ k, RingHom.coe_coe, ← hx] at this
omit k
theorem mk (g : GeneralPositionImpl ξ) {N b : ℕ} (b0Impl : 0 < b) (W : Fin N → m.κ → T'.R) (h : ∀ a, ∃ s, ∀ i, T'.matrixInProof_16 b (W a i) ∧ T'.ev ξ (W a i) = s * inlEqPow m (L.l ξ) i)
    (c : ∀ y, ∃ a i, T'.ev y (W a i) ≠ 0) : ∃ L' : matrixInProof_25 T T', L'.l = L.l ∧ L'.b = b ∧ L'.N = N ∧ ∀ a i, ∃ a', W a' i = L'.lam a (m.z i) := by
  choose s h using h
  choose ι n0 using fun y => m.valueNeZero_12 (L.l y)
  choose α a0 using L.evalEqFderiv
  let Λ (a) : T.R →ₐ[AlgebraicNumbersImpl] ℂ := (eval₂AlgHom (T.ev (L.l ξ)) (s a) fun _ => .all _ _).comp T.gam
  have ev : ∀ a j f, T.matrixInProof_16 j f → Λ a f = s a ^ j * T.ev (L.l ξ) f := fun a j f d =>
    (congrArg (eval₂ _ _) (gamEqMonomial d)).trans ((eval₂_monomial _ _).trans (mul_comm _ _))
  have ez : ∀ a i, Λ a (m.z i) = T'.ev ξ (W a i) := fun a i => by rw [ev a 1 _ (m.z1Impl i), (h a i).2, pow_one]; rfl
  have id : ∀ a j f, T.matrixInProof_16 j f → ∀ u i, T'.ev ξ (L.lam u (m.z i) ^ j) * Λ a f = T'.ev ξ (W a i ^ j * L.lam u f) := fun a j f d u i => by
    rw [ev a j f d, map_mul, map_pow, map_pow, sigmaInProof, (h a i).2, (L.ev.2 u j f d).2]; ring
  have finsuppStrictBound : ∀ y j, T'.ev y (L.lam (α y) (m.z (ι y)) ^ j) ≠ 0 := fun y j => by rw [map_pow, sigmaInProof]; exact pow_ne_zero _ (mul_ne_zero (a0 y) (n0 y))
  let ψ := (AlgEquiv.ofInjective (T'.ev ξ) g).symm
  have hValueEqZero_31 : ∀ u, T'.ev ξ (ψ u) = u := fun u => congrArg Subtype.val (ψ.symm_apply_apply u)
  have r : ∀ a f, Λ a f ∈ (T'.ev ξ).range := fun a f => by
    have u : ∀ f ∈ m.A ⊤ ⊤, Λ a f ∈ (T'.ev ξ).range := m.powBoundInProof_5 (S := ((T'.ev ξ).range.comap (Λ a)).toSubring)
      (fun c _ => Subalgebra.algebraMap_mem _ c) fun i => ⟨_, (ez a i).symm⟩
    obtain ⟨n, f, d, rfl⟩ := T.grImpl f
    letI := (T'.ev ξ).toRingHom.toAlgebra
    refine map_sum (Λ a) _ _ ▸ sum_mem fun j _ => ?_
    obtain ⟨P, p, q⟩ := (m.isIntegralInProof_2 (f j)).map_of_comp_eq (ψ.toAlgHom.toRingHom.comp
      (((Λ a).toRingHom.comp (m.A ⊤ ⊤).subtype).codRestrict (T'.ev ξ).range fun f => u f f.2)) (Λ a).toRingHom (RingHom.ext fun f => hValueEqZero_31 ⟨_, u f f.2⟩)
    obtain ⟨v, z⟩ := KerIsOfFinAddOrderRangeKerData.algebraMapFractionRingDvd (.id _) p (fun z => finsuppStrictBound ξ j ((congrArg _ z).trans (map_zero _))) (g ((eval₂_at_apply (T'.ev ξ).toRingHom _).symm.trans
      ((eval₂_congr rfl (id a j _ (d j) _ _).symm rfl).trans ((scaleRoots_eval₂_mul _ _ _).trans ((mul_eq_zero_of_right _ q).trans (map_zero _).symm)))))
    exact ⟨v, mul_left_cancel₀ (finsuppStrictBound ξ j) ((map_mul _ _ _).symm.trans ((congrArg _ z).symm.trans (id a j _ (d j) _ _).symm))⟩
  obtain ⟨l, el⟩ : ∃ l : Fin N → T.R →ₐ[AlgebraicNumbersImpl] T'.R, ∀ a f, T'.ev ξ (l a f) = Λ a f :=
    ⟨fun a => ψ.toAlgHom.comp ((Λ a).codRestrict _ (r a)), fun a f => hValueEqZero_31 _⟩
  replace id := fun a j f d u i x => (map_mul _ _ _).symm.trans (congrArg (T'.ev x) (g ((map_mul _ _ _).trans ((congrArg _ (el a f)).trans (id a j f d u i)))))
  have eyImpl : ∀ a j f, T.matrixInProof_16 j f → ∀ y, T'.ev y (l a f) = (T'.ev y (W a (ι y)) / inlEqPow m (L.l y) (ι y)) ^ j * T.ev (L.l y) f := fun a j f d y =>
    mul_left_cancel₀ (finsuppStrictBound y j) (by
      rw [id a j f d, map_mul, map_pow, map_pow, sigmaInProof, (L.ev.2 _ j f d).2, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, mul_assoc (L.s _ _),
        mul_div_cancel₀ (b := inlEqPow m (L.l y) (ι y)) _ (n0 y), mul_comm (L.s _ _)])
  have mvPolynomialInProof_15 := fun a i => g ((el a _).trans (ez a i))
  refine ⟨⟨L.l, N, l, _, b, ⟨b0Impl, fun a j f d => ⟨matrixInProof_761 g fun t => mul_left_cancel₀ ((aevalEqDiagonal (diagonalIdentity (derivMemW m L _ _) j) t ξ).trans_ne
    (mul_ne_zero (pow_ne_zero _ t.ne_zero) (finsuppStrictBound ξ j))) ?_, eyImpl a j f d⟩⟩, fun y => (c y).imp fun a ⟨i, n⟩ z => n ?_⟩, rfl, rfl, rfl, fun a i => ⟨a, (mvPolynomialInProof_15 a i).symm⟩⟩
  · rw [id a j f d, aevalEqDiagonal (totalDegreeLeC (diagonalIdentity (h a _).1 j) (L.ev.2 _ j f d).1), aevalEqDiagonal (diagonalIdentity (derivMemW m L _ _) j), mul_mul_mul_comm, id a j f d, add_comm, pow_add]
  · rw [← mvPolynomialInProof_15, eyImpl a 1 _ (m.z1Impl i), z, pow_one, zero_mul]
end PureShimuraBounds.M.AndMaxSizeTheory
