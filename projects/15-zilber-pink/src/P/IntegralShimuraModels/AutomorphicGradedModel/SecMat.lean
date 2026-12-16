import P.IntegralShimuraModels.HeckeFrobenius.KposToRingEquiv
import P.IntegralShimuraModels.AutomorphicGradedModel.BijRankOne
import P.IntegralShimuraModels.AutomorphicGradedModel.DynamicalSetting

set_option autoImplicit false

noncomputable section
namespace PureShimura.HeckeFrobenius.KerIsOfFinAddOrderRangeKerData
open Polynomial PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.AutomorphicModel PureShimura.AutomorphicForms.P
open matrixInProof_3 (algebraicIndependentEqZero idealEqFinrank isAlgebraicIff)
open G (submoduleInProof_44 mk matrixInProof_30 mulMembership_5 matrixIdentity_261)

variable {T : subgroupInProof} {D : Dt} (o : SubgroupMatRangeMatData T D) (m : T.AlgebraicNumbersMatrixIntermediate) {F F' : T.X → ℂ} {j : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ}

theorem matrixEqFinitePlace {f : ℕ → MatrixMvPolynomialCondition D.n ℝ → ℂ} (h : ∀ i, f i ∈ D.castGtDet) (s : Finset ℕ) :
    ∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, ∑ i ∈ s, ‖f i y‖ + 1 ≤ C * (1 + ‖y‖) ^ k := by
  choose C k b using fun i => (h i).2
  refine ⟨∑ i ∈ s, |C i| + 1, ∑ i ∈ s, k i, fun y hy => ?_⟩
  rw [add_mul, one_mul, Finset.sum_mul]
  exact add_le_add (Finset.sum_le_sum fun i hi => (b i y hy).trans (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (AutomorphicForms.P.logBound_2 y)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)) (by positivity) (abs_nonneg _))) (one_le_pow₀ (AutomorphicForms.P.logBound_2 y))

theorem subalgebraLeftNeZeroOfMulMem (x : T.X) : o.pr x ∈ D.X :=
  o.im.1.le ⟨x, rfl⟩

theorem mulEqSubring (x : T.X) : ∃ s : ℂˣ, x = s • o.sec (o.pr x) :=
  (o.im.2 _ _).1 (o.sc _ (subalgebraLeftNeZeroOfMulMem o x)).1

theorem secEq (a : MvPolynomialIsHomogeneousCondition j F) (b : MvPolynomialIsHomogeneousCondition j F') (e : ∀ y ∈ D.X, F (o.sec y) = F' (o.sec y)) (x : T.X) : F x = F' x := by
  obtain ⟨s, k⟩ := mulEqSubring o x
  rw [k, a, b, e _ (subalgebraLeftNeZeroOfMulMem o x)]

theorem secGt_3 (a : MvPolynomialIsHomogeneousCondition j F) (g : T.G) : MvPolynomialIsHomogeneousCondition j fun x => F (g • x) := fun s x => by
  simp only [T.mvPolynomialNeAeval]; exact a s _

theorem matInProof_4 (g : T.G) : D.Hom D (o.mat g) :=
  ((o.inj.2 _).1 ⟨g, rfl⟩).elim fun _ h => h.2.1

theorem castGtNeSec (a : MvPolynomialIsHomogeneousCondition j F) (g : T.G) (h : y ∈ D.X) : D.castGt (idealEqFinrank (o.mat g)) y ^ (T.k * j) ≠ 0 ∧
    F (o.sec (algebraicIndependentEqZero (o.mat g) y)) = D.castGt (idealEqFinrank (o.mat g)) y ^ (T.k * j) * F (g • o.sec y) := by
  obtain ⟨s, e, k⟩ := (o.sc y h).2 g
  rw [e, a, pow_mul, ← k]
  exact ⟨pow_ne_zero _ s.ne_zero, rfl⟩

theorem prodIdentity_5 {γ : memPts D.n} {g : T.G} (e : o.mat g = isAlgebraicIff γ.1) : idealEqFinrank (o.mat g) = AutomorphicForms.adjoinEqA D γ ∧ ∀ y, algebraicIndependentEqZero (o.mat g) y = arithmeticAction γ y :=
  e ▸ ⟨Matrix.ext fun _ _ => Rat.cast_intCast _, congrFun (TorCondition.matrixEqArithmeticAction γ)⟩

def eVImpl (x : T.X) : (submoduleInProof_44 D)[X] →ₐ[ℂ] ℂ := aevalTower (G.ev ⟨_, subalgebraLeftNeZeroOfMulMem o x⟩) (mulEqSubring o x).choose.1
include m

theorem secEqEval_2 (s : ℂˣ) (h : y ∈ D.X) (P : (submoduleInProof_44 D)[X]) : eVImpl o (s • o.sec y) P = P.eval₂ (G.ev ⟨y, h⟩ : submoduleInProof_44 D →+* ℂ) s.1 := by
  have e : o.pr (s • o.sec y) = y := ((o.im.2 _ _).2 ⟨s, rfl⟩).symm.trans (o.sc y h).1
  obtain ⟨I, n, -⟩ := m.imm (o.sec y)
  have k := congrArg (T.ev · (m.z (I 0))) ((mulEqSubring o (s • o.sec y)).choose_spec.trans (congrArg (_ • o.sec ·) e))
  exact congrArg₂ (fun (a : D.X) b => P.eval₂ (G.ev a : submoduleInProof_44 D →+* ℂ) b) (Subtype.ext e) (mul_right_cancel₀
    (left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne n)) (by simpa only [m.z1Impl (I 0) _ (o.sec y), pow_one] using k.symm))

theorem monomialIdentity_59 (a : submoduleInProof_44 D) : MvPolynomialIsHomogeneousCondition j (eVImpl o · (monomial j a)) ∧ ∀ y (h : y ∈ D.X), eVImpl o (o.sec y) (monomial j a) = a.1 ⟨y, h⟩ := by
  refine ⟨fun s x => ?_, fun y h => ?_⟩
  · obtain ⟨t, k⟩ := mulEqSubring o x
    rw [k, smul_smul]
    simp only [secEqEval_2 o m _ (subalgebraLeftNeZeroOfMulMem o x), eval₂_monomial, Units.val_mul]
    ring
  · have := secEqEval_2 o m 1 h (monomial j a)
    rwa [one_smul, eval₂_monomial, Units.val_one, one_pow, mul_one] at this

theorem mono (a : MvPolynomialIsHomogeneousCondition j F) (b : (fun y => F (o.sec y)) ∈ D.castGtDet) : ∃ P, ∀ x, eVImpl o x P = F x :=
  ⟨_, secEq o (monomialIdentity_59 o m (mk b)).1 a (monomialIdentity_59 o m (mk b)).2⟩

theorem secMembership (P : (submoduleInProof_44 D)[X]) : (fun y => eVImpl o (o.sec y) P) ∈ D.castGtDet :=
  powGtMem (mulMembership_5 (P.eval 1)) fun y h => by
    have := secEqEval_2 o m 1 h P
    rw [one_smul, Units.val_one, eval₂_at_one] at this
    exact this.trans (matrixIdentity_261 _ h).symm

theorem pEqQ_30 (P Q : (submoduleInProof_44 D)[X]) (e : ∀ x, eVImpl o x P = eVImpl o x Q) : P = Q :=
  Polynomial.ext fun n => Subtype.ext (funext fun y => by
    have := eq_of_infinite_eval_eq (P.map (G.ev y : submoduleInProof_44 D →+* ℂ)) (Q.map _) ((Set.finite_singleton 0).infinite_compl.mono
      fun s (z : s ≠ 0) => (eval_map _ _).trans (((secEqEval_2 o m (.mk0 s z) y.2 P).symm.trans ((e _).trans
        (secEqEval_2 o m (.mk0 s z) y.2 Q))).trans (eval_map _ _).symm))
    exact (coeff_map _ n).symm.trans ((congrArg (coeff · n) this).trans (coeff_map _ n)))

theorem evalEqZero_2 (f : T.R) : ∃ P, ∀ x, eVImpl o x P = T.ev x f := by
  obtain ⟨N, g, a, rfl⟩ := T.grImpl f
  choose P e using fun j => (T.idealMembership_2 (g j)).elim fun A k => ((o.op A).1 k.1).elim fun M t => mono o m (a j)
    ((o.isHomogeneousIdentity M j (fun y => T.ev (o.sec y) (g j)) t.1).2 ⟨1, 1, fun _ => g j, fun _ => ⟨a j, fun b γ u v => k.2 b (t.2 b γ u v)⟩,
      fun y _ => by simp⟩).1
  exact ⟨∑ j ∈ Finset.range N, P j, fun x => by simp [e]⟩

variable (Y : G.filterInProof_5) {C : D.BaseBaseIsAlgebraicYData} {M : ℕ} (p : 0 < M) (i : Is o 1 C M m)
include Y in
theorem matrixEqExp (g : T.G) (P : (submoduleInProof_44 D)[X]) : ∃ Q, ∀ x, eVImpl o x Q = eVImpl o (g⁻¹ • x) P := by
  obtain ⟨c, -⟩ := Y.addBound_2 D
  induction P using Polynomial.induction_on' with
  | add _ _ a b => exact ⟨a.choose + b.choose, fun x => by rw [map_add, map_add, a.choose_spec, b.choose_spec]⟩
  | monomial j a =>
    refine mono o m (secGt_3 (monomialIdentity_59 o m a).1 g⁻¹) (powGtMem (G.bijMatrixMem c c Y.hc Y.ce (matInProof_4 o g⁻¹) (mul_mem (S := Subalgebra ℂ _)
      (s := subalgebraInProof_6 D) (pow_mem (castGtMembership Y.cn (idealEqFinrank (o.mat g))) (T.k * j)) (secMembership o m (monomial j a)))) fun y h => ?_)
    have := (castGtNeSec o (secGt_3 (monomialIdentity_59 o m (j := j) a).1 g⁻¹) g (y := algebraicIndependentEqZero (o.mat g⁻¹) y) ((matInProof_4 o g⁻¹).2 y h)).2
    rw [← G.mulIdentity_6, ← map_mul, mul_inv_cancel, map_one, G.adjoinIff] at this
    simp only [inv_smul_smul] at this
    exact this

include i

theorem subMembershipIff_6 (g : T.G) : g ∈ m.Γ ↔ ∃ γ ∈ D.subMembership M, o.mat g = isAlgebraicIff γ.1 := by
  simpa only [Matrix.one_mul, Matrix.mul_one] using i.subMembership g

include p in
theorem submoduleMembership_2 (a : MvPolynomialIsHomogeneousCondition j F) (b : (fun y => F (o.sec y)) ∈ D.castGtDet) (k : ∀ g ∈ m.Γ, ∀ x, F (g • x) = F x) :
    ∃ (l : ℕ) (c : Fin l → ℂ) (b : Fin l → T.R), ∀ x, F x = ∑ i, c i * T.ev x (b i) := by
  obtain ⟨l, c, g, g1, g2⟩ := (o.isHomogeneousIdentity M j _ p).1 ⟨b, fun γ u y h => by
    obtain ⟨g, e⟩ := (o.inj.2 (isAlgebraicIff γ.1)).2 (G.submonoidInProof_6.existsDetNatAbs (β := isAlgebraicIff γ⁻¹.1) ⟨(G.subsemiringDep_4 u).2.2, (G.subsemiringDep_4 (inv_mem u)).2.2,
      by rw [← G.mulIdentity_7, inv_mul_cancel]; exact L.idealIdentityEqOne, by rw [← G.mulIdentity_7, mul_inv_cancel]; exact L.idealIdentityEqOne⟩)
    have := (castGtNeSec o a g h).2
    rwa [(prodIdentity_5 o e).1, (prodIdentity_5 o e).2, k g ((subMembershipIff_6 o m i g).2 ⟨γ, u, e⟩)] at this⟩
  exact ⟨l, c, g, secEq o a (fun s x => by simp only [fun i => (g1 i).1 s x, Finset.mul_sum, mul_left_comm]) g2⟩

include Y in
theorem psImpl {A : Subgroup T.G} (l : A ≤ m.Γ) (x : T.X) {g : T.G} (u : g ∈ m.Γ) (n : g ∉ A) :
    ∃ P, (∀ a ∈ A, ∀ y, eVImpl o (a • y) P = eVImpl o y P) ∧ eVImpl o (g • x) P ≠ eVImpl o x P := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subgroup (memPts D.n), ∀ γ, γ ∈ Λ ↔ γ ∈ D.subMembership M ∧ ∃ a ∈ A, o.mat a = isAlgebraicIff γ.1 :=
    ⟨D.subMembership M ⊓ (A.map o.mat.toHomUnits).comap (Units.map (Int.castRingHom ℚ).mapMatrix.toMonoidHom), fun γ =>
      and_congr_right' (exists_congr fun a => and_congr_right' Units.ext_iff)⟩
  obtain ⟨b, -, s⟩ := Y.psImpl D Λ fun γ h => AdelicGaloisAction.subMembershipLePow (one_dvd M) ((hΛ γ).1 h).1
  obtain ⟨f, q, f1, pairIdentity⟩ := s _ (subalgebraLeftNeZeroOfMulMem o (g • x)) {o.pr x} (Set.singleton_subset_iff.2 (subalgebraLeftNeZeroOfMulMem o x)) (Set.finite_singleton _) (by
    rintro ⟨γ, h, _, rfl, e⟩
    obtain ⟨-, a, v, w⟩ := (hΛ γ).1 h
    obtain ⟨t, k⟩ := (o.im.2 _ _).1 (e.trans (((prodIdentity_5 o w).2 _).symm.trans (o.eqv a x).symm))
    exact n (inv_mul_eq_one.1 (m.free _ (mul_mem (inv_mem u) (l v)) x t (by rw [mul_smul, k, T.mvPolynomialNeAeval, inv_smul_smul])) ▸ v))
  obtain ⟨w, -, r, -⟩ := id q
  obtain ⟨e1, e2⟩ := monomialIdentity_59 o m (j := w) (mk (b q) ^ T.k)
  replace e2 : ∀ y ∈ D.X, eVImpl o (o.sec y) (monomial w (mk (b q) ^ T.k)) = f y ^ T.k := e2
  have v : ∀ x, eVImpl o x (monomial w (mk (b q) ^ T.k)) = 0 ↔ f (o.pr x) = 0 := fun x => by
    obtain ⟨t, k⟩ := mulEqSubring o x
    rw [show eVImpl o x _ = t.1 ^ w * f (o.pr x) ^ T.k from
      ((congrArg (eVImpl o · _) k).trans (e1 t _)).trans (congrArg _ (e2 _ (subalgebraLeftNeZeroOfMulMem o x)))]
    simp [T.kpos.ne']
  refine ⟨_, fun a h => secEq o (secGt_3 e1 a) e1 fun y t => ?_, fun z => f1 ((v _).1 (z.trans ((v x).2 (pairIdentity _ rfl))))⟩
  obtain ⟨γ, c, e⟩ := (subMembershipIff_6 o m i a).1 (l h)
  obtain ⟨z, k⟩ := castGtNeSec o e1 a t
  refine mul_left_cancel₀ z (k.symm.trans ?_)
  rw [e2 (algebraicIndependentEqZero (o.mat a) y) ((matInProof_4 o a).2 y t), e2 y t, (prodIdentity_5 o e).1, (prodIdentity_5 o e).2, r γ ((hΛ γ).2 ⟨c, a, h, e⟩) y t]
  ring

def expIdentity_32 (relIndexNeZero : IsOpenIsPreconnectedCondition) : submoduleZModIdentity m where
  H := (submoduleInProof_44 D)[X]
  dom := have := G.mvPolynomialEqAdjoin Y (D := D); inferInstance
  idealEqLog := have := G.mvPolynomialEqAdjoin Y (D := D); have := G.idealEqLog (Y.addBound_2 D).choose Y relIndexNeZero; inferInstance
  ev := eVImpl o
  inj := pEqQ_30 o m
  grImpl P := ⟨_, _, fun j => (monomialIdentity_59 o m (P.coeff j)).1, P.as_sum_range⟩
  inc := evalEqZero_2 o m
  matrixEqExp := matrixEqExp o m Y
  full _ P a := submoduleMembership_2 o m p i a (secMembership o m P)
  psImpl _ l x _ := psImpl o m Y i l x

omit o m p i in
theorem secExpIdentity (Y : G.filterInProof_5) (relIndexNeZero : IsOpenIsPreconnectedCondition) : SubgroupExtCondition_2 := fun D C M T o m p _ i => by
  obtain ⟨h, e1, e2⟩ : ∃ h : submoduleZModIdentity m, (∀ P, (fun y => h.ev (o.sec y) P) ∈ D.castGtDet) ∧
      ∀ j F, MvPolynomialIsHomogeneousCondition j F → (fun y => F (o.sec y)) ∈ D.castGtDet → ∃ P, ∀ x, h.ev x P = F x :=
    ⟨expIdentity_32 o m Y p i relIndexNeZero, secMembership o m, fun _ _ => mono o m⟩
  refine ⟨h.mapDomainEqDegree, h.minpolyIdentity, h.ext, h.overEqLift o.can.1, fun j F a => ⟨fun ⟨f, e⟩ => ⟨(powGtMem (e1 f.1) fun y _ => (e _).symm).1,
    _, monic_X_sub_C f, fun y => by simp [e]⟩, fun ⟨b, P, p1, p2⟩ => ?_⟩⟩
  obtain ⟨c, k, g⟩ := matrixEqFinitePlace (fun l => e1 (P.coeff l).1) (Finset.range P.natDegree)
  obtain ⟨Q, q⟩ := e2 j F a ⟨b, c, k, fun y t => by
    have := G.pNeNatDegree (p1.map (h.mapDomainEqDegree.ev (o.sec y) : h.mapDomainEqDegree.R →+* ℂ)) (a := F (o.sec y)) (b := 1)
      (by rw [scaleRoots_one, eval_map]; exact p2 _)
    rw [p1.natDegree_map, norm_one, mul_one, Finset.sum_congr rfl fun l _ => congrArg norm (coeff_map _ l)] at this
    exact this.trans (g y t)⟩
  exact ⟨⟨Q, isIntegral_trans (A := h.subsemiringMvPolynomial) _ ⟨P, p1, h.inj _ _ fun x => (hom_eval₂ (R := h.subsemiringMvPolynomial) P _ (h.ev x : h.H →+* ℂ) Q).trans
    (((congrArg (P.eval₂ _) (q x)).trans (p2 x)).trans (map_zero _).symm)⟩⟩, q⟩

end PureShimura.HeckeFrobenius.KerIsOfFinAddOrderRangeKerData
