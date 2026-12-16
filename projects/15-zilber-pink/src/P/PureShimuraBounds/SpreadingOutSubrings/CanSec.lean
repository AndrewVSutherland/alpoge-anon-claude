import P.PureShimuraBounds.SpreadingOutSubrings.LiePlaceMaxCondition
import P.PureShimuraBounds.SpreadingOutSubrings.InvMem
import P.IntegralShimuraModels.IntegralLieConnections.MatSec
import P.PureShimuraBounds.SpreadingOutSubrings.NRow
import P.PureShimuraVarieties.HermitianSymmetricDomains.BoundedDegreeRename
import P.IntegralShimuraModels.AutomorphicGradedModel.DvdThreePos
import P.PureShimuraBounds.CongruenceSpans.DifferentialRatFunc

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.C.KposIsUnitDetOfLeftInverseTheory
open Matrix Finset Filter Topology PureShimura PureShimura.IntegralLieConnections PureShimura.IntegralLieConnections.P
open GaloisActionOnPoints (HasDerivAtCondition)
open matrixInProof_3 (idealEqFinrank)
open GradedRingModels (AlgebraicNumbersImpl subgroupInProof SubgroupMatRangeMatData Is)
open AutomorphicForms.P (subalgebraInProof_6)
variable {D : Dt} {K : HasDerivAtCondition D} {μ : IdealMembershipIsOpenIsCompactData K} {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {ψ : T.F →+* μ.M} {f f' : MatrixMvPolynomialCondition D.n ℝ → ℂ} {a a' : μ.M}
  {F G : T.R} {j : ℕ}
local notation "elimInProof_8" => algebraMap ℂ (IdealMembershipIsOpenIsCompactData.M μ)

variable (μ) in
def KInProof (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) (a : μ.M) : Prop := ∀ y ∈ D.X, subringInProof_10 μ y a (f y)
variable (μ) in
theorem KInProof.ex (h : f ∈ D.castGtDet) : ∃ a, KInProof μ f a :=
  (μ.isHomogeneousEqEval f h 1 (subalgebraInProof_6 D).one_mem).imp fun _ q y hy => ⟨(q y hy one_ne_zero).1, (mul_one _).symm.trans (q y hy one_ne_zero).2⟩
theorem KInProof.eq (h : KInProof μ f a) (h' : KInProof μ f' a') (e : ∀ y ∈ D.X, f y = f' y) : a = a' :=
  aIdentity_109 fun y hy _ => by rw [(h y hy).2, e y hy]; exact h' y hy
theorem KInProof.mul (h : KInProof μ f a) (h' : KInProof μ f' a') : KInProof μ (fun y => f y * f' y) (a * a') := fun y hy => (h y hy).mul hy (h' y hy)
theorem KInProof.pow (h : KInProof μ f a) (n : ℕ) : KInProof μ (fun y => f y ^ n) (a ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact fun y hy => subringInProof_10.ackMembership hy
  | succ n ih => simp only [pow_succ]; exact ih.mul h
theorem KInProof.const (z : ℂ) : KInProof μ (fun _ => z) (elimInProof_8 z) := fun _ hy => subringInProof_10.const hy z
theorem KInProof.aevalEqPolynomial (h : KInProof μ f a) (p : Fin K.N) :
    KInProof μ (fun y => fderiv ℂ (fun v => f (K.pt v)) (K.cd y) (Pi.single p 1)) (μ.ξ (K.Bᵀ p) a) := fun y hy =>
  ⟨subringMatrixMem hy (h y hy).1 _, by
    show _ = fderiv ℂ (fun v => f (K.pt v)) (K.cd y) (Pi.single p 1)
    rw [Filter.EventuallyEq.fderiv_eq (f := fun u => μ.val (K.pt u) a) (mem_of_superset (K.op.1.mem_nhds (K.bij.2 _ hy).1)
      fun u p => (h _ (K.bij.1 u p).1).2.symm), ((μ.hom _ hy).2.2.2 _ (h _ hy).1).2.2.2.2.2]
    exact congrArg (fun z => μ.val y (μ.ξ z a)) (mulVec_single_one K.B p).symm⟩
def submoduleInProof_53 (Z : Fin (K.N + 1) → μ.M) : μ.M :=
  (of fun i => Fin.cons (Z i) fun p => μ.ξ (K.Bᵀ p) (Z i) : Matrix (Fin (K.N + 1)) (Fin (K.N + 1)) μ.M).det
theorem KInProof.pderivDivisibility {Θ : Fin (K.N + 1) → MatrixMvPolynomialCondition D.n ℝ → ℂ} {Z : Fin (K.N + 1) → μ.M} (h : ∀ i, KInProof μ (Θ i) (Z i)) :
    KInProof μ (AdelicGaloisAction.pderivDivisibility K.toMatrixIsOpenConvexIsConnectedData Θ) (submoduleInProof_53 Z) := fun y hy => by
  unfold submoduleInProof_53 AdelicGaloisAction.pderivDivisibility
  refine SubringMatrixCondition_7.det hy fun i j => ?_
  refine Fin.cases ?_ (fun p => ?_) j
  exacts [h i y hy, (h i).aevalEqPolynomial p y hy]
theorem KInProof.mulEqSubmodule (h : KInProof μ (secMapMul o F) a) (h' : KInProof μ (secMapMul o G) a') : KInProof μ (secMapMul o (F * G)) (a * a') := fun y hy => by
  rw [mulIdentity_373]; exact h.mul h' y hy
theorem KInProof.spanEqPow (h : KInProof μ (secMapMul o F) a) (n : ℕ) : KInProof μ (secMapMul o (F ^ n)) (a ^ n) := fun y hy => by
  rw [secMapMul, map_pow]; exact h.pow n y hy
theorem diagonalIdentity (h : T.matrixInProof_16 j F) (n : ℕ) : T.matrixInProof_16 (n * j) (F ^ n) := fun s x => by
  have := h s x
  simp only at this ⊢
  rw [map_pow, map_pow, this, mul_pow, pow_mul']

variable (μ) in
def subringInProof_17 : Subring μ.M where
  carrier := {a | ∃ f ∈ D.castGtDet, KInProof μ f a}
  mul_mem' := fun ⟨_, p, q⟩ ⟨_, r, s⟩ => ⟨_, (subalgebraInProof_6 D).mul_mem p r, q.mul s⟩
  one_mem' := ⟨_, (subalgebraInProof_6 D).one_mem, fun _ hy => subringInProof_10.ackMembership hy⟩
  add_mem' := fun ⟨_, p, q⟩ ⟨_, r, s⟩ => ⟨_, (subalgebraInProof_6 D).add_mem p r, fun y hy => (q y hy).add hy (s y hy)⟩
  zero_mem' := ⟨_, (subalgebraInProof_6 D).zero_mem, fun _ hy => subringInProof_10.aevalIff hy⟩
  neg_mem' := fun ⟨_, p, q⟩ => ⟨_, (subalgebraInProof_6 D).neg_mem p, fun y hy => (q y hy).existsCharZeroIsAlgClosed hy⟩
theorem subringMembership_40 (z : ℂ) : elimInProof_8 z ∈ subringInProof_17 μ := ⟨_, (subalgebraInProof_6 D).algebraMap_mem z, KInProof.const z⟩
theorem subringMembership_68 (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (p : Fin K.N) (a : μ.M) (h : a ∈ subringInProof_17 μ) : μ.ξ (K.Bᵀ p) a ∈ subringInProof_17 μ := by
  obtain ⟨𝓗, h1, h2, -⟩ := minpolyIdentity D K.toMatrixIsOpenConvexIsConnectedData
  obtain ⟨f, hf, l⟩ := h
  exact ⟨_, (h1 _).1 (h2 (fun v => f (K.pt v)) ((h1 _).2 (MonodromyFramework.ExistsGtDetOneAddMulCommTheory.powGtMem hf fun y hy =>
    congrArg f (K.bij.2 y hy).2.1)) (Pi.single p 1)), l.aevalEqPolynomial p⟩
theorem subringMembership_51 (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (x : MatrixMvPolynomialCondition D.n ℂ) (a : μ.M) (h : a ∈ subringInProof_17 μ) : μ.ξ x a ∈ subringInProof_17 μ := by
  obtain ⟨𝓗, h1, -, h3, -⟩ := minpolyIdentity D K.toMatrixIsOpenConvexIsConnectedData
  have v : ∀ p, μ.v p ∈ subringInProof_17 μ := fun p => ⟨_, (h1 _).1 (h3 p), fun y hy => (μ.hom y hy).2.1 p⟩
  have Z : ∀ i j, ad D.L μ.M (K.B.map elimInProof_8 *ᵥ μ.v) i j ∈ subringInProof_17 μ :=
    sMembership_5 D.L.c (subsemiringDepMemOfEqOfMemMem (A := K.B.map elimInProof_8) (fun k p => subringMembership_40 (K.B k p)) v)
  have two := subringMembership_40 (μ := μ) 2⁻¹
  rw [map_inv₀, map_ofNat] at two
  rw [μ.ch]
  refine sum_mem fun p _ => mul_mem ?_ (subringMembership_68 minpolyIdentity p a h)
  rw [congrFun (μ.nodeInProof x) p]
  exact subsemiringDepMemOfEqOfMemMem (A := K.A.map elimInProof_8) (fun p i => subringMembership_40 (K.A p i)) (subsemiringDepMemOfEqOfMemMem (x := elimInProof_8 ∘ x) (fromBlocksMemTop Z two) fun k => subringMembership_40 (x k)) p
theorem submoduleMemSubring_2 (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) {Z : Fin (K.N + 1) → μ.M} (h : ∀ i, Z i ∈ subringInProof_17 μ) : submoduleInProof_53 Z ∈ subringInProof_17 μ := by
  unfold submoduleInProof_53
  refine (submoduleInProof_12.det (e := 0) fun i j => .subringLinearMap ?_).matrixAckMembership
  refine Fin.cases ?_ (fun p => ?_) j
  exacts [h i, subringMembership_68 minpolyIdentity p _ (h i)]
theorem mulEqOne_69 (c : IntegralLieConnections.LstSubgroupCondition μ K.N) : (of fun b p => c.δ b (μ.v p)) * (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)) = 1 :=
  Matrix.ext fun b j => (c.sp b (c.t j)).symm.trans ((c.dt b j).trans Matrix.one_apply.symm)
theorem castGtEqMatrix (g : T.G) (hF : T.matrixInProof_16 j F) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) :
    secMapMul o (T.ρ g⁻¹ F) y * D.castGt (idealEqFinrank (o.mat g)) y ^ (T.k * j) = secMapMul o F (matrixInProof_4 (o.mat g) *ᵥ y) := by
  obtain ⟨s, hs, e⟩ := (o.sc y hy).2 g
  have e1 := T.algebraicNumbersIdentity g⁻¹ F (g • o.sec y)
  rw [inv_smul_smul] at e1
  rw [pow_mul, ← e, secMapMul, e1, mul_comm]
  exact (hF s _).symm.trans (congrArg (T.ev · F) hs.symm)

variable (prodEqZero : FrameCastCondition μ o m ψ)
include prodEqZero
theorem mvPolynomialEqEval {u : T.F} (hF : T.matrixInProof_16 j F) (hG : T.matrixInProof_16 j G) (e : T.φ u * T.ι G = T.ι F) (h : KInProof μ (secMapMul o F) a)
    (h' : KInProof μ (secMapMul o G) a') : ψ u * a' = a := by
  by_cases z : G = 0
  · have z' : F = 0 := injectiveInProof_4 (by rw [← e, z, map_zero, mul_zero])
    have k : KInProof μ (fun _ => 0) 0 := fun _ hy => subringInProof_10.aevalIff hy
    rw [h.eq k fun y _ => by rw [z', secMapMul, map_zero], h'.eq k fun y _ => by rw [z, secMapMul, map_zero], mul_zero]
  obtain ⟨y, hy, n⟩ := valueNeZero_273 (o := o) hG z
  have fb : ∀ F : T.R, F ∈ T.aevalEqU ⊥ := fun F g k => by rw [Subgroup.mem_bot.1 k, map_one]; rfl
  refine fEqG_4 hy (((valueNeZero_330 μ hG hy n).and self_mem_nhdsWithin).mono fun x ⟨p, q⟩ => ⟨_, ?_, h x q⟩)
  have v := (prodEqZero.val (o.sec x) u (secMapMul o F x / secMapMul o G x)).1 ⟨j, F, fb F, G, fb G, hF, hG, p, e, div_mul_cancel₀ _ p⟩
  rw [(o.sc x q).1] at v
  have := subringInProof_10.mul q v (h' x q)
  rwa [div_mul_cancel₀ _ p] at this
theorem lam (h : K.N = T.n) : ∃ l : μ.M, ∀ (z : Fin (T.n + 1) → T.R) (J : T.R) (t : Fin T.n → T.F) (Z : Fin (K.N + 1) → μ.M) (fromBlocksInProof : μ.M),
    (∀ i, T.matrixInProof_16 1 (z i)) → z 0 ≠ 0 → T.matrixInProof_16 (T.k * (T.n + 1) + 1) J → (∀ b, T.φ (t b) = T.ι (z b.succ) / T.ι (z 0)) →
    T.ι J = T.ι (z 0) ^ (T.k * (T.n + 1)) * T.integralIdentity t → (∀ i, KInProof μ (secMapMul o (z (i.cast (congrArg (· + 1) h)))) (Z i)) →
    KInProof μ (secMapMul o J) fromBlocksInProof → fromBlocksInProof = l * submoduleInProof_53 Z ^ T.k := by
  obtain ⟨a₀, -⟩ := ((fullCondition_2 T).2.2 m K.N).1 h (o.sec D.y₀)
  have c1 := (((fullCondition_2 T).2.2 m _).2 a₀).1
  obtain ⟨c, hc, -⟩ := prodEqZero.co _ a₀
  obtain ⟨ν, hν⟩ := KInProof.ex μ (idealMembershipHMMem o (j := 1) T.hNeInProof_2.2)
  have finsuppStrictBound := (isUnit_det_of_left_inverse (mulEqOne_69 c)).ne_zero
  refine ⟨ν * ψ (T.h * (of fun a j : Fin K.N => T.d (a.cast h) (a₀.t j)).det ^ T.k) /
    (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)).det ^ T.k, fun z J t Z fromBlocksInProof z1Impl z0 submoduleExpIdentity_5 ht hj hZImpl hJImpl => ?_⟩
  have e1 : (of fun a b => T.d a (t b)).det = (of fun a j : Fin K.N => T.d (a.cast h) (a₀.t j)).det *
      (of fun j b : Fin K.N => a₀.d j (t (b.cast h))).det := by
    rw [← det_mul, ← det_submatrix_equiv_self (finCongr h) (of fun a b => T.d a (t b))]
    exact congrArg det (Matrix.ext fun a b => c1 _ _)
  have e2 : (of fun p b : Fin K.N => μ.ξ (K.Bᵀ p) (ψ (t (b.cast h)))).det = (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)).det *
      ψ (of fun j b : Fin K.N => a₀.d j (t (b.cast h))).det := by
    rw [RingHom.map_det, ← det_mul]
    exact congrArg det (Matrix.ext fun p b => (CharZeroSubmoduleCondition.fderivEqZero ψ c1 _ _).trans (sum_congr rfl fun j _ => by rw [(hc j).1]; rfl))
  have logDetEqMax : ∀ b : Fin K.N, Z b.succ = ψ (t (b.cast h)) * Z 0 := fun b => (mvPolynomialEqEval prodEqZero (z1Impl (b.cast h).succ) (z1Impl 0)
    (by rw [ht, div_mul_cancel₀ _ ((map_ne_zero_iff _ injectiveInProof_4).2 z0)]) (hZImpl b.succ) (hZImpl 0)).symm
  have d := diagonalIdentity (z1Impl 0) (T.k * (T.n + 1))
  rw [mul_one] at d
  have e3Impl := mvPolynomialEqEval prodEqZero (u := T.h * (of fun a b => T.d a (t b)).det ^ T.k) submoduleExpIdentity_5 (matrixInProof_483 d (j' := 1) T.hNeInProof_2.2)
    (by rw [hj, subgroupInProof.integralIdentity, map_mul T.ι, map_pow T.ι]; ring) hJImpl ((KInProof.spanEqPow (F := z 0) (hZImpl 0) _).mulEqSubmodule hν)
  have hp : Z 0 ^ (T.k * (T.n + 1)) = (Z 0 ^ (K.N + 1)) ^ T.k := by rw [← h, pow_mul']
  rw [← e3Impl, submoduleInProof_53, elimEqCard (fun p => μ.ξ (K.Bᵀ p)) Z _ logDetEqMax, e1, e2, hp, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ finsuppStrictBound)]
  simp only [map_mul, map_pow, mul_pow]
  ring
omit prodEqZero

theorem toSubmoduleLam (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (el : GaloisActionOnPoints.IsAlgebraicSubDepCondition) (toSubmoduleInProof_2 : SubmonoidConditionCondition) (ln : SubsemiringDepSubmoduleCondition) : SecSubgroupZModCondition := by
  intro T D o C m hm K h
  obtain ⟨μ⟩ := toSubmoduleInProof_2 D K
  obtain ⟨ψ, prodEqZero⟩ := ln T D o C m hm K μ
  obtain ⟨l, hl⟩ := lam prodEqZero h
  obtain ⟨c, mvPolynomialBound_4, r⟩ := valueEqZero_99 fun _ : Unit => l
  have main : ∀ I, ∀ y ∈ D.X, secMapMul o (m.J I) y =
      μ.val c l * AdelicGaloisAction.pderivDivisibility K.toMatrixIsOpenConvexIsConnectedData (fun i => secMapMul o (m.z (I (i.cast (congrArg (· + 1) h))))) y ^ T.k := fun I y hy => by
    choose t ht using fun b : Fin T.n => (T.rangeIff _).2 ⟨1, _, _, m.z1Impl (I b.succ), m.z1Impl (I 0), rfl⟩
    have e := m.jac I t ht
    have submoduleExpIdentity_5 := IntegralExpansions.P.matrixInProof_181 (m := m) I
    by_cases z0 : m.z (I 0) = 0
    · have pairIdentity : secMapMul o (m.z (I ((0 : Fin (K.N + 1)).cast (congrArg (· + 1) h)))) = fun _ => 0 :=
        funext fun _ => (congrArg (T.ev _) z0).trans (map_zero _)
      have j0Impl : m.J I = 0 := injectiveInProof_4 (by
        rw [e, z0, map_zero, zero_pow (Nat.mul_pos T.kpos T.n.succ_pos).ne', zero_mul])
      have finsuppStrictBound : AdelicGaloisAction.pderivDivisibility K.toMatrixIsOpenConvexIsConnectedData (fun i => secMapMul o (m.z (I (i.cast (congrArg (· + 1) h))))) y = 0 :=
        det_eq_zero_of_row_eq_zero 0 fun j => by
          refine Fin.cases (congrFun pairIdentity y) (fun p => ?_) j
          show fderiv ℂ (fun v => secMapMul o (m.z (I ((0 : Fin (K.N + 1)).cast (congrArg (· + 1) h)))) (K.pt v)) _ _ = 0
          rw [pairIdentity]; simp
      rw [j0Impl, finsuppStrictBound, zero_pow T.kpos.ne', mul_zero, secMapMul, map_zero]
    have pts : ∀ g, GaloisActionOnPoints.SubsemiringDepSubringCondition D g → secMapMul o (m.J I) (matrixInProof_4 g *ᵥ c) =
        μ.val c l * AdelicGaloisAction.pderivDivisibility K.toMatrixIsOpenConvexIsConnectedData (fun i => secMapMul o (m.z (I (i.cast (congrArg (· + 1) h))))) (matrixInProof_4 g *ᵥ c) ^ T.k := fun g hg => by
      obtain ⟨g, rfl⟩ := (o.inj.2 g).2 (MBImpl.existsExistsImpMulIdentity hg.1)
      obtain ⟨π, p, -⟩ := (fullCondition_2 T).2.1 g
      have can := o.can.1 g⁻¹
      choose Z hZImpl using fun i : Fin (K.N + 1) => KInProof.ex μ (idealMembershipHMMem o (can.2.1 1 _ (m.z1Impl (I (i.cast (congrArg (· + 1) h))))))
      obtain ⟨fromBlocksInProof, hJImpl⟩ := KInProof.ex μ (idealMembershipHMMem o (can.2.1 _ _ submoduleExpIdentity_5))
      have q := hl (fun i => (T.ρ g⁻¹).toRingEquiv (m.z (I i))) _ (fun b => π (t b)) Z fromBlocksInProof (fun i => can.2.1 1 _ (m.z1Impl _))
        ((map_ne_zero_iff _ (T.ρ g⁻¹).toRingEquiv.injective).2 z0) (can.2.1 _ _ submoduleExpIdentity_5)
        (fun b => (p _).trans (by rw [ht, map_div₀]; exact congrArg₂ _ (isFractionRingRingEquivOfRingEquivEq _ _) (isFractionRingRingEquivOfRingEquivEq _ _)))
        (by rw [can.2.2 t (fun b => π (t b)) fun b => p _, ← isFractionRingRingEquivOfRingEquivEq _ (m.J I), ← isFractionRingRingEquivOfRingEquivEq _ (m.z (I 0)), e, map_mul, map_pow]) hZImpl hJImpl
      have v : secMapMul o (T.ρ g⁻¹ (m.J I)) c = _ :=
        (hJImpl c mvPolynomialBound_4).2.symm.trans ((congrArg (μ.val c) q).trans (subringInProof_10.mul mvPolynomialBound_4 ⟨r (), rfl⟩ ((KInProof.pderivDivisibility hZImpl).pow T.k c mvPolynomialBound_4)).2)
      have w := (HeckeWronskians.P.pderivDivisibilityIdentity K.toMatrixIsOpenConvexIsConnectedData (fun i x hx => eq_div_of_mul_eq (pow_ne_zero _ (HeckeWronskians.P.matrixSubmodule_3 cn hg.1 hx))
        (castGtEqMatrix (o := o) g (m.z1Impl (I (i.cast (congrArg (· + 1) h)))) hx)) mvPolynomialBound_4).trans
        (HeckeWronskians.P.pderivDivisibilityIdentity_2 K.toMatrixIsOpenConvexIsConnectedData hc ce cn (k := T.k * 1) hg.1 mvPolynomialBound_4 fun i => (idealMembershipHMMem o (m.z1Impl (I (i.cast (congrArg (· + 1) h))))).1)
      have w' := (eq_div_iff (pow_ne_zero _ (HeckeWronskians.P.matrixSubmodule_3 cn hg.1 mvPolynomialBound_4))).1 w
      have ex : T.k * (T.k * (T.n + 1) + 1) = ((K.N + 1) * (T.k * 1) + 1) * T.k := by rw [h]; ring
      rw [← castGtEqMatrix g submoduleExpIdentity_5 mvPolynomialBound_4, v, ex, pow_mul, mul_assoc, ← mul_pow]
      exact congrArg (fun s => μ.val c l * s ^ T.k) w'
    obtain ⟨Y, hY, -, eyImpl⟩ := (hc D.n D.L c (MonodromyFramework.AlgImpl.yMemPts_2 mvPolynomialBound_4)).2.2.2.2.2.1 y ((ce D c mvPolynomialBound_4).1.ge hy)
    have cl := mem_closure_image (f := fun g : FlipCondition D.n ℝ => g *ᵥ c) (continuous_id.matrix_mulVec continuous_const).continuousAt
      ((el D).2.2.2.1 c mvPolynomialBound_4 Y ((ce D c mvPolynomialBound_4).2.1.le hY))
    rw [← eyImpl] at cl
    choose Z hZImpl using fun i : Fin (K.N + 1) => KInProof.ex μ (idealMembershipHMMem o (m.z1Impl (I (i.cast (congrArg (· + 1) h)))))
    obtain ⟨W, w1Impl, w2Impl⟩ := submoduleMemSubring_2 minpolyIdentity fun i => ⟨_, idealMembershipHMMem o (m.z1Impl _), hZImpl i⟩
    have hG := (subalgebraInProof_6 D).sub_mem (idealMembershipHMMem o submoduleExpIdentity_5) ((subalgebraInProof_6 D).mul_mem ((subalgebraInProof_6 D).algebraMap_mem (μ.val c l)) ((subalgebraInProof_6 D).pow_mem
      (MonodromyFramework.ExistsGtDetOneAddMulCommTheory.powGtMem w1Impl fun y hy => (KInProof.pderivDivisibility hZImpl y hy).2.symm.trans (w2Impl y hy).2) T.k))
    refine sub_eq_zero.1 (isClosed_singleton.closure_subset_iff.2 ?_
      (((AutomorphicForms.P.continuousOnGtFderiv K.toMatrixIsOpenConvexIsConnectedData hG.1 y hy).mono ?_).mem_closure_image cl))
    · rintro _ ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
      exact sub_eq_zero.2 (pts g hg)
    · rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact hg.1.2.2.2 c mvPolynomialBound_4
  refine ⟨μ.val c l, fun z => ?_, main⟩
  obtain ⟨I, p, -⟩ := m.imm (o.sec c)
  exact p (by rw [map_mul, show T.ev (o.sec c) (m.J I) = 0 from (main I c mvPolynomialBound_4).trans (by rw [z, zero_mul]), mul_zero])
end PureShimuraBounds.C.KposIsUnitDetOfLeftInverseTheory
