import P.PureShimuraVarieties.ProjectiveEmbeddings.ProofCondition
import P.PureShimuraVarieties.ProjectiveEmbeddings.CenterInvariant

set_option autoImplicit false
noncomputable section
namespace PureShimura.ProjectiveEmbedding.CommuteDiagonalDiagonalMapTheory
open Set PureShimura.mvPolynomialInProof_2 PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition
open PureShimura.AutomorphicForms (Bd)

variable {D : Dt} {Γ : Subgroup (memPts D.n)} {k l : ℕ} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ}
variable (Γ k f) in
def MatrixPderivGtNotAndCases : Prop := f ∈ minpolyIdentity D ∧ matrixInProof_18 D Γ k f ∧ Bd D k f
theorem MatrixPderivGtNotAndCases.mul (a : MatrixPderivGtNotAndCases Γ k f) (b : MatrixPderivGtNotAndCases Γ l g) : MatrixPderivGtNotAndCases Γ (k + l) (f * g) := by
  obtain ⟨C, c⟩ := valuationLePow_6.1 a.2.2
  obtain ⟨C', c'⟩ := valuationLePow_6.1 b.2.2
  refine ⟨mul_mem a.1 b.1, fun γ u y v => ?_, valuationLePow_6.2 ⟨C * C', fun y v => ?_⟩⟩
  · rw [Pi.mul_apply, a.2.1 γ u y v, b.2.1 γ u y v, Pi.mul_apply, pow_add, mul_mul_mul_comm]
  rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (c y v) (c' y v) (by positivity) (le_trans (by positivity) (c y v))
theorem MatrixPderivGtNotAndCases.pow (a : MatrixPderivGtNotAndCases Γ k f) (n : ℕ) : MatrixPderivGtNotAndCases Γ (k * n) (f ^ n) := by
  induction n with
  | zero => exact ⟨pow_mem a.1 0, fun _ _ _ _ => by simp, 1, fun _ _ => by simp⟩
  | succ n ih => rw [pow_succ]; exact ih.mul a
variable (Γ) in
structure FamImpl where
  k : ℕ
  ι : Type
  [fin : Finite ι]
  u : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ
  pos : 0 < k
  arrGt : ∀ i, MatrixPderivGtNotAndCases Γ k (u i)
attribute [instance] FamImpl.fin
def FamImpl.FamMaxIdentityCondition (F : FamImpl Γ) : Prop := ∀ y ∈ D.X, ∃ i, F.u i y ≠ 0
theorem vEqAlgebraicIndependent (v : padicAlgCl) (s : OneCardCondition_2) (ar : DimCondition D.L D.y₀ Γ) : ∃ F : FamImpl Γ, F.FamMaxIdentityCondition := by
  have h := maxIdentity v ar
  obtain ⟨_, ⟨F, rfl⟩, m⟩ := h.n.wf (range fun F : FamImpl Γ => {x ∈ D.X | ∀ f ∈ range F.u, f x = 0})
    ⟨_, ⟨1, Empty, Empty.elim, one_pos, fun i => i.elim⟩, rfl⟩ (by
      rintro _ ⟨F, rfl⟩
      exact ⟨_, range_subset_iff.2 fun i => ⟨F.k, (F.arrGt i).1.1, (F.arrGt i).2⟩, rfl⟩)
  refine ⟨F, fun x u => by_contra fun n => ?_⟩
  obtain ⟨a, b⟩ := s D Γ h.g1
  obtain ⟨Q, -, e, e0, b⟩ := b x u
  obtain ⟨b1Impl, b2Impl⟩ := b _ (minpolyIdentityMembership 1)
  obtain ⟨j, j0Impl, c1, c2⟩ := ((Filter.eventually_gt_atTop 0).and ((b2Impl one_ne_zero).and
    ((Filter.tendsto_id.const_mul_atTop' e0).eventually (a _ b1Impl)))).exists
  have w := mul_pos e0 j0Impl
  refine pow_ne_zero F.k c1 ((m ⟨⟨F.k * (e * j), Option F.ι, fun o => o.elim (_ ^ F.k) fun i => F.u i ^ (e * j), mul_pos F.pos w, fun o => ?_⟩, rfl⟩
    (fun y t => ⟨t.1, forall_mem_range.2 fun i => pow_eq_zero_iff w.ne' |>.1 (t.2 _ ⟨some i, rfl⟩)⟩)
    ⟨u, forall_mem_range.2 fun i => by_contra fun z => n ⟨i, z⟩⟩).2 _ ⟨none, rfl⟩)
  cases o
  exacts [mul_comm F.k _ ▸ MatrixPderivGtNotAndCases.pow ⟨c2.1, c2.2.1, c2.2.2.1⟩ _, (F.arrGt _).pow _]

theorem isTranscendenceBasisEqTrdeg : ProofCondition_5 := fun v s D Γ ar => by
  obtain ⟨E, e, h⟩ := pderivEqTotalDegree D D
  obtain ⟨Δ, g, hAnalyticAtPiIffIdentity⟩ := existsThreePosProd h v ar ar
  have b := maxIdentity v hAnalyticAtPiIffIdentity
  have g1 := (maxIdentity v ar).g1
  let Z : FamImpl Γ → Set (MatrixMvPolynomialCondition E.n ℝ) := fun F => {z | ∃ x ∈ D.X, ∃ y ∈ D.X, z = elimBound_2 e x y ∧ ∀ i j, F.u i x * F.u j y = F.u j x * F.u i y}
  have mZ : ∀ F x y, elimBound_2 e x y ∈ Z F → ∀ i j, F.u i x * F.u j y = F.u j x * F.u i y := fun F x y ⟨x', _, y', _, q, r⟩ => by
    obtain ⟨rfl, rfl⟩ := (degreeIff (Z := {x'}) (V := {y'})).1 ⟨x', rfl, y', rfl, q⟩
    exact r
  obtain ⟨_, ⟨F, ne, rfl⟩, m⟩ := b.n.wf (Z '' {F | F.FamMaxIdentityCondition}) (Nonempty.image Z (vEqAlgebraicIndependent v s ar)) (by
    rintro _ ⟨F, -, rfl⟩
    refine (b.cl _).2 ⟨SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.closedIffMvPolynomial.2 ⟨fun _ ⟨x, s, y, t, k, _⟩ => k ▸ (elimBoundIff h x y).2 ⟨s, t⟩, fun p t n => ?_⟩,
      inrBoundIdentity.2 fun γ m _ ⟨x, s, y, t, k, r⟩ => ?_⟩
    · obtain ⟨x, y, rfl⟩ := uEqElimBound e p
      obtain ⟨i, j, n⟩ : ∃ i j, F.u i x * F.u j y ≠ F.u j x * F.u i y := by
        by_contra! z
        exact n ⟨x, ((elimBoundIff h x y).1 t).1, y, ((elimBoundIff h x y).1 t).2, rfl, z⟩
      refine ⟨_, (minpolyIdentity E).sub_mem ((minpolyIdentity E).mul_mem (inlMembership h v.ch (F.arrGt i).1) (inrMembership h v.ch (F.arrGt j).1))
        ((minpolyIdentity E).mul_mem (inlMembership h v.ch (F.arrGt j).1) (inrMembership h v.ch (F.arrGt i).1)), ?_, fun _ ⟨x, _, y, _, k, r⟩ => ?_⟩
      · simpa only [Pi.sub_apply, Pi.mul_apply, elimBoundEqX, elimBoundIdentity, sub_ne_zero] using n
      · simp only [k, Pi.sub_apply, Pi.mul_apply, elimBoundEqX, elimBoundIdentity, r i j, sub_self]
    obtain ⟨α, i, β, j, rfl⟩ := (g γ).1 m
    refine ⟨_, arithmeticActionMembership v.lv (g1 i) s, _, arithmeticActionMembership v.lv (g1 j) t, k ▸ arithmeticActionEqElimBound _ _ _ _, fun p q => ?_⟩
    rw [(F.arrGt p).2.1 α i x s, (F.arrGt q).2.1 α i x s, (F.arrGt p).2.1 β j y t, (F.arrGt q).2.1 β j y t, mul_mul_mul_comm, r, mul_mul_mul_comm])
  obtain ⟨r, ⟨q⟩⟩ := Finite.exists_equiv_fin F.ι
  refine ⟨r, F.k, fun y i => F.u (q.symm i) y, ⟨fun i => ⟨(F.arrGt _).1, (F.arrGt _).2.1⟩, fun y u z => (ne y u).elim fun i n => n (by
    simpa using congrFun z (q i)), fun x s y t ⟨c, _, p⟩ => by_contra fun n => ?_⟩, fun i => (F.arrGt _).2.2⟩
  obtain ⟨f, pairIdentity, f1, f2⟩ := (v.psImpl D Γ g1).2.2 y t {x} (singleton_subset_iff.2 s) (finite_singleton x) n
  obtain ⟨l, f3Impl⟩ := id pairIdentity
  let G : FamImpl Γ := ⟨F.k * l + F.k, Option F.ι × F.ι, fun o => (o.1.elim (f ^ F.k) fun i => F.u i ^ l) * F.u o.2, Nat.add_pos_right _ F.pos,
    fun ⟨o, j⟩ => MatrixPderivGtNotAndCases.mul (by
      cases o
      exacts [mul_comm F.k l ▸ MatrixPderivGtNotAndCases.pow ⟨(v.psImpl D Γ g1).1 pairIdentity, f3Impl.2⟩ _, (F.arrGt _).pow _]) (F.arrGt j)⟩
  have nz : ∀ {i y}, F.u i y ≠ 0 → F.u i y ^ l * F.u i y ≠ 0 := fun z => mul_ne_zero (pow_ne_zero _ z) z
  have key := mZ G x y (m ⟨G, fun y u => (ne y u).elim fun i z => ⟨(some i, i), nz z⟩, rfl⟩ (fun _ ⟨x, s, y, t, k, w⟩ => ⟨x, s, y, t, k, fun i j => by
    obtain ⟨a, a0⟩ := ne x s
    obtain ⟨b, b0Impl⟩ := ne y t
    have w1Impl : F.u a x ^ l * F.u a x * (F.u b y ^ l * F.u b y) = _ * (F.u a y ^ l * F.u a y) := w (some a, a) (some b, b)
    have w2Impl : F.u a x ^ l * F.u i x * (F.u a y ^ l * F.u j y) = F.u a x ^ l * F.u j x * (F.u a y ^ l * F.u i y) := w (some a, i) (some a, j)
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero l a0) (left_ne_zero_of_mul (right_ne_zero_of_mul (w1Impl ▸ mul_ne_zero (nz a0) (nz b0Impl))))) ?_
    rw [mul_mul_mul_comm, w2Impl, mul_mul_mul_comm]⟩) ⟨x, s, y, t, rfl, fun i j => by
    have p : ∀ i, F.u i y = c * F.u i x := fun i => by simpa using congrFun p (q i)
    rw [p i, p j]; ring⟩)
  obtain ⟨a, a0⟩ := ne x s
  obtain ⟨j, j0Impl⟩ := ne y t
  have w : F.u a x ^ l * F.u a x * (f y ^ F.k * F.u j y) = f x ^ F.k * F.u j x * _ := key (some a, a) (none, j)
  rw [f2 x rfl, zero_pow F.pos.ne', zero_mul, zero_mul] at w
  exact mul_ne_zero (nz a0) (mul_ne_zero (pow_ne_zero _ f1) j0Impl) w

end PureShimura.ProjectiveEmbedding.CommuteDiagonalDiagonalMapTheory
