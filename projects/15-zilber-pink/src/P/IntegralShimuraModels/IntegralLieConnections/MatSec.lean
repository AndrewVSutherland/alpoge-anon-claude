import Mathlib
import P.IntegralShimuraModels.IntegralLieConnections.RowMat
import P.IntegralShimuraModels.IntegralLieConnections.DotMatrixMul
import P.PureShimuraBounds.SpreadingOutSubrings.AlgebraicNumbers
import P.IntegralShimuraModels.IntegralLieConnections.ExistsVecMulEqZeroIffBij
import P.IntegralShimuraModels.IntegralLieConnections.ComapIffValuation

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralLieConnections
open Matrix Filter Topology
open GradedRingModels (subgroupInProof SubgroupMatRangeMatData Is AlgebraicNumbersImpl)

theorem subMembershipIdentity_36 {T : subgroupInProof} {D : Dt} {o : SubgroupMatRangeMatData T D} {C : D.BaseBaseIsAlgebraicYData} {m : T.AlgebraicNumbersMatrixIntermediate} (h : Is o 1 C 3 m) :
    ∀ γ ∈ m.Γ, ∃ β ∈ D.subMembership 3, o.mat γ = algebraMapIffMul β := by
  intro γ hγ
  obtain ⟨β, hβ, e⟩ := (h.subMembership γ).1 hγ
  exact ⟨β, hβ, by rw [one_mul, mul_one] at e; rw [e]; rfl⟩

section
variable {D : Dt} {K : GaloisActionOnPoints.HasDerivAtCondition D} (μ : IdealMembershipIsOpenIsCompactData K)
def AddMemMapAddCondition (y : MatrixMvPolynomialCondition D.n ℝ) (a : μ.M) (z : ℂ) : Prop := a ∈ μ.O y ∧ μ.val y a = z
variable {μ} {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) {a a' : μ.M} {z z' : ℂ}
include hy
theorem AddMemMapAddCondition.add (h : AddMemMapAddCondition μ y a z) (h' : AddMemMapAddCondition μ y a' z') : AddMemMapAddCondition μ y (a + a') (z + z') :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨add_mem h.1 h'.1, (e (⟨a, h.1⟩ + ⟨a', h'.1⟩)).symm.trans (by rw [map_add, e, e, h.2, h'.2])⟩
theorem AddMemMapAddCondition.mul (h : AddMemMapAddCondition μ y a z) (h' : AddMemMapAddCondition μ y a' z') : AddMemMapAddCondition μ y (a * a') (z * z') :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨mul_mem h.1 h'.1, (e (⟨a, h.1⟩ * ⟨a', h'.1⟩)).symm.trans (by rw [map_mul, e, e, h.2, h'.2])⟩
theorem AddMemMapAddCondition.const (z : ℂ) : AddMemMapAddCondition μ y (algebraMap ℂ μ.M z) z :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨algebraMap_mem _ z, (e (algebraMap ℂ _ z)).symm.trans (ε.commutes z)⟩
theorem AddMemMapAddCondition.aevalIff : AddMemMapAddCondition μ y 0 0 := map_zero (algebraMap ℂ μ.M) ▸ AddMemMapAddCondition.const hy 0
theorem AddMemMapAddCondition.ackMembership : AddMemMapAddCondition μ y 1 1 := map_one (algebraMap ℂ μ.M) ▸ AddMemMapAddCondition.const hy 1
theorem AddMemMapAddCondition.smul (s : ℂ) (h : AddMemMapAddCondition μ y a z) : AddMemMapAddCondition μ y (s • a) (s * z) :=
  Algebra.smul_def s a ▸ (AddMemMapAddCondition.const hy s).mul hy h
theorem AddMemMapAddCondition.existsCharZeroIsAlgClosed (h : AddMemMapAddCondition μ y a z) : AddMemMapAddCondition μ y (-a) (-z) := by simpa using h.smul hy (-1)
theorem AddMemMapAddCondition.evalIffFilter (h : AddMemMapAddCondition μ y a z) (hz : z ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact hz (h.2.symm.trans (AddMemMapAddCondition.aevalIff hy).2)
theorem AddMemMapAddCondition.fderivIdentity (h : AddMemMapAddCondition μ y a z) (hz : z ≠ 0) : AddMemMapAddCondition μ y a⁻¹ z⁻¹ := by
  have m : a⁻¹ ∈ μ.O y := ((μ.hom y hy).2.2.2 a h.1).1 (h.2.symm ▸ hz)
  have p := h.mul hy (⟨m, rfl⟩ : AddMemMapAddCondition μ y a⁻¹ (μ.val y a⁻¹))
  rw [mul_inv_cancel₀ (h.evalIffFilter hy hz)] at p
  refine ⟨m, ?_⟩
  have q : z * μ.val y a⁻¹ = 1 := p.2.symm.trans (AddMemMapAddCondition.ackMembership hy).2
  exact eq_inv_of_mul_eq_one_right q
theorem AddMemMapAddCondition.mprInProof {ι : Type} {a : ι → μ.M} {z : ι → ℂ} (h : ∀ i, AddMemMapAddCondition μ y (a i) (z i)) (s : Finset ι) :
    AddMemMapAddCondition μ y (∑ i ∈ s, a i) (∑ i ∈ s, z i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using AddMemMapAddCondition.aevalIff hy
  | cons i s m ih => rw [Finset.sum_cons, Finset.sum_cons]; exact (h i).add hy ih
theorem aIdentity_164 (h : ∀ᶠ x in 𝓝[D.X] y, ∃ z, AddMemMapAddCondition μ x a z ∧ AddMemMapAddCondition μ x a' z) : a = a' := by
  have e : ∀ᶠ x in 𝓝[D.X] y, AddMemMapAddCondition μ x (a + -a') 0 := (h.and self_mem_nhdsWithin).mono fun x ⟨⟨z, p, q⟩, m⟩ =>
    add_neg_cancel z ▸ p.add m (q.existsCharZeroIsAlgClosed m)
  exact add_neg_eq_zero.1 (((μ.hom y hy).2.2.2 _ (e.self_of_nhdsWithin hy).1).2.2.2.2.1 (e.mono fun x p => p.2))
end

section
variable {T : subgroupInProof} {D : Dt} (o : SubgroupMatRangeMatData T D)
def secMapMul (F : T.R) : MatrixMvPolynomialCondition D.n ℝ → ℂ := fun y => T.ev (o.sec y) F
theorem mulIdentity_373 (F G : T.R) (y : MatrixMvPolynomialCondition D.n ℝ) : secMapMul o (F * G) y = secMapMul o F y * secMapMul o G y := map_mul _ _ _
theorem addIdentity_836 (F G : T.R) (y : MatrixMvPolynomialCondition D.n ℝ) : secMapMul o (F + G) y = secMapMul o F y + secMapMul o G y := map_add _ _ _
theorem oneIdentity_356 (y : MatrixMvPolynomialCondition D.n ℝ) : secMapMul o 1 y = 1 := map_one _
theorem idealMembershipHMMem {j : ℕ} {F : T.R} (hF : T.matrixInProof_16 j F) : secMapMul o F ∈ D.castGtDet := by
  obtain ⟨A, hA, hf⟩ := T.idealMembership_2 F
  obtain ⟨M, hM, hM'⟩ := (o.op A).1 hA
  exact ((o.isHomogeneousIdentity M j (secMapMul o F) hM).2 ⟨1, fun _ => 1, fun _ => F,
    fun _ => ⟨hF, fun a γ hγ e => hf a (hM' a γ hγ e)⟩, fun y _ => by simp [secMapMul]⟩).1
theorem memRangeSelfSecMem (x : T.X) : o.pr x ∈ D.X := by rw [← o.im.1]; exact Set.mem_range_self x
theorem secIdentity_6 (x : T.X) : ∃ s : ℂˣ, o.sec (o.pr x) = s • x :=
  (o.im.2 x (o.sec (o.pr x))).1 (o.sc _ (memRangeSelfSecMem o x)).1.symm
theorem matrixEqPow_21 (x : T.X) : ∃ s : ℂˣ, ∀ {j'} {F' : T.R}, T.matrixInProof_16 j' F' →
    secMapMul o F' (o.pr x) = s.1 ^ j' * T.ev x F' := by
  obtain ⟨s, e⟩ := secIdentity_6 o x
  exact ⟨s, fun {j'} {F'} h => by rw [secMapMul, e]; exact h s x⟩
theorem matrixInProof_833 : T.matrixInProof_16 0 (1 : T.R) := fun s x => by simp
theorem matrixInProof_537 (j : ℕ) : T.matrixInProof_16 j (0 : T.R) := fun s x => by simp
theorem matrixInProof_483 {j j' : ℕ} {F G : T.R} (hF : T.matrixInProof_16 j F) (hG : T.matrixInProof_16 j' G) : T.matrixInProof_16 (j + j') (F * G) := fun s x => by
  have a := hF s x
  have b := hG s x
  simp only at a b ⊢
  rw [map_mul, map_mul, a, b, pow_add]; ring
theorem matrixInProof_843 {j : ℕ} {F G : T.R} (hF : T.matrixInProof_16 j F) (hG : T.matrixInProof_16 j G) : T.matrixInProof_16 j (F + G) := fun s x => by
  have a := hF s x
  have b := hG s x
  simp only at a b ⊢
  rw [map_add, map_add, a, b]; ring
theorem valueNeZero_372 {F : T.R} (h : F ≠ 0) : ∃ x, T.ev x F ≠ 0 := by
  by_contra hc
  push Not at hc
  have li := T.ind {F} ((linearIndepOn_singleton_iff AlgebraicNumbersImpl).2 h)
  exact (linearIndepOn_singleton_iff ℂ).1 li (funext hc)
end

section
variable {T : subgroupInProof} {D : Dt} (o : SubgroupMatRangeMatData T D) {K : GaloisActionOnPoints.HasDerivAtCondition D} (μ : IdealMembershipIsOpenIsCompactData K)
def MatrixCondition_65 (f g : T.R) (b : μ.M) : Prop := ∀ y ∈ D.X, secMapMul o g y ≠ 0 → AddMemMapAddCondition μ y b (secMapMul o f y / secMapMul o g y)
variable {o μ}
theorem valueNeZero_330 (μ : IdealMembershipIsOpenIsCompactData K) {j : ℕ} {G : T.R} (hG : T.matrixInProof_16 j G) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (h : secMapMul o G y ≠ 0) :
    ∀ᶠ x in 𝓝[D.X] y, secMapMul o G x ≠ 0 := by
  obtain ⟨c, hc⟩ := μ.isHomogeneousEqEval _ (idealMembershipHMMem o hG) _ (idealMembershipHMMem o matrixInProof_833)
  have ev : ∀ x ∈ D.X, AddMemMapAddCondition μ x c (secMapMul o G x) := fun x hx => by
    have := hc x hx (by rw [oneIdentity_356]; exact one_ne_zero)
    exact ⟨this.1, by simpa [oneIdentity_356] using this.2⟩
  have m := (ev y hy).fderivIdentity hy h
  filter_upwards [((μ.hom y hy).2.2.2 _ m.1).2.2.1, self_mem_nhdsWithin] with x hx hX
  intro z
  have p := (ev x hX).mul hX (⟨hx, rfl⟩ : AddMemMapAddCondition μ x c⁻¹ (μ.val x c⁻¹))
  rw [z, zero_mul, mul_inv_cancel₀ ((ev y hy).evalIffFilter hy h)] at p
  exact one_ne_zero (p.2.symm.trans (AddMemMapAddCondition.ackMembership hX).2).symm
theorem valueNeZero_273 {j : ℕ} {G : T.R} (hG : T.matrixInProof_16 j G) (h : G ≠ 0) : ∃ y ∈ D.X, secMapMul o G y ≠ 0 := by
  obtain ⟨x, hx⟩ := valueNeZero_372 h
  obtain ⟨s, hs⟩ := matrixEqPow_21 o x
  exact ⟨o.pr x, memRangeSelfSecMem o x, by rw [hs hG]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) hx⟩
theorem bIdentity_53 {j j' : ℕ} {f g f' g' : T.R} (hg : T.matrixInProof_16 j g) (hg' : T.matrixInProof_16 j' g') (g0Impl : g * g' ≠ 0)
    (e : f * g' = f' * g) {b b' : μ.M} (hb : MatrixCondition_65 o μ f g b) (hb' : MatrixCondition_65 o μ f' g' b') : b = b' := by
  obtain ⟨y, hy, hNeInProof⟩ := valueNeZero_273 (matrixInProof_483 hg hg') g0Impl
  refine aIdentity_164 hy ?_
  filter_upwards [valueNeZero_330 μ (matrixInProof_483 hg hg') hy hNeInProof, self_mem_nhdsWithin] with x hx hX
  rw [mulIdentity_373] at hx
  have h1 := left_ne_zero_of_mul hx
  have h2 := right_ne_zero_of_mul hx
  refine ⟨_, hb x hX h1, ?_⟩
  have := hb' x hX h2
  have v : secMapMul o f' x / secMapMul o g' x = secMapMul o f x / secMapMul o g x := by
    rw [div_eq_div_iff h2 h1, ← mulIdentity_373, ← mulIdentity_373, e]
  rwa [v] at this
theorem existsMatrixCondition_3 {j j' : ℕ} {f g : T.R} (hf : T.matrixInProof_16 j f) (hg : T.matrixInProof_16 j' g) : ∃ b, MatrixCondition_65 o μ f g b := by
  obtain ⟨b, hb⟩ := μ.isHomogeneousEqEval _ (idealMembershipHMMem o hf) _ (idealMembershipHMMem o hg)
  exact ⟨b, fun y hy h => ⟨(hb y hy h).1, eq_div_of_mul_eq h (hb y hy h).2⟩⟩
end

section
variable {T : subgroupInProof} {D : Dt} (o : SubgroupMatRangeMatData T D) {K : GaloisActionOnPoints.HasDerivAtCondition D} (μ : IdealMembershipIsOpenIsCompactData K)
def MatrixMapNeZeroIffCondition (a : T.F) (j : ℕ) (f g : T.R) : Prop := T.matrixInProof_16 j f ∧ T.matrixInProof_16 j g ∧ g ≠ 0 ∧ T.φ a = T.ι f / T.ι g
theorem valueNeZero_461 {g : T.R} (h : g ≠ 0) : T.ι g ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 h
theorem existsRangeIffRingHom (a : T.F) : ∃ j f g, MatrixMapNeZeroIffCondition a j f g := by
  obtain ⟨j, f, g, hf, hg, e⟩ := (T.rangeIff _).1 (RingHom.mem_range_self _ a)
  by_cases g0Impl : g = 0
  · refine ⟨0, 0, 1, matrixInProof_537 0, matrixInProof_833, one_ne_zero, ?_⟩
    rw [e, g0Impl]; simp
  · exact ⟨j, f, g, hf, hg, g0Impl, e⟩
theorem mulIdentity_983 {a : T.F} {j j' : ℕ} {f g f' g' : T.R} (r : MatrixMapNeZeroIffCondition a j f g) (r' : MatrixMapNeZeroIffCondition a j' f' g') :
    f * g' = f' * g := by
  have := r.2.2.2.symm.trans r'.2.2.2
  rw [div_eq_div_iff (valueNeZero_461 r.2.2.1) (valueNeZero_461 r'.2.2.1), ← map_mul, ← map_mul] at this
  exact IsFractionRing.injective T.R T.Ω this
theorem matrixOneNeZero : MatrixMapNeZeroIffCondition (1 : T.F) 0 1 1 := ⟨matrixInProof_833, matrixInProof_833, one_ne_zero, by simp⟩
theorem matrixOneNeZero_2 : MatrixMapNeZeroIffCondition (0 : T.F) 0 0 1 := ⟨matrixInProof_537 0, matrixInProof_833, one_ne_zero, by simp⟩
theorem matrixMulNeZero {a a' : T.F} {j j' : ℕ} {f g f' g' : T.R} (r : MatrixMapNeZeroIffCondition a j f g) (r' : MatrixMapNeZeroIffCondition a' j' f' g') :
    MatrixMapNeZeroIffCondition (a * a') (j + j') (f * f') (g * g') :=
  ⟨matrixInProof_483 r.1 r'.1, matrixInProof_483 r.2.1 r'.2.1, mul_ne_zero r.2.2.1 r'.2.2.1, by
    rw [map_mul, r.2.2.2, r'.2.2.2, map_mul, map_mul, div_mul_div_comm]⟩
theorem matrixAddComm {a a' : T.F} {j j' : ℕ} {f g f' g' : T.R} (r : MatrixMapNeZeroIffCondition a j f g) (r' : MatrixMapNeZeroIffCondition a' j' f' g') :
    MatrixMapNeZeroIffCondition (a + a') (j + j') (f * g' + f' * g) (g * g') :=
  ⟨matrixInProof_843 (matrixInProof_483 r.1 r'.2.1) (add_comm j' j ▸ matrixInProof_483 r'.1 r.2.1), matrixInProof_483 r.2.1 r'.2.1,
    mul_ne_zero r.2.2.1 r'.2.2.1, by
    rw [map_add, r.2.2.2, r'.2.2.2, div_add_div _ _ (valueNeZero_461 r.2.2.1) (valueNeZero_461 r'.2.2.1), map_add, map_mul, map_mul,
      map_mul]; ring⟩
variable {o μ}
theorem matrixCondition_88 {f g f' g' : T.R} {b b' : μ.M} (hb : MatrixCondition_65 o μ f g b) (hb' : MatrixCondition_65 o μ f' g' b') :
    MatrixCondition_65 o μ (f * f') (g * g') (b * b') := fun y hy h => by
  rw [mulIdentity_373] at h
  have := (hb y hy (left_ne_zero_of_mul h)).mul hy (hb' y hy (right_ne_zero_of_mul h))
  rwa [div_mul_div_comm, ← mulIdentity_373, ← mulIdentity_373] at this
theorem matrixCondition_74 {f g f' g' : T.R} {b b' : μ.M} (hb : MatrixCondition_65 o μ f g b) (hb' : MatrixCondition_65 o μ f' g' b') :
    MatrixCondition_65 o μ (f * g' + f' * g) (g * g') (b + b') := fun y hy h => by
  rw [mulIdentity_373] at h
  have h1 := left_ne_zero_of_mul h
  have h2 := right_ne_zero_of_mul h
  have := (hb y hy h1).add hy (hb' y hy h2)
  rw [div_add_div _ _ h1 h2] at this
  rw [addIdentity_836, mulIdentity_373, mulIdentity_373, mulIdentity_373]
  convert this using 2 <;> ring
theorem matrixCondition_84 : MatrixCondition_65 o μ 1 1 1 := fun y hy _ => by rw [oneIdentity_356, div_one]; exact AddMemMapAddCondition.ackMembership hy
theorem matrixCondition_65 : MatrixCondition_65 o μ 0 1 0 := fun y hy _ => by
  rw [oneIdentity_356, div_one, show secMapMul o 0 y = 0 from map_zero _]; exact AddMemMapAddCondition.aevalIff hy
variable (o μ)
theorem existsMatrixCondition_4 (a : T.F) : ∃ b : μ.M, ∀ j f g, MatrixMapNeZeroIffCondition a j f g → MatrixCondition_65 o μ f g b := by
  obtain ⟨j, f, g, r⟩ := existsRangeIffRingHom a
  obtain ⟨b, hb⟩ := existsMatrixCondition_3 (o := o) (μ := μ) r.1 r.2.1
  refine ⟨b, fun j' f' g' r' => ?_⟩
  obtain ⟨b', hb'⟩ := existsMatrixCondition_3 (o := o) (μ := μ) r'.1 r'.2.1
  rwa [bIdentity_53 r.2.1 r'.2.1 (mul_ne_zero r.2.2.1 r'.2.2.1) (mulIdentity_983 r r') hb hb']
def matrixConditionToFun (a : T.F) : μ.M := (existsMatrixCondition_4 o μ a).choose
theorem matrixCondition_67 (a : T.F) {j : ℕ} {f g : T.R} (r : MatrixMapNeZeroIffCondition a j f g) : MatrixCondition_65 o μ f g (matrixConditionToFun o μ a) :=
  (existsMatrixCondition_4 o μ a).choose_spec j f g r
def toFunMapOne_18 : T.F →+* μ.M where
  toFun := matrixConditionToFun o μ
  map_one' := bIdentity_53 matrixInProof_833 matrixInProof_833 (by simp) rfl (matrixCondition_67 o μ 1 matrixOneNeZero) matrixCondition_84
  map_zero' := bIdentity_53 matrixInProof_833 matrixInProof_833 (by simp) rfl (matrixCondition_67 o μ 0 matrixOneNeZero_2) matrixCondition_65
  map_mul' a a' := by
    obtain ⟨j, f, g, r⟩ := existsRangeIffRingHom a
    obtain ⟨j', f', g', r'⟩ := existsRangeIffRingHom a'
    have r2 := matrixMulNeZero r r'
    exact bIdentity_53 r2.2.1 r2.2.1 (mul_ne_zero r2.2.2.1 r2.2.2.1) rfl (matrixCondition_67 o μ _ r2)
      (matrixCondition_88 (matrixCondition_67 o μ a r) (matrixCondition_67 o μ a' r'))
  map_add' a a' := by
    obtain ⟨j, f, g, r⟩ := existsRangeIffRingHom a
    obtain ⟨j', f', g', r'⟩ := existsRangeIffRingHom a'
    have r2 := matrixAddComm r r'
    exact bIdentity_53 r2.2.1 r2.2.1 (mul_ne_zero r2.2.2.1 r2.2.2.1) rfl (matrixCondition_67 o μ _ r2)
      (matrixCondition_74 (matrixCondition_67 o μ a r) (matrixCondition_67 o μ a' r'))
theorem matrixCondition_85 (a : T.F) {j : ℕ} {f g : T.R} (r : MatrixMapNeZeroIffCondition a j f g) : MatrixCondition_65 o μ f g (toFunMapOne_18 o μ a) :=
  matrixCondition_67 o μ a r
theorem mapZeroEqDivOfMulEq {x : T.X} {a : T.F} {z : ℂ} (h : Val ⊥ x a z) : AddMemMapAddCondition μ (o.pr x) (toFunMapOne_18 o μ a) z := by
  obtain ⟨j, f, -, g, -, hf, hg, hx, e1, e2⟩ := h
  have g0Impl : g ≠ 0 := fun h => hx (by rw [h, map_zero])
  have r : MatrixMapNeZeroIffCondition a j f g := ⟨hf, hg, g0Impl, eq_div_of_mul_eq (valueNeZero_461 g0Impl) e1⟩
  obtain ⟨s, hs⟩ := matrixEqPow_21 o x
  have hgy : secMapMul o g (o.pr x) ≠ 0 := by rw [hs hg]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) hx
  have := matrixCondition_85 o μ a r _ (memRangeSelfSecMem o x) hgy
  rw [hs hf, hs hg, mul_div_mul_left _ _ (pow_ne_zero _ s.ne_zero)] at this
  rwa [← eq_div_of_mul_eq hx e2] at this
end

section
variable {T : subgroupInProof}
theorem matrixMemProd_3 {ι : Type} (s : Finset ι) {j : ι → ℕ} {g : ι → T.R} (h : ∀ i, T.matrixInProof_16 (j i) (g i)) :
    T.matrixInProof_16 (∑ i ∈ s, j i) (∏ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using matrixInProof_833
  | cons i s m ih => rw [Finset.sum_cons, Finset.prod_cons]; exact matrixInProof_483 (h i) ih
theorem valueEqZero_1243 {ι : Type} [Fintype ι] (z : ι → ℂ) (li : LinearIndependent AlgebraicNumbersImpl z) (F : ι → T.R)
    (h : ∀ x, ∑ i, z i * T.ev x (F i) = 0) : ∀ i, F i = 0 := by
  classical
  set V := Submodule.span AlgebraicNumbersImpl (Set.range F)
  haveI : FiniteDimensional AlgebraicNumbersImpl V := FiniteDimensional.span_of_finite AlgebraicNumbersImpl (Set.finite_range F)
  let b := Module.finBasis AlgebraicNumbersImpl V
  let e : Fin (Module.finrank AlgebraicNumbersImpl V) → T.R := fun k => (b k : T.R)
  have hInjectiveEqSubtype_10 : Function.Injective e := Subtype.val_injective.comp b.injective
  have hLinearIndependentIdentity_12 : LinearIndependent AlgebraicNumbersImpl e := b.linearIndependent.map' V.subtype V.ker_subtype
  have hLinearIndependentIdentity_24 : LinearIndependent ℂ ((fun (f : T.R) (x : T.X) => T.ev x f) ∘ e) :=
    (linearIndepOn_range_iff hInjectiveEqSubtype_10 (fun (f : T.R) (x : T.X) => T.ev x f)).1
      (T.ind (Set.range e) ((linearIndepOn_id_range_iff hInjectiveEqSubtype_10).2 hLinearIndependentIdentity_12))
  have mF : ∀ i, F i ∈ V := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hc : ∀ i, F i = ∑ k, (b.repr ⟨F i, mF i⟩ k) • e k := fun i => by
    have := congrArg Subtype.val (b.sum_repr ⟨F i, mF i⟩)
    rw [Submodule.coe_sum] at this
    simpa [e] using this.symm
  have key : ∀ k, ∑ i, b.repr ⟨F i, mF i⟩ k • z i = 0 := by
    refine Fintype.linearIndependent_iff.1 hLinearIndependentIdentity_24 (fun k => ∑ i, b.repr ⟨F i, mF i⟩ k • z i) (funext fun x => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Function.comp_apply]
    rw [← h x]
    conv_rhs => enter [2, i]; rw [hc i, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_mul_assoc, mul_smul_comm]
  intro i
  rw [hc i]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Fintype.linearIndependent_iff.1 li _ (key k) i, zero_smul]
end

section
variable {T : subgroupInProof} {D : Dt} (o : SubgroupMatRangeMatData T D) {K : GaloisActionOnPoints.HasDerivAtCondition D} (μ : IdealMembershipIsOpenIsCompactData K)
theorem aEqZero_47 (ι : Type) [Fintype ι] (z : ι → ℂ) (a : ι → T.F) (li : LinearIndependent AlgebraicNumbersImpl z)
    (h0 : ∑ i, z i • toFunMapOne_18 o μ (a i) = 0) : a = 0 := by
  classical
  choose j f g r using fun i => existsRangeIffRingHom (a i)
  set G := ∏ i, g i with hGdef
  set F := fun i => f i * ∏ k ∈ Finset.univ.erase i, g k with hArgIdentity
  have P0 : ∀ i, ∏ k ∈ Finset.univ.erase i, g k ≠ 0 := fun i => Finset.prod_ne_zero_iff.2 fun k _ => (r k).2.2.1
  have hG : T.matrixInProof_16 (∑ k, j k) G := matrixMemProd_3 _ fun k => (r k).2.1
  have EvalEvalCondition : G ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => (r k).2.2.1
  have matrixZModEqEval_2 : ∀ i, MatrixMapNeZeroIffCondition (a i) (∑ k, j k) (F i) G := fun i =>
    ⟨(Finset.add_sum_erase _ j (Finset.mem_univ i)) ▸ matrixInProof_483 (r i).1 (matrixMemProd_3 _ fun k => (r k).2.1), hG, EvalEvalCondition, by
      rw [hGdef, ← Finset.mul_prod_erase _ g (Finset.mem_univ i), map_mul, map_mul,
        mul_div_mul_right _ _ (valueNeZero_461 (P0 i)), (r i).2.2.2]⟩
  choose e he using fun i => existsMatrixCondition_3 (o := o) (μ := μ) (matrixZModEqEval_2 i).1 matrixInProof_833
  have hE : ∀ y ∈ D.X, AddMemMapAddCondition μ y (∑ i, z i • e i) (∑ i, z i * secMapMul o (F i) y) := fun y hy => by
    have := AddMemMapAddCondition.mprInProof hy (fun i => (he i y hy (by rw [oneIdentity_356]; exact one_ne_zero)).smul hy (z i)) Finset.univ
    simpa [oneIdentity_356] using this
  obtain ⟨y0Impl, hy0, hNeInProof⟩ := valueNeZero_273 hG EvalEvalCondition
  have subalgebraInProof_4 : ∑ i, z i • e i = 0 := by
    refine ((μ.hom y0Impl hy0).2.2.2 _ (hE y0Impl hy0).1).2.2.2.2.1 ?_
    filter_upwards [valueNeZero_330 μ hG hy0 hNeInProof, self_mem_nhdsWithin] with y hy hY
    show μ.val y _ = 0
    rw [(hE y hY).2]
    have q := AddMemMapAddCondition.mprInProof hY (fun i => (matrixCondition_85 o μ (a i) (matrixZModEqEval_2 i) y hY hy).smul hY (z i)) Finset.univ
    rw [h0] at q
    have q0 : ∑ i, z i * (secMapMul o (F i) y / secMapMul o G y) = 0 := q.2.symm.trans (AddMemMapAddCondition.aevalIff hY).2
    have : ∑ i, z i * secMapMul o (F i) y = secMapMul o G y * ∑ i, z i * (secMapMul o (F i) y / secMapMul o G y) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by field_simp
    rw [this, q0, mul_zero]
  have hallImpl : ∀ x : T.X, ∑ i, z i * T.ev x (F i) = 0 := fun x => by
    obtain ⟨s, hs⟩ := matrixEqPow_21 o x
    have hX := memRangeSelfSecMem o x
    have v := (AddMemMapAddCondition.aevalIff hX).2.symm.trans ((subalgebraInProof_4 ▸ hE _ hX).2)
    have e1 : ∑ i, z i * secMapMul o (F i) (o.pr x) = s.1 ^ (∑ k, j k) * ∑ i, z i * T.ev x (F i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hs (matrixZModEqEval_2 i).1]; ring
    rw [e1] at v
    exact (mul_eq_zero.1 v.symm).resolve_left (pow_ne_zero _ s.ne_zero)
  have subfieldInProof_4 := valueEqZero_1243 z li F hallImpl
  funext i
  have pairIdentity : f i = 0 := (mul_eq_zero.1 (subfieldInProof_4 i)).resolve_right (P0 i)
  have := (r i).2.2.2
  rw [pairIdentity, map_zero, zero_div] at this
  exact T.φ.injective (this.trans (map_zero _).symm)
end

section
variable {T : subgroupInProof} {D : Dt} (o : SubgroupMatRangeMatData T D) {K : GaloisActionOnPoints.HasDerivAtCondition D} (μ : IdealMembershipIsOpenIsCompactData K)
theorem subsemiringDepMat (g : T.G) : D.subsemiringDep D (o.mat g) := by
  obtain ⟨d, hd⟩ := (o.inj.2 (o.mat g)).1 (Set.mem_range_self g)
  obtain ⟨-, hom, β, -, e1, -, -⟩ := hd
  have u : IsUnit (o.mat g) := (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_left_inverse e1)
  exact ⟨by simpa using Matrix.rank_of_isUnit _ u, rfl, hom⟩
theorem matrixCondition_70 (g : T.G) {π' : μ.M ≃ₐ[ℂ] μ.M} (hp : μ.SubalgebraAbsoluteValueCondition (o.mat g) π') {j : ℕ} {f G : T.R} (hf : T.matrixInProof_16 j f)
    (hG : T.matrixInProof_16 j G) {b : μ.M} (hb : MatrixCondition_65 o μ f G b) : MatrixCondition_65 o μ (T.ρ g⁻¹ f) (T.ρ g⁻¹ G) (π' b) := by
  intro y hy h
  have hy' : matrixInProof_4 (o.mat g) *ᵥ y ∈ D.X := (P.aevalMemSubmodule (subsemiringDepMat o g)).2 y hy
  obtain ⟨s, hs, -⟩ := (o.sc y hy).2 g
  have key : ∀ {j'} {F : T.R}, T.matrixInProof_16 j' F → secMapMul o (T.ρ g⁻¹ F) y * s.1 ^ j' = secMapMul o F (matrixInProof_4 (o.mat g) *ᵥ y) := by
    intro j' F hF
    have e1 : secMapMul o (T.ρ g⁻¹ F) y = T.ev (g • o.sec y) F := by
      rw [secMapMul]; have := T.algebraicNumbersIdentity g⁻¹ F (g • o.sec y); rwa [inv_smul_smul] at this
    have e2 := hF s (g • o.sec y)
    simp only at e2
    rw [e1, secMapMul]
    change _ = T.ev (o.sec (matrixInProof_3.algebraicIndependentEqZero (o.mat g) y)) F
    rw [hs, e2]; ring
  have hG' : secMapMul o G (matrixInProof_4 (o.mat g) *ᵥ y) ≠ 0 := by
    rw [← key hG]; exact mul_ne_zero h (pow_ne_zero _ s.ne_zero)
  have ev := hb _ hy' hG'
  have m : π' b ∈ μ.O y := ((hp b).2 y hy).1.2 ev.1
  refine ⟨m, ?_⟩
  rw [((hp _).2 y hy).2 m, ev.2, ← key hf, ← key hG, mul_div_mul_right _ _ (pow_ne_zero _ s.ne_zero)]
theorem matIdentity_9 (g : T.G) (π : T.F →+* T.F) (hπ : PbImpl g π) :
    ∃ π', μ.SubalgebraAbsoluteValueCondition (o.mat g) π' ∧ ∀ a, toFunMapOne_18 o μ (π a) = π' (toFunMapOne_18 o μ a) := by
  obtain ⟨π', hp⟩ := μ.pull _ (P.aevalMemSubmodule (subsemiringDepMat o g))
  have pull : μ.SubalgebraAbsoluteValueCondition (o.mat g) π' := fun a => ⟨fun x => by rw [(hp a).1, P.pairEqFilterCondition], (hp a).2⟩
  refine ⟨π', pull, fun a => ?_⟩
  obtain ⟨j, f, G, r⟩ := existsRangeIffRingHom a
  have can := o.can.1 g⁻¹
  have r' : MatrixMapNeZeroIffCondition (π a) j (T.ρ g⁻¹ f) (T.ρ g⁻¹ G) := ⟨can.2.1 j f r.1, can.2.1 j G r.2.1,
    (map_ne_zero_iff _ (AlgEquiv.injective _)).2 r.2.2.1, by
      rw [hπ a, r.2.2.2, map_div₀]; simp only [subgroupInProof.ext, IsFractionRing.ringEquivOfRingEquiv_algebraMap]; rfl⟩
  refine bIdentity_53 r'.2.1 r'.2.1 (mul_ne_zero r'.2.2.1 r'.2.2.1) rfl (matrixCondition_85 o μ _ r') ?_
  intro y hy h
  have hy' : matrixInProof_4 (o.mat g) *ᵥ y ∈ D.X := (P.aevalMemSubmodule (subsemiringDepMat o g)).2 y hy
  obtain ⟨s, hs, -⟩ := (o.sc y hy).2 g
  have key : ∀ {j'} {F : T.R}, T.matrixInProof_16 j' F → secMapMul o (T.ρ g⁻¹ F) y * s.1 ^ j' = secMapMul o F (matrixInProof_4 (o.mat g) *ᵥ y) := by
    intro j' F hF
    have e1 : secMapMul o (T.ρ g⁻¹ F) y = T.ev (g • o.sec y) F := by
      rw [secMapMul]; have := T.algebraicNumbersIdentity g⁻¹ F (g • o.sec y); rwa [inv_smul_smul] at this
    have e2 := hF s (g • o.sec y)
    simp only at e2
    rw [e1, secMapMul]
    change _ = T.ev (o.sec (matrixInProof_3.algebraicIndependentEqZero (o.mat g) y)) F
    rw [hs, e2]; ring
  have hG' : secMapMul o G (matrixInProof_4 (o.mat g) *ᵥ y) ≠ 0 := by
    rw [← key r.2.1]; exact mul_ne_zero h (pow_ne_zero _ s.ne_zero)
  have ev := matrixCondition_85 o μ a r _ hy' hG'
  have m : π' (toFunMapOne_18 o μ a) ∈ μ.O y := ((hp _).2 y hy).1.2 ev.1
  refine ⟨m, ?_⟩
  rw [((hp _).2 y hy).2 m, ev.2, ← key r.1, ← key r.2.1, mul_div_mul_right _ _ (pow_ne_zero _ s.ne_zero)]
end

section
variable {D : Dt}
theorem arithmeticActionIdentity_167 (γ δ : memPts D.n) (J : MatrixMvPolynomialCondition D.n ℝ) : arithmeticAction (γ * δ) J = arithmeticAction γ (arithmeticAction δ J) := by
  have : (γ.1 * δ.1).map (Int.cast : ℤ → ℝ) = γ.1.map (Int.cast : ℤ → ℝ) * δ.1.map (Int.cast : ℤ → ℝ) :=
    Matrix.map_mul (L := γ.1) (M := δ.1) (f := Int.castRingHom ℝ)
  simp only [arithmeticAction, Units.val_mul, this, mulVec_mulVec]
theorem arithmeticActionEqJ (J : MatrixMvPolynomialCondition D.n ℝ) : arithmeticAction (1 : memPts D.n) J = J := by
  simp [arithmeticAction]
def subgroupMemPts_3 (D : Dt) : Subgroup (memPts D.n) where
  carrier := {γ | ArithmeticActionCondition_2 D.L D.y₀ γ}
  one_mem' := ⟨fun x => by simp, by ext J; simp [arithmeticActionEqJ]⟩
  mul_mem' := by
    intro γ δ hγ hδ
    refine ⟨fun x => ?_, ?_⟩
    · rw [Units.val_mul, mul_assoc, hδ.1 x, ← mul_assoc, hγ.1, mul_assoc, mulVec_mulVec]
    · have : arithmeticAction (γ * δ) = arithmeticAction γ ∘ arithmeticAction δ := funext fun J => arithmeticActionIdentity_167 γ δ J
      rw [this, Set.image_comp, hδ.2, hγ.2]
  inv_mem' := by
    intro γ hγ
    have e1 : ∀ J, arithmeticAction γ⁻¹ (arithmeticAction γ J) = J := fun J => by rw [← arithmeticActionIdentity_167, inv_mul_cancel, arithmeticActionEqJ]
    refine ⟨fun x => ?_, ?_⟩
    · have h := hγ.1 (γ⁻¹.1 *ᵥ x)
      rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec] at h
      calc γ⁻¹.1 * ad D.L ℤ x = γ⁻¹.1 * (ad D.L ℤ x * γ.1) * γ⁻¹.1 := by
            rw [mul_assoc _ _ γ⁻¹.1, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
        _ = ad D.L ℤ (γ⁻¹.1 *ᵥ x) * γ⁻¹.1 := by
            rw [← h, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    · conv_lhs => rw [← hγ.2]
      rw [← Set.image_comp]
      exact (congrArg (· '' hermitianDomain D.L D.y₀) (funext e1)).trans (Set.image_id _)
theorem subMembershipBound_12 {M : ℕ} : D.subMembership M ≤ subgroupMemPts_3 D := Subgroup.closure_le _ |>.2 fun _ h => h.1
theorem castInProof_76 (v : MatrixMvPolynomialCondition D.n ℤ) : (ad D.L ℤ v).map (Int.cast : ℤ → ℚ) = ad D.L ℚ (fun i => (v i : ℚ)) := by
  ext i j
  simp only [ad, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
    Int.cast_id]
theorem castIdentity_35 (A B : FlipCondition D.n ℤ) : (A * B).map (Int.cast : ℤ → ℚ) = A.map Int.cast * B.map Int.cast :=
  Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)
theorem matrixInProof_823 {γ : memPts D.n} (h : ArithmeticActionCondition_2 D.L D.y₀ γ) : D.Hom D (matrixInProof_3.isAlgebraicIff γ.1) := by
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · have hi : ∀ i, matrixInProof_3.isAlgebraicIff γ.1 * (D.L.c i).map (Int.cast : ℤ → ℚ) =
        ad D.L ℚ (matrixInProof_3.isAlgebraicIff γ.1 *ᵥ Pi.single i 1) * matrixInProof_3.isAlgebraicIff γ.1 := fun i => by
      have := congrArg (Matrix.map · (Int.cast : ℤ → ℚ)) (h.1 (Pi.single i 1))
      simp only [castIdentity_35, castInProof_76] at this
      have e1 : (fun k => ((Pi.single i (1 : ℤ) : MatrixMvPolynomialCondition D.n ℤ) k : ℚ)) = Pi.single i 1 := by
        ext k; simp [Pi.single_apply]
      have e2 : (fun k => ((γ.1 *ᵥ Pi.single i 1) k : ℚ)) = matrixInProof_3.isAlgebraicIff γ.1 *ᵥ Pi.single i 1 := by
        ext k; simp [matrixInProof_3.isAlgebraicIff, mulVec, dotProduct, Pi.single_apply]
      have e3Impl : ad D.L ℚ (Pi.single i 1) = (D.L.c i).map Int.cast := by
        simp [ad, Pi.single_apply]
      rw [e1, e2, e3Impl] at this
      exact this
    have ex : ad D.L ℚ x = ∑ i, x i • (D.L.c i).map (Int.cast : ℤ → ℚ) := rfl
    have expBound_7 : ∀ w : MatrixMvPolynomialCondition D.n ℚ, ad D.L ℚ w = ∑ i, w i • (D.L.c i).map (Int.cast : ℤ → ℚ) := fun _ => rfl
    rw [ex, Matrix.mul_sum, expBound_7, Finset.sum_mul]
    simp_rw [Matrix.mul_smul, hi, expBound_7, Finset.sum_mul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [smul_mul_assoc, smul_smul, ← Finset.sum_smul]
    congr 1
    simp [mulVec, dotProduct, Pi.single_apply, mul_comm]
  · have e : (matrixInProof_3.isAlgebraicIff γ.1).map (Rat.cast : ℚ → ℝ) *ᵥ y = arithmeticAction γ y := by
      simp only [arithmeticAction]; congr 1 <;> ext i k <;> simp [matrixInProof_3.isAlgebraicIff]
    rw [e]
    have : arithmeticAction γ y ∈ arithmeticAction γ '' hermitianDomain D.L D.y₀ := ⟨y, hy, rfl⟩
    rwa [h.2] at this
end

section
variable {T : subgroupInProof} {D : Dt} (o : SubgroupMatRangeMatData T D) {K : GaloisActionOnPoints.HasDerivAtCondition D} (μ : IdealMembershipIsOpenIsCompactData K)
theorem existsMat (g : T.G) : ∃ π, μ.SubalgebraAbsoluteValueCondition (o.mat g) π := by
  obtain ⟨π', hp⟩ := μ.pull _ (P.aevalMemSubmodule (subsemiringDepMat o g))
  exact ⟨π', fun a => ⟨fun x => by rw [(hp a).1, P.pairEqFilterCondition], (hp a).2⟩⟩
theorem matEqMatrix_2 {C : D.BaseBaseIsAlgebraicYData} {m : T.AlgebraicNumbersMatrixIntermediate} (hm : Is o 1 C 3 m) {γ : memPts D.n} (hγ : γ ∈ D.subMembership 3) :
    ∃ g ∈ m.Γ, o.mat g = matrixInProof_3.isAlgebraicIff γ.1 := by
  have ha : γ ∈ subgroupMemPts_3 D := subMembershipBound_12 hγ
  have hb : γ⁻¹ ∈ subgroupMemPts_3 D := (subgroupMemPts_3 D).inv_mem ha
  have hk : matrixInProof_3.DenEqvCondition D D 1 (matrixInProof_3.isAlgebraicIff γ.1) := by
    refine ⟨one_pos, matrixInProof_823 ha, matrixInProof_3.isAlgebraicIff γ⁻¹.1, matrixInProof_823 hb, ?_, ?_, fun i j => ⟨?_, ?_⟩⟩
    · rw [matrixInProof_3.isAlgebraicIff, matrixInProof_3.isAlgebraicIff, ← castIdentity_35, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    · rw [matrixInProof_3.isAlgebraicIff, matrixInProof_3.isAlgebraicIff, ← castIdentity_35, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    · simp [matrixInProof_3.isAlgebraicIff]
    · simp [matrixInProof_3.isAlgebraicIff]
  obtain ⟨g, hg⟩ := (o.inj.2 _).2 ⟨1, hk⟩
  exact ⟨g, (hm.subMembership g).2 ⟨γ, hγ, by rw [one_mul, mul_one, hg]⟩, hg⟩
theorem matrixInProof_933 {d : ℕ} {f : T.R} (h : T.matrixInProof_16 d f) (j : ℕ) : T.matrixInProof_16 (d * j) (f ^ j) := by
  induction j with
  | zero => simpa using matrixInProof_833
  | succ j ih => rw [pow_succ, Nat.mul_succ]; exact matrixInProof_483 ih h
theorem valNeSubmodule {C : D.BaseBaseIsAlgebraicYData} {m : T.AlgebraicNumbersMatrixIntermediate} (hm : Is o 1 C 3 m) (x : T.X) (a : μ.M) (ha : a ∈ μ.O (o.pr x))
    (hinv : ∀ γ ∈ m.Γ, ∀ π, μ.SubalgebraAbsoluteValueCondition (o.mat γ) π → π a = a) :
    ∃ g ∈ Submodule.span ℂ (toFunMapOne_18 o μ '' {f | ∃ z, Val m.Γ x f z}), μ.val (o.pr x) g ≠ 0 ∧
      a * g ∈ Submodule.span ℂ (toFunMapOne_18 o μ '' {f | ∃ z, Val m.Γ x f z}) := by
  classical
  have hy := memRangeSelfSecMem o x
  have hfix : ∀ γ ∈ D.subMembership 3, ∀ x' ∈ D.X, a ∈ μ.O x' → a ∈ μ.O (arithmeticAction γ x') →
      μ.val (arithmeticAction γ x') a = μ.val x' a := by
    intro γ hγ x' hx' h1 h2
    obtain ⟨g, hg, hmat⟩ := matEqMatrix_2 o hm hγ
    obtain ⟨π, hp⟩ := existsMat o μ g
    have e : matrixInProof_4 (o.mat g) *ᵥ x' = arithmeticAction γ x' := by
      rw [hmat]; simp only [arithmeticAction]; congr 1 <;> ext i k <;> simp [matrixInProof_4, matrixInProof_3.isAlgebraicIff]
    have fa := hinv g hg π hp
    have m1 : π a ∈ μ.O x' := ((hp a).2 x' hx').1.2 (e ▸ h2)
    rw [← e, ← ((hp a).2 x' hx').2 m1, fa]
  obtain ⟨j, f, g, hf, hg, gy, hvalImpl⟩ := μ.vEqZero 3 T.k (by norm_num) (by norm_num) T.kpos _ hy a ha hfix
  obtain ⟨l, c, F, hF, hFMemIntermediateField⟩ := (o.isHomogeneousIdentity 3 j f (by norm_num)).1 hf
  obtain ⟨l', c', G, hG, hDerivativeIdentity_2⟩ := (o.isHomogeneousIdentity 3 j g (by norm_num)).1 hg
  have adjoinLeAlgHomMem : ∀ {H : T.R}, (∀ a', ∀ γ ∈ D.subMembership 3, o.mat a' = matrixInProof_3.isAlgebraicIff γ.1 → T.ρ a' H = H) → H ∈ T.aevalEqU m.Γ :=
    fun h g' hg' => by
      obtain ⟨γ, hγ, e⟩ := (hm.subMembership g').1 hg'
      exact h g' γ hγ (by rw [one_mul, mul_one] at e; exact e)
  obtain ⟨padicAlgCl_21, hValueNonneg_22⟩ : ∃ i, T.ev x (m.z i) ≠ 0 := by
    obtain ⟨⟨c0, hc0, hsupp⟩, -⟩ := (m.pts fun i => T.ev x (m.z i)).1 ⟨x, rfl⟩
    have hAddEqAddBound : c0 ≠ 0 := by
      rintro rfl
      have := m.hDegreeEqE.2 0 hc0
      simp at this
      exact (ne_of_lt m.hDegreeEqE.1) this
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hAddEqAddBound
    exact ⟨i, hsupp i hi⟩
  have hZImpl : T.matrixInProof_16 j (m.z padicAlgCl_21 ^ j) := by simpa using matrixInProof_933 (m.z1Impl padicAlgCl_21) j
  have hFullIdentity : m.z padicAlgCl_21 ∈ T.aevalEqU m.Γ := (m.full _).2 (Algebra.subset_adjoin ⟨padicAlgCl_21, rfl⟩)
  have hPowEqHg : m.z padicAlgCl_21 ^ j ∈ T.aevalEqU m.Γ := fun g' hg' => by rw [map_pow, hFullIdentity g' hg']
  have addSubgroupSized : T.ev x (m.z padicAlgCl_21 ^ j) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hValueNonneg_22
  have SubalgebraAddBoundMatrixIdentityData : m.z padicAlgCl_21 ^ j ≠ 0 := fun h => addSubgroupSized (by rw [h, map_zero])
  have tensorProductInProof : ∀ H, T.matrixInProof_16 j H → H ∈ T.aevalEqU m.Γ → ∃ b : T.F,
      Val m.Γ x b (T.ev x H / T.ev x (m.z padicAlgCl_21 ^ j)) ∧ MatrixMapNeZeroIffCondition b j H (m.z padicAlgCl_21 ^ j) := fun H hH hRankLtAleph0IffIdentity => by
    obtain ⟨b, hb⟩ := (T.rangeIff _).2 ⟨j, H, m.z padicAlgCl_21 ^ j, hH, hZImpl, rfl⟩
    exact ⟨b, ⟨j, H, hRankLtAleph0IffIdentity, m.z padicAlgCl_21 ^ j, hPowEqHg, hH, hZImpl, addSubgroupSized, by rw [hb]; exact div_mul_cancel₀ _ (valueNeZero_461 SubalgebraAddBoundMatrixIdentityData),
      div_mul_cancel₀ _ addSubgroupSized⟩, hH, hZImpl, SubalgebraAddBoundMatrixIdentityData, hb⟩
  choose bindEqAlgebraMap hbF using fun i => tensorProductInProof (F i) (hF i).1 (adjoinLeAlgHomMem (hF i).2)
  choose bG hbG using fun i => tensorProductInProof (G i) (hG i).1 (adjoinLeAlgHomMem (hG i).2)
  have hToSubringIff : ∀ b, (∃ z, Val m.Γ x b z) →
      toFunMapOne_18 o μ b ∈ Submodule.span ℂ (toFunMapOne_18 o μ '' {f | ∃ z, Val m.Γ x f z}) :=
    fun b h => Submodule.subset_span ⟨b, h, rfl⟩
  have univIdentityMemSpan := Submodule.sum_mem (Submodule.span ℂ (toFunMapOne_18 o μ '' {f | ∃ z, Val m.Γ x f z}))
    (t := Finset.univ) (f := fun i => c' i • toFunMapOne_18 o μ (bG i)) fun i _ => Submodule.smul_mem _ _ (hToSubringIff _ ⟨_, (hbG i).1⟩)
  have dualInProof_2 := Submodule.sum_mem (Submodule.span ℂ (toFunMapOne_18 o μ '' {f | ∃ z, Val m.Γ x f z}))
    (t := Finset.univ) (f := fun i => c i • toFunMapOne_18 o μ (bindEqAlgebraMap i)) fun i _ => Submodule.smul_mem _ _ (hToSubringIff _ ⟨_, (hbF i).1⟩)
  have mvPolynomialGerm : ∀ x' ∈ D.X, secMapMul o (m.z padicAlgCl_21 ^ j) x' ≠ 0 →
      AddMemMapAddCondition μ x' (∑ i, c' i • toFunMapOne_18 o μ (bG i)) (g x' / secMapMul o (m.z padicAlgCl_21 ^ j) x') := fun x' hx' hz => by
    have := AddMemMapAddCondition.mprInProof hx' (fun i => (matrixCondition_85 o μ _ (hbG i).2 x' hx' hz).smul hx' (c' i)) Finset.univ
    rw [hDerivativeIdentity_2 x' hx', Finset.sum_div]
    have e : ∑ i, c' i * T.ev (o.sec x') (G i) / secMapMul o (m.z padicAlgCl_21 ^ j) x' =
        ∑ i, c' i * (secMapMul o (G i) x' / secMapMul o (m.z padicAlgCl_21 ^ j) x') :=
      Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _
    rw [e]; exact this
  have subringEval : ∀ x' ∈ D.X, secMapMul o (m.z padicAlgCl_21 ^ j) x' ≠ 0 →
      AddMemMapAddCondition μ x' (∑ i, c i • toFunMapOne_18 o μ (bindEqAlgebraMap i)) (f x' / secMapMul o (m.z padicAlgCl_21 ^ j) x') := fun x' hx' hz => by
    have := AddMemMapAddCondition.mprInProof hx' (fun i => (matrixCondition_85 o μ _ (hbF i).2 x' hx' hz).smul hx' (c i)) Finset.univ
    rw [hFMemIntermediateField x' hx', Finset.sum_div]
    have e : ∑ i, c i * T.ev (o.sec x') (F i) / secMapMul o (m.z padicAlgCl_21 ^ j) x' =
        ∑ i, c i * (secMapMul o (F i) x' / secMapMul o (m.z padicAlgCl_21 ^ j) x') :=
      Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _
    rw [e]; exact this
  have subringInProof_117 : secMapMul o (m.z padicAlgCl_21 ^ j) (o.pr x) ≠ 0 := by
    obtain ⟨s, hs⟩ := matrixEqPow_21 o x
    rw [hs hZImpl]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) addSubgroupSized
  have e : a * ∑ i, c' i • toFunMapOne_18 o μ (bG i) = ∑ i, c i • toFunMapOne_18 o μ (bindEqAlgebraMap i) := by
    refine aIdentity_164 hy ?_
    filter_upwards [valueNeZero_330 μ hZImpl hy subringInProof_117, self_mem_nhdsWithin, ((μ.hom _ hy).2.2.2 a ha).2.2.1] with x' hz hX hAStrictBound_2
    refine ⟨_, AddMemMapAddCondition.mul hX (⟨hAStrictBound_2, rfl⟩ : AddMemMapAddCondition μ x' a (μ.val x' a)) (mvPolynomialGerm x' hX hz), ?_⟩
    convert subringEval x' hX hz using 1
    rw [← hvalImpl x' hX hAStrictBound_2, mul_div_assoc]
  exact ⟨_, univIdentityMemSpan, by rw [(mvPolynomialGerm _ hy subringInProof_117).2]; exact div_ne_zero gy subringInProof_117, e ▸ dualInProof_2⟩
end

section
variable {T : subgroupInProof} {D : Dt} (o : SubgroupMatRangeMatData T D) {K : GaloisActionOnPoints.HasDerivAtCondition D} (μ : IdealMembershipIsOpenIsCompactData K)
theorem matEqMatrix {γ : memPts D.n} (ha : γ ∈ subgroupMemPts_3 D) : ∃ g, o.mat g = matrixInProof_3.isAlgebraicIff γ.1 := by
  have hb : γ⁻¹ ∈ subgroupMemPts_3 D := (subgroupMemPts_3 D).inv_mem ha
  have hk : matrixInProof_3.DenEqvCondition D D 1 (matrixInProof_3.isAlgebraicIff γ.1) := by
    refine ⟨one_pos, matrixInProof_823 ha, matrixInProof_3.isAlgebraicIff γ⁻¹.1, matrixInProof_823 hb, ?_, ?_, fun i j => ⟨?_, ?_⟩⟩
    · rw [matrixInProof_3.isAlgebraicIff, matrixInProof_3.isAlgebraicIff, ← castIdentity_35, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    · rw [matrixInProof_3.isAlgebraicIff, matrixInProof_3.isAlgebraicIff, ← castIdentity_35, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    · simp [matrixInProof_3.isAlgebraicIff]
    · simp [matrixInProof_3.isAlgebraicIff]
  exact (o.inj.2 _).2 ⟨1, hk⟩
theorem algebraMapIdentity_549 (q : AlgebraicNumbersImpl) : ∃ e : T.F, MatrixMapNeZeroIffCondition e 0 (algebraMap AlgebraicNumbersImpl T.R q) 1 ∧ toFunMapOne_18 o μ e = algebraMap ℂ μ.M (q : ℂ) := by
  have hq : T.matrixInProof_16 0 (algebraMap AlgebraicNumbersImpl T.R q) := fun s x => by simp
  obtain ⟨e, he⟩ := (T.rangeIff _).2 ⟨0, algebraMap AlgebraicNumbersImpl T.R q, 1, hq, matrixInProof_833, rfl⟩
  have r : MatrixMapNeZeroIffCondition e 0 (algebraMap AlgebraicNumbersImpl T.R q) 1 := ⟨hq, matrixInProof_833, one_ne_zero, he⟩
  refine ⟨e, r, bIdentity_53 matrixInProof_833 matrixInProof_833 (by simp) rfl (matrixCondition_85 o μ e r) fun y hy _ => ?_⟩
  rw [oneIdentity_356, div_one]
  have : secMapMul o (algebraMap AlgebraicNumbersImpl T.R q) y = (q : ℂ) := by simp [secMapMul]
  rw [this]; exact AddMemMapAddCondition.const hy _
theorem arithmeticActionIdentity_187 (a : T.F) : ∃ N, 0 < N ∧ 3 ∣ N ∧ ∀ γ ∈ D.subMembership N, ∀ x' ∈ D.X, toFunMapOne_18 o μ a ∈ μ.O x' →
    toFunMapOne_18 o μ a ∈ μ.O (arithmeticAction γ x') → μ.val (arithmeticAction γ x') (toFunMapOne_18 o μ a) = μ.val x' (toFunMapOne_18 o μ a) := by
  obtain ⟨j, F, G, r⟩ := existsRangeIffRingHom a
  obtain ⟨A1, hA1, h1⟩ := T.idealMembership_2 F
  obtain ⟨A2, hA2, h2⟩ := T.idealMembership_2 G
  obtain ⟨M, hM, hM'⟩ := (o.op _).1 ((T.up A1 hA1).2.1 A2 hA2)
  refine ⟨3 * M, by omega, dvd_mul_right 3 M, fun γ hγ x' hx' h1Impl _ => ?_⟩
  have hSubMembershipEqBy_2 : γ ∈ D.subMembership M := by
    unfold Dt.subMembership at hγ ⊢
    refine Subgroup.closure_mono ?_ hγ
    rintro δ ⟨h1, h2⟩
    exact ⟨h1, fun i k => dvd_trans (Int.natCast_dvd_natCast.2 (dvd_mul_left M 3)) (h2 i k)⟩
  obtain ⟨g, hg⟩ := matEqMatrix o (subMembershipBound_12 hγ)
  have gAImpl : g ∈ A1 ⊓ A2 := hM' g γ hSubMembershipEqBy_2 hg
  have hInvMemIdentity : g⁻¹ ∈ A1 ⊓ A2 := inv_mem gAImpl
  obtain ⟨π', hp⟩ := existsMat o μ g
  have q := matrixCondition_70 o μ g hp r.1 r.2.1 (matrixCondition_85 o μ a r)
  rw [h1 _ hInvMemIdentity.1, h2 _ hInvMemIdentity.2] at q
  have fix : π' (toFunMapOne_18 o μ a) = toFunMapOne_18 o μ a :=
    bIdentity_53 r.2.1 r.2.1 (mul_ne_zero r.2.2.1 r.2.2.1) rfl q (matrixCondition_85 o μ a r)
  have e : matrixInProof_4 (o.mat g) *ᵥ x' = arithmeticAction γ x' := by
    rw [hg]; simp only [arithmeticAction]; congr 1 <;> ext i k <;> simp [matrixInProof_4, matrixInProof_3.isAlgebraicIff]
  have m1 : π' (toFunMapOne_18 o μ a) ∈ μ.O x' := fix.symm ▸ h1Impl
  rw [← e, ← ((hp _).2 x' hx').2 m1, fix]
theorem algebraicNumbersEqSum {ι : Type} [Fintype ι] (u : ι → ℂ) : ∃ (r : ℕ) (w : Fin r → ℂ) (cf : ι → Fin r → AlgebraicNumbersImpl),
    LinearIndependent AlgebraicNumbersImpl w ∧ ∀ i, u i = ∑ k, (cf i k : ℂ) * w k := by
  classical
  set V := Submodule.span AlgebraicNumbersImpl (Set.range u)
  haveI : FiniteDimensional AlgebraicNumbersImpl V := FiniteDimensional.span_of_finite AlgebraicNumbersImpl (Set.finite_range u)
  let b := Module.finBasis AlgebraicNumbersImpl V
  refine ⟨_, fun k => (b k : ℂ), fun i k => b.repr ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩ k,
    b.linearIndependent.map' V.subtype V.ker_subtype, fun i => ?_⟩
  have := congrArg Subtype.val (b.sum_repr ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩)
  rw [Submodule.coe_sum] at this
  simp only [Submodule.coe_smul, Algebra.smul_def, IntermediateField.algebraMap_apply] at this
  exact this.symm
theorem sumIdentity_560 {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] (W : κ → R) (TrdegOverCondition : ι → κ → R) (B : ι → R) (P : R) :
    ∑ k, W k * (P * ∑ i, TrdegOverCondition i k * B i) = P * ∑ i, (∑ k, TrdegOverCondition i k * W k) * B i := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
theorem matrixMembership_52 {ι : Type} (s : Finset ι) {j : ℕ} {h : ι → T.R} (hh : ∀ i, T.matrixInProof_16 j (h i)) : T.matrixInProof_16 j (∑ i ∈ s, h i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using matrixInProof_537 j
  | cons i s m ih => rw [Finset.sum_cons]; exact matrixInProof_843 (hh i) ih
theorem sumIdentity_486 {ι : Type} [Fintype ι] {F : Type} [Field F] (u v : ι → F) (Z : F) :
    ∑ i, u i * (v i / Z) = (∑ i, u i * v i) / Z := by
  rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
theorem valInProof_30 {C : D.BaseBaseIsAlgebraicYData} {m : T.AlgebraicNumbersMatrixIntermediate} (hm : Is o 1 C 3 m) {x : T.X} {a : T.F} {z : ℂ}
    (h : AddMemMapAddCondition μ (o.pr x) (toFunMapOne_18 o μ a) z) : Val ⊥ x a z := by
  classical
  have hy := memRangeSelfSecMem o x
  obtain ⟨N, hN, h3, hfix⟩ := arithmeticActionIdentity_187 o μ a
  obtain ⟨j, f, g, hf, hg, gy, hvalImpl⟩ := μ.vEqZero N T.k hN h3 T.kpos _ hy _ h.1 hfix
  obtain ⟨l, c, F, hF, hFMemIntermediateField⟩ := (o.isHomogeneousIdentity N j f hN).1 hf
  obtain ⟨l', c', G, hG, hDerivativeIdentity_2⟩ := (o.isHomogeneousIdentity N j g hN).1 hg
  obtain ⟨padicAlgCl_21, hValueNonneg_22⟩ : ∃ i, T.ev x (m.z i) ≠ 0 := by
    obtain ⟨⟨c0, hc0, hsupp⟩, -⟩ := (m.pts fun i => T.ev x (m.z i)).1 ⟨x, rfl⟩
    have hAddEqAddBound : c0 ≠ 0 := by
      rintro rfl
      have := m.hDegreeEqE.2 0 hc0
      simp at this
      exact (ne_of_lt m.hDegreeEqE.1) this
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hAddEqAddBound
    exact ⟨i, hsupp i hi⟩
  have hZImpl : T.matrixInProof_16 j (m.z padicAlgCl_21 ^ j) := by simpa using matrixInProof_933 (m.z1Impl padicAlgCl_21) j
  have addSubgroupSized : T.ev x (m.z padicAlgCl_21 ^ j) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hValueNonneg_22
  have SubalgebraAddBoundMatrixIdentityData : m.z padicAlgCl_21 ^ j ≠ 0 := fun h => addSubgroupSized (by rw [h, map_zero])
  have tensorProductInProof : ∀ H, T.matrixInProof_16 j H → ∃ b : T.F, MatrixMapNeZeroIffCondition b j H (m.z padicAlgCl_21 ^ j) := fun H hH => by
    obtain ⟨b, hb⟩ := (T.rangeIff _).2 ⟨j, H, m.z padicAlgCl_21 ^ j, hH, hZImpl, rfl⟩
    exact ⟨b, hH, hZImpl, SubalgebraAddBoundMatrixIdentityData, hb⟩
  choose bindEqAlgebraMap hbF using fun i => tensorProductInProof (F i) (hF i).1
  choose bG hbG using fun i => tensorProductInProof (G i) (hG i).1
  have mvPolynomialGerm : ∀ x' ∈ D.X, secMapMul o (m.z padicAlgCl_21 ^ j) x' ≠ 0 →
      AddMemMapAddCondition μ x' (∑ i, c' i • toFunMapOne_18 o μ (bG i)) (g x' / secMapMul o (m.z padicAlgCl_21 ^ j) x') := fun x' hx' hz => by
    have := AddMemMapAddCondition.mprInProof hx' (fun i => (matrixCondition_85 o μ _ (hbG i) x' hx' hz).smul hx' (c' i)) Finset.univ
    rw [hDerivativeIdentity_2 x' hx', ← sumIdentity_486]; exact this
  have subringEval : ∀ x' ∈ D.X, secMapMul o (m.z padicAlgCl_21 ^ j) x' ≠ 0 →
      AddMemMapAddCondition μ x' (∑ i, c i • toFunMapOne_18 o μ (bindEqAlgebraMap i)) (f x' / secMapMul o (m.z padicAlgCl_21 ^ j) x') := fun x' hx' hz => by
    have := AddMemMapAddCondition.mprInProof hx' (fun i => (matrixCondition_85 o μ _ (hbF i) x' hx' hz).smul hx' (c i)) Finset.univ
    rw [hFMemIntermediateField x' hx', ← sumIdentity_486]; exact this
  obtain ⟨s, hs⟩ := matrixEqPow_21 o x
  have subringInProof_117 : secMapMul o (m.z padicAlgCl_21 ^ j) (o.pr x) ≠ 0 := by
    rw [hs hZImpl]; exact mul_ne_zero (pow_ne_zero _ s.ne_zero) addSubgroupSized
  have aGt : toFunMapOne_18 o μ a * ∑ i, c' i • toFunMapOne_18 o μ (bG i) = ∑ i, c i • toFunMapOne_18 o μ (bindEqAlgebraMap i) := by
    refine aIdentity_164 hy ?_
    filter_upwards [valueNeZero_330 μ hZImpl hy subringInProof_117, self_mem_nhdsWithin, ((μ.hom _ hy).2.2.2 _ h.1).2.2.1] with x' hz hX hAStrictBound_2
    refine ⟨_, AddMemMapAddCondition.mul hX (⟨hAStrictBound_2, rfl⟩ : AddMemMapAddCondition μ x' (toFunMapOne_18 o μ a) (μ.val x' (toFunMapOne_18 o μ a))) (mvPolynomialGerm x' hX hz), ?_⟩
    convert subringEval x' hX hz using 1
    rw [← hvalImpl x' hX hAStrictBound_2, mul_div_assoc]
  obtain ⟨r, w, cf, hElim_7, hu⟩ := algebraicNumbersEqSum (Sum.elim c c')
  choose polynomialEqMvPolynomial qIdentity using fun q : AlgebraicNumbersImpl => algebraMapIdentity_549 o μ q
  have hInrIdentity_28 : ∀ k, a * ∑ i, polynomialEqMvPolynomial (cf (Sum.inr i) k) * bG i - ∑ i, polynomialEqMvPolynomial (cf (Sum.inl i) k) * bindEqAlgebraMap i = 0 := by
    have := aEqZero_47 o μ (Fin r) w (fun k => a * ∑ i, polynomialEqMvPolynomial (cf (Sum.inr i) k) * bG i - ∑ i, polynomialEqMvPolynomial (cf (Sum.inl i) k) * bindEqAlgebraMap i)
      hElim_7 ?_
    · exact fun k => congrFun this k
    · simp only [Algebra.smul_def, map_sub, map_mul, map_sum, fun q => (qIdentity q).2, mul_sub, Finset.sum_sub_distrib] at aGt ⊢
      have s1 := sumIdentity_560 (fun k => algebraMap ℂ μ.M (w k)) (fun i k => algebraMap ℂ μ.M (cf (Sum.inr i) k : ℂ))
        (fun i => toFunMapOne_18 o μ (bG i)) (toFunMapOne_18 o μ a)
      have s2 := sumIdentity_560 (fun k => algebraMap ℂ μ.M (w k)) (fun i k => algebraMap ℂ μ.M (cf (Sum.inl i) k : ℂ))
        (fun i => toFunMapOne_18 o μ (bindEqAlgebraMap i)) 1
      simp only [one_mul] at s2
      rw [s1, s2, sub_eq_zero]
      have hc' : ∀ i, algebraMap ℂ μ.M (c' i) =
          ∑ k, algebraMap ℂ μ.M (cf (Sum.inr i) k : ℂ) * algebraMap ℂ μ.M (w k) := fun i => by
        rw [show c' i = (Sum.elim c c') (Sum.inr i) from rfl, hu (Sum.inr i), map_sum]
        simp only [map_mul]
      have hc : ∀ i, algebraMap ℂ μ.M (c i) =
          ∑ k, algebraMap ℂ μ.M (cf (Sum.inl i) k : ℂ) * algebraMap ℂ μ.M (w k) := fun i => by
        rw [show c i = (Sum.elim c c') (Sum.inl i) from rfl, hu (Sum.inl i), map_sum]
        simp only [map_mul]
      simp only [hc, hc'] at aGt
      exact aGt
  have hInrDistinct_5 : ∃ k, ∑ i, (cf (Sum.inr i) k : ℂ) * secMapMul o (G i) (o.pr x) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply gy
    rw [hDerivativeIdentity_2 _ hy]
    have e : ∀ i, c' i = ∑ k, (cf (Sum.inr i) k : ℂ) * w k := fun i => hu (Sum.inr i)
    simp only [e, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    calc ∑ i, (cf (Sum.inr i) k : ℂ) * w k * T.ev (o.sec (o.pr x)) (G i)
        = w k * ∑ i, (cf (Sum.inr i) k : ℂ) * secMapMul o (G i) (o.pr x) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [secMapMul]; ring
      _ = 0 := by rw [hc k, mul_zero]
  obtain ⟨k, hk⟩ := hInrDistinct_5
  have supportEqUpdate : ∀ q : AlgebraicNumbersImpl, T.matrixInProof_16 0 (algebraMap AlgebraicNumbersImpl T.R q) := fun q s x => by simp
  have hg' : T.matrixInProof_16 j (∑ i, algebraMap AlgebraicNumbersImpl T.R (cf (Sum.inr i) k) * G i) :=
    matrixMembership_52 _ fun i => zero_add j ▸ matrixInProof_483 (supportEqUpdate _) (hG i).1
  have hf' : T.matrixInProof_16 j (∑ i, algebraMap AlgebraicNumbersImpl T.R (cf (Sum.inl i) k) * F i) :=
    matrixMembership_52 _ fun i => zero_add j ▸ matrixInProof_483 (supportEqUpdate _) (hF i).1
  have hAlgebraicNumbers_3 : ∀ {ι' : Type} [Fintype ι'] (q : ι' → AlgebraicNumbersImpl) (H : ι' → T.R) (y' : MatrixMvPolynomialCondition D.n ℝ),
      secMapMul o (∑ i, algebraMap AlgebraicNumbersImpl T.R (q i) * H i) y' = ∑ i, (q i : ℂ) * secMapMul o (H i) y' := by
    intro ι' _ q H y'; simp [secMapMul, map_sum, map_mul]
  have HE : ∀ q, T.φ (polynomialEqMvPolynomial q) = T.ι (algebraMap AlgebraicNumbersImpl T.R q) := fun q => by rw [(qIdentity q).1.2.2.2, map_one, div_one]
  have coeffIffRange : MatrixMapNeZeroIffCondition (∑ i, polynomialEqMvPolynomial (cf (Sum.inr i) k) * bG i) j (∑ i, algebraMap AlgebraicNumbersImpl T.R (cf (Sum.inr i) k) * G i) (m.z padicAlgCl_21 ^ j) :=
    ⟨hg', hZImpl, SubalgebraAddBoundMatrixIdentityData, by simp only [map_sum, map_mul, HE, fun i => (hbG i).2.2.2]; rw [sumIdentity_486]⟩
  have ratFuncEqTop : MatrixMapNeZeroIffCondition (∑ i, polynomialEqMvPolynomial (cf (Sum.inl i) k) * bindEqAlgebraMap i) j (∑ i, algebraMap AlgebraicNumbersImpl T.R (cf (Sum.inl i) k) * F i) (m.z padicAlgCl_21 ^ j) :=
    ⟨hf', hZImpl, SubalgebraAddBoundMatrixIdentityData, by simp only [map_sum, map_mul, HE, fun i => (hbF i).2.2.2]; rw [sumIdentity_486]⟩
  have hSubEqZeroIdentity_2 := sub_eq_zero.1 (hInrIdentity_28 k)
  have mvPolynomialInProof_10 : T.ev x (∑ i, algebraMap AlgebraicNumbersImpl T.R (cf (Sum.inr i) k) * G i) ≠ 0 := fun h0 => hk (by
    rw [← hAlgebraicNumbers_3, hs hg', h0, mul_zero])
  have singleIdentity := congrArg T.φ hSubEqZeroIdentity_2
  rw [map_mul, ratFuncEqTop.2.2.2, coeffIffRange.2.2.2] at singleIdentity
  have basicOpenInProof_2 := valueNeZero_461 SubalgebraAddBoundMatrixIdentityData
  have v1 := matrixCondition_85 o μ _ coeffIffRange _ hy subringInProof_117
  have v2 := matrixCondition_85 o μ _ ratFuncEqTop _ hy subringInProof_117
  rw [← hSubEqZeroIdentity_2, map_mul] at v2
  have v3 := (h.mul hy v1).2.symm.trans v2.2
  rw [hs hg', hs hf', hs hZImpl, mul_div_mul_left _ _ (pow_ne_zero _ s.ne_zero),
    mul_div_mul_left _ _ (pow_ne_zero _ s.ne_zero), ← mul_div_assoc, div_left_inj' (by simpa using addSubgroupSized)] at v3
  refine ⟨j, _, fun g' hAlgebraicIndependentEqBy => ?_, _, fun g' hAlgebraicIndependentEqBy => ?_, hf', hg', mvPolynomialInProof_10, ?_, v3⟩
  · rw [Subgroup.mem_bot] at hAlgebraicIndependentEqBy; subst hAlgebraicIndependentEqBy; simp
  · rw [Subgroup.mem_bot] at hAlgebraicIndependentEqBy; subst hAlgebraicIndependentEqBy; simp
  · rw [← mul_div_assoc, div_left_inj' basicOpenInProof_2] at singleIdentity
    exact singleIdentity
end

theorem matIdentity_5
    (co : ∀ {T : subgroupInProof} {D : Dt} (o : SubgroupMatRangeMatData T D) (C : D.BaseBaseIsAlgebraicYData) (m : T.AlgebraicNumbersMatrixIntermediate), Is o 1 C 3 m → ∀ (K : GaloisActionOnPoints.HasDerivAtCondition D) (μ : IdealMembershipIsOpenIsCompactData K)
      (ψ : T.F →+* μ.M), (∀ x a z, Val ⊥ x a z → ψ a ∈ μ.O (o.pr x) ∧ μ.val (o.pr x) (ψ a) = z) → ∀ n (a : subalgebraInProof_5 m n),
        ∃ c : LstSubgroupCondition μ n, (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) ∧ ∀ x, a.subalgebraInProof x → c.CoeffEvalCondition (o.pr x))
    (cm : ∀ {T : subgroupInProof} {D : Dt} (o : SubgroupMatRangeMatData T D) (C : D.BaseBaseIsAlgebraicYData) (m : T.AlgebraicNumbersMatrixIntermediate), Is o 1 C 3 m → ∀ x, D.FiniteDimensionalStarCondition (o.pr x) → AlgImpl x) :
    SubsemiringDepSubmoduleCondition := by
  intro T D o C m hm K μ
  exact ⟨toFunMapOne_18 o μ, ⟨fun x a z => ⟨fun h => mapZeroEqDivOfMulEq o μ h, fun h => valInProof_30 o μ hm h⟩,
    fun ι _ z a li h0 => aEqZero_47 o μ ι z a li h0, fun g π hπ => matIdentity_9 o μ g π hπ,
    fun x a ha hinv => valNeSubmodule o μ hm x a ha hinv, fun n a => co o C m hm K μ _ (fun x a z h => mapZeroEqDivOfMulEq o μ h) n a,
    fun x h => cm o C m hm x h, subMembershipIdentity_36 hm⟩⟩

theorem matIdentityLieClosure (wz : AdelicGaloisAction.MinpolyIdentityPderivDivisibility) (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (lieClosure : F.LieClosureCondition) (mkHu : F.CardMvPolynomialCondition) : SubsemiringDepSubmoduleCondition :=
  matIdentity_5 (fun _ _ _ hm _ _ _ polynomialMvPolynomial_3 n a => CharZeroSubmoduleCondition.co hm polynomialMvPolynomial_3 fullCondition_2 wz n a)
    (fun _ _ _ hm x h => IsClosedDiagonalContinuousAtTheory.comapIffValuation_2 auImpl lieClosure mkHu (by norm_num) (by norm_num) hm x h)

end PureShimura.IntegralLieConnections
