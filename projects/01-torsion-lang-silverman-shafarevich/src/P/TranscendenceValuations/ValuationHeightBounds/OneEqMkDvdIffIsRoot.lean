import P.TranscendenceValuations.ValuationHeightBounds.DetLogIff
set_option autoImplicit false

noncomputable section
namespace UniformPoints.OptOneEqMkTheory
open Polynomial IntermediateField FunctionFieldHeights
variable {k E L ν : Type} [Field k] [Field E] [Algebra k E] [Field L] [Algebra k L] {ψ : E}

theorem totalDegreeEqAeval {a : E} (ha : a ∈ k⟮ψ⟯) (c : k) :
    ∃ p q : k[X], a * aeval ψ q = aeval ψ p ∧ aeval ψ q ≠ 0 ∧ (p.eval c = 0 → q.eval c ≠ 0) := by
  classical
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k a).1 ha
  by_cases h : aeval ψ s = 0
  · exact ⟨0, 1, by simp [h], by simp, by simp⟩
  obtain ⟨p, q, hp, hq, u⟩ := extract_gcd r s
  generalize gcd r s = g at hp hq
  subst hp hq
  rw [map_mul] at h
  refine ⟨p, q, ?_, right_ne_zero_of_mul h, fun a b =>
    not_isUnit_X_sub_C c (isUnit_of_dvd_unit (dvd_gcd (dvd_iff_isRoot.2 a) (dvd_iff_isRoot.2 b)) u)⟩
  rw [map_mul, map_mul, mul_div_mul_left _ _ (left_ne_zero_of_mul h), div_mul_cancel₀ _ (right_ne_zero_of_mul h)]

theorem valuationEqAeval (N : MvPolynomial ν k⟮ψ⟯) : ∃ (P : (MvPolynomial ν k)[X]) (q : k[X]), aeval ψ q ≠ 0 ∧ ∀ x : ν → k,
    aeval ψ (P.map (MvPolynomial.eval x)) = aeval ψ q * (MvPolynomial.eval (fun j => algebraMap k k⟮ψ⟯ (x j)) N : k⟮ψ⟯) := by
  have mm : ∀ (q : k[X]) (x : ν → k), (q.map MvPolynomial.C).map (MvPolynomial.eval x) = q := fun q x =>
    Polynomial.ext fun i => by rw [coeff_map, coeff_map, MvPolynomial.eval_C]
  induction N using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨p, q, h, q0, -⟩ := totalDegreeEqAeval a.2 0
    exact ⟨p.map MvPolynomial.C, q, q0, fun x => by rw [mm, MvPolynomial.eval_C, ← h, mul_comm]⟩
  | add N N' h h' =>
    obtain ⟨P, q, q0, h⟩ := h
    obtain ⟨P', q', hRightNeZeroOfMulDistinct, h'⟩ := h'
    refine ⟨q'.map MvPolynomial.C * P + q.map MvPolynomial.C * P', q * q', by rw [map_mul]; exact mul_ne_zero q0 hRightNeZeroOfMulDistinct, fun x => ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, mm, mm, map_add, map_mul, map_mul, h, h', map_add, map_mul,
      AddMemClass.coe_add]
    ring
  | mul_X N j h =>
    obtain ⟨P, q, q0, h⟩ := h
    refine ⟨P * C (MvPolynomial.X j), q, q0, fun x => ?_⟩
    rw [Polynomial.map_mul, map_C, map_mul, h, aeval_C, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, mul_assoc]
    rfl

theorem monicEqAlgebraMap (hψ : Transcendental k ψ) (f : (ν → k) → E) (n : ℕ) : ∀ (P : (MvPolynomial ν k)[X]) (l : E), P.natDegree = n → P ≠ 0 →
    (∀ x, aeval ψ (P.map (MvPolynomial.eval x)) = l * f x) → ∃ (P : (MvPolynomial ν k)[X]) (l : E),
      (∀ x, aeval ψ (P.map (MvPolynomial.eval x)) = l * f x) ∧ ∀ c, P.eval (MvPolynomial.C c) ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P l d P0 h
    by_cases z : ∀ c, P.eval (MvPolynomial.C c) ≠ 0
    · exact ⟨P, l, h, z⟩
    obtain ⟨c, z⟩ := not_forall.1 z
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 (not_not.1 z)
    have n0 : ψ - algebraMap k E c ≠ 0 := sub_ne_zero.2 fun e => hψ (e ▸ isAlgebraic_algebraMap c)
    refine ih _ ?_ Q (l / (ψ - algebraMap k E c)) rfl (right_ne_zero_of_mul P0) fun x => ?_
    · rw [← d, natDegree_mul (X_sub_C_ne_zero _) (right_ne_zero_of_mul P0), natDegree_X_sub_C]
      omega
    · rw [div_mul_eq_mul_div, ← h, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, MvPolynomial.eval_C, map_mul, map_sub,
        aeval_X, aeval_C, mul_div_cancel_left₀ _ n0]

theorem mvPolynomialEqNorm [FiniteDimensional k E] [Fintype ν] (α : ν → E) :
    ∃ N : MvPolynomial ν k, ∀ x : ν → k, MvPolynomial.eval x N = Algebra.norm k (∑ j, x j • α j) := by
  let b := Module.finBasis k E
  refine ⟨(Matrix.of fun a c => ∑ j, MvPolynomial.X j * MvPolynomial.C (Algebra.leftMulMatrix b (α j) a c)).det, fun x => ?_⟩
  rw [RingHom.map_det, Algebra.norm_eq_matrix_det b]
  congr 1
  ext a c
  simp [Matrix.sum_apply]

theorem overSpec (k E : Type) [Field k] [Field E] [Algebra k E] [CharZero k] [FiniteDimensional k E] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (s : Fin (Module.finrank k E) → E →ₐ[k] L), FiniteDimensional k L ∧
      ∀ y, algebraMap k L (Algebra.norm k y) = ∏ i, s i y := by
  let e := (Fintype.equivFinOfCardEq (AlgHom.card k E (AlgebraicClosure k))).symm
  refine ⟨normalClosure k E (AlgebraicClosure k), inferInstance, inferInstance,
    fun i => (normalClosure.algHomEquiv k E _).symm (e i), inferInstance, fun y => Subtype.ext ?_⟩
  rw [IntermediateField.coe_prod]
  exact (Algebra.norm_eq_prod_embeddings k _ y).trans (e.prod_comp fun s => s y).symm

theorem powIffCast (φ : E →ₐ[k] L) (hψ : Transcendental k ψ) [Algebra k⟮ψ⟯ L] [FiniteDimensional k⟮ψ⟯ L]
    (h : ∀ a : k⟮ψ⟯, algebraMap _ L a = φ a) : IrreducibleSubmoduleCondition k L := by
  have m : ∀ a : k⟮ψ⟯, algebraMap _ L a ∈ k⟮φ ψ⟯ := fun a => by
    rw [h, ← Set.image_singleton, ← adjoin_map]
    exact ⟨a, a.2, rfl⟩
  let _ : Algebra k⟮ψ⟯ k⟮φ ψ⟯ := ((algebraMap k⟮ψ⟯ L).codRestrict _ m).toAlgebra
  have : IsScalarTower k⟮ψ⟯ k⟮φ ψ⟯ L := .of_algebraMap_eq fun _ => rfl
  exact ⟨φ ψ, fun z => hψ ((isAlgebraic_algHom_iff φ φ.injective).1 z), Module.Finite.of_restrictScalars_finite k⟮ψ⟯ _ _⟩

theorem g0Impl {v : PlaceImpl k E} {u : E} {a : k} (h : v.WithTopCondition (u - algebraMap k E a) 1) : v.WithTopCondition u 0 := by
  simpa using (h.mono zero_le_one).add (v.algebraMapInProof_4 a)

def submoduleInProof_2 (v : PlaceImpl k E) : Subalgebra k (E × k) where
  carrier := {x | v.WithTopCondition (x.1 - algebraMap k E x.2) 1}
  mul_mem' {x y} hx hy := by
    have := ((g0Impl hx).mul hy).add ((v.algebraMapInProof_4 y.2).mul hx)
    rw [zero_add] at this
    refine (congrArg (v.WithTopCondition · 1) ?_).mp this
    rw [Prod.fst_mul, Prod.snd_mul, map_mul]
    ring
  add_mem' {x y} hx hy := by
    refine (congrArg (v.WithTopCondition · 1) ?_).mp (PlaceImpl.WithTopCondition.add hx hy)
    rw [Prod.fst_add, Prod.snd_add, map_add]
    ring
  algebraMap_mem' c := (congrArg (v.WithTopCondition · 1) (sub_self _)).mpr (v.genInProof_2 1)

variable {v : PlaceImpl k E}
theorem submoduleEqM {u u' : E} {a b : k} (h : (u, a) ∈ submoduleInProof_2 v) (h' : (u', b) ∈ submoduleInProof_2 v) (e : u = u') : a = b := by
  have : v.WithTopCondition (u' - u - algebraMap k E (b - a)) 1 := sub_mem h' h
  rw [e, sub_self, zero_sub, ← map_neg, v.algebraMapIff_6, neg_sub] at this
  exact sub_eq_zero.1 this

theorem residueEqZero {ι : Type} [Fintype ι] {u : ι → E} {a : ι → k} (h : ∀ i, (u i, a i) ∈ submoduleInProof_2 v) : (∏ i, u i, ∏ i, a i) ∈ submoduleInProof_2 v := by
  rw [prod_mk_prod]
  exact prod_mem fun i _ => h i

theorem aevalMemSubmodule {c : k} (h : (ψ, c) ∈ submoduleInProof_2 v) (p : k[X]) : (aeval ψ p, p.eval c) ∈ submoduleInProof_2 v := by
  have : (aeval ψ p, p.eval c) = aeval (ψ, c) p :=
    Prod.ext (aeval_algHom_apply (AlgHom.fst k E k) (ψ, c) p)
      ((coe_aeval_eq_eval c ▸ rfl : p.eval c = aeval c p).trans (aeval_algHom_apply (AlgHom.snd k E k) (ψ, c) p))
  rw [this]
  exact Algebra.adjoin_le (Set.singleton_subset_iff.2 h) (aeval_mem_adjoin_singleton k _)

theorem starIdentity {w : PlaceImpl k E} {c : k} {a : E} (h : (ψ, c) ∈ submoduleInProof_2 v) (h' : (ψ, c) ∈ submoduleInProof_2 w) (ha : a ∈ k⟮ψ⟯) (z : (a, 0) ∈ submoduleInProof_2 v)
    (o : (a, 1) ∈ submoduleInProof_2 w) : False := by
  obtain ⟨p, q, e, -, n⟩ := totalDegreeEqAeval ha c
  have p0 := (submoduleEqM (aevalMemSubmodule h p) (mul_mem z (aevalMemSubmodule h q)) e.symm).trans (zero_mul _)
  exact n p0 ((one_mul _).symm.trans ((submoduleEqM (mul_mem o (aevalMemSubmodule h' q)) (aevalMemSubmodule h' p) e).trans p0))

variable [IsAlgClosed k] [CharZero k] [IrreducibleSubmoduleCondition k E]
theorem algebraMapEqSingle {ι : Type} [Fintype ι] {u : ι → E} (h : ∀ i, v.WithTopCondition (u i) 0) {j : ι} (z : (u j, 0) ∈ submoduleInProof_2 v) : (∏ i, u i, 0) ∈ submoduleInProof_2 v := by
  choose a ha using fun i => v.bNeMvPolynomial (h i)
  have := residueEqZero (v := v) ha
  rwa [Finset.prod_eq_zero (f := a) (Finset.mem_univ j) (submoduleEqM (ha j) z rfl)] at this

theorem idealEqLog [Fintype ν] (v : PlaceImpl k E) {α : ν → E} (h : α ≠ 0) : ∃ (e : E) (t : ν → k), t ≠ 0 ∧ ∀ j, (e * α j, t j) ∈ submoduleInProof_2 v := by
  obtain ⟨i, i0, hi⟩ := v.valuationIdentityDistinct_3 h
  choose t ht using fun j => v.bNeMvPolynomial (u := (α i)⁻¹ * α j) (by simpa [hi] using (v.valuationIdentity_16 (α i)⁻¹).mul (v.placeNegNeg α j))
  exact ⟨_, t, fun z => one_ne_zero ((submoduleEqM (one_mem (submoduleInProof_2 v)) (ht i) (inv_mul_cancel₀ i0).symm).trans (congrFun z i)), ht⟩

theorem totalDegreeEqAeval_2 (hψ : Transcendental k ψ) {w : PlaceImpl k E} (n : w ≠ v) (h : w.WithTopCondition ψ 0) (h' : v.WithTopCondition ψ 0) :
    ∃ z, (∀ v : PlaceImpl k E, v.WithTopCondition ψ 0 → v.WithTopCondition z 0) ∧ (z, 1) ∈ submoduleInProof_2 w ∧ (z, 0) ∈ submoduleInProof_2 v := by
  obtain ⟨u, hu⟩ := not_forall.1 fun a => n (PlaceImpl.sIdentity_3 a)
  obtain ⟨u1, primrecGtUnpair⟩ := Classical.not_imp.1 hu
  obtain ⟨b, z, ib, isIntegralInProof, z1Impl, e⟩ := w.isHomogeneousNeAeval hψ h u1
  refine ⟨z, fun v hvImpl => v.valuationSubringInProof_31 hvImpl isIntegralInProof, (congrArg (fun x => w.WithTopCondition (z - x) 1) (map_one (algebraMap k E))).mpr z1Impl, ?_⟩
  have := PlaceImpl.WithTopCondition.aInProof (m := -1) (n := 1) (e ▸ v.valuationSubringInProof_31 h' ib) primrecGtUnpair
  exact (congrArg (v.WithTopCondition · 1) (by simp)).mp this

variable [IrreducibleSubmoduleCondition k L]
theorem up (φ : E →ₐ[k] L) (W : PlaceImpl k L) {u : E} {a : k} : (φ u, a) ∈ submoduleInProof_2 W ↔ (u, a) ∈ submoduleInProof_2 (finrankBound φ W) := by
  have := finrankBoundIff_3 φ W (u - algebraMap k E a)
  rwa [map_sub, φ.commutes] at this

theorem sMemEval (hψ : Transcendental k ψ) {n : ℕ} (s : Fin n → E →ₐ[k] L) (i₀ : Fin n) (hs : ∀ i, s i ψ = s i₀ ψ) (N : E → k⟮ψ⟯)
    (hN : ∀ y, s i₀ (N y) = ∏ i, s i y) [Fintype ν] {α : ν → E} (α0 : α ≠ 0) (c : k) (R : MvPolynomial ν k) (intermediateFieldFrame : R ≠ 0) (l : E)
    (p : (ν → k) → k[X]) (hp : ∀ x, aeval ψ (p x) = l * N (∑ j, x j • α j)) (hR : ∀ x, (p x).eval c = MvPolynomial.eval x R) :
    ∃ (v : Fin n → PlaceImpl k E) (t : Fin n → ν → k), R = ∏ i, ∑ j, MvPolynomial.C (t i j) * MvPolynomial.X j ∧
      Set.range v = {w | w.WithTopCondition (ψ - algebraMap k E c) 1} ∧ ∀ i, t i ≠ 0 ∧ ∃ e : E, ∀ j, (e * α j, t i j) ∈ submoduleInProof_2 (v i) := by
  classical
  have hA : ∀ W i, (ψ, c) ∈ submoduleInProof_2 (finrankBound (s i₀) W) → (ψ, c) ∈ submoduleInProof_2 (finrankBound (s i) W) := fun W i h => (up _ W).1 (hs i ▸ (up _ W).2 h)
  obtain ⟨w₀, h₀⟩ := existsPlaceAlgebraMap (fun _ : Unit => ψ) (fun _ => c) ⟨(), hψ⟩ fun A z => by
    rw [(algebraicIndependent_unique_type_iff.2 hψ).eq_zero_of_aeval_eq_zero A z, map_zero]
  obtain ⟨W, rfl⟩ := surjectiveFinrankBound (s i₀) w₀
  replace h₀ := fun i => hA W i (h₀ ())
  choose e t t0 ht using fun i => idealEqLog (finrankBound (s i) W) α0
  obtain ⟨Q, hQ⟩ : ∃ Q : MvPolynomial ν k, Q = ∏ i, ∑ j, MvPolynomial.C (t i j) * MvPolynomial.X j := ⟨_, rfl⟩
  have LatticeSubmoduleCondition : Q ≠ 0 := hQ ▸ Finset.prod_ne_zero_iff.2 fun i _ z => t0 i (funext fun j => by
    simpa [Pi.single_apply] using congrArg (MvPolynomial.eval (Pi.single j 1)) z)
  have a1 : ∀ x : ν → k, ((∏ i, s i (e i)) * s i₀ (N (∑ j, x j • α j)), MvPolynomial.eval x Q) ∈ submoduleInProof_2 W := fun x => by
    rw [hN, ← Finset.prod_mul_distrib, hQ, map_prod]
    refine residueEqZero fun i => ?_
    rw [← map_mul, up, Finset.mul_sum, map_sum, prod_mk_sum]
    refine sum_mem fun j _ => (congrArg (· ∈ submoduleInProof_2 _) ?_).mp (Subalgebra.smul_mem _ (ht i j) (x j))
    simp [mul_comm]
  have a2 : ∀ x : ν → k, (s i₀ l * s i₀ (N (∑ j, x j • α j)), MvPolynomial.eval x R) ∈ submoduleInProof_2 W := fun x => by
    rw [← map_mul, ← hp, ← hR, up]
    exact aevalMemSubmodule (h₀ i₀) _
  obtain ⟨x₀, hx⟩ := not_forall.1 fun z => mul_ne_zero LatticeSubmoduleCondition intermediateFieldFrame (MvPolynomial.funext z)
  rw [map_mul, map_zero] at hx
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (MvPolynomial.eval x₀ R / MvPolynomial.eval x₀ Q) i₀.pos
  have z0 : z ≠ 0 := fun y => div_ne_zero (right_ne_zero_of_mul hx) (left_ne_zero_of_mul hx) (by rw [← hz, y, zero_pow i₀.pos.ne'])
  refine ⟨fun i => finrankBound (s i) W, fun i => z • t i, MvPolynomial.funext fun x => ?_,
    (Set.range_subset_iff.2 h₀).antisymm fun w hw => by_contra fun no => ?_, fun i => ⟨smul_ne_zero z0 (t0 i), z • e i, fun j => ?_⟩⟩
  · have : MvPolynomial.eval x Q * MvPolynomial.eval x₀ R = MvPolynomial.eval x₀ Q * MvPolynomial.eval x R :=
      submoduleEqM (mul_mem (a1 x) (a2 x₀)) (mul_mem (a1 x₀) (a2 x)) (by ring)
    rw [← mul_div_cancel_left₀ (MvPolynomial.eval x R) (left_ne_zero_of_mul hx), ← this, mul_div_assoc, ← hz, hQ]
    simp [← Finset.mul_sum, mul_assoc, Finset.prod_mul_distrib, mul_comm (z ^ n)]
  · choose y y0Impl y1Impl y2 using fun i => totalDegreeEqAeval_2 hψ (fun q => no ⟨i, q.symm⟩) (g0Impl hw) (g0Impl (h₀ i))
    obtain ⟨W', rfl⟩ := surjectiveFinrankBound (s i₀) w
    have yi : ∀ v : PlaceImpl k E, v.WithTopCondition ψ 0 → v.WithTopCondition (1 - ∏ i, y i) 0 := fun v hvImpl =>
      v.nonunitsIff.intermediateFieldGt (by simpa using PlaceImpl.WithTopCondition.inlMemInr (s := Finset.univ) fun i _ => y0Impl i v hvImpl)
    refine starIdentity hw (h₀ i₀) (N (1 - ∏ i, y i)).2 ((up _ _).1 ?_) ((up _ _).1 ?_) <;> rw [hN]
    · refine algebraMapEqSingle (fun i => (finrankBoundIff_4 _ _ _).2 (yi _ (g0Impl (hA W' i hw)))) (j := i₀) ((up _ _).2 ?_)
      simpa [Prod.one_eq_mk] using sub_mem (one_mem _) (residueEqZero y1Impl)
    · have := residueEqZero (v := W) (u := fun i => s i (1 - ∏ i, y i)) (a := fun _ => 1) fun i => (up _ _).2 (by
        simpa [Prod.one_eq_mk] using sub_mem (one_mem _) (algebraMapEqSingle (fun j => y0Impl j _ (g0Impl (h₀ i))) (y2 i)))
      rwa [Finset.prod_const_one] at this
  · rw [smul_mul_assoc]
    exact Subalgebra.smul_mem _ (ht i j) z

theorem rangeEqIdeal (hψ : Transcendental k ψ) [Fintype ν] {α : ν → E} (α0 : α ≠ 0) : ∃ P : (MvPolynomial ν k)[X], ∀ c : k,
    ∃ (v : Fin (asIdealEqP k ψ) → PlaceImpl k E) (t : Fin (asIdealEqP k ψ) → ν → k),
      P.eval (MvPolynomial.C c) = ∏ i, ∑ j, MvPolynomial.C (t i j) * MvPolynomial.X j ∧
      Set.range v = {w | w.WithTopCondition (ψ - algebraMap k E c) 1} ∧ ∀ i, t i ≠ 0 ∧ ∃ e : E, ∀ j, (e * α j, t i j) ∈ submoduleInProof_2 (v i) := by
  classical
  have := finiteDimensionalInProof_2 hψ
  have : CharZero k⟮ψ⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  obtain ⟨N, hN⟩ := mvPolynomialEqNorm (k := k⟮ψ⟯) α
  obtain ⟨P, q, q0, hP⟩ := valuationEqAeval N
  simp only [hN, algebraMap_smul] at hP
  obtain ⟨j, hj⟩ := Function.ne_iff.1 α0
  obtain ⟨P, l, hP, P0⟩ := monicEqAlgebraMap hψ _ _ P _ rfl (fun z => by
    have := hP (Pi.single j 1)
    rw [z, Polynomial.map_zero, map_zero] at this
    exact hj (by simpa [q0, Pi.single_apply] using this)) hP
  obtain ⟨L, _, _, s, _, hs⟩ := overSpec k⟮ψ⟯ E
  let _ : Algebra k L := ((algebraMap k⟮ψ⟯ L).comp (algebraMap k _)).toAlgebra
  have : IsScalarTower k k⟮ψ⟯ L := .of_algebraMap_eq fun _ => rfl
  let i₀ : Fin (asIdealEqP k ψ) := ⟨0, finrankBound_5 hψ⟩
  have := powIffCast ((s i₀).restrictScalars k) hψ fun a => ((s i₀).commutes a).symm
  exact ⟨P, fun c => sMemEval hψ (fun i => (s i).restrictScalars k) i₀
    (fun i => ((s i).commutes (AdjoinSimple.gen k ψ)).trans ((s i₀).commutes (AdjoinSimple.gen k ψ)).symm) (Algebra.norm k⟮ψ⟯)
    (fun y => ((s i₀).commutes _).trans (hs y)) α0 c _ (P0 c) l _ hP fun x => by
      rw [eval_map, ← eval₂_at_apply, MvPolynomial.eval_C]⟩

omit [IsAlgClosed k] [CharZero k] in
theorem opt (c : k) (P : (MvPolynomial ν k)[X]) : MvPolynomial.aeval (fun o : Option ν => o.elim (MvPolynomial.C c) MvPolynomial.X)
    ((MvPolynomial.optionEquivLeft k ν).symm P) = P.eval (MvPolynomial.C c) := by
  obtain ⟨R, rfl⟩ := (MvPolynomial.optionEquivLeft k ν).surjective P
  rw [AlgEquiv.symm_apply_apply]
  induction R using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.optionEquivLeft_C]
  | add p q hp hq => rw [map_add, map_add, eval_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, map_mul, eval_mul, hp]
    cases o <;> simp [MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some]
end UniformPoints.OptOneEqMkTheory
