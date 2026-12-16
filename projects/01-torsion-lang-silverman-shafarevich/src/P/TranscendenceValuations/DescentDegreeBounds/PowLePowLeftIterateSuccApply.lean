import P.TranscendenceValuations.NumberFieldDescent.UncurryAck
import P.TranscendenceValuations.DescentDegreeBounds.UncurryTotalDegree
import P.TranscendenceValuations.DescentDegreeBounds.BoundedDegreeSumAlgEquiv
import P.TranscendenceValuations.DescentDegreeBounds.DPosBind
import P.TranscendenceValuations.DescentDegreeBounds.SupportEqAlgebraMap
set_option autoImplicit false

namespace SmallPointsDescent.P
end SmallPointsDescent.P
namespace SmallPointsDescentNumberField.P
open SmallPointsDescent SmallPointsDescent.P
variable [matrixInProof_40]
open MvPolynomial hiding funext
open ValuationHeightToolkit FunctionFieldHeights UniformBoundedness EffectiveElimination Arithmetic.V.EffectiveForm EffectiveElimination.C.SumAlgEquivSumAssocTheory Finset
noncomputable section
attribute [local irreducible] EffectiveElimination.iteratedTower
variable {A B : Type} {M e : ℕ}
theorem mapSumMapMulGt_2 [CommRing A] [CommRing B] (φ : A →+* B) (c : (Fin (M + 1) → Fin (e + 1)) → A) (x : Fin (M + 1) → A) :
    φ (subringInProof_8 c x) = subringInProof_8 (fun μ => φ (c μ)) fun l => φ (x l) := by
  simp only [subringInProof_8, map_sum, map_mul, apply_ite φ, map_prod, map_pow, map_zero]
theorem aevalEqAlgebraMap_6 [Field A] [CommRing B] [Algebra A B] (c : (Fin (M + 1) → Fin (e + 1)) → A) (x : Fin (M + 1) → B) :
    aeval x (C.vEqZero c) = subringInProof_8 (fun μ => algebraMap A B (c μ)) x := by
  simp only [C.vEqZero, subringInProof_8, ProjectiveDynamics.aevalEqZero, map_sum, map_smul, Algebra.smul_def, apply_ite (aeval x), map_prod, map_pow, map_zero, aeval_X,
    map_mul, AlgHom.commutes]
theorem isHomogeneousInProof_10 [Field A] (c : (Fin (M + 1) → Fin (e + 1)) → A) : (C.vEqZero c).IsHomogeneous e :=
  (homogeneousSubmodule _ A e).sum_mem fun μ _ => (homogeneousSubmodule _ A e).smul_mem _ (ProjectiveDynamics.isHomogeneousInProof_5 μ)
theorem valuationLeValueGroup [Field A] (O : ValuationSubring A) {c : (Fin (M + 1) → Fin (e + 1)) → A} (h : ∀ μ, c μ ∈ O) (x : Fin (M + 1) → A) :
    O.valuation (subringInProof_8 c x) ≤ valueGroupInProof O x ^ e := O.valuation.map_sum_le fun μ _ => by
  rw [map_mul]
  refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h μ))).trans ?_
  split_ifs with q
  · rw [map_prod]
    exact (prod_le_prod fun l _ => (map_pow _ _ _).trans_le (pow_le_pow_left' (UltrafilterTendstoAtTopRepData.valuationBound_26 O x l) _)).trans_eq
      ((prod_pow_eq_pow_sum _ _ _).trans (congrArg _ q))
  · exact (map_zero _).trans_le zero_le
theorem valueGroupEqValuation_2 [Field A] {ι : Type} [Fintype ι] [Nonempty ι] (O : ValuationSubring A) (x : ι → A) : ∃ i, valueGroupInProof O x = O.valuation (x i) :=
  (exists_mem_eq_sup univ univ_nonempty fun i => O.valuation (x i)).imp fun _ h => h.2

section
variable {σ τ τ' : Type} [Fintype τ] [Fintype τ'] {j m : ℕ} {P Q : MvPolynomial σ ℤ}
def BoundedDegreeCondition_3 (j m : ℕ) (P : MvPolynomial σ ℤ) : Prop := Bounded (T j m) P
theorem addLePow_7 {a b : ℕ} (p : a ≤ T j m) (q : b ≤ T j m) : a + b ≤ T (j + 1) m := cMFieldProperties 1 j ((Le.subInProof_2 p).add (Le.subInProof_2 q))
theorem transcendentalAlgebraMap {a b : ℕ} (p : a ≤ T j m) (q : b ≤ T j m) : a * b ≤ T (j + 1) m := cMFieldProperties 1 j ((Le.subInProof_2 p).mul (Le.subInProof_2 q))
theorem powBoundInProof_80 {a b : ℕ} (p : a ≤ T j m) (q : b ≤ T j m) : a ^ b ≤ T (j + 2) m := cMFieldProperties 2 j ((Le.subInProof_2 p).pow (Le.subInProof_2 q))
theorem tendstoAtTop {a : ℕ} (h : a ≤ m + 65536 := by omega) : a ≤ T j m := h.trans (xBound j _)
theorem BoundedDegreeCondition_3.up {i : ℕ} (p : BoundedDegreeCondition_3 j m P) (h : j ≤ i := by omega) : BoundedDegreeCondition_3 i m P := boundedDegree_14 (unfoldContainsSpecialLinearLe h le_rfl) p
theorem boundedDegreeMvPolynomial_23 (i : σ) : BoundedDegreeCondition_3 j m (X i) := boundedDegree_14 tendstoAtTop (boundedDegreeMvPolynomial_9 i)
theorem mvPolynomialInProof_199 : BoundedDegreeCondition_3 j m (1 : MvPolynomial σ ℤ) := boundedDegree_14 zero_le boundedDegreeMvPolynomial_10
theorem BoundedDegreeCondition_3.mul (p : BoundedDegreeCondition_3 j m P) (q : BoundedDegreeCondition_3 j m Q) : BoundedDegreeCondition_3 (j + 1) m (P * Q) := boundedDegree_14 (addLePow_7 le_rfl le_rfl) (boundedDegree_19 p q)
theorem BoundedDegreeCondition_3.intermediateFieldGt (p : BoundedDegreeCondition_3 j m P) (q : BoundedDegreeCondition_3 j m Q) : BoundedDegreeCondition_3 (j + 1) m (P - Q) := boundedDegree_14 (addLePow_7 le_rfl tendstoAtTop) (boundedDegree_23 p q)
theorem BoundedDegreeCondition_3.pow (p : BoundedDegreeCondition_3 j m P) {n : ℕ} (h : n ≤ T j m) : BoundedDegreeCondition_3 (j + 1) m (P ^ n) := boundedDegree_14 (transcendentalAlgebraMap h le_rfl) (boundedDegree_20 p n)
theorem boundedDegreeLeRfl {f : τ → MvPolynomial σ ℤ} (h : Fintype.card τ ≤ T j m) (p : ∀ i, BoundedDegreeCondition_3 j m (f i)) : BoundedDegreeCondition_3 (j + 1) m (∑ i, f i) :=
  boundedDegree_14 (addLePow_7 le_rfl h) (boundedDegreeCard_2 p).1
theorem cardMembership_3 {f : τ → MvPolynomial σ ℤ} (h : Fintype.card τ ≤ T j m) (p : ∀ i, BoundedDegreeCondition_3 j m (f i)) : BoundedDegreeCondition_3 (j + 1) m (∏ i, f i) :=
  boundedDegree_14 (transcendentalAlgebraMap h le_rfl) (boundedDegreeCard_2 p).2
theorem matrixDet_8 [DecidableEq τ] {f : τ → τ → MvPolynomial σ ℤ} (h : Fintype.card τ ≤ T j m) (p : ∀ i l, BoundedDegreeCondition_3 j m (f i l)) :
    BoundedDegreeCondition_3 (j + 2) m (Matrix.of f).det := boundedDegree_14 (transcendentalAlgebraMap (boxInProof h) (addLePow_7 le_rfl h)) (boundedDegreeCard_4 p)
theorem tSubsetS {n : ℕ} (h : n ≤ m + 65536 := by omega) : Fintype.card (Fin n) ≤ T j m := (Fintype.card_fin n).trans_le (tendstoAtTop h)
theorem addBound_67 [DecidableEq τ] (p : Fintype.card τ ≤ T j m) (q : Fintype.card τ' ≤ T j m) : Fintype.card (τ → τ') ≤ T (j + 2) m :=
  Fintype.card_fun.trans_le (powBoundInProof_80 q p)
theorem cardLeAdd_3 (p : Fintype.card τ ≤ T j m) (q : Fintype.card τ' ≤ T j m) : Fintype.card (τ × τ') ≤ T (j + 1) m :=
  (Fintype.card_prod _ _).trans_le (transcendentalAlgebraMap p q)
theorem sumEqCard_3 (p : Fintype.card τ ≤ T j m) (q : Fintype.card τ' ≤ T j m) : Fintype.card (τ ⊕ τ') ≤ T (j + 1) m :=
  Fintype.card_sum.trans_le (addLePow_7 p q)
theorem cardLeAdd_2 (p : Fintype.card τ ≤ T j m) : Fintype.card (Option τ) ≤ T (j + 1) m := Fintype.card_option.trans_le (addLePow_7 p tendstoAtTop)
theorem cardLeAdd_6 {ρ : Fin 2 → Type} [∀ a, Fintype (ρ a)] (p : ∀ a, Fintype.card (ρ a) ≤ T j m) : Fintype.card (Σ a, ρ a) ≤ T (j + 1) m :=
  (Fintype.card_sigma.trans (Fin.sum_univ_two _)).trans_le (addLePow_7 (p 0) (p 1))
theorem addBoundExacts (h : M ≤ m) (h' : e ≤ m + 9) {c : (Fin (M + 1) → Fin (e + 1)) → MvPolynomial σ ℤ} {x : Fin (M + 1) → MvPolynomial σ ℤ}
    (p : ∀ μ, BoundedDegreeCondition_3 j m (c μ)) (q : ∀ l, BoundedDegreeCondition_3 j m (x l)) : BoundedDegreeCondition_3 (j + 4) m (subringInProof_8 c x) := boundedDegreeLeRfl (addBound_67 (j := j + 1) tSubsetS tSubsetS) fun μ =>
  BoundedDegreeCondition_3.mul (j := j + 2) (p μ).up (by
    split_ifs
    exacts [cardMembership_3 tSubsetS fun l => (q l).pow (tendstoAtTop (by have := (μ l).2; omega)), boundedDegreeMvPolynomial_7])
end

theorem affineHeightBound_2 {ι ι' : Type} [Fintype ι] [Fintype ι'] (x : ι → AlgebraicClosureCarrier) (y : ι' → AlgebraicClosureCarrier) :
    affineHeightImpl (fun p : ι × ι' => x p.1 * y p.2) ≤ affineHeightImpl x + affineHeightImpl y := by
  by_cases h : x = 0 ∨ y = 0
  · rw [show (fun p : ι × ι' => x p.1 * y p.2) = fun _ => 0 from funext fun p => by rcases h with rfl | rfl <;> simp, affineHeightEqZero]
    exact add_nonneg (affineHeightNonneg _) (affineHeightNonneg _)
  · exact (affineHeightIdentity_3 (not_or.1 h).1 (not_or.1 h).2).le
theorem affineHeightBound_4 {ι : Type} [Fintype ι] (d : ℕ) (v : Fin d → ι → AlgebraicClosureCarrier) : affineHeightImpl (fun J : Fin d → ι => ∏ s, v s (J s)) ≤ ∑ s, affineHeightImpl (v s) := by
  induction d with
  | zero => exact ((congrArg affineHeightImpl (funext fun J => Fin.prod_univ_zero _)).trans (affineHeightEqZero 1)).trans_le (Fin.sum_univ_zero _).ge
  | succ d ih =>
    rw [show (fun J : Fin (d + 1) → ι => ∏ s, v s (J s)) = (fun p : ι × (Fin d → ι) => v 0 p.1 * ∏ s : Fin d, v s.succ (p.2 s)) ∘
      fun J => (J 0, fun s => J s.succ) from funext fun J => Fin.prod_univ_succ _, Fin.sum_univ_succ]
    exact (ModelEmbZetaZetaData.affineHeightBound _ _).trans ((affineHeightBound_2 (v 0) fun J : Fin d → ι => ∏ s : Fin d, v s.succ (J s)).trans
      (add_le_add le_rfl (ih fun s => v s.succ)))
theorem affineHeightBound_8 {d : ℕ} (b : Fin d → AlgebraicClosureCarrier) : affineHeightImpl (fun o : Option (Fin d) => o.elim 1 b) ≤ ∑ s, affineHeightImpl ![1, b s] := by
  refine le_trans (le_of_eq (congrArg affineHeightImpl (funext fun o => ?_))) ((ModelEmbZetaZetaData.affineHeightBound _ fun (o : Option (Fin d)) s =>
    if o = some s then 1 else 0).trans (affineHeightBound_4 d fun s => ![1, b s]))
  cases o <;> simp [apply_ite (Matrix.vecCons (1 : AlgebraicClosureCarrier) _)]
theorem affineHeightBound_6 {ι : Type} [Fintype ι] (t : AlgebraicClosureCarrier) (x : ι → AlgebraicClosureCarrier) : affineHeightImpl (t • x) ≤ affineHeightImpl x := by
  rcases eq_or_ne t 0 with rfl | h
  exacts [(congrArg affineHeightImpl (zero_smul _ _)).trans_le ((affineHeightEqZero 0).trans_le (affineHeightNonneg x)), (affineHeightIdentity x h).le]

variable {κ δ k j G m : ℕ} {U : ℝ} {D : IsSymmSubCondition M κ δ} (R : LowGenExceptionalUncurryData D k j G U)
theorem existsCastDivDivEqInvMul {x : SubmoduleSubringCarrier M} (h : x ∈ D.P G) {l} (z : x l ≠ 0) : ∃ y : Fin (M + 1) → NumberFieldFinrankCarrier, y l = 1 ∧ (fun l => (y l : AlgebraicClosureCarrier)) ∈ D.P G ∧
    x = x l • fun l => (y l : AlgebraicClosureCarrier) := by
  choose q hq using h.2.2.1
  have e : (fun i => ((q i / q l : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier)) = (x l)⁻¹ • x := funext fun i => by
    rw [Pi.smul_apply, hq i, hq l, smul_eq_mul, ← div_eq_inv_mul]; rfl
  refine ⟨fun i => q i / q l, div_self fun c => z (by rw [hq, c]; rfl), ⟨e ▸ smul_ne_zero (inv_ne_zero z) h.1,
    e ▸ MatrixMvPolynomialCondition_3.iBound_2 D.hom h.2.1 _, fun i => ⟨_, rfl⟩, ?_⟩, by rw [e, smul_inv_smul₀ z]⟩
  rw [e]
  exact D.submoduleInProof_173 (inv_ne_zero z) h.2.2.2
theorem powIdentity_57 [CommRing A] [CommRing B] (φ : A →+* B) (b : Fin R.s → A) (ν : ℕ) (x : Fin (M + 1) → A) :
    φ ∘ (fun x l => subringInProof_8 (b ∘ R.f l) x)^[ν] x = (fun x l => subringInProof_8 ((φ ∘ b) ∘ R.f l) x)^[ν] (φ ∘ x) :=
  ν.rec rfl fun ν i => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← i]
    exact funext fun _ => mapSumMapMulGt_2 φ _ _
theorem mapMulMapPowEq [CommRing A] [CommRing B] (φ : A →+* B) (w ν : ℕ) (v : Fin R.s ⊕ Fin m × Fin (M + 1) → A) (o) :
    φ (mulEqDiagonal R w ν v o) = mulEqDiagonal R w ν (φ ∘ v) o := by
  simp only [mulEqDiagonal, map_mul, map_pow, map_prod]
  exact congrArg₂ _ (congrArg (· ^ _) (o.1.rec (map_one φ) fun _ => rfl)) (prod_congr rfl fun i _ =>
    congrArg (· ^ w) (congrFun (powIdentity_57 R φ (v ∘ .inl) ν _) _))
theorem aevalInProof_5 [CommRing A] [Algebra ℤ A] (w ν : ℕ) (v : Fin R.s ⊕ Fin m × Fin (M + 1) → A) (o) : aeval (R := ℤ) v (mulEqDiagonal R w ν X o) = mulEqDiagonal R w ν v o :=
  (mapMulMapPowEq R (aeval v : MvPolynomial _ ℤ →ₐ[ℤ] A).toRingHom w ν X o).trans (congrArg (mulEqDiagonal R w ν · o) (funext (aeval_X v)))
attribute [local irreducible] BoundedDegreeCondition_3 subringInProof_8 in
theorem mvPolynomialInl_3 {n w ν : ℕ} (h : M + δ ≤ n) (h' : R.s ≤ n) (q : m ≤ n) (q' : ν ≤ n) (hw : w ≤ T 3 n) (o) :
    BoundedDegreeCondition_3 (4 * ν + 7) n (mulEqDiagonal R (m := m) w ν X o) := by
  obtain ⟨v, e, p⟩ : ∃ v : Fin R.s ⊕ Fin m × Fin (M + 1) → MvPolynomial _ ℤ, X = v ∧ ∀ a l, BoundedDegreeCondition_3 a n (v l) := ⟨X, rfl, fun _ => boundedDegreeMvPolynomial_23⟩
  have k1Impl : ∀ ν i l, BoundedDegreeCondition_3 (4 * ν + 3) n ((fun x l => subringInProof_8 (v ∘ .inl ∘ R.f l) x)^[ν] (fun l => v (.inr (i, l))) l) := fun ν i => by
    induction ν with
    | zero => exact fun _ => p _ _
    | succ ν ih =>
      intro l
      rw [Function.iterate_succ_apply']
      exact (addBoundExacts (c := v ∘ .inl ∘ R.f l) (by omega) (by omega) (fun _ => p _ _) ih).up
  have k2Impl : BoundedDegreeCondition_3 3 n (o.1.elim 1 (v ∘ .inl)) := by
    cases o.1
    exacts [mvPolynomialInProof_199, p _ _]
  have k3 : (R.s + 1) * δ ^ ν ≤ T 3 n := transcendentalAlgebraMap (j := 2) tendstoAtTop (powBoundInProof_80 (j := 0) tendstoAtTop tendstoAtTop)
  have k4 := cardMembership_3 (τ := Fin m) tSubsetS fun i => (k1Impl ν i (o.2 i)).pow (boxInProof hw)
  rw [e, mulEqDiagonal]
  exact (((k2Impl.pow k3).up (i := 4 * ν + 3 + 1 + 1)).mul k4).up
theorem valueGroupEqMax [Field A] (O : ValuationSubring A) (w ν : ℕ) (v : Fin R.s ⊕ Fin m × Fin (M + 1) → A) : valueGroupInProof O (mulEqDiagonal R w ν v) =
    max 1 (valueGroupInProof O (v ∘ .inl)) ^ ((R.s + 1) * δ ^ ν) * ∏ i, valueGroupInProof O ((fun x l => subringInProof_8 (v ∘ .inl ∘ R.f l) x)^[ν] fun l => v (.inr (i, l))) ^ w := by
  rw [← subIff.valueGroupEqMax_2]
  obtain ⟨o, p⟩ := valueGroupEqValuation_2 O fun o : Option (Fin R.s) => o.elim 1 (v ∘ .inl)
  choose J q using fun i => valueGroupEqValuation_2 O ((fun x l => subringInProof_8 (v ∘ .inl ∘ R.f l) x)^[ν] fun l => v (.inr (i, l)))
  refine le_antisymm (Finset.sup_le fun u _ => ?_) (le_trans (le_of_eq ?_) (UltrafilterTendstoAtTopRepData.valuationBound_26 O _ (o, J))) <;>
    simp only [mulEqDiagonal, map_mul, map_pow, map_prod]
  · exact mul_le_mul' (pow_le_pow_left' (UltrafilterTendstoAtTopRepData.valuationBound_26 O (fun o : Option (Fin R.s) => o.elim 1 (v ∘ .inl)) u.1) _)
      (prod_le_prod fun i _ => pow_le_pow_left' (UltrafilterTendstoAtTopRepData.valuationBound_26 O _ _) _)
  · rw [p, prod_congr rfl fun i _ => congrArg (· ^ w) (q i)]
theorem powIdentity_126 {k' G' : ℕ} (ok : D.SubringLamCondition k' G') {x : SubmoduleSubringCarrier M} (ν : ℕ) : ∀ n, x ∈ D.P (δ ^ ν * n) → ∃ c : AlgebraicClosureCarrier, ∃ y ∈ D.P n,
    (fun x l => subringInProof_8 ((fun i => (R.b i : AlgebraicClosureCarrier)) ∘ R.f l) x)^[ν] x = c • y := by
  obtain ⟨a, -, sp⟩ := R.sp
  refine ν.rec (fun n h => ⟨1, x, D.normLeSingle (by simp) h, (one_smul _ _).symm⟩) fun ν ih n h => ?_
  obtain ⟨c, y, p, e⟩ := ih (δ * n) (by rwa [← mul_assoc, ← pow_succ])
  obtain ⟨t, q⟩ := ok.next p
  refine ⟨a * c ^ δ * t⁻¹, _, q, ?_⟩
  rw [Function.iterate_succ_apply', e, smul_smul, inv_mul_cancel_right₀ fun z => q.1 (by rw [z, zero_smul]), mul_smul,
    ← MatrixMvPolynomialCondition_3.powIdentity_11 D.isHomogeneousInProof]
  refine funext fun l => ?_
  have := RingHom.mem_ker.1 (MatrixMvPolynomialCondition_3.iBound_2 D.hom p.2.1 c (sp l).1)
  rw [map_sub, map_mul, aeval_C, sub_eq_zero, aevalEqAlgebraMap_6] at this
  exact this
theorem mNePolynomial {k' G' : ℕ} (ok : D.SubringLamCondition k' G') {z : Fin (M + 1) → NumberFieldFinrankCarrier} (h : (fun l => (z l : AlgebraicClosureCarrier)) ∈ D.P m) (O : ValuationSubring NumberFieldFinrankCarrier)
    (hb : ∀ l, R.b l ∈ O) (ν : ℕ) : valueGroupInProof O ((fun x l => subringInProof_8 (R.b ∘ R.f l) x)^[ν] z) = valueGroupInProof O z ^ δ ^ ν := by
  refine ν.rec (pow_one _).symm fun ν ih => ?_
  obtain ⟨c, y, p, e⟩ := powIdentity_126 R ok ν 0 (D.normLeSingle m.zero_le h)
  replace e := (powIdentity_57 R (algebraMap NumberFieldFinrankCarrier AlgebraicClosureCarrier) R.b ν z).trans e
  rw [Function.iterate_succ_apply', pow_succ, pow_mul, ← ih]
  generalize (fun x l => subringInProof_8 (R.b ∘ R.f l) x)^[ν] z = u at e
  refine le_antisymm (Finset.sup_le fun l _ => valuationLeValueGroup O (fun _ => hb _) u) ?_
  obtain ⟨i, q⟩ := valueGroupEqValuation_2 O u
  have := RingHom.mem_ker.1 ((e ▸ MatrixMvPolynomialCondition_3.iBound_2 D.hom p.2.1 c) (R.sp.choose_spec.2 i).2)
  simp only [map_sub, map_sum, map_mul, map_pow, aeval_X, aevalEqAlgebraMap_6, sub_eq_zero] at this
  replace : u i ^ (R.t + δ) = ∑ l, subringInProof_8 (R.b ∘ R.c i l) u * subringInProof_8 (R.b ∘ R.f l) u := (algebraMap NumberFieldFinrankCarrier AlgebraicClosureCarrier).injective (by
    simp only [map_sum, map_mul, map_pow, mapSumMapMulGt_2]; exact this)
  rcases eq_or_ne (valueGroupInProof O u) 0 with c | c
  · rw [c, zero_pow (by have := D.two; omega)]; exact zero_le
  refine le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_iff.2 c) R.t)
  refine ((pow_add _ _ _).symm.trans ((congrArg (· ^ _) q).trans ((map_pow _ _ _).symm.trans (congrArg _ this)))).trans_le
    (O.valuation.map_sum_le fun l _ => (map_mul _ _ _).trans_le (mul_le_mul' (valuationLeValueGroup O (fun _ => hb _) u) ?_))
  exact UltrafilterTendstoAtTopRepData.valuationBound_26 O (fun l => subringInProof_8 (R.b ∘ R.f l) u) l

end
end SmallPointsDescentNumberField.P
