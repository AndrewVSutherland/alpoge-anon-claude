module

public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Tangent2

@[expose] public section

noncomputable section
open Arithmetic.AbelianHeights.Dual Polynomial NumberField
namespace Arithmetic.AbelianHeights.RelativeForm

namespace DegreePosOfRootMapDivByMonicTheory

theorem isIntegralEval {p : AlgebraicClosureCarrier[X]} (hp : ∀ k, IsIntegral ℤ (p.coeff k)) {x : AlgebraicClosureCarrier} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (p.eval x) := by
  rw [eval_eq_sum_range]
  exact Subalgebra.sum_mem (integralClosure ℤ AlgebraicClosureCarrier) fun k _ =>
    Subalgebra.mul_mem _ (hp k) (Subalgebra.pow_mem _ hx k)

theorem derivationMemIsIntegral {G : ℕ} {L : GroundImpl} {P : MvPolynomial (Fin G) AlgebraicClosureCarrier} (h : CoeffIsIntegralCondition L P) (u₀ : Fin G → ℤ) :
    derivationInProof_2 u₀ P ∈ L ∧ IsIntegral ℤ (derivationInProof_2 u₀ P) := by
  rw [derivationInProof_2, MvPolynomial.eval_eq]
  refine ⟨L.sum_mem fun d _ => L.mul_mem (h d).1 (L.prod_mem fun i _ => pow_mem (intCast_mem L (u₀ i)) (d i)),
    Subalgebra.sum_mem (integralClosure ℤ AlgebraicClosureCarrier) fun d _ => Subalgebra.mul_mem _ (h d).2
      (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (Subalgebra.intCast_mem _ _) _)⟩

theorem fMemLifts {f : AlgebraicClosureCarrier[X]} (hf : ∀ k, IsIntegral ℤ (f.coeff k)) :
    f ∈ lifts (algebraMap (integralClosure ℤ AlgebraicClosureCarrier) AlgebraicClosureCarrier) :=
  (lifts_iff_coeff_lifts f).2 fun k => ⟨⟨_, hf k⟩, rfl⟩

theorem isIntegralInProof_4 {f : AlgebraicClosureCarrier[X]} (hm : f.Monic) (hf : ∀ k, IsIntegral ℤ (f.coeff k)) {α : AlgebraicClosureCarrier}
    (hα : f.IsRoot α) : IsIntegral ℤ α := by
  obtain ⟨F, hF, -, monicInProof_34⟩ := lifts_and_natDegree_eq_and_monic (fMemLifts hf) hm
  have : IsIntegral (integralClosure ℤ AlgebraicClosureCarrier) α := ⟨F, monicInProof_34, by rw [← eval_map, hF]; exact hα⟩
  exact isIntegral_trans α this

theorem isIntegralCoeff_2 {f : AlgebraicClosureCarrier[X]} (hf : ∀ k, IsIntegral ℤ (f.coeff k)) {α : AlgebraicClosureCarrier}
    (hα : IsIntegral ℤ α) (k : ℕ) : IsIntegral ℤ ((f /ₘ (X - C α)).coeff k) := by
  obtain ⟨F, hF⟩ := fMemLifts hf
  rw [coe_mapRingHom] at hF
  have : f /ₘ (X - C α) = (F /ₘ (X - C ⟨α, hα⟩)).map (algebraMap (integralClosure ℤ AlgebraicClosureCarrier) AlgebraicClosureCarrier) := by
    rw [map_divByMonic _ (monic_X_sub_C _), hF]
    simp
  rw [this, coeff_map]
  exact ((F /ₘ (X - C ⟨α, hα⟩)).coeff k).2

open scoped Classical in
theorem natDegreeIdentity_7 {E : Type} [Field E] (φ ψ : AlgebraicClosureCarrier →+* E) {f : AlgebraicClosureCarrier[X]} {α s : AlgebraicClosureCarrier} (hα : f.IsRoot α)
    (hs : f.derivative.eval α * s = 1) (hφψ : ∀ k, φ (f.coeff k) = ψ (f.coeff k)) :
    ∑ k : Fin f.natDegree, φ (α ^ (k : ℕ)) * ψ ((f /ₘ (X - C α)).coeff k * s) =
      if φ α = ψ α then 1 else 0 := by
  set q := f /ₘ (X - C α) with hq
  have hf : (X - C α) * q = f := mul_divByMonic_eq_iff_isRoot.2 hα
  have rEqZero : f ≠ 0 := by rintro rfl; simp at hs
  have hdegImpl : q.natDegree < f.natDegree := by
    have := natDegree_pos_iff_degree_pos.2 (degree_pos_of_root rEqZero hα)
    rw [hq, natDegree_divByMonic f (monic_X_sub_C α), natDegree_X_sub_C]
    omega
  have hsum : ∑ k : Fin f.natDegree, φ (α ^ (k : ℕ)) * ψ (q.coeff k * s) = (q.map ψ).eval (φ α) * ψ s := by
    rw [eval_eq_sum_range' (natDegree_map_le.trans_lt hdegImpl), Finset.sum_mul,
      ← Fin.sum_univ_eq_sum_range (fun k => (q.map ψ).coeff k * φ α ^ k * ψ s)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_map, map_pow, map_mul]
    ring
  rw [hsum]
  split_ifs with h
  · have hQBound_4 : q.eval α = f.derivative.eval α := by
      rw [← hf, derivative_mul]
      simp
    rw [h, eval_map, eval₂_at_apply, hQBound_4, ← map_mul, hs, map_one]
  · have hmapImpl : f.map ψ = f.map φ := by
      ext k
      rw [coeff_map, coeff_map, hφψ]
    have hz : (f.map ψ).eval (φ α) = 0 := by
      rw [hmapImpl, eval_map, eval₂_at_apply, hα.eq_zero, map_zero]
    rw [← hf, Polynomial.map_mul, eval_mul] at hz
    simp only [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at hz
    rw [(mul_eq_zero.1 hz).resolve_left (sub_ne_zero.2 h), zero_mul]

theorem mulEqSupport_2 {E : Type} [CommRing E] (φ ψ : AlgebraicClosureCarrier →+* E) {J R : Type} [Fintype J] [Fintype R] [DecidableEq R]
    {κ : R → Type} [∀ x, Fintype (κ x)] (θ θ' : J → AlgebraicClosureCarrier) (A B : ∀ x, κ x → AlgebraicClosureCarrier) :
    ∑ p : J × (∀ x, κ x), φ (θ p.1 * ∏ x, A x (p.2 x)) * ψ (θ' p.1 * ∏ x, B x (p.2 x)) =
      (∑ j, φ (θ j) * ψ (θ' j)) * ∏ x, ∑ k, φ (A x k) * ψ (B x k) := by
  rw [Fintype.prod_sum, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => ?_
  simp only [map_mul, map_prod, Finset.prod_mul_distrib]
  ring

variable [Algebra AlgebraicClosureCarrier ℂ]

def intermediateFieldInProof_65 (σ : ℂ ≃+* ℂ) : IntermediateField ℚ AlgebraicClosureCarrier :=
  (RingHom.eqLocusField ((σ : ℂ →+* ℂ).comp (algebraMap AlgebraicClosureCarrier ℂ)) (algebraMap AlgebraicClosureCarrier ℂ)).toIntermediateField
    fun q => by simp [RingHom.eqLocusField]

theorem intermediateFieldIffAlgebraMap {σ : ℂ ≃+* ℂ} {y : AlgebraicClosureCarrier} : y ∈ intermediateFieldInProof_65 σ ↔ σ (algebraMap AlgebraicClosureCarrier ℂ y) = algebraMap AlgebraicClosureCarrier ℂ y :=
  Iff.rfl

theorem isIntegralAlgebraMap_3 {L : GroundImpl} {m m' : ℕ} {J : Type} [Fintype J] {θ θ' : J → AlgebraicClosureCarrier}
    (h : GroundIsIntegralAlgebraMapDownData L m θ θ') (hm : m ∣ m') : GroundIsIntegralAlgebraMapDownData L m' θ θ' := by
  obtain ⟨c, rfl⟩ := hm
  refine ⟨fun j => ⟨(h.fueterPolyaConjectureStatement j).1, (h.fueterPolyaConjectureStatement j).2.1, ?_⟩, h.one, h.zero⟩
  have := ((h.fueterPolyaConjectureStatement j).2.2).mul (isIntegral_algebraMap (R := ℤ) (A := AlgebraicClosureCarrier) (x := (c : ℤ)))
  convert this using 1
  push_cast
  ring

theorem normLePadicAlgCl_2 {L L' : GroundImpl} {m n : ℕ} {J : Type} [Fintype J] {θ θ' : J → AlgebraicClosureCarrier} (hd : GroundIsIntegralAlgebraMapDownData L m θ θ')
    {R : Type} [Fintype R] [DecidableEq R] (f : R → AlgebraicClosureCarrier[X]) (α s : R → AlgebraicClosureCarrier) (hm : ∀ x, (f x).Monic)
    (hf : ∀ x k, (f x).coeff k ∈ L ∧ IsIntegral ℤ ((f x).coeff k)) (hα : ∀ x, (f x).IsRoot (α x))
    (hs : ∀ x, (f x).derivative.eval (α x) * s x = 1) (hns : ∀ x, IsIntegral ℤ (n * s x)) (hCardinalIdentity_2 : L ≤ L')
    (hMem_50 : ∀ x, α x ∈ L')
    (hfix : ∀ σ, ArithmeticAbelianHeightsCondition_2 σ L → (∀ x, σ (algebraMap AlgebraicClosureCarrier ℂ (α x)) = algebraMap AlgebraicClosureCarrier ℂ (α x)) → ArithmeticAbelianHeightsCondition_2 σ L') :
    ∃ (J' : Type) (_ : Fintype J') (ϑ sumSubtypeAddSumSubtype : J' → AlgebraicClosureCarrier), GroundIsIntegralAlgebraMapDownData L' (m * n ^ Fintype.card R) ϑ sumSubtypeAddSumSubtype := by
  have hIsIntegralIdentity_9 : ∀ x, IsIntegral ℤ (α x) := fun x => isIntegralInProof_4 (hm x) (fun k => (hf x k).2) (hα x)
  set A : ∀ x, Fin (f x).natDegree → AlgebraicClosureCarrier := fun x k => α x ^ (k : ℕ)
  set B : ∀ x, Fin (f x).natDegree → AlgebraicClosureCarrier := fun x k => (f x /ₘ (X - C (α x))).coeff k * s x
  refine ⟨J × ((x : R) → Fin (f x).natDegree), inferInstance, fun p => θ p.1 * ∏ x, A x (p.2 x),
    fun p => θ' p.1 * ∏ x, B x (p.2 x), ⟨fun p => ⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · exact L'.mul_mem (hCardinalIdentity_2 (hd.fueterPolyaConjectureStatement p.1).1) (prod_mem fun x _ => pow_mem (hMem_50 x) _)
  · exact (hd.fueterPolyaConjectureStatement p.1).2.1.mul (IsIntegral.prod _ fun x _ => (hIsIntegralIdentity_9 x).pow _)
  · have key : ((m * n ^ Fintype.card R : ℕ) : AlgebraicClosureCarrier) * (θ' p.1 * ∏ x, B x (p.2 x)) =
        (m * θ' p.1) * ∏ x, (f x /ₘ (X - C (α x))).coeff (p.2 x) * (n * s x) := by
      simp only [B, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      push_cast
      ring
    rw [key]
    exact (hd.fueterPolyaConjectureStatement p.1).2.2.mul (IsIntegral.prod _ fun x _ =>
      (isIntegralCoeff_2 (fun k => (hf x k).2) (hIsIntegralIdentity_9 x) _).mul (hns x))
  · have := mulEqSupport_2 (RingHom.id AlgebraicClosureCarrier) (RingHom.id AlgebraicClosureCarrier) θ θ' A B
    simp only [RingHom.id_apply] at this
    rw [this, hd.one, one_mul]
    refine Finset.prod_eq_one fun x _ => ?_
    simpa using natDegreeIdentity_7 (RingHom.id AlgebraicClosureCarrier) (RingHom.id AlgebraicClosureCarrier) (hα x) (hs x) fun k => rfl
  · intro σ hσ
    have := mulEqSupport_2 ((σ : ℂ →+* ℂ).comp (algebraMap AlgebraicClosureCarrier ℂ)) (algebraMap AlgebraicClosureCarrier ℂ) θ θ' A B
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom] at this
    rw [this]
    by_cases hL : ArithmeticAbelianHeightsCondition_2 σ L
    · obtain ⟨x, hx⟩ : ∃ x, σ (algebraMap AlgebraicClosureCarrier ℂ (α x)) ≠ algebraMap AlgebraicClosureCarrier ℂ (α x) := by
        by_contra! h
        exact hσ (hfix σ hL h)
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ x) ?_)
      simpa [A, B, hx] using natDegreeIdentity_7 ((σ : ℂ →+* ℂ).comp (algebraMap AlgebraicClosureCarrier ℂ)) (algebraMap AlgebraicClosureCarrier ℂ) (hα x) (hs x)
        fun k => hL ⟨_, (hf x k).1⟩
    · rw [hd.zero σ hL, zero_mul]

end DegreePosOfRootMapDivByMonicTheory

open DegreePosOfRootMapDivByMonicTheory

theorem hbaseSimpleMap : GroundNumberFieldCondition_23 → GroundNumberFieldCondition_26 := by
  intro hbase _ L _ ι _ G δ n u₀ l Φ hn hΦ
  classical
  obtain ⟨J, _, θ, θ', hd⟩ := hbase L
  choose a b r hab heq hdivImpl using fun i => (hΦ i).simple
  choose c hc hcnImpl using hdivImpl
  set f : ι → AlgebraicClosureCarrier[X] := fun i => (Φ i).map (derivationInProof_2 u₀) with hfdefImpl
  have hn' : (n : AlgebraicClosureCarrier) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hm : ∀ i, (f i).Monic := fun i => (hΦ i).monic.map _
  have hf : ∀ i k, (f i).coeff k ∈ L ∧ IsIntegral ℤ ((f i).coeff k) := fun i k => by
    rw [hfdefImpl, coeff_map]
    exact derivationMemIsIntegral ((hΦ i).fueterPolyaConjectureStatement.2 k) u₀
  have hIntegralClosureMvPolynomial : ∀ i k, IsIntegral ℤ (((b i).map (derivationInProof_2 u₀)).coeff k) := fun i k => by
    rw [coeff_map]
    exact (derivationMemIsIntegral (hab i k).2 u₀).2
  have hbf : ∀ i α, (f i).IsRoot α →
      ((b i).map (derivationInProof_2 u₀)).eval α * (f i).derivative.eval α = derivationInProof_2 u₀ (r i) := by
    intro i α hα
    have h := congrArg (fun P => (P.map (derivationInProof_2 u₀)).eval α) (heq i)
    have h0 : ((Φ i).map (derivationInProof_2 u₀)).eval α = 0 := hα
    simp only [Polynomial.map_add, Polynomial.map_mul, ← derivative_map, map_C, eval_add, eval_mul, eval_C, h0,
      mul_zero, zero_add] at h
    exact h
  have oneLeExpExp : ∀ i α, α ∈ (f i).roots.toFinset ↔ (f i).IsRoot α := fun i α => by
    rw [Multiset.mem_toFinset, mem_roots (hm i).ne_zero]
  set S : Finset AlgebraicClosureCarrier := Finset.univ.biUnion fun i => (f i).roots.toFinset
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set AlgebraicClosureCarrier)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  set L' : GroundImpl := L ⊔ IntermediateField.adjoin ℚ (S : Set AlgebraicClosureCarrier)
  have : NumberField L' := { }
  have hLeSupRightIdentity_3 : ∀ i α, (f i).IsRoot α → α ∈ L' := fun i α h => (le_sup_right : _ ≤ L')
    (IntermediateField.subset_adjoin ℚ _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (oneLeExpExp i α).2 h⟩))
  let R := Σ i : ι, {α // α ∈ (f i).roots.toFinset}
  have hcard : Fintype.card R ≤ Fintype.card ι * δ := by
    rw [Fintype.card_sigma]
    calc ∑ i, Fintype.card {α // α ∈ (f i).roots.toFinset} ≤ ∑ _i : ι, δ := Finset.sum_le_sum fun i _ => by
          rw [Fintype.card_coe]
          exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans (hΦ i).degree))
      _ = Fintype.card ι * δ := by simp
  have hs : ∀ x : R, (f x.1).derivative.eval (x.2 : AlgebraicClosureCarrier) *
      (((b x.1).map (derivationInProof_2 u₀)).eval (x.2 : AlgebraicClosureCarrier) * c x.1 / n) = 1 := by
    rintro ⟨i, α, hα⟩
    have h1 := hbf i α ((oneLeExpExp i α).1 hα)
    calc (f i).derivative.eval α * (((b i).map (derivationInProof_2 u₀)).eval α * c i / n)
        = ((b i).map (derivationInProof_2 u₀)).eval α * (f i).derivative.eval α * c i / n := by ring
      _ = 1 := by rw [h1, hcnImpl i, div_self hn']
  have hns : ∀ x : R, IsIntegral ℤ ((n : AlgebraicClosureCarrier) * (((b x.1).map (derivationInProof_2 u₀)).eval (x.2 : AlgebraicClosureCarrier) * c x.1 / n)) := by
    rintro ⟨i, α, hα⟩
    have h2 : (n : AlgebraicClosureCarrier) * (((b i).map (derivationInProof_2 u₀)).eval α * c i / n) = ((b i).map (derivationInProof_2 u₀)).eval α * c i := by
      field_simp
    rw [h2]
    exact (isIntegralEval (hIntegralClosureMvPolynomial i) (isIntegralInProof_4 (hm i) (fun k => (hf i k).2) ((oneLeExpExp i α).1 hα))).mul (hc i)
  have hfix : ∀ σ, ArithmeticAbelianHeightsCondition_2 σ L → (∀ x : R, σ (algebraMap AlgebraicClosureCarrier ℂ x.2) = algebraMap AlgebraicClosureCarrier ℂ x.2) → ArithmeticAbelianHeightsCondition_2 σ L' := by
    intro σ hL hR
    have hle : L' ≤ intermediateFieldInProof_65 σ := sup_le (fun y hy => hL ⟨y, hy⟩) (IntermediateField.adjoin_le_iff.2 fun y hy => by
      obtain ⟨i, -, hy⟩ := Finset.mem_biUnion.1 hy
      exact intermediateFieldIffAlgebraMap.2 (hR ⟨i, y, hy⟩))
    exact fun y => hle y.2
  obtain ⟨J', _, ϑ, sumSubtypeAddSumSubtype, hd'⟩ := normLePadicAlgCl_2 (L' := L') (n := n) hd (R := R) (fun x => f x.1) (fun x => (x.2 : AlgebraicClosureCarrier))
    (fun x => ((b x.1).map (derivationInProof_2 u₀)).eval (x.2 : AlgebraicClosureCarrier) * c x.1 / n) (fun x => hm x.1) (fun x => hf x.1)
    (fun x => (oneLeExpExp _ _).1 x.2.2) hs hns le_sup_left (fun x => hLeSupRightIdentity_3 _ _ ((oneLeExpExp _ _).1 x.2.2)) hfix
  exact ⟨L', inferInstance, J', inferInstance, ϑ, sumSubtypeAddSumSubtype, le_sup_left, hLeSupRightIdentity_3,
    isIntegralAlgebraMap_3 hd' (mul_dvd_mul_left _ (pow_dvd_pow _ hcard))⟩

end Arithmetic.AbelianHeights.RelativeForm
