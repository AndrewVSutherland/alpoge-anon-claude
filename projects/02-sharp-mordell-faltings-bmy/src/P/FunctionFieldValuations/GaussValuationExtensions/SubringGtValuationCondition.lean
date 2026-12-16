import P.FunctionFieldValuations.GaussValuationExtensions.ContractDataAtlasLocContractData

namespace Arithmetic.FunctionFieldValuations.ClosureInductionMemTorsionOfIffTheory
open AlgebraicFunctionFields.V Polynomial
open scoped Classical Polynomial.Bivariate
variable {K L : Type} [Field K] [Field L] [Algebra K L] {P P' : Subring K → Prop}

theorem subringGtP (p : Prop) : SubringCondition_21 fun _ : Subring K => p := fun _ h => ⟨∅, by simp, fun _ _ => h⟩

theorem aMemF (a : K) : SubringCondition_21 fun R : Subring K => a ∈ R :=
  fun _ h => ⟨{a}, by simpa, fun _ h => by simpa using h⟩

theorem propextInProof_2 (h : SubringCondition_21 P) (e : ∀ R, P' R ↔ P R) : SubringCondition_21 P' := by
  rwa [show P' = P from funext fun R => propext (e R)]

theorem hsCoeUnionGt (h : SubringCondition_21 P) (h' : SubringCondition_21 P') : SubringCondition_21 fun R => P R ∧ P' R := fun R ⟨a, a'⟩ => by
  obtain ⟨s, hs, f⟩ := h R a
  obtain ⟨s', hs', f'⟩ := h' R a'
  refine ⟨s ∪ s', by simp [hs, hs'], fun R' e => ?_⟩
  rw [Finset.coe_union, Set.union_subset_iff] at e
  exact ⟨f _ e.1, f' _ e.2⟩

theorem subringConditionGt {ι : Sort*} {P : ι → Subring K → Prop} (h : ∀ i, SubringCondition_21 (P i)) : SubringCondition_21 fun R => ∃ i, P i R :=
  fun R ⟨i, a⟩ => by
    obtain ⟨s, hs, f⟩ := h i R a
    exact ⟨s, hs, fun R' e => ⟨i, f _ e⟩⟩

theorem propextGt_2 {p : Prop} (h : p → SubringCondition_21 P) : SubringCondition_21 fun R => p → P R := by
  by_cases e : p
  · exact propextInProof_2 (h e) (by simp [e])
  · exact propextInProof_2 (subringGtP True) (by simp [e])

theorem inductionOnEmptyMem_5 {ι : Type} (T : Finset ι) {P : ι → Subring K → Prop} (h : ∀ i, SubringCondition_21 (P i)) :
    SubringCondition_21 fun R => ∀ i ∈ T, P i R := by
  induction T using Finset.induction_on with
  | empty => exact propextInProof_2 (subringGtP True) (by simp)
  | insert i T _ ih => exact propextInProof_2 (hsCoeUnionGt (h i) ih) (by simp)

theorem propextGt_3 {ι : Type} (T : Finset ι) {P : ι → Subring K → Prop} (h : ∀ i, SubringCondition_21 (P i))
    (h' : ∀ i ∉ T, ∀ R, P i R) : SubringCondition_21 fun R => ∀ i, P i R :=
  propextInProof_2 (inductionOnEmptyMem_5 T h) fun R => ⟨fun a i _ => a i, fun a i => if e : i ∈ T then a i e else h' i e R⟩

theorem propextGtUnivGt {ι : Type} [Fintype ι] {P : ι → Subring K → Prop} (h : ∀ i, SubringCondition_21 (P i)) :
    SubringCondition_21 fun R => ∀ i, P i R := propextGt_3 Finset.univ h (by simp)

theorem evalIff_12 (s : Set L) (y : L) : SubringCondition_21 fun R : Subring K => y ∈ gen R s := fun R h => by
  have two : ∀ {x y z : L}, (∀ C : Subring L, x ∈ C → y ∈ C → z ∈ C) →
      (∃ t : Finset K, ↑t ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑t ⊆ (R' : Set K) → x ∈ gen R' s) →
      (∃ t : Finset K, ↑t ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑t ⊆ (R' : Set K) → y ∈ gen R' s) →
      ∃ t : Finset K, ↑t ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑t ⊆ (R' : Set K) → z ∈ gen R' s := by
    rintro x y z H ⟨t, ht, f⟩ ⟨t', ht', f'⟩
    refine ⟨t ∪ t', by simp [ht, ht'], fun R' e => ?_⟩
    rw [Finset.coe_union, Set.union_subset_iff] at e
    exact H _ (f _ e.1) (f' _ e.2)
  induction h using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | hx
    · exact ⟨{a}, by simpa, fun _ e => algebraMapMemGen (by simpa using e)⟩
    · exact ⟨∅, by simp, fun _ _ => genMembership hx⟩
  | zero => exact ⟨∅, by simp, fun _ _ => zero_mem _⟩
  | one => exact ⟨∅, by simp, fun _ _ => one_mem _⟩
  | add x y _ _ hx hy => exact two (fun _ => add_mem) hx hy
  | neg x _ hx => exact two (fun _ a _ => neg_mem a) hx hx
  | mul x y _ _ hx hy => exact two (fun _ => mul_mem) hx hy

theorem isIntegralIffMonic (C : Subring L) (x : L) :
    IsIntegral C x ↔ ∃ p : L[X], (p.Monic ∧ p.eval x = 0) ∧ ∀ i, p.coeff i ∈ C := by
  constructor
  · rintro ⟨p, hp, e⟩
    exact ⟨p.map (algebraMap C L), ⟨hp.map _, by rwa [eval_map]⟩, fun i => by rw [coeff_map]; exact (p.coeff i).2⟩
  · rintro ⟨p, ⟨hp, e⟩, hc⟩
    have : p ∈ lifts (algebraMap C L) := (lifts_iff_coeff_lifts p).2 fun i => ⟨⟨_, hc i⟩, rfl⟩
    obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic this hp
    exact ⟨q, hq, by rwa [eval_map] at e⟩

theorem subringGt_21 (φ y : L) : SubringCondition_21 fun R : Subring K => y ∈ subringInProof_23 R φ :=
  propextInProof_2 (subringConditionGt fun p : L[X] => hsCoeUnionGt (subringGtP _) (propextGt_3 p.support (fun i => evalIff_12 {φ} (p.coeff i))
    fun i hi R => by rw [notMem_support_iff.1 hi]; exact zero_mem _)) fun _ => subringIffIsIntegral.trans (isIntegralIffMonic _ _)

theorem subringGtGen (s : Set L) (y : L) : SubringCondition_21 fun R : Subring K => SubringCondition_4 (gen R s) y :=
  hsCoeUnionGt (subringGtP _) (hsCoeUnionGt (evalIff_12 _ _) (evalIff_12 _ _))

theorem subringGt_25 (y : K) : SubringCondition_21 fun R : Subring K => SubringCondition_4 R y :=
  hsCoeUnionGt (subringGtP _) (hsCoeUnionGt (aMemF _) (aMemF _))

theorem subringGtCoeff (p : K[X][Y]) : SubringCondition_21 fun R : Subring K => ∀ i j, (p.coeff i).coeff j ∈ R :=
  propextGt_3 p.support (fun i => propextGt_3 (p.coeff i).support (fun _ => aMemF _)
    fun j hj R => by rw [notMem_support_iff.1 hj]; exact zero_mem _)
    fun i hi R j => by rw [notMem_support_iff.1 hi]; exact zero_mem _

theorem sumEqX {n : ℕ} (e : Fin n → L) (y : L) : SubringCondition_21 fun R : Subring K => OfEquivEquivCondition R e y :=
  subringConditionGt fun _ => hsCoeUnionGt (propextGtUnivGt fun _ => aMemF _) (subringGtP _)

theorem integrableOnGtRel (h : SubringCondition_21 P) (a : ∀ R, P' R → P R) (b : ∀ R R', P' R → P R' → P' R') : SubringCondition_21 P' := fun R e => by
  obtain ⟨s, hs, f⟩ := h R (a R e)
  exact ⟨s, hs, fun R' e' => b R R' e (f _ e')⟩

variable {m : ℕ} (Q : Fin m → valuationSubringInProof K L)

theorem subringGtValuationCondition_2 (c : EtaleCoordinates K L m) : SubringCondition_21 fun R : Subring K => c.ValuationCondition R Q := by
  have h1 : SubringCondition_21 fun R : Subring K => ∀ i j, (c.G.coeff i).coeff j ∈ R ∧ (c.h.coeff i).coeff j ∈ R :=
    propextInProof_2 (hsCoeUnionGt (subringGtCoeff c.G) (subringGtCoeff c.h)) (by simp [forall_and])
  have h2 : SubringCondition_21 fun R : Subring K =>
      ∃ p ∈ ({diagonalEqSubmoduleZMod c.G, derivative c.G, evalIdentity_27 c.G} : Set K[X][Y]), SubringCondition_4 (c.ring R) (c.val p) :=
    subringConditionGt fun _ => hsCoeUnionGt (subringGtP _) (subringGtGen _ _)
  have h3 : SubringCondition_21 fun R : Subring K => ∀ j, c.logLeLogHeight = some j → SubringCondition_4 (c.ring R) (c.val (derivative c.G)) ∧
      (∀ y ∈ ({c.φ, c.z, (c.val c.h)⁻¹} : Set L), (Q j).1 y ≤ 1 ∧ (Q j).ev y ∈ R) ∧
      (c.z - algebraMap K L ((Q j).ev c.z)) / c.existsMvPolynomialAeval_2 Q ∈ c.ring R :=
    propextGtUnivGt fun j => propextGt_2 fun _ => hsCoeUnionGt (subringGtGen _ _) (hsCoeUnionGt (propextGt_3 {c.φ, c.z, (c.val c.h)⁻¹}
      (fun _ => propextGt_2 fun _ => hsCoeUnionGt (subringGtP _) (aMemF _)) fun y hy _ h => absurd (by simpa using h) hy)
      (evalIff_12 _ _))
  exact integrableOnGtRel (hsCoeUnionGt h1 (hsCoeUnionGt h2 h3)) (fun _ h => ⟨h.coeff, h.nodal, h.point⟩) fun _ _ h a =>
    ⟨h.tr, h.monic, h.degree, h.root, h.top, a.1, h.ne, a.2.1, h.off, a.2.2⟩

theorem subringGtValuationCondition (d : Derivation K L L) (k : ℕ) (Δ : BaseRedAlgebraMapOnFunData K L m) :
    SubringCondition_21 fun R : Subring K => Δ.ValuationCondition R Q d k := by
  have h1 : SubringCondition_21 fun R : Subring K => ∀ b, OfEquivEquivCondition R Δ.e (Δ.u b) ∧ Δ.φ b ∈ Δ.ring R b :=
    propextGtUnivGt fun _ => hsCoeUnionGt (sumEqX _ _) (evalIff_12 _ _)
  have h2 : SubringCondition_21 fun R : Subring K => ∀ b i, Δ.e i / Δ.u b ∈ subringInProof_23 R (Δ.φ b) :=
    propextGtUnivGt fun _ => propextGtUnivGt fun _ => subringGt_21 _ _
  have h3 : SubringCondition_21 fun R : Subring K => ∀ b, ∀ c ∈ Δ.valuationConditionIff b, c.φ = Δ.φ b ∧ c.ValuationCondition R Q ∧ c.z ∈ Δ.ring R b ∧
      (∀ i, Δ.e i / Δ.u b ∈ c.ring R) ∧ SubringCondition_4 (c.ring R) (Δ.u b / c.valuationBound_8 Q d ^ k) :=
    propextGtUnivGt fun _ => inductionOnEmptyMem_5 _ fun c => hsCoeUnionGt (subringGtP _) (hsCoeUnionGt (subringGtValuationCondition_2 Q c) (hsCoeUnionGt (evalIff_12 _ _)
      (hsCoeUnionGt (propextGtUnivGt fun _ => evalIff_12 _ _) (subringGtGen _ _))))
  have h4 : SubringCondition_21 fun R : Subring K => ∀ b, ∃ β : EtaleCoordinates K L m → L, (∀ c, β c ∈ Δ.ring R b) ∧
      ∑ c ∈ Δ.valuationConditionIff b, β c * c.val c.h = 1 := by
    refine propextGtUnivGt fun b => propextInProof_2 (subringConditionGt fun β : EtaleCoordinates K L m → L => hsCoeUnionGt (inductionOnEmptyMem_5 (Δ.valuationConditionIff b)
      fun c => evalIff_12 (Set.range fun i => Δ.e i / Δ.u b) (β c))
      (subringGtP (∑ c ∈ Δ.valuationConditionIff b, β c * c.val c.h = 1))) fun R => ⟨fun ⟨β, a, e⟩ => ⟨β, fun c _ => a c, e⟩, ?_⟩
    rintro ⟨β, a, e⟩
    refine ⟨fun c => if c ∈ Δ.valuationConditionIff b then β c else 0, fun c => ?_, e ▸ Finset.sum_congr rfl fun c hc => by simp [hc]⟩
    beta_reduce
    split_ifs with hc
    exacts [a c hc, zero_mem _]
  refine integrableOnGtRel (hsCoeUnionGt h1 (hsCoeUnionGt h2 (hsCoeUnionGt h3 (hsCoeUnionGt h4 (hsCoeUnionGt ?_ ?_)))))
    (fun _ h => ⟨h.mem, h.integral, h.chartImpl, h.cover, h.discr, h.dual⟩) fun _ _ h a =>
    ⟨h.tr, h.indep, h.span, a.1, a.2.1, h.normal, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2⟩
  · exact propextGtUnivGt fun _ => subringConditionGt fun _ => subringConditionGt fun _ => subringConditionGt fun _ =>
      hsCoeUnionGt (propextGtUnivGt fun _ => evalIff_12 _ _) (hsCoeUnionGt (subringGtP _) (subringGt_25 _))
  · exact subringConditionGt fun _ => subringConditionGt fun _ => subringConditionGt fun _ =>
      hsCoeUnionGt (propextGtUnivGt fun _ => evalIff_12 _ _) (hsCoeUnionGt (subringGtP _) (subringGt_25 _))

end Arithmetic.FunctionFieldValuations.ClosureInductionMemTorsionOfIffTheory
