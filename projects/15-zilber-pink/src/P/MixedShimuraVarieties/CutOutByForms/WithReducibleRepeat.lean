import P.MixedShimuraVarieties.MixedSiegelBounds.Lam
import P.MixedShimuraVarieties.CutOutByForms.FinSuccEquivDim
import P.MixedShimuraVarieties.MixedSiegelBounds.ExistsNontriviallyNormedFieldIs
import P.MixedShimuraVarieties.MixedSiegelBounds.OfAssociativeAlgebraOfAssociativeRing

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.ProjectiveVarietiesImpl
open Matrix Complex MvPolynomial Filter Topology
open SiegelModularVarieties OptimalSubvarieties SiegelModularVarieties.MumfordTateBounds.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem mvPolynomialEqEval_38 {μ κ : Type} {n e : ℕ} (j : Fin n → κ → μ) (β : Fin (n + 1) → κ →₀ ℕ) (h : ∀ l, (β l).degree = e) :
    ∃ F : MvPolynomial (μ ⊕ κ) ℤ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) e ∧
      (∀ (t : μ ⊕ κ → ℂ) (ρ : ℝ), (∀ i, ‖t i‖ ≤ ρ) → ‖aeval t F‖ ≤ (n + 1).factorial * ρ ^ (e * (n + 1))) ∧
      ∀ ρ : μ → ℂ, ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous e ∧ ∀ x, aeval (Sum.elim ρ x) F = eval x P ∧ eval x P =
        (of fun a l => eval (Fin.cons (α := fun _ => κ → ℂ) x (fun a => ρ ∘ j a) a) (monomial (β l) 1)).det := by
  let v : Fin (n + 1) → κ → μ ⊕ κ := Fin.cons Sum.inr fun a => Sum.inl ∘ j a
  have e1 : ∀ t : μ ⊕ κ → ℂ, aeval t (of fun a l => rename (v a) (monomial (β l) (1 : ℤ))).det =
      (of fun a l => eval (t ∘ v a) (monomial (β l) 1)).det := fun t => by
    rw [AlgHom.map_det]
    congr 1
    ext a l
    simp [aeval_rename, aeval_monomial, eval_monomial]
  refine ⟨(of fun a l => rename (v a) (monomial (β l) 1)).det, ?_, fun t ρ ht => ?_, fun ρ => ⟨∑ l : Fin (n + 1), C ((-1) ^ (l : ℕ) *
    (of fun a k => eval (ρ ∘ j a) (monomial (β (l.succAbove k)) 1)).det) * monomial (β l) 1, IsHomogeneous.sum _ _ _
      fun l _ => (isHomogeneous_monomial 1 (h l)).C_mul _, fun x => ?_⟩⟩
  · rw [← det_transpose, det_apply']
    refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
    convert (IsWeightedHomogeneous.prod Finset.univ _ (Fin.cons e 0) fun a _ => ?_).C_mul (Equiv.Perm.sign σ : ℤ)
    · simp
    · simp [Fin.sum_univ_succ]
    · rw [transpose_apply, of_apply, rename_monomial]
      refine isWeightedHomogeneous_monomial _ _ _ ?_
      rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
      cases a using Fin.cases <;> simp [v, ← h (σ 0), Finsupp.degree_apply, Finsupp.sum]
  · rw [e1, pow_mul]
    refine (det_le (abv := NormedField.toAbsoluteValue ℂ) (x := ρ ^ e) fun a l => ?_).trans_eq (by simp)
    show ‖eval (t ∘ v a) (monomial (β l) 1)‖ ≤ _
    rw [eval_monomial, one_mul, Finsupp.prod, norm_prod, ← h l, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (ht _) _)
  · refine (and_iff_right_of_imp fun h => ?_).2 ?_
    · rw [h, e1]
      congr 1
      ext a l
      cases a using Fin.cases <;> rfl
    · rw [det_succ_row_zero, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul, eval_C, mul_right_comm]; rfl

theorem presImpl (c1 : ThetaFunctions.MvPolynomialAlgebraicNumbers) {M n e d η R : ℕ} {V : Set (Pt (g + r))} (hV : SiegelOptimalBounds.MvPolynomialEvalCondition_5 (detEqUniv g r) (OptimalSubvarieties.co M) Set.univ e V)
    {p : Fin n → Pt (g + r)} (hp : ∀ j, p j ∈ V) (h0 : ∀ k ≤ e, ∀ P : MvPolynomial (elimAddCases g r M) ℂ, P.IsHomogeneous k →
      (∀ j, eval (OptimalSubvarieties.co M (p j)) P = 0) → ∀ T ∈ V, eval (OptimalSubvarieties.co M T) P = 0)
    (ar : ∀ j, ∃ (k : MumfordTateBounds.snocLast) (s : ℂ), (FiniteDimensional ℚ k ∧ Module.finrank ℚ k ≤ d) ∧ s ≠ 0 ∧ ∀ i, s * OptimalSubvarieties.co M (p j) i ∈ k ∧
      IsIntegral ℤ (s * OptimalSubvarieties.co M (p j) i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * OptimalSubvarieties.co M (p j) i)‖ ≤ Real.exp η)
    (b : n * Fintype.card (elimAddCases g r M) * (η + 1) + (d ^ n + ((n + 1).factorial + e * (n + 1))) ≤ R) :
    ∃ μ ≤ R, ∃ (ρ : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ elimAddCases g r M) ℤ)), MatrixAttributeFromColsData R 𝒢 ∧ NumberFieldFinrankCondition_4 ρ R R ∧
      V = ZModTailDistSigData (detEqUniv g r) (OptimalSubvarieties.co M) 𝒢 ρ := by
  choose k s k1Impl s0 k2Impl using ar
  obtain ⟨𝒢, g1, g2⟩ := hV
  obtain ⟨μ, hμ, ⟨E⟩⟩ : ∃ μ, μ = n * Fintype.card (elimAddCases g r M) ∧ Nonempty (Fin n × elimAddCases g r M ≃ Fin μ) :=
    ⟨_, rfl, ⟨Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin])⟩⟩
  rw [← hμ, mul_add_one] at b
  let ρ : Fin μ → ℂ := fun i => s (E.symm i).1 * OptimalSubvarieties.co M (p (E.symm i).1) (E.symm i).2
  refine ⟨μ, by omega, ρ, {F | MatrixAttributeFromColsData R {F} ∧ ∀ T ∈ V, aeval (Sum.elim ρ (OptimalSubvarieties.co M T)) F = 0}, fun F h => h.1 F rfl, ?_,
    Set.Subset.antisymm (fun T h => ⟨(g2.le h).1, fun F a => a.2 T h⟩) fun T h => g2.ge ⟨h.1, fun P a => by_contra fun x => ?_⟩⟩
  · obtain ⟨a1, a2⟩ := degBoundInProof k k1Impl Finset.univ
    have m : ∀ i, ρ i ∈ Finset.univ.sup k := fun i => Finset.le_sup (f := k) (Finset.mem_univ _) (k2Impl _ _).1
    generalize Finset.univ.sup k = K at a1 a2 m
    have : NumberField K := {}
    rw [Finset.card_fin] at a2
    refine ⟨K, this, fun i => ⟨_, m i⟩, by omega, fun _ => rfl, (div_le_iff₀ (Nat.cast_pos.2 Module.finrank_pos)).2
      ((Finset.sum_le_card_nsmul _ _ _ fun i _ => heightLogHeight (η := η) ((isIntegral_algHom_iff K.val.toRingHom.toIntAlgHom
        Subtype.val_injective).1 (k2Impl _ _).2.1) η.cast_nonneg fun φ => ?_).trans ?_)⟩
    · obtain ⟨σ, hσ⟩ := ThetaFunctions.existsFiniteEmptyInclusion c1 K φ.toRatAlgHom
      exact (congrArg _ (hσ _).symm).trans_le ((k2Impl _ _).2.2 σ)
    · rw [Finset.card_fin, nsmul_eq_mul, mul_left_comm, mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega)) (Nat.cast_nonneg _)
  obtain ⟨⟨m, m1, prodEqMul⟩, -⟩ := g1 P a
  obtain ⟨c, j, β, a1, a2, a3, a4Impl⟩ := adjugateEqPerm (fun j => s j • OptimalSubvarieties.co M (p j)) _ prodEqMul (fun j => by
    rw [linearIndependentGtSubmodule prodEqMul, (g2.le (hp j)).2 P a, mul_zero]) x
  obtain ⟨F, f1, f2, f3Impl⟩ := mvPolynomialEqEval_38 (fun a i => E (j a, i)) β a2
  obtain ⟨P', f3Impl, f4⟩ := f3Impl ρ
  have e : (fun a => ρ ∘ fun i => E (j a, i)) = (fun j => s j • OptimalSubvarieties.co M (p j)) ∘ j := by ext; simp [ρ]
  rw [e] at f4
  rw [Fintype.card_fin] at a1
  refine a4Impl ((f4 _).2.symm.trans ((f4 _).1.symm.trans (h.2 F ⟨?_, fun T' h' => (f4 _).1.trans (h0 m m1 P' f3Impl (fun i =>
    (mul_eq_zero.1 ((linearIndependentGtSubmodule f3Impl _ _).symm.trans ((f4 _).2.trans (a3 i)))).resolve_left (pow_ne_zero _ (s0 i))) T' h')⟩)))
  rintro _ rfl
  have := Nat.factorial_le (Nat.succ_le_succ a1)
  have := Nat.mul_le_mul m1 (Nat.succ_le_succ a1)
  exact ⟨fun t y y1Impl y2 => (f2 t y y2).trans (mul_le_mul (SiegelOptimalBounds.xLtPow (Nat.cast_le.2 (by
    simp only [Nat.succ_eq_add_one] at *; omega))).le (pow_le_pow_right₀ y1Impl (by
    simp only [Nat.succ_eq_add_one] at *; omega)) (by positivity) (by positivity)), m, f1⟩

theorem htsImpl (fx : SiegelOptimalBounds.subgroupRingAut) (f : MumfordTateBounds.Frame) (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (fb : MvPolynomialSubringCondition_2) (withReducibleInProof_6 : SiegelOptimalBounds.AnalyticAtNhdsCondition) (ms : ContainsSpecialLinearLieCondition_4) (al : InfinitePlaceSpecCondition 6)
    (go : SubringSubCondition_2) (cn : SubringMvPolynomialCondition_5) (dg : SubringConditionNcardCondition) : SubringLieCondition := by
  intro g M lv r R finiteTypeEqSpec 𝔥 T h sz
  have lo : ∀ k ≤ 8, subringInProof k g M := fun k e => ⟨lv.1, (Nat.factorial_dvd_factorial (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe e _)).trans lv.2⟩
  have addLePow_2 := lo 6 (by norm_num)
  have idealIdentity := go g M addLePow_2
  have A := idealIdentity.pure.1.1.mono finiteTypeEqSpec.1
  have submoduleInProof_8 := fb.extInProof_2 g r M _ _ idealIdentity.good
  obtain ⟨hR, hκ⟩ := SiegelOptimalBounds.containsSpecialLinearLeR A
  have hr := (Nat.le_add_left r g).trans finiteTypeEqSpec.2
  have intermediateFieldFrame := SiegelOptimalBounds.rBound 0 R
  have cardBound_4 : Fintype.card (elimAddCases g r M) ≤ SiegelOptimalBounds.E 1 R := by
    rw [Fintype.card_prod, Fintype.card_option, show Fintype.card (toLexInProof g M) = M ^ (2 * g) by simp [two_mul]]
    refine (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Fintype.card_subtype_le _) 1)).trans (SiegelOptimalBounds.integralBoundEqMin hR ?_)
    simp only [Fintype.card_prod, Fintype.card_fin]
    have := A.le.2
    repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound
  obtain ⟨e, e1, cut⟩ : ∃ e ≤ SiegelOptimalBounds.E 33 R, SiegelOptimalBounds.MvPolynomialEvalCondition_5 (detEqUniv g r) (OptimalSubvarieties.co M) Set.univ e (fixedFieldMemIcc (subgroupInProof_5 g r M) (OptimalSubvarieties.submoduleSubmodule 𝔥 T)) := by
    obtain ⟨_, minpolyIdentity⟩ := (fb.conjInProof_5 g r M _ _ idealIdentity.good).1
    obtain ⟨D, ε, d1, d2⟩ := BaseSubalgebraCondition.matrixGt_7 l.extInProof_3 submoduleInProof_8 minpolyIdentity
    have n1 : D.n ≤ SiegelOptimalBounds.E 1 R := (Fintype.card_fin _).ge.trans ((Fintype.card_congr ε).trans_le cardBound_4)
    have sp : D.subMembershipSubalgebra (fixedFieldMemIcc (subgroupInProof_5 g r M) (OptimalSubvarieties.submoduleSubmodule 𝔥 T)) := ⟨𝔥, T, h, LieSubalgebra.lieSpan_le.2 (by
      rintro _ ⟨S, rfl, rfl⟩; simp), rfl⟩
    obtain ⟨𝒢, g1, g2⟩ := MixedSiegelBounds.A.univCard fx D.model ((al g M addLePow_2 r ⊥ D).1.sub _ sp).1 (ω := SiegelOptimalBounds.E 32 R)
      (SiegelOptimalBounds.polynomialIdentity_2 (k := 31) hR (by rw [Fintype.card_fin]; have := SiegelOptimalBounds.up (k := 31) n1; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound)) fun c => ((dg g M (lo 7 (by norm_num)) r ⊥ D _
        ⟨⟨SiegelOptimalBounds.cardLeMinpoly 1 finiteTypeEqSpec.1, SiegelOptimalBounds.cardLeMinpoly 1 finiteTypeEqSpec.2⟩, n1, fun i => (d1 i).trans_le (le_trans (by norm_num) (hR.E 1)), bot_le⟩ R).2 _ sp
        ⟨𝔥, T, h, sz, rfl⟩ c).imp fun P ⟨a, ⟨⟨k, k1Impl, k2Impl⟩, b⟩, d⟩ => ⟨a, ⟨⟨k, k1Impl.trans (SiegelOptimalBounds.polynomialIdentity_2 (k := 31) hR (by
              have := (SiegelOptimalBounds.addIdentity_3 30 1 R).le; have := SiegelOptimalBounds.up (k := 31) intermediateFieldFrame; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound)), k2Impl⟩, b⟩, d⟩
    refine ⟨_, ?_, rename ε '' 𝒢, Set.forall_mem_image.2 fun P a => ⟨(g1 P a).1.imp fun k b =>
      ⟨b.1, b.2.rename_isHomogeneous⟩, fun _ => trivial⟩, g2.trans ?_⟩
    · exact SiegelOptimalBounds.polynomialIdentity_2 (k := 32) hR (by rw [MixedSiegelBounds.A.kkImpl, Fintype.card_fin]; have := le_refl (SiegelOptimalBounds.E 32 R); have := SiegelOptimalBounds.up (k := 32) n1; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound)
    · simp only [Set.forall_mem_image, eval_rename, Function.comp_def, ← d2]
      rfl
  obtain ⟨c, -, -, -, c0, hcR, -, red, -⟩ := SiegelOptimalBounds.spanBoundLeExp A
  obtain ⟨a, a1, ms⟩ := ms g r c c0 R hR hκ hr hcR
  have a2 : (R + 2) ^ a ≤ SiegelOptimalBounds.E 11 R := SiegelOptimalBounds.polynomialIdentity_2 (k := 10) hR (by have := SiegelOptimalBounds.up (k := 10) intermediateFieldFrame; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound)
  have smImpl : ∀ {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N N' : ℕ}, SubmoduleSpanCondition U N → N ≤ N' → SubmoduleSpanCondition U N' := fun h e =>
    h.trans (Submodule.span_mono fun A ⟨x, B, y, z⟩ => ⟨x, B, fun i j => (y i j).trans (Nat.cast_le.2 e), z⟩)
  have mv : ∀ (𝔨 : Lie (g + r)) T, OptimalSubvarieties.IntegralIdentityLogCondition 𝔨 T → TotalDegreeCondition 𝔨 R → ∃ γ 𝔩, baseVarInProof γ ∧ MorGtSubmoduleCondition c (arithmeticActionImpl γ.1 T) ∧ TotalDegreeCondition 𝔩 R ∧
      OptimalSubvarieties.IntegralIdentityLogCondition 𝔩 (arithmeticActionImpl γ.1 T) ∧ arithmeticActionImpl γ.1 '' OptimalSubvarieties.submoduleSubmodule 𝔨 T = OptimalSubvarieties.submoduleSubmodule 𝔩 (arithmeticActionImpl γ.1 T) := fun 𝔨 T h sz => by
    obtain ⟨γ, i, m⟩ := (l.extInProof_8 g r).2.2.2.2.2.2 c red T h.1
    obtain ⟨𝔩, cjImpl⟩ := existsDerivation G γ 𝔨
    obtain ⟨t1, -, t2⟩ := traceDivisibility G l i cjImpl
    exact ⟨γ, 𝔩, i, m, t1 _ sz, (t2 T h.1).2.1 h, (t2 T h.1).2.2.1⟩
  obtain ⟨T₁, h₁, hx⟩ : ∃ T₁, OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 T₁ ∧ ∀ γ, baseVarInProof γ → MorGtSubmoduleCondition c (arithmeticActionImpl γ.1 T₁) → ∀ i j,
      |ofRealIdentity (rankLeMinpoly (arithmeticActionImpl γ.1 T₁)) i j| ≤ SiegelOptimalBounds.E 33 R := by
    obtain ⟨γ, 𝔩, i, m, s, x, y⟩ := mv 𝔥 T h sz
    obtain ⟨q, v₀, s₀, lieInProof_138, -, -, u1, -, -, cjImpl, -, primrecGtUnpair, wittVector, -⟩ := ms 𝔩 _ R m (x.inlEqMvPolynomial l) s
    obtain ⟨-, d1, d2⟩ := isSymmEqMatrix f l ((u1.map _).smul _) cjImpl (primrecGtUnpair x) x
    obtain ⟨τ, v, S, -, z, z'⟩ := d1 _ x
    have evalEqSuccAbove : ∀ (τ : Pt g) (v : subringInProof_9 g r ℝ) s, rankLeMinpoly (mvPolynomialEqAeval τ v s) = τ := fun _ _ _ => by ext; simp [rankLeMinpoly, mvPolynomialEqAeval]
    obtain ⟨τ₁, w1Impl, w2Impl⟩ := algebraMapIdentity f c0 (hR.E 11) (SiegelOptimalBounds.cardLeMinpoly 11 hκ) (SiegelOptimalBounds.xBound_4 11 hcR) z.1 (evalEqSuccAbove τ _ _ ▸ z' ▸ m.2.1)
      fun A hA => Submodule.span_mono (by
        rintro A ⟨x, B, y, z⟩
        exact ⟨x, B, z.symm, fun i j => by exact_mod_cast y i j⟩) (smImpl wittVector a2 hA)
    obtain ⟨T₁, oneMemPow, powBoundInProof⟩ := y.ge (x.submoduleSubmoduleIff.2 (d2 τ₁ 0 0 isSymm_zero ⟨w1Impl, zero_mem _, zero_mem _⟩))
    refine ⟨T₁, h.submoduleSubmoduleIff.1 oneMemPow, fun δ i' m' => ?_⟩
    obtain ⟨P, hP⟩ := (l.extInProof_10 g r).2.1
    have i2Impl := (hP _).1 (P.mul_mem ((hP _).2 i') ((hP _).2 (baseVarInProof_3 l i)))
    obtain ⟨-, γ₀, b, c, -, e⟩ := (l.extInProof_10 g r).2.2.1 _ i2Impl
    have := (mulMembershipEqToR f l.extInProof_8 (isSymmInProof_11 l.extInProof_10 i2Impl e) e (arithmeticActionMembership G l i oneMemPow.1)).2.1
    rw [← arithmeticActionIdentity G l i i2Impl oneMemPow.1, inv_mul_cancel_right, powBoundInProof, evalEqSuccAbove] at this
    rw [SiegelOptimalBounds.addIdentity_3] at w2Impl
    exact fun a b => SiegelOptimalBounds.castLeRBound (this ▸ w2Impl γ₀ (this ▸ m'.2.1) a b)
  obtain ⟨γ, 𝔩, i, m, s, x, y⟩ := mv 𝔥 T₁ h₁ sz
  obtain ⟨q, v₀, s₀, lieInProof_138, q0, q1Impl, u1, v1, v2, cjImpl, -, primrecGtUnpair, wittVector, u4, hNLeT_2⟩ := ms 𝔩 _ R m (x.inlEqMvPolynomial l) s
  replace a2 := SiegelOptimalBounds.up (k := 33) a2
  obtain ⟨n, q', n1, n2Impl, toNNRealSubmodule, p, p1, p2⟩ := normLePow f fb.hB1 withReducibleInProof_6 G l cn addLePow_2 ⟨SiegelOptimalBounds.cardLeMinpoly 33 finiteTypeEqSpec.1, SiegelOptimalBounds.cardLeMinpoly 33 finiteTypeEqSpec.2⟩
    (A.mono (SiegelOptimalBounds.rBound 33 R)) submoduleInProof_8 q0 (q1Impl.trans a2) u1 (fun i j => (v1 i j).trans (by exact_mod_cast a2))
    (fun i j => (v2 i j).trans (by exact_mod_cast a2)) cjImpl (primrecGtUnpair x) (smImpl wittVector a2) (smImpl u4 a2) (smImpl hNLeT_2 a2) x (hx γ i m)
  rw [SiegelOptimalBounds.addIdentity_3] at n1 toNNRealSubmodule p1
  choose p' oneMemPow powBoundInProof using fun j => y.ge (x.submoduleSubmoduleIff.2 (p1 j).1)
  rw [h.matrixIdentity_28 h₁] at oneMemPow y
  have algebraMapIffMul := (go g (M * (2 * q')) ⟨Nat.mul_pos lv.1 (by omega), addLePow_2.2.mul_right _⟩).pure
  have powBoundInProof_3 : SiegelOptimalBounds.E 95 (M * (2 * q')) ≤ SiegelOptimalBounds.E 146 R := (SiegelOptimalBounds.stepIffWIdentityLe 95 (SiegelOptimalBounds.polynomialIdentity_2 (k := 50) hR (by
    have := SiegelOptimalBounds.cardLeMinpoly 50 A.le.1; have := SiegelOptimalBounds.up (k := 50) toNNRealSubmodule; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound))).trans_eq (SiegelOptimalBounds.addIdentity_3 95 51 R)
  refine presImpl MumfordTateBounds.cardMembership.hcomapImpl cut (fun j => xMembership _ (oneMemPow j)) (fun k k1Impl P hP H => ?_) (fun j => SubIffTraceCondition.finiteDimensionalNeIsIntegral f fb.hB1
    (algebraMapIffMul.1.1.mono powBoundInProof_3) (algebraMapIffMul.2.mono powBoundInProof_3) ?_) (SiegelOptimalBounds.polynomialIdentity_2 (k := 179) hR (by
      have := SiegelOptimalBounds.up (k := 179) n1; have := SiegelOptimalBounds.up (k := 179) cardBound_4; have := SiegelOptimalBounds.up (k := 179) e1; have := SiegelOptimalBounds.up (k := 179) (SiegelOptimalBounds.addIdentity_3 9 146 R).le; have := SiegelOptimalBounds.up (k := 179) (SiegelOptimalBounds.addIdentity_3 17 146 R).le; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound))
  · rintro _ ⟨δ, hδ, T', h', rfl⟩
    obtain ⟨P', r1, r2⟩ := evalIff_37 submoduleInProof_8 i hP
    obtain ⟨t, -, ht⟩ := ((submoduleInProof_8.mem δ).1 hδ).2 T' h'.1
    rw [ht, linearIndependentGtSubmodule hP, (r2 T' h'.1 (arithmeticActionMembership G l i h'.1)).1 (p2 k (k1Impl.trans e1) P' r1 (fun j => powBoundInProof j ▸
      (r2 _ (oneMemPow j).1 (arithmeticActionMembership G l i (oneMemPow j).1)).2 (H j)) _ (x.submoduleSubmoduleIff.1 (y.le ⟨_, h', rfl⟩))), mul_zero]
  · have := (p1 j).2.arithmeticActionImpl f l.extInProof_10 l.extInProof_8 (baseVarInProof_3 l i)
    rw [← powBoundInProof, arithmeticActionIdentity_2 G l i (oneMemPow j).1] at this
    exact ⟨this.1, this.2.1.imp fun t a => ⟨a.1, a.2.1, a.2.2.trans (Nat.cast_le.2 (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by norm_num) R))⟩,
      this.2.2⟩

end MixedSiegelBounds.ProjectiveVarietiesImpl
