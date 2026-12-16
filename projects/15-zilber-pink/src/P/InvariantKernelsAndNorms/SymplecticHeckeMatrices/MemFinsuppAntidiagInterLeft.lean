import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.IsWeightedHomogeneousOptionEquivLeft
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.ToRToBlocks

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.SubringMvPolynomialCarrier
open MvPolynomial Matrix W W.LtPowSelfAddOneLeExpTheory AlgebraicCoordinates.A Filter Topology

section
variable {α : Type} {n m : ℕ} {f g : (α → ℂ) → ℂ}
def filterInProof (n : ℕ) (f : (α → ℂ) → ℂ) : Prop := ∃ p : MvPolynomial α ℂ, p.totalDegree ≤ n ∧ ∀ x, f x = eval x p
theorem filterInProof.mono (h : filterInProof n f) (e : n ≤ m) : filterInProof m f := by
  exact h.imp fun _ h => ⟨h.1.trans e, h.2⟩
theorem filterInProof.const (c : ℂ) : filterInProof n fun _ : α → ℂ => c := by
  exact ⟨C c, by simp, by simp⟩
theorem filterInProof.mul (h : filterInProof n f) (h' : filterInProof m g) : filterInProof (n + m) fun x => f x * g x := by
  obtain ⟨p, p1, p2⟩ := h
  obtain ⟨q, q1Impl, q2Impl⟩ := h'
  exact ⟨p * q, (totalDegree_mul _ _).trans (add_le_add p1 q1Impl), fun x => by rw [map_mul, ← p2, ← q2Impl]⟩
theorem filterInProof.mprInProof {ι : Type} (s : Finset ι) {f : ι → (α → ℂ) → ℂ} (h : ∀ i, filterInProof n (f i)) : filterInProof n fun x => ∑ i ∈ s, f i x := by
  choose p p1 p2 using h
  exact ⟨∑ i ∈ s, p i, totalDegree_finsetSum_le fun i _ => p1 i, fun x => by simp [p2]⟩
theorem filterInProof.inlMemInr {ι : Type} (s : Finset ι) {f : ι → (α → ℂ) → ℂ} (h : ∀ i, filterInProof n (f i)) :
    filterInProof (s.card * n) fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using filterInProof.const 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    exact ((h i).mul ih).mono (le_of_eq (by ring))
theorem filterInProof.det {r : ℕ} {M : (α → ℂ) → Matrix (Fin r) (Fin r) ℂ} (h : ∀ i j, filterInProof n (M · i j)) : filterInProof (r * n) fun x => (M x).det := by
  simp only [det_apply']
  refine filterInProof.mprInProof _ fun σ => ((filterInProof.const (n := 0) _).mul (filterInProof.inlMemInr _ fun i => h _ _)).mono (by simp)
variable [Fintype α]
theorem filterInProof.analyticAtGtPolynomial (h : filterInProof n f) : AnalyticOnNhd ℂ f Set.univ := by
  obtain ⟨p, -, p2⟩ := h
  rw [show f = fun x => eval x p from funext p2]
  exact AnalyticOnNhd.eval_mvPolynomial p
theorem filterInProof.mvPolynomialEqSubtype (h : filterInProof n f) : Continuous f := by
  exact h.analyticAtGtPolynomial.continuous
theorem filterInProof.algebraMapIdentity_17 (h : filterInProof n f) {x : α → ℂ} (hx : f x ≠ 0) (y : α → ℂ) : ∃ᶠ x in 𝓝 y, f x ≠ 0 := by
  intro h0
  exact hx (congrFun (h.analyticAtGtPolynomial.eq_of_eventuallyEq (g := fun _ => 0) analyticOnNhd_const (h0.mono fun x => not_not.1)) x)
theorem filterInProof.both (h : filterInProof n f) {x y : α → ℂ} (hx : f x ≠ 0) (hg : Continuous g) (hy : g y ≠ 0) : ∃ x, f x ≠ 0 ∧ g x ≠ 0 := by
  exact ((h.algebraMapIdentity_17 hx y).and_eventually (hg.continuousAt.eventually_ne hy)).exists
theorem filterInProof.contDiffAtEqFderiv_2 (h : filterInProof n f) {x : α → ℂ} (hx : f x ≠ 0) : ∃ M : α → ℕ, (∀ i, M i ≤ n) ∧ f (fun i => M i) ≠ 0 := by
  classical
  obtain ⟨p, p1, p2⟩ := h
  by_contra hn
  push Not at hn
  refine hx ?_
  rw [p2, eq_zero_of_eval_zero_at_prod_finset p (fun _ => (Finset.range (n + 1)).image Nat.cast) (fun o => ?_) fun c hc => ?_, map_zero]
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ _).trans p1)
  · choose M m1 prodEqMul using fun o => Finset.mem_image.1 (hc o)
    rw [← p2, ← show (fun i => (M i : ℂ)) = c from funext prodEqMul]
    exact hn M fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (m1 i))
theorem filterNeZero (p : MvPolynomial α ℂ) (h : p ≠ 0) : filterInProof p.totalDegree (eval · p) ∧ ∃ x, eval x p ≠ 0 := by
  refine ⟨⟨p, le_rfl, fun _ => rfl⟩, by_contra fun hn => h (MvPolynomial.funext fun x => ?_)⟩
  push Not at hn
  simpa using hn x
end

theorem valueNeZero_212 {α ι κ : Type} [Fintype κ] (a : (α → ℂ) → ι → κ → ℂ) (d : ℕ) (ha : ∀ i j, filterInProof d (a · i j)) :
    ∃ (p : (α → ℂ) → ℂ) (v : κ → (α → ℂ) → κ → ℂ), filterInProof (Fintype.card κ * d) p ∧ (∃ A, p A ≠ 0) ∧
      (∀ k j, filterInProof (Fintype.card κ * d) (v k · j)) ∧ (∀ k A i, a A i ⬝ᵥ v k A = 0) ∧
      ∀ A, p A ≠ 0 → ∀ x, (∀ i, a A i ⬝ᵥ x = 0) → ∀ w, w ⬝ᵥ x ≠ 0 → ∃ k, w ⬝ᵥ v k A ≠ 0 := by
  classical
  have rk : ∀ A r (I : Fin r → ι) J, ConsInjectiveIffLinearIndependentTheory.aevalEqZero (a A) I J ≠ 0 → r ≤ Fintype.card κ := fun A r I J h =>
    (ConsInjectiveIffLinearIndependentTheory.finrankBound_2 _ I J h).trans ((Submodule.finrank_le _).trans (by simp))
  obtain ⟨r, I, J, ⟨A₀, h0⟩, hz⟩ : ∃ (r : ℕ) (I : Fin r → ι) (J : Fin r → κ), (∃ A, ConsInjectiveIffLinearIndependentTheory.aevalEqZero (a A) I J ≠ 0) ∧
      ∀ A (I' : Fin (r + 1) → ι) (J' : Fin (r + 1) → κ), ConsInjectiveIffLinearIndependentTheory.aevalEqZero (a A) I' J' = 0 := by
    have hex : ∃ r, ∀ A (I : Fin (r + 1) → ι) (J : Fin (r + 1) → κ), ConsInjectiveIffLinearIndependentTheory.aevalEqZero (a A) I J = 0 :=
      ⟨Fintype.card κ, fun A I J => by_contra fun h => absurd (rk A _ I J h) (by omega)⟩
    have h1 := Nat.find_spec hex
    have h2 := fun m => Nat.find_min hex (m := m)
    generalize Nat.find hex = n at h1 h2
    rcases n with _ | r
    · exact ⟨0, Fin.elim0, Fin.elim0, ⟨0, by simp [ConsInjectiveIffLinearIndependentTheory.aevalEqZero]⟩, h1⟩
    · have h3 := h2 r (by omega)
      push Not at h3
      obtain ⟨A, I, J, h4⟩ := h3
      exact ⟨r + 1, I, J, ⟨A, h4⟩, h1⟩
  have pm : ∀ J : Fin r → κ, filterInProof (Fintype.card κ * d) fun A => ConsInjectiveIffLinearIndependentTheory.aevalEqZero (a A) I J := fun J =>
    (filterInProof.det fun p q => ha _ _).mono (Nat.mul_le_mul_right _ (rk _ _ _ _ h0))
  have Ji : Function.Injective J := fun p q h => by_contra fun hn => h0 (det_zero_of_column_eq hn fun k => by simp [h])
  let c : κ → Fin (r + 1) → κ := fun k => Fin.cons k J
  let v : κ → (α → ℂ) → κ → ℂ := fun k A j => ∑ q, if c k q = j then (-1) ^ (q : ℕ) * ConsInjectiveIffLinearIndependentTheory.aevalEqZero (a A) I (c k ∘ q.succAbove) else 0
  have hvImpl : ∀ k A i, a A i ⬝ᵥ v k A = 0 := fun k A i => by
    rw [← hz A (Fin.cons i I) (c k), ConsInjectiveIffLinearIndependentTheory.aevalEqZero, det_succ_row_zero]
    simp only [dotProduct, v, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← mul_assoc, mul_comm (a A i _)]
    rfl
  refine ⟨_, v, pm J, ⟨A₀, h0⟩, fun k j => filterInProof.mprInProof _ fun q => ?_, hvImpl, fun A hd x hx w hw => ?_⟩
  · split_ifs
    exacts [((filterInProof.const (n := 0) _).mul (pm _)).mono (by simp), filterInProof.const 0]
  have hl : ∀ k l, l ∉ Set.range J → v k A l = if k = l then ConsInjectiveIffLinearIndependentTheory.aevalEqZero (a A) I J else 0 := fun k l h => by
    have e0 : ∀ q : Fin r, ¬c k q.succ = l := fun q e => h ⟨q, e⟩
    simp only [v, Fin.sum_univ_succ, e0, ite_false, Finset.sum_const_zero, add_zero]
    exact if_congr Iff.rfl (by rw [Fin.val_zero, pow_zero, one_mul]; rfl) rfl
  let s : Finset κ := Finset.univ.filter (· ∉ Set.range J)
  let y : κ → ℂ := x - ∑ k ∈ s, (x k / ConsInjectiveIffLinearIndependentTheory.aevalEqZero (a A) I J) • v k A
  have y1Impl : ∀ l, l ∉ Set.range J → y l = 0 := fun l h => by
    simp only [y, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, hl _ l h, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq']
    rw [ite_eq_left (show l ∈ s from Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩), div_mul_cancel₀ _ hd, sub_self]
  have y2 : ∀ i, a A i ⬝ᵥ y = 0 := fun i => by
    simp only [y, dotProduct_sub, dotProduct_sum, dotProduct_smul, hx, hvImpl, smul_zero, Finset.sum_const_zero, sub_self]
  have hRLeY : y ∘ J = 0 := Matrix.eq_zero_of_mulVec_eq_zero hd (funext fun p => by
    refine Eq.trans ?_ (y2 (I p))
    exact Fintype.sum_of_injective J Ji _ _ (fun l h => by rw [y1Impl l h, mul_zero]) fun q => rfl)
  have maxInProof : y = 0 := funext fun l => by
    by_cases h : l ∈ Set.range J
    · obtain ⟨q, rfl⟩ := h; exact congrFun hRLeY q
    · exact y1Impl l h
  by_contra hn
  push Not at hn
  refine hw ?_
  rw [sub_eq_zero.1 maxInProof]
  simp only [dotProduct_sum, dotProduct_smul, hn, smul_zero, Finset.sum_const_zero]

section
variable (σ : Type) [Fintype σ] [DecidableEq σ] (d : ℕ)
def IntermediateFieldBaseSubmoduleSum : Type := {μ : σ →₀ ℕ // μ ∈ Finset.univ.finsuppAntidiag d}
instance : Fintype (IntermediateFieldBaseSubmoduleSum σ d) := Finset.Subtype.fintype _
theorem cardBound_40 : Fintype.card (IntermediateFieldBaseSubmoduleSum σ d) ≤ (d + 1) ^ Fintype.card σ := by
  refine (Fintype.card_coe _).le.trans <| le_trans (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (d + 1))
    (fun μ => (μ : _ → ℕ)) (fun μ hμ => ?_) fun μ _ ν _ h => DFunLike.coe_injective h) (by simp)
  exact Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun o => Finset.mem_range.2 (Nat.lt_succ_of_le
    ((Finset.single_le_sum (f := μ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)).trans (Finset.mem_finsuppAntidiag.1 hμ).1.le)))
variable {σ d}
theorem sumEqProd_3 (μ : IntermediateFieldBaseSubmoduleSum σ d) : ∑ o, μ.1 o = d := by
  exact (Finset.mem_finsuppAntidiag.1 μ.2).1
def finsuppAntidiagIffDegree (μ : IntermediateFieldBaseSubmoduleSum σ d) : MvPolynomial σ ℂ := monomial μ.1 1
theorem isHomogeneousInProof_5 (μ : IntermediateFieldBaseSubmoduleSum σ d) : (finsuppAntidiagIffDegree μ).IsHomogeneous d := by
  exact isHomogeneous_monomial _ ((Finsupp.degree_eq_sum _).trans (sumEqProd_3 μ))
def G (v : IntermediateFieldBaseSubmoduleSum σ d → ℂ) : MvPolynomial σ ℂ := ∑ μ, v μ • finsuppAntidiagIffDegree μ
theorem isHomogeneousInProof_20 (v : IntermediateFieldBaseSubmoduleSum σ d → ℂ) : (G v).IsHomogeneous d := by
  exact (homogeneousSubmodule σ ℂ d).sum_mem fun μ _ => Submodule.smul_mem _ _ (isHomogeneousInProof_5 μ)
theorem mapSumMapSmulGt_2 (φ : MvPolynomial σ ℂ →ₗ[ℂ] ℂ) (v : IntermediateFieldBaseSubmoduleSum σ d → ℂ) : φ (G v) = (fun μ => φ (finsuppAntidiagIffDegree μ)) ⬝ᵥ v := by
  simp only [G, map_sum, map_smul, dotProduct, smul_eq_mul, mul_comm]
theorem evalIdentity_85 (p : σ → ℂ) (v : IntermediateFieldBaseSubmoduleSum σ d → ℂ) : eval p (G v) = (fun μ => eval p (finsuppAntidiagIffDegree μ)) ⬝ᵥ v := by
  simp only [G, map_sum, smul_eval, dotProduct, mul_comm]
theorem fIdentity_19 {F : MvPolynomial σ ℂ} (h : F.IsHomogeneous d) : ∃ v : IntermediateFieldBaseSubmoduleSum σ d → ℂ, G v = F := by
  refine ⟨fun μ => F.coeff μ.1, (Finset.sum_coe_sort _ fun μ => F.coeff μ • monomial μ (1 : ℂ)).trans ?_⟩
  simp only [smul_monomial, smul_eq_mul, mul_one]
  refine (Finset.sum_subset (fun μ hμ => ?_) fun μ _ hμ => ?_).symm.trans F.as_sum.symm
  · refine Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩
    simpa [Finsupp.weight_eq_sum] using h (mem_support_iff.1 hμ)
  · rw [notMem_support_iff.1 hμ, map_zero]
end

theorem optionEquivLeftIdentity {τ : Type} (H : MvPolynomial (Option τ) ℂ) :
    optionEquivLeft ℂ τ (pderiv none H) = (optionEquivLeft ℂ τ H).derivative := by
  classical
  induction H using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, pderiv_X, mul_comm, add_comm]
def aevalIdentity_2 {τ : Type} (H : MvPolynomial (Option τ) ℂ) (c : τ → ℂ) : Polynomial ℂ :=
  (optionEquivLeft ℂ τ H).map (aeval c : MvPolynomial τ ℂ →ₐ[ℂ] ℂ).toRingHom
theorem aevalIdentityEqMvPolynomial {τ : Type} (H : MvPolynomial (Option τ) ℂ) (p : Option τ → ℂ) : (aevalIdentity_2 H (p ∘ some)).eval (p none) = eval p H := by
  rw [aevalIdentity_2, Polynomial.eval_map, opt]
  exact congrArg (fun x => aeval x H) (funext fun o => by cases o <;> rfl)
theorem aevalIdentityIdentity_48 {τ : Type} (H : MvPolynomial (Option τ) ℂ) (c : τ → ℂ) : aevalIdentity_2 (pderiv none H) c = (aevalIdentity_2 H c).derivative := by
  rw [aevalIdentity_2, aevalIdentity_2, optionEquivLeftIdentity, Polynomial.derivative_map]

theorem aevalEqPolynomial (f : Polynomial ℂ) (hf : f.Monic) (r : ℂ) (hr : f.eval r = 0) (h0 : f.derivative.eval r ≠ 0) (η : ℝ) (e0 : 0 ≤ η)
    (h : ∀ r', f.eval r' = 0 → r' ≠ r → η ≤ ‖r - r'‖) : η ^ (f.natDegree - 1) ≤ ‖f.derivative.eval r‖ := by
  obtain ⟨g, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hr
  have idealIdentity := (Polynomial.monic_X_sub_C r).of_mul_monic_left hf
  have e : ((Polynomial.X - Polynomial.C r) * g).derivative.eval r = g.eval r := by simp
  rw [e] at h0 ⊢
  rw [(Polynomial.monic_X_sub_C r).natDegree_mul idealIdentity, Polynomial.natDegree_X_sub_C, Nat.add_sub_cancel_left,
    (IsAlgClosed.splits g).natDegree_eq_card_roots, (IsAlgClosed.splits g).eval_eq_prod_roots_of_monic idealIdentity]
  have h1 : ∀ r' ∈ g.roots, η ≤ ‖r - r'‖ := fun r' h' => by
    have := (Polynomial.isRoot_of_mem_roots h').eq_zero
    exact h r' (by simp [this]) fun e => h0 (e ▸ this)
  generalize g.roots = s at h1
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ']
    exact mul_le_mul (h1 a (Multiset.mem_cons_self _ _)) (ih fun r' h' => h1 r' (Multiset.mem_cons_of_mem h')) (by positivity)
      (norm_nonneg _)

theorem totalDegreeEqAeval_2 {κ σ : Type} [Fintype κ] [Fintype σ] {Z V : Set (κ → ℂ)} (hc : IsClosed Z) (hs : ∀ x ∈ Z, ∀ t : ℂ, t • x ∈ Z)
    (π : (κ → ℂ) → σ → ℂ) (c : Continuous π) (l : ∀ (t : ℂ) x, π (t • x) = t • π x) (h0 : ∀ x ∈ Z, π x = 0 → x = 0) {x₀ : κ → ℂ}
    (h1 : ∀ x ∈ Z, π x = π x₀ → x = x₀) (hV : V ∈ 𝓝[Z] x₀) : ∃ η > 0, ∀ x ∈ Z, dist (π x) (π x₀) < η → x ∈ V := by
  obtain ⟨ε, e0, e1⟩ := ((isCompact_sphere (0 : κ → ℂ) 1).inter_left hc).exists_forall_le' (f := fun x => ‖π x‖) (a := 0)
    c.norm.continuousOn fun x hx => norm_pos_iff.2 fun e => by simpa [h0 x hx.1 e] using hx.2
  have e2 : ∀ x ∈ Z, ε * ‖x‖ ≤ ‖π x‖ := fun x hx => by
    rcases (norm_nonneg x).eq_or_lt with e | e
    · rw [← e, mul_zero]; exact norm_nonneg _
    · have := e1 (((‖x‖⁻¹ : ℝ) : ℂ) • x) ⟨hs x hx _, by simp [norm_smul, e.ne']⟩
      rw [l, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_eq_div] at this
      exact (le_div_iff₀ e).1 this
  obtain ⟨O, oneMemPow, powBoundInProof, oneBound⟩ := mem_nhdsWithin.1 hV
  obtain ⟨η, n0, n1⟩ := ((isCompact_closedBall (0 : κ → ℂ) ((‖π x₀‖ + 1) / ε)).inter_left (hc.sdiff oneMemPow)).exists_forall_le'
    (f := fun x => dist (π x) (π x₀)) (a := 0) (by fun_prop) fun x hx => dist_pos.2 fun e => hx.1.2 (h1 x hx.1.1 e ▸ powBoundInProof)
  refine ⟨min η 1, lt_min n0 one_pos, fun x hx h => oneBound ⟨by_contra fun hn => ?_, hx⟩⟩
  refine absurd (n1 x ⟨⟨hx, hn⟩, mem_closedBall_zero_iff.2 ((le_div_iff₀' e0).2 ((e2 x hx).trans ?_))⟩) (lt_min_iff.1 h).1.not_ge
  exact norm_le_of_mem_closedBall (lt_min_iff.1 h).2.le

theorem condImpl {P 𝔄 κ : Type} [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [CharZero P] [CommRing 𝔄] [IsDomain 𝔄] [Algebra P 𝔄]
    [FaithfulSMul P 𝔄] [Algebra.IsIntegral P 𝔄] (u : 𝔄) (β : κ → 𝔄) (hβ : ∀ T : Subalgebra P 𝔄, (∀ i, β i ∈ T) → ∀ x, x ∈ T)
    (hp : ∀ i, ∃ g h : Polynomial P, g.aeval u ≠ 0 ∧ g.aeval u * β i = h.aeval u) (F : Polynomial P) (hF : F.aeval u = 0)
    (p q : 𝔄) (hq : q ≠ 0) (hi : IsIntegral 𝔄 (algebraMap 𝔄 (FractionRing 𝔄) p / algebraMap 𝔄 (FractionRing 𝔄) q)) :
    ∃ r, F.derivative.aeval u * p = r * q := by
  let K := FractionRing P
  let L := FractionRing 𝔄
  let _ : Algebra K L := FractionRing.liftAlgebra P L
  let ι := IsScalarTower.toAlgHom P 𝔄 L
  have ii : Function.Injective ι := IsFractionRing.injective 𝔄 L
  have hu : IsIntegral P u := Algebra.IsIntegral.isIntegral u
  have hx : IsIntegral P (ι u) := hu.map ι
  have hk : IsIntegral K (ι u) := hx.tower_top
  let E := IntermediateField.adjoin K {ι u}
  let T : Subalgebra P 𝔄 := (E.toSubalgebra.restrictScalars P).comap ι
  have t1 : ∀ g : Polynomial P, ι (g.aeval u) ∈ E := fun g => (Algebra.adjoin_le (S := T) (Set.singleton_subset_iff.2
    (IntermediateField.mem_adjoin_simple_self K _)) (Polynomial.aeval_mem_adjoin_singleton P u) :)
  have t2 : ∀ x, ι x ∈ E := hβ T fun i => by
    obtain ⟨g, h, g0Impl, e⟩ := hp i
    show ι (β i) ∈ E
    rw [show ι (β i) = ι (h.aeval u) / ι (g.aeval u) by
      rw [← e, map_mul, mul_div_cancel_left₀ _ ((map_ne_zero_iff _ ii).2 g0Impl)]]
    exact E.div_mem (t1 h) (t1 g)
  have t3Impl : E = ⊤ := eq_top_iff.2 fun x _ => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝔄) x
    exact E.div_mem (t2 a) (t2 b)
  have univPiFinset : Algebra.adjoin K {ι u} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hk.isAlgebraic]
    exact congrArg IntermediateField.toSubalgebra t3Impl
  have : FiniteDimensional K L := by
    have := IntermediateField.adjoin.finiteDimensional hk
    exact ((IntermediateField.equivOfEq t3Impl).trans IntermediateField.topEquiv).toLinearEquiv.finiteDimensional
  have hw : ι p / ι q ∈ (Algebra.traceForm K L).dualSubmodule (Algebra.adjoin P {ι u}).toSubmodule :=
    (LinearMap.BilinForm.mem_dualSubmodule _).2 fun y hy => Submodule.mem_one.2 (IsIntegrallyClosed.isIntegral_iff.1
      (Algebra.isIntegral_trace ((isIntegral_trans _ hi).mul (Algebra.adjoin_le (S := integralClosure P L)
        (Set.singleton_subset_iff.2 hx) hy))))
  rw [traceForm_dualSubmodule_adjoin P K univPiFinset hx] at hw
  obtain ⟨b, hb, e⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hw
  obtain ⟨r, rfl⟩ : b ∈ ι.range := Algebra.adjoin_le (S := ι.range) (Set.singleton_subset_iff.2 ⟨u, rfl⟩) hb
  obtain ⟨h, rfl⟩ := minpoly.isIntegrallyClosed_dvd hu hF
  have e1 : Polynomial.aeval (ι u) (minpoly K (ι u)).derivative = ι ((minpoly P u).derivative.aeval u) := by
    rw [show minpoly K (ι u) = _ from minpoly.isIntegrallyClosed_eq_field_fractions K L hu, Polynomial.derivative_map,
      Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply]
  rw [e1] at e
  rw [Polynomial.derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
  generalize (minpoly P u).derivative.aeval u = m at e
  by_cases m0 : m = 0
  · exact ⟨0, by simp [m0]⟩
  refine ⟨h.aeval u * r, ii ?_⟩
  have e2 : (ι m)⁻¹ * ι r = ι p / ι q := e
  rw [inv_mul_eq_div, div_eq_div_iff ((map_ne_zero_iff _ ii).2 m0) ((map_ne_zero_iff _ ii).2 hq)] at e2
  simp only [map_mul]
  linear_combination (-ι (h.aeval u)) * e2

end PureShimura.InvariantKernel.SubringMvPolynomialCarrier
