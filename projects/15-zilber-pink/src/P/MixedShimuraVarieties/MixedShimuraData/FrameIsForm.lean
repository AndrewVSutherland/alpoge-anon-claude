import P.MixedShimuraVarieties.MixedShimuraData.AddSubmonoidGrp
import P.SiegelModularVarieties.UniformOptimalBounds.IteratedTower
import P.MixedShimuraVarieties.MixedShimuraData.ToBlocksFromBlocksN

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimuraBounds.SubalgebraEndFilterRelData
open Matrix PureShimura PureShimura.L MixedShimura MixedShimura.SeparatingForms Set Filter MvPolynomial
open OptimalSubvarieties (matrixInProof_12)
open SiegelOptimalBounds (SubfieldWittVectorCondition)
theorem evalNeZero_17 {ι κ : Type} [Finite κ] (P : ι → MvPolynomial κ ℂ) :
    ∃ T : Finset ι, ∀ x i, eval x (P i) ≠ 0 → ∃ j ∈ T, eval x (P j) ≠ 0 := by
  classical
  obtain ⟨T, t, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian (Ideal.span (range P)))
  obtain ⟨T, -, rfl⟩ := Finset.subset_set_image_iff.1 (t.trans_eq image_univ.symm)
  exact ⟨T, fun x i n => by_contra fun u => n ((e.le.trans (Ideal.span_le (I := RingHom.ker (eval x)).2 fun f w =>
    let ⟨j, a, b⟩ := Finset.mem_image.1 w; b ▸ not_not.1 fun z => u ⟨j, a, z⟩)) (Ideal.subset_span ⟨i, rfl⟩))⟩
variable {n : ℕ} {D : Datum n} {μ₀ : MatrixMvPolynomialCondition n ℂ} {Γ : Subgroup (memPts n)} {k c : ℕ} {F : FrameMatrix D μ₀ → ℂ}
  {H : ℕ → MatrixMvPolynomialCondition n ℚ → Prop}
variable (D μ₀ Γ H) in
def submoduleFrame (k c : ℕ) : Submodule ℂ (FrameMatrix D μ₀ → ℂ) := .span ℂ {F | ∃ χ, H c χ ∧ IsForm D μ₀ Γ k χ F}
variable (D μ₀ Γ H) in
def frameIsForm (δ : ℕ) : Set (MatrixMvPolynomialCondition n ℂ → ℂ) := {F | ∃ k ≤ δ, ∃ (s : Finset (MatrixMvPolynomialCondition n ℚ)) (f : MatrixMvPolynomialCondition n ℚ → FrameMatrix D μ₀ → ℂ),
  (∀ χ ∈ s, H δ χ ∧ IsForm D μ₀ Γ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
    ∀ μ B, IsFrame D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}
theorem fMemSubmoduleFrame_2 (ht : ∀ χ, ∀ᶠ c in atTop, H c χ) {χ} (h : F ∈ toAffinePoint_9 D μ₀ Γ k χ) : ∀ᶠ c in atTop, F ∈ submoduleFrame D μ₀ Γ H k c := by
  induction h using Submodule.span_induction with
  | mem F h => exact h.elim fun χ u => (ht χ).mono fun _ v => Submodule.subset_span ⟨χ, v, u.1⟩
  | zero => exact .of_forall fun _ => zero_mem _
  | add _ _ _ _ h h' => exact (h.and h').mono fun _ u => add_mem u.1 u.2
  | smul z _ _ h => exact h.mono fun _ => Submodule.smul_mem _ z
theorem existsFrameIsForm (x : EncArrTopEncData D μ₀) (h : F ∈ submoduleFrame D μ₀ Γ H k c) (l : k ≤ c) :
    ∃ Φ ∈ frameIsForm D.numberFieldEqOne μ₀ Γ H c, ∀ μ B, IsFrame D μ₀ μ B → (Φ μ = 0 ↔ F B = 0) := by
  classical
  obtain ⟨s, f, p, rfl⟩ : ∃ (s : Finset (MatrixMvPolynomialCondition n ℚ)) (f : MatrixMvPolynomialCondition n ℚ → FrameMatrix D μ₀ → ℂ), (∀ χ ∈ s, H c χ ∧ IsForm D μ₀ Γ k χ (f χ)) ∧
      F = ∑ χ ∈ s, f χ := by
    induction h using Submodule.span_induction with
    | mem F h => exact h.elim fun χ u => ⟨{χ}, fun _ => F, by simpa using u, by simp⟩
    | zero => exact ⟨∅, 0, by simp, by simp⟩
    | smul z F _ h =>
      obtain ⟨s, f, p, rfl⟩ := h
      exact ⟨s, fun χ => z • f χ, fun χ u => ⟨(p χ u).1, by simpa using isForm_8 (p χ u).2 (p χ u).2 z 0⟩, Finset.smul_sum⟩
    | add F F' _ _ h h' =>
      obtain ⟨s, f, p, rfl⟩ := h
      obtain ⟨s', f', p', rfl⟩ := h'
      refine ⟨s ∪ s', fun χ => (if χ ∈ s then f χ else 0) + if χ ∈ s' then f' χ else 0, fun χ u => ?_, by simp [Finset.sum_add_distrib]⟩
      by_cases v : χ ∈ s <;> by_cases v' : χ ∈ s' <;> simp only [v, v', if_true, if_false, add_zero, zero_add]
      exacts [⟨(p χ v).1, by simpa using isForm_8 (p χ v).2 (p' χ v').2 1 1⟩, p χ v, p' χ v', ((Finset.mem_union.1 u).elim v v').elim]
  have q : ∀ μ B, IsFrame D μ₀ μ B → ((if ∀ B, IsFrame D μ₀ μ B → ∑ χ ∈ s, f χ B = 0 then 0 else 1 : ℂ) = 0 ↔ ∑ χ ∈ s, f χ B = 0) :=
    fun μ B u => ⟨fun e => by_contra fun z => by rw [if_neg fun y => z (y B u)] at e; exact one_ne_zero e, fun e => if_pos fun B' u' => by
      obtain ⟨g, d, rfl⟩ := x.two μ B' B u' u
      rw [← Finset.sum_congr rfl fun χ v => (p χ v).2.wt μ B' u' g d, ← Finset.sum_mul]
      exact mul_eq_zero_of_left e _⟩
  exact ⟨_, ⟨k, l, s, f, fun χ o => ⟨(p χ o).1, ⟨(p χ o).2.1, (p χ o).2.2, (p χ o).2.3, (p χ o).2.4, (p χ o).2.5⟩, fun _ _ y v => by
    rw [(Submodule.mem_bot _).1 v, dotProduct_zero, dotProduct_zero]⟩, q⟩, fun μ B u => (q μ B u).trans (by rw [Finset.sum_apply])⟩
variable {κ : Type} [Fintype κ] {G : κ → FrameMatrix D μ₀ → ℂ}
theorem prodMemCard_6 (h : ∀ i, ∃ χ, G i ∈ toAffinePoint_9 D μ₀ Γ k χ) (i₀) (α : Multiset κ) : ∃ χ, G i₀ * (α.map G).prod ∈ toAffinePoint_9 D μ₀ Γ (k * (α.card + 1)) χ := by
  induction α using Multiset.induction with
  | empty => simpa using h i₀
  | cons i α ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, mul_comm (G i), Multiset.card_cons, mul_add_one]
    exact ih.elim fun _ u => (h i).elim fun _ v => ⟨_, mulMemAdd_16 u v⟩
theorem mvPolynomialMemSubmoduleFrame (ht : ∀ χ, ∀ᶠ c in atTop, H c χ) (h : ∀ i, ∃ χ, G i ∈ toAffinePoint_9 D μ₀ Γ k χ) (i₀) (d : ℕ) : ∀ᶠ c in atTop, ∀ P : MvPolynomial κ ℂ, P.IsHomogeneous d →
    (fun B => G i₀ B * eval (G · B) P) ∈ submoduleFrame D μ₀ Γ H (k * (d + 1)) c := by
  classical
  refine ((eventually_all_finite (Finsupp.finite_of_degree_eq d)).2 fun α _ => (prodMemCard_6 h i₀ α.toMultiset).elim fun _ => fMemSubmoduleFrame_2 ht).mono
    fun c u P p => ?_
  have d' : ∀ α ∈ P.support, α.degree = d := fun α v => by_contra fun z => mem_support_iff.1 v (p.coeff_eq_zero z)
  convert sum_mem fun α v => Submodule.smul_mem _ (P.coeff α) (show _ ∈ submoduleFrame D μ₀ Γ H (k * (d + 1)) c by
    have := u α (d' α v); rwa [Finsupp.card_toMultiset, show α.sum (fun _ => id) = d from d' α v] at this) using 1
  ext B
  simp [eval_eq, Finset.mul_sum, Finset.prod_multiset_map_count, mul_left_comm]
variable {B₀ : FrameMatrix D μ₀} {k₀ χ₀ E} (K : CenterInvariant B₀ k₀ χ₀ E) (A : DimCondition D μ₀ Γ) {Θ : MatrixMvPolynomialCondition n ℂ → κ → ℂ}
  (minpolyIdentity : ∀ i, ∃ χ f, FrameAnalyticOnDetBijOnData D μ₀ 0 χ f ∧ ∀ μ B, IsFrame D μ₀ μ B → f B = Θ μ i) (ne : ∀ μ ∈ hermitianDomain D μ₀, Θ μ ≠ 0)
  (pa : ∀ γ ∈ Γ, ∀ μ ∈ hermitianDomain D μ₀, SiegelModularVarieties.IdealIndRenameBindData (Θ μ) (Θ (idealIdentity ℂ γ *ᵥ μ)))
include K A minpolyIdentity ne pa
theorem totalDegreeEqAeval {μ B} (y : IsFrame D μ₀ μ B) : ∃ (k : ℕ) (i₀ : κ) (G : κ → FrameMatrix D μ₀ → ℂ), (∀ i, ∃ χ, G i ∈ toAffinePoint_9 D μ₀ Γ k χ) ∧ G i₀ B ≠ 0 ∧
    ∀ μ B, IsFrame D μ₀ μ B → G i₀ B ≠ 0 → SiegelModularVarieties.IdealIndRenameBindData (Θ μ) (G · B) := by
  choose χ f p q using minpolyIdentity
  obtain ⟨i₀, b2Impl⟩ := Function.ne_iff.1 (ne μ y.1)
  obtain ⟨c, S⟩ := K.smImpl A ((finite_range χ).insert χ₀)
  obtain ⟨μ₁, y₁⟩ := K.fr
  obtain ⟨m, g⟩ := (eventually_all.2 fun i => K.fMemSubmodule_11 (Γ := Γ) (𝒳 := insert χ₀ (range χ)) ⟨indexIsForm (p i), (p i).matrixEqFinitePlace μ₁ B₀ y₁⟩
    (AddSubmonoid.subset_closure (.inr ⟨i, rfl⟩)) fun _ _ => rfl).exists
  have G := fun i => K.inlInProof_2 (c := c) (m := 2 * c + m) (mem_insert _ _) (g i) (by omega) 0
  simp only [zero_add, pow_one] at G
  choose Φ a1 a2 using fun j i => K.powerSeriesEqTeichmuller A (S _ K.fr) (K.monoPowLePowLeft (K.intermediateFieldEqTop_5 (K.powMemSubmodule_12 (G i₀) j) (G i)) (le_add_of_nonneg_left (by positivity)))
  obtain ⟨j, n⟩ : ∃ j, Φ j i₀ B ≠ 0 := by_contra fun c => by
    have := valueEqZero_191 (z' := fun i : Empty => i.elim) (by simpa only [pow_zero, one_mul] using (a2 0 i₀ B ⟨μ, y⟩).summable.norm) .of_finite
      (fun j => (a2 j i₀ B ⟨μ, y⟩).tsum_eq.trans ((not_not.1 fun v => c ⟨j, v⟩).trans tsum_empty.symm)) (1 : Γ) fun i => i.elim
    have i := (K.subInProof_82 (G i₀) K.fr).1.matrixGtEval A ⟨μ, y⟩ 1
    rw [this, Subgroup.coe_one, idealIdentityEqOne, matrixEqOne_18, nIdentity_2, Pi.mul_apply, q _ _ _ y] at i
    exact mul_ne_zero b2Impl (pow_ne_zero _ (K.ne B ⟨μ, y⟩)) i.symm
  refine ⟨_, i₀, Φ j, fun i => ⟨_, a1 j i⟩, n, fun μ B y n => ?_⟩
  have e : ∀ i, Φ j i B * Θ μ i₀ = Φ j i₀ B * Θ μ i := fun i => ((a2 j i B ⟨μ, y⟩).mul_right _).unique (by
    convert (a2 j i₀ B ⟨μ, y⟩).mul_right _ using 2 with t
    obtain ⟨μ', v, rfl, -⟩ := idealIdentityIdentity_10 A y t
    obtain ⟨s, -, w⟩ := pa _ t.out.2 _ v.1
    simp only [w, Pi.mul_apply, q _ _ _ v, Pi.smul_apply, smul_eq_mul]
    ring)
  have z : Θ μ i₀ ≠ 0 := fun z => ne μ y.1 (funext fun i => (mul_eq_zero.1 ((e i).symm.trans (mul_eq_zero_of_right _ z))).resolve_left n)
  exact ⟨_, div_ne_zero n z, funext fun i => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_right₀ _ z]⟩
theorem valuationEqOne_6 (ht : ∀ χ, ∀ᶠ c in atTop, H c χ) (subringInProof_18 : ∀ c, ∀ Φ ∈ frameIsForm D.numberFieldEqOne μ₀ Γ H c, ∀ p ∈ hermitianDomain D μ₀, Φ p ≠ 0 → ∃ P : MvPolynomial κ ℂ, eval (Θ p) P ≠ 0 ∧
    ∀ μ ∈ hermitianDomain D μ₀, Φ μ = 0 → eval (Θ μ) P = 0) (δ : ℕ) : ∀ᶠ c in atTop, ∀ P, SubfieldWittVectorCondition univ δ P → ∀ p ∈ hermitianDomain D μ₀, eval (Θ p) P ≠ 0 →
      ∃ Φ ∈ frameIsForm D.numberFieldEqOne μ₀ Γ H c, Φ p ≠ 0 ∧ ∀ μ ∈ hermitianDomain D μ₀, eval (Θ μ) P = 0 → Φ μ = 0 := by
  choose! β y using K.ex
  choose k i₀ G g1 g2 continuousLinearMapInProof using fun p : hermitianDomain D μ₀ => totalDegreeEqAeval K A minpolyIdentity ne pa (y p p.2)
  choose Q q1Impl q2Impl using fun p : hermitianDomain D μ₀ => show ∃ P : MvPolynomial κ ℂ, eval (Θ p) P ≠ 0 ∧ ∀ μ ∈ hermitianDomain D μ₀, G p (i₀ p) (β μ) = 0 →
      eval (Θ μ) P = 0 by
    obtain ⟨c, u, l⟩ := (((g1 p (i₀ p)).elim fun _ => fMemSubmoduleFrame_2 ht).and (eventually_ge_atTop (k p))).exists
    obtain ⟨Φ, v, w⟩ := existsFrameIsForm K.toEncArrTopEncData u l
    exact (subringInProof_18 c Φ v p p.2 (mt (w _ _ (y p p.2)).1 (g2 p))).imp fun P t => ⟨t.1, fun μ m z => t.2 μ m ((w _ _ (y μ m)).2 z)⟩
  obtain ⟨T, t⟩ := evalNeZero_17 Q
  refine (T.eventually_all.2 fun j _ => (eventually_all_finite (finite_le_nat δ)).2 fun d _ => (mvPolynomialMemSubmoduleFrame ht (g1 j) (i₀ j) d).and
    (eventually_ge_atTop (k j * (d + 1)))).mono fun c u P ⟨⟨d, l, h⟩, _⟩ p m z => ?_
  obtain ⟨j, j1Impl, j2Impl⟩ := t _ ⟨p, m⟩ (q1Impl _)
  obtain ⟨Φ, v, w⟩ := existsFrameIsForm K.toEncArrTopEncData ((u j j1Impl d l).1 P h) (u j j1Impl d l).2
  have e : ∀ μ ∈ hermitianDomain D μ₀, Φ μ = 0 ↔ G j (i₀ j) (β μ) ≠ 0 → eval (Θ μ) P = 0 := fun μ m => by
    rw [w _ _ (y μ m), mul_eq_zero, or_iff_not_imp_left]
    refine imp_congr_right fun z => ?_
    obtain ⟨s, s0, e⟩ := continuousLinearMapInProof j _ _ (y μ m) z
    rw [e, OptimalSubvarieties.mvPolynomialIdentity_2 h, mul_eq_zero_iff_left (pow_ne_zero _ s0)]
  exact ⟨Φ, v, fun w => z ((e p m).1 w (mt (q2Impl j p m) j2Impl)), fun μ m z => (e μ m).2 fun _ => z⟩
end MixedShimuraBounds.SubalgebraEndFilterRelData
