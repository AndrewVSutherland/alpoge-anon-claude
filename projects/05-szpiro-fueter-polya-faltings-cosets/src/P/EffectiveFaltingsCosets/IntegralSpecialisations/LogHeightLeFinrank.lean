module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.CorollariesLogCotangentCondition
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_4.FramesImpl
open NumberField Height Module MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm

private theorem boundedDegree_8 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem coeffEqSupport_7 {σ : Type} {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) :
    ∑ a ∈ s, (P.coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs :=
  (Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]).symm

private theorem supportBound_7 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [← coeffEqSupport_7 (support_sub σ P Q),
    ← coeffEqSupport_7 (s := P.support ∪ Q.support) Finset.subset_union_left,
    ← coeffEqSupport_7 (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_sub_le _ _

private theorem renameEqSupport {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (rename f P).support, ((rename f P).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

private theorem boundedDegreeRename_5 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) :
    Bounded (g + 1) (X none - rename some P : MvPolynomial (Option σ) ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), (supportBound_7 _ _).trans ?_⟩
  · rw [totalDegree_X]
    omega
  · exact (totalDegree_rename_le _ _).trans (hP.1.trans (Nat.le_succ g))
  · classical
    rw [renameEqSupport (Option.some_injective σ), support_X, Finset.sum_singleton,
      coeff_X]
    simp only [ite_true, Int.natAbs_one, pow_succ]
    have := hP.2
    have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    omega

private theorem renameNeZero {σ : Type} (P : MvPolynomial σ ℤ) :
    (X none - rename some P : MvPolynomial (Option σ) ℤ) ≠ 0 := by
  intro h
  have := congrArg (aeval fun o : Option σ => o.elim (P + 1) X) h
  rw [map_sub, aeval_X, aeval_rename] at this
  simp [Function.comp_def] at this

private theorem algOfSizeAeval {τ K : Type} [CommRing K] {g : ℕ} (y : τ → K)
    {P : MvPolynomial τ ℤ} (hP : Bounded g P) : AlgOfSize (g + 1) y (aeval y P) := by
  refine ⟨X none - rename some P, renameNeZero P, boundedDegreeRename_5 hP, ?_⟩
  rw [map_sub, aeval_X, aeval_rename]
  simp [Function.comp_def]

private theorem algOfSize_5 {τ K : Type} [CommRing K] (y : τ → K) (a : τ) : AlgOfSize 1 y (y a) := by
  have hNeInProof : (X none - X (some a) : MvPolynomial (Option τ) ℤ) ≠ 0 := sub_ne_zero.mpr fun h => by
    have := X_injective (R := ℤ) h
    simp at this
  have hb : Bounded 1 (X none - X (some a) : MvPolynomial (Option τ) ℤ) := by
    refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le), ?_⟩
    refine (supportBound_7 _ _).trans ?_
    simp [support_X, coeff_X]
  refine ⟨_, hNeInProof, hb, ?_⟩
  simp

private theorem optionEquivLeftInProof {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : Bounded g R) : NatDegreeBoundedDegreeCondition g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := boundedDegree_2 σ σ g g 0 0
  exact h R hR

private theorem aevalEqOptionEquivLeft_2 {σ A : Type} [CommRing A] (a : A) (v : σ → A)
    (P : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim a v) P =
      (optionEquivLeft ℤ σ P).eval₂ (aeval v).toRingHom a := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem aevalNeZero_4 {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {c : MvPolynomial τ ℤ} (hc : c ≠ 0) : aeval y c ≠ 0 := by
  intro h
  rw [← MvPolynomial.aeval_map_algebraMap ℚ] at h
  refine hc (map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
  rw [algebraicIndependent_iff.1 hy _ h, map_zero]

private theorem aevalIdentity_93 {ι K F : Type} [Field K] [Field F] (z : PointImpl K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (Q : MvPolynomial ι ℤ) :
    aeval w Q ∈ z.A ∧ z.val (aeval w Q) = aeval (z.val ∘ w) Q := by
  classical
  set ψ : MvPolynomial ι ℤ →+* z.A := eval₂Hom (Int.castRingHom z.A) fun l => ⟨w l, hw l⟩
  have h1 : z.A.subtype.comp ψ = (aeval w).toRingHom :=
    ringHom_ext (fun r => by simp [ψ]) fun l => by simp [ψ]
  have h2 : z.φ.comp ψ = (aeval (z.val ∘ w)).toRingHom :=
    ringHom_ext (fun r => by simp [ψ]) fun l => by simp [ψ, PointImpl.val, hw l]
  have e : aeval w Q = ψ Q := (congrArg (· Q) h1).symm
  have hmem : aeval w Q ∈ z.A := e ▸ (ψ Q).2
  refine ⟨hmem, ?_⟩
  rw [PointImpl.val, dite_eq_left hmem, show (⟨aeval w Q, hmem⟩ : z.A) = ψ Q from Subtype.ext e]
  exact congrArg (· Q) h2

private theorem valueEqZero_2 {K F : Type} [Field K] [Field F] (z : PointImpl K F) : z.val 0 = 0 := by
  rw [PointImpl.val, dite_eq_left z.A.zero_mem]
  exact map_zero z.φ

theorem logHeightLeFinrank_28 {G : ℕ → ℕ} (hR : LangImpl.NumberFieldPolynomialCondition G) {K : Type} [Field K] [CharZero K] {τ : Type}
    [Fintype τ] {v : τ → K} (hvImpl : AlgebraicIndependent ℚ v) {m m' : ℕ} (hm : m + 1 ≤ m') {x : K}
    (hx : AlgOfSize m v x) {F : Type} [Field F] [NumberField F] (z : PointImpl K F) (hz : TendstoHeightPushCondition m' v z) :
    logHeight₁ (z.val x) ≤ G m * (finrank ℚ F + ∑ a, logHeight₁ (z.val (v a))) := by
  classical
  obtain ⟨H, hH0, boundedDegree_138, hAevalIdentity_5⟩ := hx
  have algebraMapInProof_153 : ∀ a, v a ∈ z.A := fun a =>
    (hz (v a) (let ⟨P, hP0, hPb, hPv⟩ := algOfSize_5 v a; ⟨P, hP0, boundedDegree_8 (by omega) hPb, hPv⟩)).1
  have hxA : x ∈ z.A := (hz x ⟨H, hH0, boundedDegree_8 (by omega) boundedDegree_138, hAevalIdentity_5⟩).1
  have hRb : NatDegreeBoundedDegreeCondition m (optionEquivLeft ℤ τ H) := optionEquivLeftInProof boundedDegree_138
  have hR0Impl : optionEquivLeft ℤ τ H ≠ 0 := fun h =>
    hH0 ((optionEquivLeft ℤ τ).injective (h.trans (map_zero _).symm))
  have hq : (optionEquivLeft ℤ τ H).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR0Impl
  have hc : aeval v (optionEquivLeft ℤ τ H).leadingCoeff ≠ 0 := aevalNeZero_4 hvImpl hq
  have hCNotMemAdjoin : AlgOfSize m' v (aeval v (optionEquivLeft ℤ τ H).leadingCoeff) :=
    let ⟨P, hP0, hPb, hPv⟩ := algOfSizeAeval v (hRb.2 (optionEquivLeft ℤ τ H).natDegree)
    ⟨P, hP0, boundedDegree_8 hm hPb, hPv⟩
  have hcz := (hz _ hCNotMemAdjoin).2 hc
  rw [(aevalIdentity_93 z v algebraMapInProof_153 _).2] at hcz
  have hw : ∀ o, (fun o : Option τ => o.elim x v) o ∈ z.A := fun o => by cases o <;> simp [hxA, algebraMapInProof_153]
  have hHEqSpan := (aevalIdentity_93 z _ hw H).2
  rw [hAevalIdentity_5, valueEqZero_2] at hHEqSpan
  have hcomp : (z.val ∘ fun o : Option τ => o.elim x v) = fun o => o.elim (z.val x) (z.val ∘ v) := by
    funext o
    cases o <;> rfl
  rw [hcomp, aevalEqOptionEquivLeft_2] at hHEqSpan
  have key := hR m F τ (z.val ∘ v) (z.val x) _ hRb ⟨_, hcz⟩ hHEqSpan.symm
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have e : ∀ y : F, AbcStatement.ht y = logHeight₁ y / finrank ℚ F := fun y => rfl
  simp only [e, Function.comp_apply, ← Finset.sum_div] at key
  rw [div_le_iff₀ hF] at key
  calc logHeight₁ (z.val x) ≤ G m * (1 + (∑ a, logHeight₁ (z.val (v a))) / finrank ℚ F) * finrank ℚ F := key
    _ = G m * (finrank ℚ F + ∑ a, logHeight₁ (z.val (v a))) := by field_simp

end Corollaries.LogCotangent.GCondition_4.FramesImpl
