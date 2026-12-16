import P.MilnorWoodMethod.GenericSimpleBranching.CentralTransport

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.PointsLaurentSeriesTheory
open GenusImpl (CoeffCondition_2)
open PointedCurveAlgebra (existsMvPolynomialAeval_2 OrderEncardCondition CoeffConditionCondition pts shift)

private lemma isRootInProof_4 {A : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : A} {u : ComputableIrreducibleCondition k d}
    (h : existsMvPolynomialAeval_2 u.1 φ f = 0) (x : A →ₐ[ℂ] ℂ) : (u.F (x φ)).IsRoot (x f) := by
  have hx := congrArg x h
  simp only [existsMvPolynomialAeval_2, map_add, map_sub, map_pow, map_sum, map_smul, map_mul, map_zero, smul_eq_mul] at hx
  simpa [ComputableIrreducibleCondition.F, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum, eval_mul, mul_assoc] using hx

private lemma separableInProof_16 {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {u : ComputableIrreducibleCondition k d} {T : ℂ}
    (bGt : PointedCurveAlgebra.SubalgebraCoeffConditionCondition) (hA : OrderEncardCondition A γ) (hk : 0 < k) (hu : CoeffConditionCondition φ f u)
    (hcard : k ≤ (pts φ T).ncard) (hinj : InjOn (fun x => x f) (pts φ T)) : (u.F T).Separable := by
  classical
  obtain ⟨-, -, hfin, hF⟩ := bGt A γ k φ f hA hk hu.1 hu.2.1
  obtain ⟨hmonImpl, hdegImpl, -⟩ := (hF d u hu.2.2.1).2 T
  have hNeInProof : u.F T ≠ 0 := hmonImpl.ne_zero
  have hs : ((hfin T).toFinset.image fun x => x f).card = (pts φ T).ncard := by
    rw [Finset.card_image_of_injOn (by rw [Set.Finite.coe_toFinset]; exact hinj),
      Set.ncard_eq_toFinset_card _ (hfin T)]
  have hsub : ((hfin T).toFinset.image fun x => x f) ⊆ (u.F T).roots.toFinset := by
    intro y hy
    simp only [Finset.mem_image, Set.Finite.mem_toFinset] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [Multiset.mem_toFinset, mem_roots hNeInProof]
    have := isRootInProof_4 hu.2.2.1 x
    rwa [show x φ = T from hx] at this
  have h1 := Finset.card_le_card hsub
  have h2 := Multiset.toFinset_card_le (u.F T).roots
  have h3 := Polynomial.card_roots' (u.F T)
  have hnd : (u.F T).roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
  exact (nodup_roots_iff_of_splits hNeInProof (IsAlgClosed.splits _)).mp hnd

private lemma mvPolynomialIdentity_396 {k : ℕ} (Q : MvPolynomial (Fin k) ℂ) (p : Fin k → ℂ) :
    MvPolynomial.aeval (fun j (q : Fin k → ℂ) => q j) Q p = MvPolynomial.eval p Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P j hP => simp [hP]

private lemma qNeZero_3 {k : ℕ} {Q : MvPolynomial (Fin k) ℂ} {p : Fin k → ℂ}
    (h : MvPolynomial.eval p Q ≠ 0) : Q ≠ 0 := by
  rintro rfl
  simp at h

theorem hmonoShift : ArithmeticGeneratorsCondition_7 := by
  intro e hfam hSLeUniv hsep g n k d M a' hM hk hd
  obtain ⟨hC, hptImpl⟩ := hM
  have hk0Impl : 0 < k := by omega
  have hclImpl := e.leadingInProof g ℂ M.toMvPolynomialPolynomialConstBallData hC
  have hA : OrderEncardCondition M.ring g := e.arithmeticCondition_3.1 g M.toMvPolynomialPolynomialConstBallData hC
  have hmono : ∀ (j : ℕ) (b : Fin j → ℂ), 2 * g ≤ j →
      shift M.toMvPolynomialPolynomialConstBallData j b ∈ M.ring ∧ CoeffCondition_2 j (shift M.toMvPolynomialPolynomialConstBallData j b) :=
    fun j b hj => (hclImpl.2.2.2.1 j hj _).2 ⟨b, rfl⟩
  let f : M.ring := ⟨_, (hmono (k + 1) a' (by omega)).1⟩
  let φ : (Fin k → ℂ) → M.ring := fun a => ⟨_, (hmono k a (by omega)).1⟩
  have hplImpl := e.points ℂ g M.toMvPolynomialPolynomialConstBallData hC
  choose x hx using fun i => (hplImpl.2 (M.val i) (hptImpl i)).1
  have hvalImpl : ∀ a (v : TopologicalSpaceCarrier k d n), ShiftValueCondition M a a' v → ∀ i, v.2 i = (x i (φ a), x i f) := by
    intro a v hvImpl i
    rw [hvImpl.2 i, hx, hx]
  have hInjectiveEqBy_20 : Function.Injective M.val → Function.Injective x := by
    intro hinj i j hij
    apply hinj
    funext l
    have hl := congrArg (fun χ : M.ring →ₐ[ℂ] ℂ => χ ⟨M.f l, Algebra.subset_adjoin ⟨l, rfl⟩⟩) hij
    simp only [hx] at hl
    rwa [(hplImpl.2 _ (hptImpl i)).2.1 l, (hplImpl.2 _ (hptImpl j)).2.1 l] at hl
  let S : Subalgebra ℂ ((Fin k → ℂ) → ℂ) := (MvPolynomial.aeval fun j (q : Fin k → ℂ) => q j).range
  have hconst : ∀ c : ℂ, (fun _ : Fin k → ℂ => c) ∈ S := fun c =>
    (AlgHom.mem_range _).2 ⟨MvPolynomial.C c, by ext p; rw [mvPolynomialIdentity_396]; simp⟩
  have hcoord : ∀ j, (fun p : Fin k → ℂ => p j) ∈ S := fun j =>
    (AlgHom.mem_range _).2 ⟨MvPolynomial.X j, by ext p; rw [mvPolynomialIdentity_396]; simp⟩
  have aevalEqEvalEval : ∀ h ∈ S, ∃ Q : MvPolynomial (Fin k) ℂ, ∀ p, h p = MvPolynomial.eval p Q := by
    rintro h ⟨Q, rfl⟩
    exact ⟨Q, fun p => mvPolynomialIdentity_396 Q p⟩
  obtain ⟨u, matrixInProof_961, τ, -, -, -, hu⟩ := hfam g n k d (Fin k → ℂ) S M.cardLeDistBound (fun _ => M) id (fun _ => a') hk0Impl
    (by omega) hd (fun _ => ⟨⟨hC, hptImpl⟩, rfl⟩) (fun _ => hconst _) hcoord (fun _ => hconst _)
  let M₀ : CellData ℂ g 0 := ⟨M.toMvPolynomialPolynomialConstBallData, Fin.elim0⟩
  obtain ⟨u₀, realInProof_3, sumLeSum, -, -, -, minimalPeriodInProof⟩ := hfam g 0 k d (Fin k → ℂ) S M.cardLeDistBound (fun _ => M₀) id (fun _ => a') hk0Impl
    (by omega) hd (fun _ => ⟨⟨hC, fun i => i.elim0⟩, rfl⟩) (fun _ => hconst _) hcoord (fun _ => hconst _)
  choose hconstInProof_6 hScEqBy_3 using fun i => aevalEqEvalEval _ (τ i).2
  obtain ⟨Θ, hΘ⟩ := aevalEqEvalEval _ realInProof_3.2
  by_cases hic : IsIntegrallyClosed M.ring
  swap
  · refine ⟨1, one_ne_zero, fun a v _ hvImpl => ?_⟩
    have hN := (e.arithmeticCondition_9 M.ring g k d (φ a) f v.1 hA hk0Impl (hvImpl.1 (φ a) f rfl rfl)).1
    exact ⟨fun h => absurd (hN.1 h) hic, ⟨fun h => absurd (hN.1 h.1) hic, fun h => absurd h.1 hic⟩,
      fun h => absurd h.1 hic⟩
  obtain ⟨φ₁, hφ₁, hbrImpl⟩ := e.arithmeticCondition_25 g k M.toMvPolynomialPolynomialConstBallData hC hic hk
  obtain ⟨a₁, ha₁⟩ := (hclImpl.2.2.2.1 k (by omega) φ₁.1).1 ⟨φ₁.2, hφ₁⟩
  have hFrameIdentity_4 : Θ ≠ 0 := by
    apply qNeZero_3 (p := a₁)
    rw [← hΘ]
    apply (minimalPeriodInProof a₁).2.1.2
    have hvImpl := ((minimalPeriodInProof a₁).1 (u₀ a₁)).2 rfl
    exact ⟨(e.arithmeticCondition_9 M.ring g k d φ₁ f (u₀ a₁).1 hA hk0Impl (hvImpl.1 φ₁ f ha₁ rfl)).2.2 hic hbrImpl,
      fun i => i.elim0, fun i => i.elim0⟩
  have hgood : ∀ a, MvPolynomial.eval a Θ ≠ 0 → (u a).1.ValuationCondition := by
    intro a h
    have hvImpl := ((hu a).1 (u a)).2 rfl
    have h0 : ((u a).1, (Fin.elim0 : Fin 0 → ℂ × ℂ)) = u₀ a := ((minimalPeriodInProof a).1 _).1 ⟨hvImpl.1, fun i => i.elim0⟩
    have h1 := (minimalPeriodInProof a).2.1.1 (by rw [hΘ]; exact h)
    rw [← h0] at h1
    exact h1.1
  have hHconst : ∀ i, hconstInProof_6 i ≠ 0 := by
    intro i
    obtain ⟨φ₂, hφ₂, hcard, hinj⟩ := hSLeUniv g k M.toMvPolynomialPolynomialConstBallData (x i) f hC hic hk (hmono (k + 1) a' (by omega)).2
    obtain ⟨a₂, ha₂⟩ := (hclImpl.2.2.2.1 k (by omega) φ₂.1).1 ⟨φ₂.2, hφ₂⟩
    apply qNeZero_3 (p := a₂)
    rw [← hScEqBy_3]
    apply ((hu a₂).2.2 i).2.2
    have hvImpl := ((hu a₂).1 (u a₂)).2 rfl
    have hφ : φ₂ = φ a₂ := Subtype.ext ha₂
    rw [hvalImpl a₂ _ hvImpl i, ← hφ]
    exact separableInProof_16 e.leadingInProof_2 hA hk0Impl (hvImpl.1 φ₂ f ha₂ rfl) hcard hinj
  obtain ⟨B, -, hB, -⟩ := (e.arithmeticCondition_3.2 M.ring g hA).2.2.2
  obtain ⟨Qs, hQsNeMapZero, hQs⟩ := (hsep g k M.toMvPolynomialPolynomialConstBallData hC (by omega)).2 B (range x) hB (finite_range x)
  refine ⟨Θ * Qs * ∏ i, hconstInProof_6 i,
    mul_ne_zero (mul_ne_zero hFrameIdentity_4 hQsNeMapZero) (Finset.prod_ne_zero_iff.2 fun i _ => hHconst i), ?_⟩
  intro a v hQ hvImpl
  simp only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hQ
  obtain ⟨⟨hHconst_2, hAddLeS⟩, hQP⟩ := hQ
  obtain rfl := ((hu a).1 v).1 hvImpl
  have hN := (e.arithmeticCondition_9 M.ring g k d (φ a) f (u a).1 hA hk0Impl (hvImpl.1 (φ a) f rfl rfl)).1
  have hSeparableIdentity_6 : ∀ i, ((u a).1.F ((u a).2 i).1).Separable := fun i =>
    ((hu a).2.2 i).2.1 (by rw [hScEqBy_3]; exact hQP i (Finset.mem_univ i))
  have hfst : Function.Injective M.val → Function.Injective fun i => ((u a).2 i).1 := by
    intro hinj i j hij
    simp only [hvalImpl a _ hvImpl] at hij
    exact hInjectiveEqBy_20 hinj (hQs a (φ a) hAddLeS rfl (Or.inr ⟨i, rfl⟩) (Or.inr ⟨j, rfl⟩) hij)
  refine ⟨fun _ => hSeparableIdentity_6, ⟨fun h => ⟨hic, ?_⟩, fun h => ⟨hN.2 hic, ?_⟩⟩,
    fun h => ⟨hgood a hHconst_2, fun i => ⟨mem_univ _, hSeparableIdentity_6 i, ((hu a).2.2 i).1⟩, hfst h.2⟩⟩
  · intro i j hij
    apply h.2
    rw [hvImpl.2 i, hvImpl.2 j, hij]
  · intro i j hij
    exact hfst h.2 (congrArg Prod.fst hij)

end Arithmetic.MilnorWood.MarkedCurves.PointsLaurentSeriesTheory
