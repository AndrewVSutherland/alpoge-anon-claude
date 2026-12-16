import P.PureShimuraBounds.ZariskiClosureBounds.PriorityExample
import P.PureShimuraBounds.ZariskiClosureBounds.MatrixEqSpan
import P.PureShimuraBounds.ZariskiClosureBounds.Lift
import P.PureShimuraBounds.ZariskiClosureBounds.IntermediateField
import P.PureShimuraBounds.ZariskiClosureBounds.DenIsIntegral
import P.PureShimuraBounds.ZariskiClosureBounds.IterateAddApplyOfRealHom
import P.PureShimuraBounds.ZariskiClosureBounds.FactorialBoundSubring

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds.ComplexityBounds.submoduleMatrix_5
open Matrix Finset MvPolynomial PureShimuraBounds.AckLeAckLtAckRightTheory
open PureShimuraBounds.K (sAImpl mulIdentity CsImpl aMembership_2)
variable {F : ℕ → ℕ} {R R' k : ℕ} {σ τ : Type} {E : IntermediateField ℚ ℂ}
def submoduleInProof_32 (R : ℕ) {σ K : Type} [CommRing K] (x : σ → K) : Prop := ∀ i, IsAlgebraicSubringCondition R (x i)
def subringInProof_5 (R : ℕ) {σ τ K : Type} [CommRing K] (M : Matrix σ τ K) : Prop := ∀ i j, IsAlgebraicSubringCondition R (M i j)
theorem b2Impl (b : ContainsSpecialLinearImpl R) (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b
theorem semiconjByMatrix (h : k ≤ R) : k + 1 ≤ finrankEqSubmodule R := by nlinarith [idealLeValuationBound R]
theorem submoduleInProof_32.mono {x : σ → ℂ} (l : R ≤ R') (h : submoduleInProof_32 R x) : submoduleInProof_32 R' x := fun i => subringMono (h i) l
theorem submoduleIff_15 [Fintype σ] {x : σ → ℂ} : MvPolynomialMatrixCondition ℂ R x ↔ submoduleInProof_32 R x := ⟨fun h i => h (i, ()), fun h j => h j.1⟩
theorem submoduleSingle {K : Type} [CommRing K] [DecidableEq σ] (b : ContainsSpecialLinearImpl R) (i : σ) : submoduleInProof_32 R (Pi.single i 1 : σ → K) := fun j => by
  rw [Pi.single_apply]
  split_ifs
  exacts [Int.cast_one (R := K) ▸ subringInProof_14 (Int.ofNat_le.2 (b2Impl b (k := 1))) (b2Impl b), subringCard (b2Impl b)]
theorem logLeFinrank {β : Type} [LstSubgroupCondition ℂ β] {S : β → Prop} (b : ContainsSpecialLinearImpl R) (c : contDiffAtEqFderiv ℂ β ≤ R) (d : ElimCardValuationSubringCondition R S) (h : {x | S x}.Countable) {x : β} (s : S x) :
    MvPolynomialMatrixCondition ℂ (A 3 R) x :=
  PureShimuraBounds.K.OptMemAlgebraicClosureIffTheory.algebraicIndependentAlgebraic_2.1 Unit β (A 2 R) (b.trans (rBound_3 2 R)) (Nat.zero_le _) (c.trans (rBound_3 2 R)) () x (·.elim)
    ((PureShimuraBounds.primePadicAlgCl_2.intermediateFieldInProof_10 Unit β R b (Nat.zero_le _) c (fun _ p => S p.2) (fun _ _ _ _ e => d _ _ _ _ (eqvInProof_15 e)) () () x s).2 h).1
variable [Fintype σ]
theorem cardIdentity_17 (c : Fintype.card σ ≤ R) : contDiffAtEqFderiv ℂ (σ → ℂ) ≤ R := ((Fintype.card_prod σ Unit).trans (mul_one _)).trans_le c
theorem submoduleInProof_508 (b : ContainsSpecialLinearImpl R) (c : Fintype.card σ ≤ R) {𝓔 : Set (MvPolynomial σ ℂ)} {x : σ → ℂ} (p : ∀ P ∈ 𝓔, matrixInProof_9 R P)
    (h : {y | ∀ P ∈ 𝓔, eval y P = 0}.Countable) (s : ∀ P ∈ 𝓔, eval x P = 0) : submoduleInProof_32 (A 3 R) x :=
  submoduleIff_15.1 (logLeFinrank (S := fun y => ∀ P ∈ 𝓔, eval y P = 0) b (cardIdentity_17 c) (fun _ y _ y' e u P m => by
    have k : ∀ y : σ → ℂ, ev (K := ℂ) y (rename (fun i => (i, ())) P) = eval y P := fun y =>
      eval_rename (fun i => (i, ())) (fun p : σ × Unit => y p.1) P
    have z : ∀ y : σ → ℂ, ev (K := ℂ) y (C 0) = 0 := fun y => eval_C 0
    have := e _ _ (submoduleRename (f := fun i => (i, ())) (fun _ _ => congrArg Prod.fst) (p P m)) (matrixMvPolynomial_4 (subringCard (b2Impl b)))
    rw [k, k, z, z] at this
    exact this.1 (u P m)) h s)
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem mulEqDiagonal_2 [DecidableEq σ] (b : ContainsSpecialLinearImpl R) (c : Fintype.card σ ≤ R) {M : Matrix σ σ ℂ} {l : ℂ} {x : σ → ℂ} (m : subringInProof_5 R M) (x0 : x ≠ 0) (e : M *ᵥ x = l • x) :
    IsAlgebraicSubringCondition (A 43 R) l := by
  have := PureShimuraBounds.K.SubringEqvCondition.sAImpl PureShimuraBounds.primePadicAlgCl_2.intermediateFieldInProof_11 b
  have : mulIdentity (sAImpl b) (Fintype.card σ) 0 := ⟨c⟩
  have : CsImpl ℂ (sAImpl b) M 0 := ⟨fun y => m y.1 y.2.1⟩
  have d : ElimCardValuationSubringCondition (A 40 R) fun l : ℂ => ∃ x : σ → ℂ, ¬ x = 0 ∧ M *ᵥ x = l • x := aMembership_2 (sAImpl b) 40
  exact addIdentity_4 3 40 R ▸ logLeFinrank (β := ℂ) (S := fun l => ∃ x : σ → ℂ, ¬ x = 0 ∧ M *ᵥ x = l • x) (b.trans (rBound_3 40 R)) ((b2Impl b (k := 1)).trans (rBound_3 40 R)) d ((Module.End.finite_hasEigenvalue M.mulVecLin).countable.mono
    fun l ⟨x, a, e⟩ => Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 e, a⟩) ⟨x, x0, e⟩ ()
theorem bindEqAdd (g : ContainsSpecialLinearImpl R) (c : Fintype.card σ ≤ R) {M : Matrix τ σ ℂ} {b : τ → ℂ} (m : subringInProof_5 R M) (v : submoduleInProof_32 R b) (e : ∀ i, b i ∈ E ∧ ∀ j, M i j ∈ E)
    {x : σ → ℂ} (h : M *ᵥ x = b) : ∃ y, M *ᵥ y = b ∧ submoduleInProof_32 (A 4 R) y ∧ (∀ j, y j ∈ E) ∧ ∀ j, x j = 0 → y j = 0 := by
  obtain ⟨y, ⟨y1Impl, y2⟩, aevalEqZero⟩ := (InvImage.wf Function.support (wellFounded_lt (α := Set σ))).has_min
    {y : σ → ℂ | M *ᵥ y = b ∧ ∀ j, x j = 0 → y j = 0} ⟨x, h, fun _ => id⟩
  have u : ∀ z, M *ᵥ z = b → (∀ j, y j = 0 → z j = 0) → z = y := fun z p q => funext fun i => by_contra fun n => by
    have w : ∀ j, y j = 0 → (y - (y i / (z i - y i)) • (z - y)) j = 0 := fun j a => by simp [a, q j a]
    refine aevalEqZero _ ⟨by rw [mulVec_sub, mulVec_smul, mulVec_sub, p, y1Impl, sub_self, smul_zero, sub_zero], fun j a => w j (y2 j a)⟩
      ⟨fun j a z => a (w j z), fun s => s (fun a => n ((q i a).trans a.symm) : y i ≠ 0) ?_⟩
    simp [div_mul_cancel₀ _ (sub_ne_zero.2 n)]
  obtain ⟨φ, f⟩ := Module.Projective.exists_dual_eq_one E (one_ne_zero' ℂ)
  have k : ∀ a ∈ E, ∀ z, (φ (a * z) : ℂ) = a * φ z := fun a m z => congrArg Subtype.val (φ.map_smul ⟨a, m⟩ z)
  refine ⟨y, y1Impl, submoduleInProof_508 (g.trans (rBound_3 1 R)) (c.trans (rBound_3 1 R)) (𝓔 := Set.range (fun i => ∑ o : Option σ, o.elim (C (-1) * C (b i)) fun j => C (M i j) * X j) ∪
    X '' {j | y j = 0}) ?_ ((Set.countable_singleton y).mono fun z a => u z (funext fun i => ?_) fun j p => ?_) ?_, fun j => ?_, y2⟩
  · rintro _ (⟨i, rfl⟩ | ⟨j, -, rfl⟩)
    · refine matrixInProof_46 (matrixMonomial (R := finrankEqSubmodule^[8] R) ?_ fun o _ => ?_) (powBoundUnfold g (k := 12))
      · rw [card_univ, Fintype.card_option]
        exact (semiconjByMatrix c).trans (powBoundInProof_27 (k := 1) (by omega) R)
      · cases o
        · exact matrixInProof_99 c (matrixMvPolynomial_4 (by simpa using subringInProof_14 (K := ℂ) (c := -1) (by simpa using b2Impl g (k := 1)) (b2Impl g))) (matrixMvPolynomial_4 (v i)) (b2Impl g)
        · exact matrixInProof_99 c (matrixMvPolynomial_4 (m i _)) (matrixMvPolynomial_2 (b2Impl g) _) (b2Impl g)
    · exact matrixMvPolynomial_2 ((b2Impl g).trans (rBound_3 1 R)) j
  · exact Eq.symm (by simpa [neg_add_eq_zero, mulVec, dotProduct] using a _ (.inl ⟨i, rfl⟩))
  · simpa using a _ (.inr ⟨j, p, rfl⟩)
  · rintro _ (⟨i, rfl⟩ | ⟨j, p, rfl⟩)
    · simp [← y1Impl, mulVec, dotProduct]
    · simpa using p
  · rw [← u (fun j => φ (y j)) (funext fun i => ?_) fun j a => by simp [a]]
    · exact (φ _).2
    have := k _ (e i).1 1
    rw [mul_one, f, OneMemClass.coe_one, mul_one] at this
    rw [← this, ← y1Impl]
    simp only [mulVec, dotProduct, map_sum, AddSubmonoidClass.coe_finset_sum, k _ ((e i).2 _)]
theorem mulIdentity_41 (h : ∀ R, A 9 R ≤ F R) {M : Matrix τ σ ℂ} {b : τ → ℂ} (g : ContainsSpecialLinearImpl R) (c : Fintype.card σ ≤ R) (m : subringInProof_5 R M) (v : submoduleInProof_32 R b) :
    ((∀ i, b i ∈ E ∧ ∀ j, M i j ∈ E) → (∀ x, M *ᵥ x = 0 → x ∈ Submodule.span ℂ {y | M *ᵥ y = 0 ∧ submoduleInProof_32 (F R) y ∧ ∀ j, y j ∈ E}) ∧
      ∀ x, M *ᵥ x = b → ∃ y, M *ᵥ y = b ∧ submoduleInProof_32 (F R) y ∧ ∀ j, y j ∈ E) ∧
    ∀ x : σ → ℚ, M *ᵥ (fun j => (x j : ℂ)) = b → ∃ y : σ → ℚ, M *ᵥ (fun j => (y j : ℂ)) = b ∧ submoduleInProof_32 (F R) y := by
  classical
  have l : A 4 R ≤ F R := (monotoneInProof_5 (by omega) R).trans (h R)
  refine ⟨fun e => ⟨fun x => ?_, fun x a => (bindEqAdd g c m v e a).imp fun y p => ⟨p.1, p.2.1.mono l, p.2.2.1⟩⟩, fun x a => ?_⟩
  · refine (InvImage.wf (fun x : σ → ℂ => Function.support x) (wellFounded_lt (α := Set σ))).induction (C := fun x => M *ᵥ x = 0 → x ∈ _) x
      fun x ih a => ?_
    rcases eq_or_ne x 0 with rfl | n
    · exact zero_mem _
    obtain ⟨i, n⟩ := Function.ne_iff.1 n
    obtain ⟨y, y1Impl, y2, hRLeY, maxInProof⟩ := bindEqAdd (E := E) (M := of fun o : Option τ => o.elim (Pi.single i 1) M) (b := Pi.single none 1) (x := (x i)⁻¹ • x) g c
      (fun o => o.rec (submoduleSingle g i) m) (submoduleSingle g _) (fun o => ⟨by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _],
        o.rec (fun j => by change (Pi.single i 1 : σ → ℂ) j ∈ E; rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]) fun k => (e k).2⟩)
      (funext fun o => o.rec ((single_one_dotProduct i _).trans (inv_mul_cancel₀ n)) fun k =>
        (congrFun (mulVec_smul M _ x) k).trans (by simp [a]))
    have y0Impl : M *ᵥ y = 0 := funext fun k => (congrFun y1Impl (some k)).trans (by simp)
    have yi : y i = 1 := (single_one_dotProduct i y).symm.trans (congrFun y1Impl none)
    rw [← sub_add_cancel x (x i • y)]
    exact add_mem (ih _ ⟨fun j p z => p (by simp [z, maxInProof j (by simp [z])]), fun s => s n (by simp [yi])⟩ (by
      rw [mulVec_sub, mulVec_smul, a, y0Impl, smul_zero, sub_zero])) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨y0Impl, y2.mono l, hRLeY⟩))
  · have g1 := g.trans (bLePow_2 R)
    obtain ⟨z, ⟨z1Impl, z2Impl⟩, powMemAddSubmonoid⟩ := (PureShimuraBounds.K.CastNeZeroValInjectiveTheory.factorialBoundSubring PureShimuraBounds.K.OptMemAlgebraicClosureIffTheory.denIsIntegral (Option σ) (finrankEqSubmodule R) (Set.range fun i o => o.elim (b i) (M i)) g1 (Fintype.card_option.trans_le (semiconjByMatrix c)) (by
        rintro _ ⟨i, rfl⟩; exact submoduleIff_15.2 fun o => subringMono (o.rec (v i) (m i)) (bLePow_2 R))).2 (X none) (by simpa using b2Impl g1)
      ⟨fun o => o.elim (-1) x, by rintro _ ⟨i, rfl⟩; simp [dotProduct, ← a, mulVec], by simp⟩
    rw [eval_X] at powMemAddSubmonoid
    have g2 := g1.trans (rBound_3 1 _)
    have s : ∀ o (ε : ℤ), |ε| = 1 → IsAlgebraicSubringCondition (A 1 (finrankEqSubmodule R)) (ε * z o) := fun o ε e => by
      rw [← Rat.coe_int_num_of_den_eq_one (z2Impl o).1, ← Int.cast_mul]
      refine subringInProof_14 ?_ (b2Impl g2)
      have := (z2Impl o).2
      rw [← Rat.coe_int_num_of_den_eq_one (z2Impl o).1] at this
      rw [abs_mul, e, one_mul]
      exact_mod_cast this
    refine ⟨fun j => (-1 : ℤ) * z (some j) * ((1 : ℤ) * z none)⁻¹, funext fun i => ?_, fun j => subringMono (subringCard_2 (s _ _ rfl) (subringFderivIdentity (s _ _ rfl)) (b2Impl g2))
      ((powBoundUnfold g2).trans (le_trans ((ack_mono_right 6).iterate 2 (powBoundUnfold g (k := 1))) ((monotoneInProof_5 (k := 3) (by omega) R).trans (h R))))⟩
    have := z1Impl _ ⟨i, rfl⟩
    simp only [dotProduct, Fintype.sum_option, Option.elim, add_eq_zero_iff_eq_neg] at this
    simp only [mulVec, dotProduct]
    push_cast
    simp only [← mul_assoc, ← sum_mul, one_mul, mul_neg, mul_one, neg_mul, sum_neg_distrib]
    rw [← neg_mul, ← this, mul_inv_cancel_right₀ powMemAddSubmonoid]
end PureShimuraBounds.ComplexityBounds.submoduleMatrix_5
