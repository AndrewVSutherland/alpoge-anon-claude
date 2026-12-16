import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne
import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletion
import P.MixedShimuraVarieties.LieAlgebraLifts.IsSymmInductionLinear

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 800000
namespace MixedShimuraBounds.MaxSizeSynthInstanceTheory
open PureShimuraBounds PureShimuraBounds.K PureShimuraBounds.AckLeAckLtAckRightTheory
open SiegelModularVarieties (IdealIndRenameBindData)
open OptimalSubvarieties.C (invNeZeroSmulSmul)
variable {κ κ₂ ι : Type} {n n' m m' m₂ Z : ℕ}

theorem addIdentity_20 (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem natDegreeNeEval_2 {π₁ : κ₂ → κ} {π₂ : κ₂ → ι} {a a' : κ → ℂ} {b b' : ι → ℂ} {u : ι} (injectiveIdentity : ∀ k, ∃ i, π₁ i = k ∧ π₂ i = u) (hu : b u ≠ 0)
    (h : IdealIndRenameBindData (fun i => a (π₁ i) * b (π₂ i)) fun i => a' (π₁ i) * b' (π₂ i)) (n : a ≠ 0) : IdealIndRenameBindData a a' := by
  obtain ⟨s, -, e⟩ := invNeZeroSmulSmul h
  have e : a = (s * b' u / b u) • a' := funext fun k => by
    obtain ⟨i, rfl, rfl⟩ := injectiveIdentity k
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, congrFun e i, Pi.smul_apply, smul_eq_mul]
    ring
  exact invNeZeroSmulSmul ⟨_, fun z => n (by rw [e, z, zero_smul]), e⟩
theorem containsSpecialLinearInlIdentity {α : Type} [LstSubgroupCondition ℂ α] {S S' : α → Prop} (h : ElimCardValuationSubringCondition Z S) (l : Z ≤ n) (e : ∀ w, S' w ↔ S w) : ElimCardValuationSubringCondition n S' :=
  P.eqvAddSubmonoid (fun _ _ _ _ q k => (e _).2 (h _ _ _ _ q ((e _).1 k))) l
variable (z : ContainsSpecialLinearImpl Z)
include z
theorem inlIdentity_2 (l : n ≤ Z) {a b : Fin n → ℂ} (u : ∀ i, IsAlgebraicSubringCondition Z (a i)) (v : ∀ i, IsAlgebraicSubringCondition Z (b i)) : IsAlgebraicSubringCondition (A 1 Z) (∑ i, a i * b i) :=
  have : mulIdentity (cardGt z) n 0 := ⟨l⟩
  have : CsImpl ℂ (cardGt z) a 0 := ⟨fun i => u i.1⟩
  have : CsImpl ℂ (cardGt z) b 0 := ⟨fun i => v i.1⟩
  have := K.integralBound (K := ℂ) (cardGt z) 99 (b := ∑ i, a i * b i)
  subringMono (this ()) (cardGtMvPolynomial z 99)
theorem bindEqAdd (l : n ≤ Z) {b : ι → Fin n → ℂ} {t : ι → ℂ} {s : Fin n → ℂ} (u : ∀ p i, IsAlgebraicSubringCondition Z (b p i)) (v : ∀ p, IsAlgebraicSubringCondition Z (t p))
    (h : ∀ x, (∀ p, ∑ i, x i * b p i = t p) ↔ x = s) (i) : IsAlgebraicSubringCondition (A 4 Z) (s i) := by
  have : mulIdentity (cardGt z) n 0 := ⟨l⟩
  have : ∀ p, CsImpl ℂ (cardGt z) (b p) 0 := fun p => ⟨fun i => u p i.1⟩
  have : ∀ p, CsImpl ℂ (cardGt z) (t p) 0 := fun p => ⟨fun _ => v p⟩
  have d : ElimCardValuationSubringCondition (A 1 Z) fun x : Unit × (Fin n → ℂ) => ∀ p, ∑ i, x.2 i * b p i = t p := addSubmonoidImp z
  have c : contDiffAtEqFderiv ℂ (Fin n → ℂ) ≤ A 1 Z := containsSpecialLinearIntermediate z _
  have r : SubmoduleMatrixCondition ℂ (A 2 (A 1 Z)) () s := ((ForAllDataInProof.intermediateFieldInProof_10 Unit _ _ ((sAImpl z).factorialBoundIdentity 1) (Nat.zero_le _) c _ d () () s ((h s).2 rfl)).2
    ((Set.countable_singleton s).mono fun x e => (h x).1 e)).1
  rw [addIdentity_20] at r
  have q : MvPolynomialMatrixCondition ℂ (A 1 (A 3 Z)) s := ForAllDataInProof.algebraicIndependentAlgebraic_2.1 Unit _ _ ((sAImpl z).factorialBoundIdentity 3) (Nat.zero_le _) (c.trans (MixedShimuraBounds.monotoneIterateOfIdLeLtAckRightLe_2 (by omega) Z)) _ _ (·.elim) r
  rw [addIdentity_20] at q
  exact q (i, ())
theorem prodIdentity_79 [Fintype κ] [Fintype κ₂] (π₁ π₂ : κ₂ → κ) (α : Fin n → κ → ℕ) (α' : Fin n' → κ → ℕ) {S : (κ₂ × Fin m₂ → ℂ) → Prop}
    {G : (Fin m₂ → ℂ) × (Fin m → ℂ) → Prop} {G' : (Fin m₂ → ℂ) × (Fin m' → ℂ) → Prop}
    (l : Fintype.card κ ≤ Z ∧ Fintype.card κ₂ ≤ Z ∧ n ≤ Z ∧ n' ≤ Z ∧ m ≤ Z ∧ m' ≤ Z ∧ m₂ ≤ Z) (a : ∀ i k, α i k ≤ Z) (a' : ∀ i k, α' i k ≤ Z)
    (s : ElimCardValuationSubringCondition Z S) (g : ElimCardValuationSubringCondition Z G) (g' : ElimCardValuationSubringCondition Z G') : ElimCardValuationSubringCondition (A 1 Z) fun w : (Fin n × Fin m → ℂ) × (Fin n' × Fin m' → ℂ) =>
      ∃ (c c' : κ → ℂ) (η : Fin m₂ → ℂ) (t : Fin m → ℂ) (t' : Fin m' → ℂ), S (fun i => c (π₁ i.1) * c' (π₂ i.1) * η i.2) ∧ G (η, t) ∧ G' (η, t') ∧
        (∀ i, w.1 i = (∏ k, c k ^ α i.1 k) * t i.2) ∧ ∀ i, w.2 i = (∏ k, c' k ^ α' i.1 k) * t' i.2 := by
  obtain ⟨l1, l2Impl, expLeNorm, logLeMul, addBound_3, addLePow_2, powerSeriesCardLe⟩ := l
  have : mulIdentity (cardGt z) (Fintype.card κ) 0 := ⟨l1⟩
  have : mulIdentity (cardGt z) (Fintype.card κ₂) 0 := ⟨l2Impl⟩
  have : mulIdentity (cardGt z) n 0 := ⟨expLeNorm⟩
  have : mulIdentity (cardGt z) n' 0 := ⟨logLeMul⟩
  have : mulIdentity (cardGt z) m 0 := ⟨addBound_3⟩
  have : mulIdentity (cardGt z) m' 0 := ⟨addLePow_2⟩
  have : mulIdentity (cardGt z) m₂ 0 := ⟨powerSeriesCardLe⟩
  have : ∀ i k, mulIdentity (cardGt z) (α i k) 0 := fun i k => ⟨a i k⟩
  have : ∀ i k, mulIdentity (cardGt z) (α' i k) 0 := fun i k => ⟨a' i k⟩
  have := (logDet.subringLinearMap (s := cardGt z) s).comp
  have := (logDet.subringLinearMap (s := cardGt z) g).comp
  have := (logDet.subringLinearMap (s := cardGt z) g').comp
  exact addSubmonoidImp z
theorem cardBound_4 {g r M : ℕ} (a : g ≤ Z) (b : r ≤ Z) (c : M ≤ Z) : Fintype.card (OptimalSubvarieties.elimAddCases g r M) ≤ A 1 Z :=
  have : mulIdentity (cardGt z) g 0 := ⟨a⟩
  have : mulIdentity (cardGt z) r 0 := ⟨b⟩
  have : mulIdentity (cardGt z) M 0 := ⟨c⟩
  (Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul (Fintype.card_option.trans_le (Nat.succ_le_succ
    ((Fintype.card_subtype_le _).trans_eq (by simp)))) (by simp)).trans (containsSpecialLinearIntermediate z ((r * r + 1) * M ^ (g + g))))

end MixedShimuraBounds.MaxSizeSynthInstanceTheory
