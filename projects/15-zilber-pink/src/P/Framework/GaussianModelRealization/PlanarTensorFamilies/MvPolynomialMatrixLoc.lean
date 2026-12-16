module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.Submonoid

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.mvPolynomialMatrix
variable {A B : Type}

def Loc (e e' : mvPolynomialMatrix A) : Prop :=
  ∃ K ∈ submonoidInProof_11 e.X e'.X e.d e'.d, (∀ ω x, e.T ω x = ∑ x', K x x' * e'.T ω x') ∧
    ∀ ω x x', e'.T ω x' ≠ 0 → K x x' ≠ 0 → e.supportLeUniv x ≤ e'.supportLeUniv x'

def CramerGeneratesSolutionsGlobalData (e : mvPolynomialMatrix A) (e' : mvPolynomialMatrix B) : Prop := ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l

theorem locIff {e e' : mvPolynomialMatrix A} : e.MatrixTranslateIsSymmPhaseCases e' ↔ e.CramerGeneratesSolutionsGlobalData e' ∧ e.Loc e' :=
  and_congr Iff.rfl (iffSubmonoid_2 e.T e'.T fun x x' => e.supportLeUniv x ≤ e'.supportLeUniv x')

theorem Loc.evalDistinct {e e' : mvPolynomialMatrix A} (h : e.Loc e') (h' : e.CramerGeneratesSolutionsGlobalData e') : e.ZXCondition e' :=
  .single (locIff.2 ⟨h', h⟩)

theorem Loc.locInProof_10 {e e' : mvPolynomialMatrix A} (ψ : (∀ l, e.X l) → ∀ l, e'.X l)
    (hψ : ∀ l' x₁ x₂, (∀ l, e.d l = e'.d l' → x₁ l = x₂ l) → ψ x₁ l' = ψ x₂ l')
    (f : (∀ l, e.X l) → ℚ) (hf : (fun x _ => f x) ∈ submonoidInProof_11 e.X e'.X e.d e'.d)
    (hT : ∀ ω x, e.T ω x = f x * e'.T ω (ψ x))
    (hw : ∀ ω x, e.T ω x ≠ 0 → e.supportLeUniv x ≤ e'.supportLeUniv (ψ x)) : e.Loc e' := by
  have hc : (fun x x' => aevalIdentity_3 (x' = ψ x)) ∈ submonoidInProof_11 e.X e'.X e.d e'.d :=
    aevalIdentityMemSubmonoid e'.d (fun l x x' => x' l = ψ x l)
      (fun l _ _ _ _ h h' => by dsimp only; rw [h' l rfl, hψ l _ _ h]) fun _ _ => funext_iff
  refine ⟨_, mulMemSubmonoid hf hc, fun ω x => ?_, fun ω x x' _ hK => ?_⟩
  · rw [hT, ← aevalIdentityIdentity_8 (ψ x) fun x' => f x * e'.T ω x']
    exact sum_congr rfl fun _ _ => by ring
  · obtain rfl := aevalIdentityIffP.1 (right_ne_zero_of_mul hK)
    exact hw ω x (hT ω x ▸ mul_ne_zero (left_ne_zero_of_mul hK) ‹_›)

theorem Loc.locInProof_5 {e e' : mvPolynomialMatrix A} {P : A → Type} [∀ ω, Fintype (P ω)]
    (n : ∀ ω, P ω → ∀ l, e'.X l) (c : ∀ ω, P ω → ℚ)
    (hT' : ∀ ω x', e'.T ω x' = ∑ p, aevalIdentity_3 (x' = n ω p) * c ω p)
    {K : (∀ l, e.X l) → (∀ l, e'.X l) → ℚ} (hK : K ∈ submonoidInProof_11 e.X e'.X e.d e'.d)
    (hT : ∀ ω x, e.T ω x = ∑ p, K x (n ω p) * c ω p)
    (hw : ∀ ω x p, c ω p ≠ 0 → K x (n ω p) ≠ 0 → e.supportLeUniv x ≤ e'.supportLeUniv (n ω p)) : e.Loc e' := by
  refine ⟨K, hK, fun ω x => ?_, fun ω x x' h0 hK0 => ?_⟩
  · simp_rw [hT, hT', mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← aevalIdentityIdentity_8 (n ω p) fun x' => K x x' * c ω p]
    exact sum_congr rfl fun _ _ => by ring
  · obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero (hT' ω x' ▸ h0)
    obtain rfl := aevalIdentityIffP.1 (left_ne_zero_of_mul hp)
    exact hw ω x p (right_ne_zero_of_mul hp) hK0

theorem Loc.reflImpl (e : mvPolynomialMatrix A) : e.Loc e :=
  Loc.locInProof_10 id (fun l' _ _ h => h l' rfl) (fun _ => 1) (submonoidMembership 1)
    (fun _ _ => (one_mul _).symm) fun _ _ _ => le_rfl

theorem CramerGeneratesSolutionsGlobalData.reflImpl (e : mvPolynomialMatrix A) : e.CramerGeneratesSolutionsGlobalData e := fun l => .inr ⟨l, rfl⟩

theorem MatrixTranslateIsSymmPhaseCases.reflImpl (e : mvPolynomialMatrix A) : e.MatrixTranslateIsSymmPhaseCases e := locIff.2 ⟨CramerGeneratesSolutionsGlobalData.reflImpl e, Loc.reflImpl e⟩

def natDegreeNeEval (e : mvPolynomialMatrix A) [Fintype A] (q : B → A → ℚ) : mvPolynomialMatrix B :=
  { e with T := fun β x => ∑ α, q β α * e.T α x }

theorem Loc.natDegreeNeEval [Fintype A] {e e' : mvPolynomialMatrix A} (h : e.Loc e') (q : B → A → ℚ) :
    (e.natDegreeNeEval q).Loc (e'.natDegreeNeEval q) := by
  obtain ⟨K, hK, hT, hw⟩ := h
  refine ⟨K, hK, fun β (x : ∀ l, e.X l) => ?_, fun β x x' h0 hK0 => ?_⟩
  · show ∑ α, q β α * e.T α x = ∑ x', K x x' * ∑ α, q β α * e'.T α x'
    simp_rw [hT, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · obtain ⟨α, -, hα⟩ := exists_ne_zero_of_sum_ne_zero h0
    exact hw α x x' (right_ne_zero_of_mul hα) hK0

theorem Loc.comapSubmodule {e e' : mvPolynomialMatrix A} (h : e.Loc e') (f : B → A) : (e.comapSubmodule f).Loc (e'.comapSubmodule f) :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, fun b => hT (f b), fun b => hw (f b)⟩

theorem addIdentity_55 (e : mvPolynomialMatrix A) (c : ℝ) (x) : (e.up c).supportLeUniv x = e.supportLeUniv x + c :=
  (add_assoc _ _ _).symm

theorem Loc.up {e e' : mvPolynomialMatrix A} (h : e.Loc e') {c c' : ℝ} (hc : c ≤ c') :
    (e.up c).Loc (e'.up c') :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, hT, fun ω x x' h0 hK0 => by
    rw [addIdentity_55, addIdentity_55]; exact add_le_add (hw ω x x' h0 hK0) hc⟩

theorem Loc.matrixGeneralLinearGroup {e e' : mvPolynomialMatrix A} (h : e.Loc e') : e.matrixGeneralLinearGroup.Loc e'.matrixGeneralLinearGroup :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, submonoidMembership_2 hK recInProof_2 id id (fun v _ _ h => h v rfl) fun v _ _ h => h v rfl, hT, hw⟩

theorem evalIffEqMul_5 (e : mvPolynomialMatrix A) (t : ℝ) (x : ∀ l, e.X l) : (e.evalIff t).supportLeUniv x = t * e.supportLeUniv x := by
  change ∑ l, t * e.wt l (x l) + t * e.finsuppStrictBound = _
  rw [supportLeUniv, mul_add, mul_sum]

theorem Loc.evalIff {e e' : mvPolynomialMatrix A} (h : e.Loc e') {t : ℝ} (ht : 0 ≤ t) :
    (e.evalIff t).Loc (e'.evalIff t) :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, submonoidMembership_2 hK (t • ·) id id (fun v _ _ h => h v rfl) (fun v _ _ h => h v rfl), hT,
    fun ω x x' h0 hK0 => by
      exact (evalIffEqMul_5 e t x).trans_le <|
        (mul_le_mul_of_nonneg_left (hw ω x x' h0 hK0) ht).trans_eq (evalIffEqMul_5 e' t x').symm⟩

theorem inlIdentity_4 (e : mvPolynomialMatrix A) (f : mvPolynomialMatrix B) (x) :
    (e.mul f).supportLeUniv x = e.supportLeUniv (fun l => x (.inl l)) + f.supportLeUniv fun l => x (.inr l) := by
  change ∑ l : e.L ⊕ f.L, _ + (e.finsuppStrictBound + f.finsuppStrictBound) = _
  rw [Fintype.sum_sum_type]
  exact add_add_add_comm _ _ _ _

theorem inlEqSum {L L' : Type} {X : L ⊕ L' → Type} {_ : Fintype (∀ l, X l)}
    {_ : Fintype (∀ l, X (.inl l))} {_ : Fintype (∀ l, X (.inr l))}
    (f : (∀ l, X (.inl l)) → ℚ) (g : (∀ l, X (.inr l)) → ℚ) :
    ∑ x : ∀ l, X l, f (fun l => x (.inl l)) * g (fun l => x (.inr l)) = (∑ x, f x) * ∑ x, g x := by
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumPiEquivProdPi X) _ _ fun _ => rfl

theorem Loc.mul {e e' : mvPolynomialMatrix A} {f f' : mvPolynomialMatrix B} (h : e.Loc e') (h' : f.Loc f') :
    (e.mul f).Loc (e'.mul f') := by
  obtain ⟨K, hK, hT, hw⟩ := h
  obtain ⟨K', hK', hT', hw'⟩ := h'
  refine ⟨_, mulMemSubmonoid (submonoidMembership_2 hK id (fun (x : ∀ v, (e.mul f).X v) l => x (Sum.inl l))
      (fun (x : ∀ v, (e'.mul f').X v) l => x (Sum.inl l)) (fun v _ _ h => h (Sum.inl v) rfl)
      fun v _ _ h => h (Sum.inl v) rfl) (submonoidMembership_2 hK' id
      (fun (x : ∀ v, (e.mul f).X v) l => x (Sum.inr l))
      (fun (x : ∀ v, (e'.mul f').X v) l => x (Sum.inr l))
      (fun v _ _ h => h (Sum.inr v) rfl) fun v _ _ h => h (Sum.inr v) rfl),
    fun ω x => ?_, fun ω x x' h0 hK0 => ?_⟩
  · refine (congrArg₂ (· * ·) (hT ω.1 _) (hT' ω.2 _)).trans ?_
    refine (inlEqSum (X := (e'.mul f').X) _ _).symm.trans (sum_congr rfl fun _ _ => ?_)
    change _ = _ * (_ * _); ring
  · refine (inlIdentity_4 e f x).trans_le (le_of_le_of_eq ?_ (inlIdentity_4 e' f' x').symm)
    exact add_le_add (hw _ _ _ (left_ne_zero_of_mul h0) (left_ne_zero_of_mul hK0))
      (hw' _ _ _ (right_ne_zero_of_mul h0) (right_ne_zero_of_mul hK0))

theorem productSubmodulesEqSum {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, mvPolynomialMatrix (A p)) (x) :
    (productSubmodules e).supportLeUniv x = ∑ p, (e p).supportLeUniv fun l => x ⟨p, l⟩ := by
  change ∑ l : (p : P) × (e p).L, _ + ∑ p, (e p).finsuppStrictBound = _
  rw [Fintype.sum_sigma, ← sum_add_distrib]
  rfl

theorem CramerGeneratesSolutionsGlobalData.mul {A' B' : Type} {e : mvPolynomialMatrix A} {e' : mvPolynomialMatrix A'} {f : mvPolynomialMatrix B} {f' : mvPolynomialMatrix B'}
    (h : e.CramerGeneratesSolutionsGlobalData e') (h' : f.CramerGeneratesSolutionsGlobalData f') : (e.mul f).CramerGeneratesSolutionsGlobalData (e'.mul f') := fun
  | .inl l => (h l).imp_right fun ⟨l', hl⟩ => ⟨.inl l', hl⟩
  | .inr l => (h' l).imp_right fun ⟨l', hl⟩ => ⟨.inr l', hl⟩

theorem valueEqZero_258 : recInProof_2 0 = 0 := by
  ext i; fin_cases i <;> simp [recInProof_2]

theorem pIdentity_17 (p : EuclideanPlane) : recInProof_2 (recInProof_2 p) = p := by
  ext i; fin_cases i <;> simp [recInProof_2]

theorem eIdentity_4 (e : mvPolynomialMatrix A) : e.matrixGeneralLinearGroup.matrixGeneralLinearGroup = e := by
  simp [matrixGeneralLinearGroup, pIdentity_17]

theorem ZXCondition.lift {e e' : mvPolynomialMatrix A} (h : e.ZXCondition e') (Φ : mvPolynomialMatrix A → mvPolynomialMatrix B)
    (hΦ : ∀ e e', e.CramerGeneratesSolutionsGlobalData e' → e.Loc e' → (Φ e).CramerGeneratesSolutionsGlobalData (Φ e') ∧ (Φ e).Loc (Φ e')) :
    (Φ e).ZXCondition (Φ e') := by
  unfold ZXCondition at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (locIff.2 ((locIff.1 hs).elim (hΦ _ _)))

end ArithmeticProofFramework.FlatRealization.mvPolynomialMatrix
