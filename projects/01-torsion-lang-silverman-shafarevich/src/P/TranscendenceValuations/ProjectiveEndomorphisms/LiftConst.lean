import P.TranscendenceValuations.ProjectiveEndomorphisms.ArithmeticAction
import P.TranscendenceValuations.ProjectiveEndomorphisms.AddOneMulChooseEqCoeffEqZero
import P.TranscendenceValuations.ProjectiveEndomorphisms.DenTotalDegree

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ProjectiveDynamics.T
open ProjectiveDynamics.K
open FunctionFieldHeights (AlgebraicClosureCarrier)
open MvPolynomial hiding funext
open Matrix
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (MvPolynomialCarrier K N)}

def PbImpl (φ : ℕ → ℕ) : Prop := ∃ c, ∀ e, 2 ≤ e → φ e ≤ e ^ c
namespace PbImpl
variable {φ ψ : ℕ → ℕ}
theorem const (a : ℕ) : PbImpl fun _ => a := ⟨a, fun _ h => (Nat.lt_pow_self h).le⟩
theorem idImpl : PbImpl fun e => e := ⟨1, fun _ _ => (pow_one _).ge⟩
theorem mul : PbImpl φ → PbImpl ψ → PbImpl fun e => φ e * ψ e := fun ⟨a, h⟩ ⟨b, h'⟩ =>
  ⟨a + b, fun e c => pow_add e a b ▸ Nat.mul_le_mul (h e c) (h' e c)⟩
theorem pow (n : ℕ) : PbImpl φ → PbImpl fun e => φ e ^ n := fun ⟨a, h⟩ =>
  ⟨a * n, fun e c => pow_mul e a n ▸ Nat.pow_le_pow_left (h e c) n⟩
theorem add : PbImpl φ → PbImpl ψ → PbImpl fun e => φ e + ψ e := fun ⟨a, h⟩ ⟨b, h'⟩ => ⟨a + b + 1, fun e c => by
  have := (h e c).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have := (h' e c).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  have := Nat.mul_le_mul_left (e ^ (a + b)) c
  rw [pow_succ]; beta_reduce; omega⟩
end PbImpl

def afImpl (x : MvPolynomialCarrier K N) : Fin N → K := fun l => x l.succ / x 0
theorem invMulCancelDivEqInvMulEq {x : MvPolynomialCarrier K N} (h : x 0 ≠ 0) : mvPolynomialIsHomogeneous_2 (afImpl x) = (x 0)⁻¹ • x :=
  funext (Fin.cases (inv_mul_cancel₀ h).symm fun _ => div_eq_inv_mul _ _)
theorem mapMatrixInProof (s : K →+* L) (a : Fin N → K) : mvPolynomialIsHomogeneous_2 (s ∘ a) = s ∘ mvPolynomialIsHomogeneous_2 a := funext (Fin.cases (map_one s).symm fun _ => rfl)
theorem mapDivMulDivMulLeftEq_3 (s : K →+* L) (x : MvPolynomialCarrier K N) : afImpl (s ∘ x) = s ∘ afImpl x := funext fun _ => (map_div₀ s _ _).symm
theorem mulDivMulLeftOneNeZeroEq {c : K} (h : c ≠ 0) (x : MvPolynomialCarrier K N) : afImpl (c • x) = afImpl x := funext fun _ => mul_div_mul_left _ _ h
theorem valueNeZero_140 (a : Fin N → K) : mvPolynomialIsHomogeneous_2 a ≠ 0 := fun z => one_ne_zero (congrFun z 0)
theorem evalIdentity_381 [CharZero K] {A : MvPolynomial (Fin N) K} (h : A.totalDegree ≤ m) : ∃ G : ModelEmbZetaZetaData K N, G.IsHomogeneous m ∧
    (A ≠ 0 → G ≠ 0) ∧ ∀ x, x 0 ≠ 0 → eval x G = x 0 ^ m * eval (afImpl x) A := by
  have u : (∑ i ∈ Finset.range (A.totalDegree + 1), MvPolynomial.X 0 ^ (m - i) * rename Fin.succ (homogeneousComponent i A) :
      ModelEmbZetaZetaData K N).IsHomogeneous m := IsHomogeneous.sum _ _ _ fun i a => by
    have := (isHomogeneous_X_pow (R := K) (0 : Fin (N + 1)) (m - i)).mul
      ((homogeneousComponent_isHomogeneous i A).rename_isHomogeneous (f := Fin.succ))
    rwa [Nat.sub_add_cancel ((Nat.le_of_lt_succ (Finset.mem_range.1 a)).trans h)] at this
  generalize hG : (∑ i ∈ _, _ : ModelEmbZetaZetaData K N) = G at u
  have v : ∀ a, eval (mvPolynomialIsHomogeneous_2 a) G = eval a A := fun a => by
    conv_rhs => rw [← sum_homogeneousComponent A]
    rw [← hG, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, eval_X, eval_rename]
    exact (congrArg (· * _) (one_pow _)).trans (one_mul _)
  exact ⟨G, u, fun n z => n (MvPolynomial.funext fun a => by rw [← v, z, map_zero, map_zero]), fun x n => by
    rw [← v, ← mvPolynomialIdentity_13 u, invMulCancelDivEqInvMulEq n, smul_inv_smul₀ n]⟩
theorem evalNeZero_29 (s : K →+* L) {H : ModelEmbZetaZetaData L N} (h : H.IsHomogeneous m) (n : H ≠ 0) : subalgebraMvPolynomial m X fun x => eval (s ∘ x) H ≠ 0 := by
  obtain ⟨μ, hμ⟩ := ne_zero_iff.1 n
  obtain ⟨φ, Φ, a, -, b⟩ := isHomogeneousEqEval_4 (σ := Fin (N + 1)) s hμ
  exact ⟨Φ H, m, ne_zero_iff.2 ⟨μ, (b H).1 μ ▸ a⟩, (b H).2.1 m h, le_rfl, fun x _ z w => z (by rw [(b H).2.2, w, map_zero])⟩
theorem valueNeZero_57 : subalgebraMvPolynomial 1 X fun x => x 0 ≠ 0 :=
  ⟨_, 1, X_ne_zero 0, isHomogeneous_X _ _, le_rfl, fun _ _ z => by simpa using z⟩
theorem evalNeZero_58 [CharZero L] (s : K →+* L) {A : MvPolynomial (Fin N) L} (h : A.totalDegree ≤ m) (n : A ≠ 0) :
    subalgebraMvPolynomial m X fun x => x 0 ≠ 0 → eval (s ∘ afImpl x) A ≠ 0 :=
  let ⟨_, a, b, c⟩ := evalIdentity_381 h
  (evalNeZero_29 s a (b n)).mono le_rfl subset_rfl fun x _ z w =>
    mapDivMulDivMulLeftEq_3 s x ▸ right_ne_zero_of_mul (c (s ∘ x) ((map_ne_zero s).2 w) ▸ z)
section
variable {σ : K →+* AlgebraicClosureCarrier} {f : EncPrimrecCondition K N e} {g : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N}
theorem isAlgebraicLeN (σ : K →+* AlgebraicClosureCarrier) (f : EncPrimrecCondition K N e) (h : 0 < e) : ∃ g, Lift σ f g :=
  ⟨⟨(f.map σ).F, e, h, (f.map σ).hom, fun _ a => by_contra fun n => (f.map σ).arithmeticActionNeZero n (funext a)⟩, rfl, fun _ => rfl⟩
theorem arithmeticActionIdentity_138 (h : Lift σ f g) (x : MvPolynomialCarrier K N) : g.eNNRealIdentity (σ ∘ x) = σ ∘ f.arithmeticActionImpl x :=
  funext fun i => (congrArg _ (h.2 i)).trans (evalEqAeval σ _ x)
theorem denEqArithmeticAction (h : Lift σ f g) (a : Fin N → K) : den g (σ ∘ a) = σ (f.arithmeticActionImpl (mvPolynomialIsHomogeneous_2 a) 0) := by
  rw [den, mapMatrixInProof, arithmeticActionIdentity_138 h]; rfl
theorem arithmeticActionIdentity_171 (h : Lift σ f g) (a : Fin N → K) : arithmeticActionImpl g (σ ∘ a) = σ ∘ afImpl (f.arithmeticActionImpl (mvPolynomialIsHomogeneous_2 a)) := by
  rw [← mapDivMulDivMulLeftEq_3, ← arithmeticActionIdentity_138 h, ← mapMatrixInProof]; rfl
theorem liftInProof_35 {s : K →+* L} {j : L →+* AlgebraicClosureCarrier} (h : Lift (j.comp s) f g) : Lift j (f.map s) g :=
  ⟨h.1, fun i => (h.2 i).trans (map_map _ _ _).symm⟩
end
variable [NumberField K]
theorem computableGtIdentity (H : NumberFieldCondition_11) (σ : K →+* AlgebraicClosureCarrier) (a : Fin N → K) : computableGt_8 (σ ∘ a) = ht (mvPolynomialIsHomogeneous_2 a) := by rw [computableGt_8, mapMatrixInProof, H.1, ht]
theorem computableGtIdentity_4 (H : NumberFieldCondition_11) (σ : K →+* AlgebraicClosureCarrier) {x : MvPolynomialCarrier K N} (h : x 0 ≠ 0) : computableGt_8 (σ ∘ afImpl x) = ht x := by
  rw [computableGtIdentity H, invMulCancelDivEqInvMulEq h]; exact logHeightSmulEqLogHeightLogHeightEq _ (inv_ne_zero h)
def coeffIffRange (σ : K →+* AlgebraicClosureCarrier) : IntermediateField ℚ AlgebraicClosureCarrier := σ.toRatAlgHom.fieldRange
theorem finrankIdentity_106 (σ : K →+* AlgebraicClosureCarrier) : finrank ℚ (coeffIffRange σ) = finrank ℚ K :=
  (AlgEquiv.ofInjectiveField σ.toRatAlgHom).toLinearEquiv.finrank_eq.symm
theorem finiteDimensionalInProof_14 (σ : K →+* AlgebraicClosureCarrier) : FiniteDimensional ℚ (coeffIffRange σ) :=
  Module.finite_of_finrank_pos (finrankIdentity_106 σ ▸ Module.finrank_pos)
theorem existsNumberField_7 {ι : Type} [Fintype ι] (σ : K →+* AlgebraicClosureCarrier) (a : ι → AlgebraicClosureCarrier) : ∃ (L : Type) (_ : Field L) (_ : NumberField L)
    (j : L →+* AlgebraicClosureCarrier) (s : K →+* L) (x : ι → L), j.comp s = σ ∧ j ∘ x = a :=
  have := finiteDimensionalInProof_14 σ
  ⟨↥(coeffIffRange σ ⊔ IntermediateField.adjoin ℚ (Set.range a)), inferInstance, NumberField.of_module_finite ℚ _, algebraMap _ _,
    σ.codRestrict _ fun t => (le_sup_left : coeffIffRange σ ≤ _) ⟨t, rfl⟩,
    fun i => ⟨a i, (le_sup_right : _ ≤ coeffIffRange σ ⊔ _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)⟩, rfl, rfl⟩

theorem factorialBound_4 (H : NumberFieldCondition_11) : NumberFieldGeneralPositionCondition := by
  intro N
  have p : PbImpl fun e => ProjectiveDynamics.X.submoduleInProof_8 N e + e := ((PbImpl.const _).mul (PbImpl.idImpl.mul ((PbImpl.const _).mul (PbImpl.idImpl.pow N)))).add PbImpl.idImpl
  obtain ⟨c, hc⟩ := (PbImpl.const 2).mul (p.add ((PbImpl.const 4).mul
    (((PbImpl.const ((N + 1) ^ 2)).mul ((p.add (PbImpl.const 1)).pow (N + 1))).pow 2)))
  refine ⟨c, fun K _ _ e f X Y U e2 U1Impl h a b genIdentity σ g natDegreeEqQ z z0 => ?_⟩
  replace hc : 2 * (ProjectiveDynamics.X.submoduleInProof_8 N e + e + coeffEqSupport N (ProjectiveDynamics.X.submoduleInProof_8 N e + e)) ≤ e ^ c := hc e e2
  obtain ⟨L, _, _, j, s, z, rfl, rfl⟩ := existsNumberField_7 σ z
  replace natDegreeEqQ := liftInProof_35 natDegreeEqQ
  rw [denEqArithmeticAction natDegreeEqQ, map_ne_zero] at z0
  rw [arithmeticActionIdentity_171 natDegreeEqQ, computableGtIdentity_4 H _ z0, computableGtIdentity H]
  refine (mulLeArithmeticAction (m := ProjectiveDynamics.X.submoduleInProof_8 N e) (fun i => by
      obtain ⟨A, -, w⟩ := ProjectiveDynamics.X.matrixInProof_125 (f.map s) (by omega) (Nat.le_add_right _ _) (isHomogeneous_X_pow i _)
      exact Ideal.mem_span_range_iff_exists_fun.2 ⟨A, w.symm⟩) (h.map s)
    ((evalEqMonomial s).2 (genIdentity.mono (by omega) subset_rfl)) (a.map s) (b.map s) (valueNeZero_140 z)).trans (add_le_add_right ?_ _)
  have : (2 * coeffEqSupport N (ProjectiveDynamics.X.submoduleInProof_8 N e + e) : ℝ) ≤ e ^ c := by exact_mod_cast le_trans (by omega) hc
  nlinarith [Nat.cast_nonneg (α := ℝ) (coeffEqSupport N (ProjectiveDynamics.X.submoduleInProof_8 N e + e))]

end ProjectiveDynamics.T
