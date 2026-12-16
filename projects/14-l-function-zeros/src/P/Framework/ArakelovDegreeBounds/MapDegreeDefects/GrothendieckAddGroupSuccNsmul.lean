module

public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.WordOneLe

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.WordSumSumSumCommTheory
open ArithmeticGaussianGeometry

variable {A : ArithmeticGaussianGeometry}

def DependsOnMeasureCondition (u : subsemiringDep A) (h : ℝ) : Prop :=
  ∃ (μ : Type) (_ : Fintype μ) (U : μ → A.M.Sub Unit) (hU : ∀ j, U j ∈ A.stepSubspaces),
    idealInclusion (BinaryForms.piSubspace U) (submoduleSystem fun j => submoduleSystemGen (hU j)) = u ∧
      ∑ j, Real.binEntropy (FiniteMassSubmoduleSystem.rank (U j)) = h

theorem DependsOnMeasureCondition.aevalIff : DependsOnMeasureCondition (0 : subsemiringDep A) 0 :=
  ⟨Empty, inferInstance, Empty.elim, (·.elim), idealInclusionEqZero _, by simp⟩

theorem DependsOnMeasureCondition.polynomialIdentity_2 {U : A.M.Sub Unit} (hU : U ∈ A.stepSubspaces) :
    DependsOnMeasureCondition (idealInclusion U (submoduleSystemGen hU)) (Real.binEntropy (FiniteMassSubmoduleSystem.rank U)) :=
  ⟨Unit, inferInstance, fun _ => U, fun _ => hU,
    clsIdentity (SubmoduleSystem.Sub.ext fun _ => by rw [BinaryForms.iffEquivIdentity, Unique.forall_iff]) _ _, by simp⟩

theorem DependsOnMeasureCondition.add {u u' : subsemiringDep A} {h h' : ℝ} (hu : DependsOnMeasureCondition u h) (hu' : DependsOnMeasureCondition u' h') :
    DependsOnMeasureCondition (u + u') (h + h') := by
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  obtain ⟨μ', _, U', hU', rfl, rfl⟩ := hu'
  exact ⟨μ ⊕ μ', inferInstance, Sum.elim U U', Sum.forall.2 ⟨hU, hU'⟩,
    clsIdentity (WordSumSumSumCommTheory.elimIdentity_5 U U') _ _, Fintype.sum_sum_type _⟩

theorem DependsOnMeasureCondition.valuationLeSize {u : subsemiringDep A} {h : ℝ} (hu : DependsOnMeasureCondition u h) (n : ℕ) : DependsOnMeasureCondition (n • u) (n * h) := by
  induction n with
  | zero => simpa using DependsOnMeasureCondition.aevalIff
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hu

theorem submoduleInProof_28.vLeH_2 {a b u t : subsemiringDep A} {v h : ℝ} (hopImpl : submoduleInProof_28 a b v) (hu : DependsOnMeasureCondition u h)
    (e : b + u = a + t) : v ≤ h := by
  obtain ⟨p, rfl, rfl, hvImpl⟩ := hopImpl
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  induction t using subsemiringDep.adjoinEqTop with | _ θ T hT
  obtain ⟨f, hf⟩ := idealInclusionIffLow.1 e
  have hc := (⟨p.S, p.word, p.g, p.inj, Real.log p.R, fun k i hk => by
    refine Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 hk)) ?_
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast p.bound k i, U, hU, T, f, hf⟩ : SubWordMatrixWordData A _ _ _ _ _).mvPolynomialNonpos
  simp only [SubWordMatrixWordData.mvPolynomialInProof_4] at hc
  simp only [MatrixDetNumberFieldCondition.val] at hvImpl
  linarith

theorem addIdentity_370 {M : Type*} [AddCommMonoid M] {x y c : M} (e : x + c = y + c)
    (n : ℕ) : n • x + c = n • y + c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, add_right_comm, ih, add_assoc, add_comm c x, e, ← add_assoc]

theorem submoduleInProof_28.vLeH {a b u t c : subsemiringDep A} {v h : ℝ} (hopImpl : submoduleInProof_28 a b v) (hu : DependsOnMeasureCondition u h)
    (e : b + u + c = a + t + c) : v ≤ h := by
  obtain ⟨w, hw⟩ := submoduleInProof_28.reflImpl c
  have key (n : ℕ) : n * v + w ≤ n * h := by
    refine ((hopImpl.valuationLeSize n).add hw).vLeH_2 (hu.valuationLeSize n) (t := n • t) ?_
    have := addIdentity_370 e n
    rw [nsmul_add, nsmul_add] at this
    convert this using 1 <;> abel
  by_contra hlt
  push_neg at hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (-w / (v - h))
  rw [div_lt_iff₀ (sub_pos.2 hlt), mul_sub] at hn
  linarith [key n]

abbrev submoduleCompletion (A : ArithmeticGaussianGeometry) : Type 1 := Algebra.GrothendieckAddGroup (subsemiringDep A)
abbrev grImpl : subsemiringDep A →+ submoduleCompletion A := Algebra.GrothendieckAddGroup.of

theorem addIff_19 {a b : subsemiringDep A} : grImpl a = grImpl b ↔ ∃ c, a + c = b + c :=
  (AddLocalization.addMonoidOf ⊤).eq_iff_exists.trans
    ⟨fun ⟨c, h⟩ => ⟨c, by rwa [add_comm, add_comm b]⟩,
      fun ⟨c, h⟩ => ⟨⟨c, AddSubmonoid.mem_top c⟩, by rwa [add_comm, add_comm _ b]⟩⟩

def SubmoduleCondition_48 (x : submoduleCompletion A) (γ : ℝ) : Prop :=
  ∃ a b u t v h, submoduleInProof_28 a b v ∧ DependsOnMeasureCondition u h ∧ x = grImpl b + grImpl u - (grImpl a + grImpl t) ∧ γ ≤ v - h

theorem SubmoduleCondition_48.aevalIff : SubmoduleCondition_48 (0 : submoduleCompletion A) 0 :=
  ⟨0, 0, 0, 0, 0, 0, submoduleInProof_28.aevalIff, DependsOnMeasureCondition.aevalIff, by simp, by simp⟩

theorem SubmoduleCondition_48.add {x y : submoduleCompletion A} {γ δ : ℝ} (hx : SubmoduleCondition_48 x γ) (hy : SubmoduleCondition_48 y δ) :
    SubmoduleCondition_48 (x + y) (γ + δ) := by
  obtain ⟨a, b, u, t, v, h, hopImpl, hu, rfl, hγ⟩ := hx
  obtain ⟨a', b', u', t', v', h', hop', hu', rfl, hδ⟩ := hy
  exact ⟨a + a', b + b', u + u', t + t', v + v', h + h', hopImpl.add hop', hu.add hu',
    by simp only [map_add]; abel, by linarith⟩

theorem SubmoduleCondition_48.valuationLeSize {x : submoduleCompletion A} {γ : ℝ} (hx : SubmoduleCondition_48 x γ) (n : ℕ) : SubmoduleCondition_48 (n • x) (n * γ) := by
  induction n with
  | zero => simpa using SubmoduleCondition_48.aevalIff
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hx

theorem SubmoduleCondition_48.optionEquivLeftEqAeval_3 {a b : subsemiringDep A} {v : ℝ} (h : submoduleInProof_28 a b v) : SubmoduleCondition_48 (grImpl b - grImpl a) v :=
  ⟨a, b, 0, 0, v, 0, h, DependsOnMeasureCondition.aevalIff, by simp, by simp⟩

theorem SubmoduleCondition_48.indepFunGt {u : subsemiringDep A} {h : ℝ} (hu : DependsOnMeasureCondition u h) : SubmoduleCondition_48 (grImpl u) (-h) :=
  ⟨0, 0, u, 0, 0, h, submoduleInProof_28.aevalIff, hu, by simp, by simp⟩

theorem SubmoduleCondition_48.existsCharZeroIsAlgClosed (t : subsemiringDep A) : SubmoduleCondition_48 (-grImpl t) 0 :=
  ⟨0, 0, 0, t, 0, 0, submoduleInProof_28.aevalIff, DependsOnMeasureCondition.aevalIff, by simp, by simp⟩

theorem SubmoduleCondition_48.eNonpos {γ : ℝ} (h : SubmoduleCondition_48 (0 : submoduleCompletion A) γ) : γ ≤ 0 := by
  obtain ⟨a, b, u, t, v, h', hopImpl, hu, e, hγ⟩ := h
  rw [eq_comm, sub_eq_zero, ← map_add, ← map_add, addIff_19] at e
  obtain ⟨c, hc⟩ := e
  linarith [hopImpl.vLeH hu hc]

end ArithmeticProofFramework.WordSumSumSumCommTheory
