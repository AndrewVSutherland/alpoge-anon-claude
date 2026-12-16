module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.AevalEqRange
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.Rational

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SumFiberwiseProdNeZeroIffTheory
variable {V M P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M] {T : (∀ v, X v) → ℚ} {S : Finset V} {c : ∀ v, X v → M}

theorem sumEqSingleMemUniv (hS : S.Nonempty)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    IsRationalTensorRestriction T (rationalInProof S q c T) := by
  obtain ⟨u₀, minimalPeriodInProof⟩ := hS
  obtain ⟨A, hA⟩ := IsRationalTensorRestriction.sumGt_2 q (fun _ _ => (1 : ℚ)) fun m x =>
    if ∀ u ∈ S, c u (x u) = m then T x else 0
  refine ⟨A, fun x => Eq.trans ?_ (hA x)⟩
  dsimp only
  rw [sum_eq_single (c u₀ (x u₀)) (fun m _ hm => by
    rw [ite_eq_right fun h => hm (h u₀ minimalPeriodInProof).symm, mul_zero]) (by simp), one_mul]
  by_cases h0 : T x = 0
  · simp [h0]
  · exact (ite_eq_left fun u hu => hc x h0 u hu u₀ minimalPeriodInProof).symm

omit [∀ v, Fintype (X v)] [Fintype M] in
theorem prodIteZeroFunextIffGt (q : V) (n : ℕ) (z : ∀ v, Fin n → X v × M) : tensorPower n (rationalInProof S q c T) z =
    rationalInProof S q (fun v a i => c v (a i)) (tensorPower n T)
      fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
  simp only [tensorPower, rationalInProof, Fintype.prod_ite_zero, funext_iff]
  congr 1
  exact propext ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩

variable (F : TensorValuation P)

theorem sSupBound_6 (h0 : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) (hS : S.Nonempty)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    (polynomialGNonneg F y).sSupInProof_2 (rationalInProof S q c T) (fun v a => wt v a.1) ≤ (polynomialGNonneg F y).sSupInProof_2 T wt +
      ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) *
        Real.log (Fintype.card M) := by
  obtain ⟨u₀, minimalPeriodInProof⟩ := hS
  have hNeInProof : rationalInProof S q c T ≠ 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
    refine Function.ne_iff.2 ⟨fun v => (x v, c u₀ (x u₀)), ?_⟩
    simpa [rationalInProof] using And.intro (fun u hu => hc x hx u hu u₀ minimalPeriodInProof) hx
  refine GNonnegMonoGNonnegData.sSupLeB _ hNeInProof _ fun n τ hP => ?_
  set b : V → ℝ := fun v => ∑ l, wt v l.1 * τ v l
  let c' : ∀ v, (Fin n → X v) → Fin n → M := fun v a i => c v (a i)
  have key : ∀ z, (∀ v, IteNeRightIffCondition (z v) (τ v)) → zMemRange (fun _ a => a) (rationalInProof S q c T) n τ z =
      rationalInProof S q c' (aevalEqRange T wt n b) fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
    intro z hz
    have hCutEqMin : aevalEqRange T wt n b (fun v i => (z v i).1) = tensorPower n T (fun v i => (z v i).1) :=
      ite_eq_left fun v => (hz v).supportEqHeight fun l => wt v l.1
    rw [unfoldGt, ite_eq_left hz, prodIteZeroFunextIffGt]
    simp only [rationalInProof, hCutEqMin, c']
  have hres : IsRationalTensorRestriction (zMemRange (fun _ a => a) (rationalInProof S q c T) n τ) (rationalInProof S q c' (aevalEqRange T wt n b)) :=
    prodBooleOneMul (fun v a => IteNeRightIffCondition a (τ v)) (fun v a => (fun i => (a i).1, fun i => (a i).2))
      key fun z h => (valueNeZero_40 h).1
  have hIteEqLeft : aevalEqRange T wt n b ≠ 0 := by
    obtain ⟨z, hz⟩ := Function.ne_iff.1 hP
    intro h
    rw [key z (valueNeZero_40 hz).1] at hz
    simp [rationalInProof, h] at hz
  have hc' : ∀ x, aevalEqRange T wt n b x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c' u (x u) = c' v (x v) := by
    intro x hx u hu v hvImpl
    have : tensorPower n T x ≠ 0 := fun h => hx (by simp [aevalEqRange, h])
    funext i
    exact hc _ (prod_ne_zero_iff.1 this i (mem_univ _)) u hu v hvImpl
  have h2 := F.polynomialBound (aevalEqRange T wt n b) y S ⟨u₀, minimalPeriodInProof⟩ c' hc' q
  change F.val (labelledTensor (rationalInProof S q c' (aevalEqRange T wt n b)) y) ≤ _ at h2
  have h3 := GNonnegMonoGNonnegData.sumLeSSup (polynomialGNonneg F y) h0 wt hIteEqLeft
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h2
  change F.val (labelledTensor _ y) + ∑ v, b v ≤ _
  change F.val (labelledTensor _ y) + ∑ v, b v ≤ _ at h3
  linarith [F.finrankBound hres y]

end ArithmeticProofFramework.FlatRealization.SumFiberwiseProdNeZeroIffTheory
