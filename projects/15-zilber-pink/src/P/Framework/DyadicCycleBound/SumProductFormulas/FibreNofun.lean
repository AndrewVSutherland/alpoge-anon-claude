module
public import P.Framework.DyadicCycleBound.SumProductFormulas.NormFlags
import P.Framework.DyadicCycleBound.SumProductFormulas.ProductSubmodules

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open Fintype (card)
noncomputable section

def FilterExpCondition_2 (D i : ℕ) (p : AddMonoidAlgebraData) (u m : ℕ) {X A : Type} [Fintype A] (f : X → submoduleInProof_3) (f' : X → A → submoduleInProof_3)
    (n : X → A → Bool → ℕ) : Prop :=
  ∀ x, ∃ (Y U : Type) (_ : Fintype Y) (_ : Fintype U) (L : Y → submoduleInProof_3) (I : Y → U → Prop) (g : Y → U → addMonoidAlgebra → submoduleInProof_3),
    card U ≤ u ∧ (∀ y, CoeffSupportCondition 0 i (L y)) ∧ ∑ y, idealEqLog D (L y) ≤ 2 ^ m ∧ (∀ y v, ConstVarSaturationData D i p (I y v) (g y v)) ∧
    f x = ∑ y, L y * ∏ v, adjoinEqTop (I y v) ∧
    ∀ k : Bool → ℕ, ∑ y, L y * ∑ st : U → addMonoidAlgebra, adjoinEqTop (∀ c, #{v | st v = some c} = k c) * ∏ v, g y v (st v) =
      ∑ a, adjoinEqTop (n x a = k) * f' x a

namespace FilterExpCondition_2
variable {D i u u' m m' : ℕ} {p : AddMonoidAlgebraData} {X X' A A' B J : Type} [Fintype A] [Fintype A'] [Fintype B] [Fintype J]
  {f : X → submoduleInProof_3} {f' : X → A → submoduleInProof_3} {n : X → A → Bool → ℕ}

private lemma submoduleIdentity_230 {U : Type} [Fintype U] (st : U → addMonoidAlgebra) (k : Bool → ℕ) :
    (adjoinEqTop (submoduleCondition_18 st = k) : submoduleInProof_3) = adjoinEqTop (∀ c, #{v | st v = some c} = k c) :=
  propextExactsEq funext_iff

private lemma sumIdentity_657 {K Q : Type} [CommRing K] [Fintype Q] {Y : Q → Type} [∀ q, Fintype (Y q)] (q : Q)
    (F : ∀ q, Y q → K) : ∑ y : (Σ q, Y q), adjoinEqTop (y.1 = q) * F y.1 y.2 = ∑ y, F q y := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single q]
  · simp
  · intro q' _ hq; simp [valueEqZero_9 hq]
  · simp

private lemma mulBoundInProof_38 (P : Prop) (w : submoduleInProof_3) : idealEqLog D (adjoinEqTop P * w) = adjoinEqTop P * idealEqLog D w := by
  by_cases hP : P <;> simp [oneIdentity_2, valueEqZero_9, hP]

private lemma subEqSubmoduleSystem (h : FilterExpCondition_2 D i p u m f f' n) (x : X) : SubmoduleCondition_53 D i p (Fin u) m (f x) (f' x) (n x) := by
  obtain ⟨Y, U, _, _, L, I, g, hU, h1, h2, h3, h4, h5⟩ := h x
  refine SubmoduleCondition_53.fin ⟨Y, inferInstance, L, I, g, h1, h2, h3, h4, fun G => ?_⟩ hU
  have hT : SubmoduleConditionCondition_28 (fun t : Y × (U → addMonoidAlgebra) => submoduleCondition_18 t.2) (fun t => L t.1 * ∏ v, g t.1 v (t.2 v)) (n x) (f' x) := by
    intro k
    have e := sumProdTypeMulSumEq L g fun h => adjoinEqTop (h = k)
    beta_reduce at e
    rw [← h5 k, ← e]
    simp only [submoduleIdentity_230]
  rw [sumProdTypeMulSumEq, hT.expBound]
private lemma funextIff {U : Type} [Fintype U] (hU : card U ≤ u) (h : ∀ x, SubmoduleCondition_53 D i p U m (f x) (f' x) (n x)) :
    FilterExpCondition_2 D i p u m f f' n := by
  intro x
  obtain ⟨Y, _, L, I, g, h1, h2, h3, h4, h5⟩ := h x
  refine ⟨Y, U, inferInstance, inferInstance, L, I, g, hU, h1, h2, h3, h4, fun k => ?_⟩
  simpa only [submoduleIdentity_230] using h5 fun h => adjoinEqTop (h = k)

lemma mono (h : FilterExpCondition_2 D i p u m f f' n) (h1 : u ≤ u') (h2 : m ≤ m') : FilterExpCondition_2 D i p u' m' f f' n := by
  intro x
  obtain ⟨Y, U, _, _, L, I, g, hU, hL, hn, hg, he, hk⟩ := h x
  exact ⟨Y, U, _, _, L, I, g, hU.trans h1, hL, hn.trans (pow_le_pow_right₀ one_le_two h2), hg, he, hk⟩
lemma congr (h : FilterExpCondition_2 D i p u m f f' n) {g : X → submoduleInProof_3} {g' : X → A' → submoduleInProof_3} {n'} (e : ∀ x, g x = f x)
    (e' : ∀ x k, ∑ a, adjoinEqTop (n' x a = k) * g' x a = ∑ a, adjoinEqTop (n x a = k) * f' x a) : FilterExpCondition_2 D i p u m g g' n' := by
  intro x
  obtain ⟨Y, U, _, _, L, I, g, hU, hL, hn, hg, he, hk⟩ := h x
  exact ⟨Y, U, _, _, L, I, g, hU, hL, hn, hg, (e x).trans he, fun k => (hk k).trans (e' x k).symm⟩
lemma ackMembership {I : X → Prop} {g : X → addMonoidAlgebra → submoduleInProof_3} (h : ∀ x, ConstVarSaturationData D i p (I x) (g x)) :
    FilterExpCondition_2 D i p 1 0 (fun x => adjoinEqTop (I x)) g fun _ s c => if s = some c then 1 else 0 := by
  refine funextIff (U := Unit) (by simp) fun x => ⟨Unit, inferInstance, fun _ => 1, fun _ _ => I x, fun _ _ => g x,
    fun _ => by simpa using CoeffSupportCondition.natAbsMvPolynomial (lo := 0) (hi := i) 1, by simp, fun _ _ => h x, by simp, fun G => ?_⟩
  rw [Fintype.sum_unique, one_mul]
  refine Fintype.sum_equiv (Equiv.funUnique Unit addMonoidAlgebra) _ _ fun st => ?_
  simp only [Fintype.prod_unique, Equiv.funUnique_apply]
  congr 2
  funext c
  simp only [submoduleCondition_18, Finset.univ_unique, PUnit.default_eq_unit, Finset.filter_singleton]
  split_ifs <;> rfl
lemma const (he : ∀ x, CoeffSupportCondition 0 i (f x)) (hn : ∀ x, idealEqLog D (f x) ≤ 2 ^ m) :
    FilterExpCondition_2 D i p 0 m f (fun x (_ : Unit) => f x) fun _ _ _ => 0 := by
  refine funextIff (U := Empty) (by simp) fun x => ⟨Unit, inferInstance, fun _ => f x, fun _ v => v.elim,
    fun _ v => v.elim, fun _ => he x, by simpa using hn x, fun _ v => v.elim, by simp, fun G => ?_⟩
  have e : ∀ st : Empty → addMonoidAlgebra, submoduleCondition_18 st = fun _ => 0 := fun st => funext fun c => by simp [submoduleCondition_18]
  simp [e, mul_comm]
lemma inlMemInr {f : J → X → submoduleInProof_3} {f' : J → X → A → submoduleInProof_3} {n : J → X → A → Bool → ℕ}
    (h : ∀ j, FilterExpCondition_2 D i p u m (f j) (f' j) (n j)) :
    FilterExpCondition_2 D i p (card J * u) (card J * m) (fun x => ∏ j, f j x) (fun x (a : J → A) => ∏ j, f' j x (a j))
      fun x a c => ∑ j, n j x (a j) c := by
  have e : (fun x (a : J → A) (c : Bool) => ∑ j, n j x (a j) c) = fun x a => ∑ j, n j x (a j) := by
    funext x a c; simp [Finset.sum_apply]
  rw [e]
  exact funextIff (U := J × Fin u) (by simp) fun x => SubmoduleCondition_53.inlMemInr fun j => subEqSubmoduleSystem (h j) x
lemma comapAlgebraMap (h : FilterExpCondition_2 D i p u m f f' n) (M : X' → B → submoduleInProof_3) (r : X' → B → X) (he : ∀ x b, CoeffSupportCondition 0 i (M x b))
    (hn : ∀ x, ∑ b, idealEqLog D (M x b) ≤ 2 ^ m') : FilterExpCondition_2 D i p u (m' + m) (fun x => ∑ b, M x b * f (r x b))
      (fun x (a : B × A) => M x a.1 * f' (r x a.1) a.2) fun x a => n (r x a.1) a.2 :=
  funextIff (U := Fin u) (by simp) fun x => SubmoduleCondition_53.comapAlgebraMap (fun b => subEqSubmoduleSystem h (r x b)) (M x) (he x) (hn x)
theorem rw {frameInProof : Frame} {Z T : Type} [Fintype Z] [Fintype T] {h h' c σ : ℕ} {f : Z × T × T → submoduleInProof_3}
    {f' : Z × T × T → A → submoduleInProof_3} {n} (H : FilterExpCondition_2 frameInProof.D i p u m f f' n) (hF : frameInProof.Flat i (i + 1) h')
    (hc : c + m + u * (p.m + 2) + frameInProof.s ≤ h') (hp : p.SignIdentityWittVectorCondition h' u σ) :
    SubmoduleSpanCondition_3 frameInProof h i 1 c (fun z a b => f (z, a, b))
      fun z a b => ∑ y, adjoinEqTop (∀ c, n (z, a, b) y c ≤ σ) * f' (z, a, b) y := by
  have hN := fun q => subEqSubmoduleSystem H q
  unfold SubmoduleCondition_53 at hN
  choose Y iY L I g hL hn hg he hG using hN
  refine (SubmoduleSpanCondition_3.powerSeriesExpand (Y := Σ q, Y q) (U := Fin u) hF (fun z a b y => adjoinEqTop (y.1 = (z, a, b)) * L y.1 y.2)
    (fun _ _ _ y => I y.1 y.2) (fun _ _ _ y => g y.1 y.2) (fun z a b y => ?_) (fun z a b => ?_)
    (fun _ _ _ y v => hg y.1 y.2 v) (by simp) hc hp).congr (fun z a b => ?_) fun z a b => ?_
  · by_cases hy : y.1 = (z, a, b)
    · simpa [oneIdentity_2 hy] using hL y.1 y.2
    · simpa [valueEqZero_9 hy] using (CoeffSupportCondition.aevalIff : CoeffSupportCondition 0 i 0)
  · simp only [mulBoundInProof_38]
    exact (sumIdentity_657 (z, a, b) fun q y => idealEqLog frameInProof.D (L q y)).trans_le (hn _)
  · simp only [mul_assoc]
    exact (he _).trans (sumIdentity_657 (z, a, b) fun q y => L q y * ∏ v, adjoinEqTop (I q y v)).symm
  · have h1 := hG (z, a, b) fun k => adjoinEqTop (∀ c, k c ≤ σ)
    have h2 := sumIdentity_657 (z, a, b) fun q y => L q y * ∑ st : Fin u → addMonoidAlgebra, adjoinEqTop (CutOutInWeightCondition σ st) * ∏ v, g q y v (st v)
    simp only [mul_assoc]
    exact h1.symm.trans h2.symm
end FilterExpCondition_2

end
end ArithmeticProofFramework.DyadicCycleBound
