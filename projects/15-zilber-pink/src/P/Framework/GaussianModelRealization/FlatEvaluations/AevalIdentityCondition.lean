module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ExpIdentity

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ImageUnivEquivFactorsThroughTheory

variable {P : Type} [Fintype P]

def AevalIdentityCondition_2 (a : kroneckerMapTraceEnd) (n : P → ∀ v, a.X v) (c : P → ℚ) : Prop := ∀ x, a.T x = ∑ p, aevalIdentity_3 (x = n p) * c p

theorem AevalIdentityCondition_2.evalDistinct {a b : kroneckerMapTraceEnd} {n : P → ∀ v, a.X v} {n' : P → ∀ v, b.X v} {c : P → ℚ}
    (ha : AevalIdentityCondition_2 a n c) (hb : AevalIdentityCondition_2 b n' c)
    (h : ∀ v p p', (∀ v', b.y v' = a.y v → n' p v' = n' p' v') → n p v = n p' v)
    (hw : ∀ p, a.supportLeUniv (n p) ≤ b.supportLeUniv (n' p)) : a.ZXCondition b := by
  unfold AevalIdentityCondition_2 at ha hb
  let R : a.V → (∀ v, a.X v) → (∀ v, b.X v) → Prop := fun v x x' =>
    ∃ p, x v = n p v ∧ ∀ v', b.y v' = a.y v → x' v' = n' p v'
  have key : ∀ x p, (∀ v, R v x (n' p)) ↔ x = n p := fun x p =>
    ⟨fun hx => funext fun v => by
      obtain ⟨q, hq, hq'⟩ := hx v
      exact hq.trans (h v q p fun v' hv' => (hq' v' hv').symm),
     fun hx v => ⟨p, by rw [hx], fun _ _ => rfl⟩⟩
  refine Relation.ReflTransGen.single (kroneckerMapTraceEnd.iffSubmonoid
    (aevalIdentityMemSubmonoid a.y R (fun v x₁ x₂ x₁' x₂' hx hx' => propext (exists_congr fun p =>
      and_congr (by rw [hx v rfl]) (forall₂_congr fun v' hv' => by rw [hx' v' hv'])))
      (P := fun x x' => ∀ v, R v x x') fun _ _ => Iff.rfl) (fun x => ?_) fun x x' hT hK => ?_)
  · simp_rw [ha x, hb, mul_sum, mul_left_comm (aevalIdentity_3 (∀ v, R v x _))]
    rw [sum_comm]
    simp_rw [aevalIdentityIdentity_8, key]
  · rw [hb] at hT
    obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero hT
    obtain rfl : x' = n' p := aevalIdentityIffP.1 (left_ne_zero_of_mul hp)
    obtain rfl := (key x p).1 (aevalIdentityIffP.1 hK)
    exact hw p

theorem AevalIdentityCondition_2.recGt {a : kroneckerMapTraceEnd} {n : P → ∀ v, a.X v} {c : P → ℚ} (ha : AevalIdentityCondition_2 a n c) {M Q : Type}
    [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V) (r : a.X v₀ → M) (q : Q → EuclideanPlane) :
    AevalIdentityCondition_2 (a.recGt v₀ r q) (fun p => Sum.rec (n p) fun _ => r (n p v₀)) c := by
  intro z
  dsimp only [kroneckerMapTraceEnd.recGt]
  rw [aevalIdentityIdentity_5]
  refine (congrArg (aevalIdentity_3 _ * ·) (ha _)).trans ?_
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_assoc, ← aevalIdentityIdentity_4]
  exact congrArg (fun S => aevalIdentity_3 S * c p) (propext ⟨fun ⟨hq, hz⟩ => funext fun t =>
    t.rec (congrFun hz) fun k => (hq k).trans (congrArg r (congrFun hz v₀)),
    by rintro rfl; exact ⟨fun _ => rfl, rfl⟩⟩)

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ]

omit [Fintype A] in
private theorem aevalIdentityIdentity_59 {a : ι → mvPolynomialMatrix A} {ψ : ∀ i, A → ∀ l, (a i).X l}
    (h : ∀ i ω x, (a i).T ω x = aevalIdentity_3 (x = ψ i ω)) (α : ι × A) (z) :
    (mvPolynomialMatrix.detEqFromCols a).T α z = aevalIdentity_3 (z = mvPolynomialMatrix.supIdentity a α.1 (ψ α.1 α.2)) := by
  simp only [mvPolynomialMatrix.supIdentityIdentity_2, h, mul_comm (aevalIdentity_3 (z = _)), aevalIdentityIdentity_8]

theorem adjoinIdentityGt_2 (s : ℝ) {b : κ → mvPolynomialMatrix A} {a : ι → mvPolynomialMatrix A} {φ : ∀ k, A → ∀ l, (b k).X l}
    {ψ : ∀ i, A → ∀ l, (a i).X l} (hb : ∀ k ω x, (b k).T ω x = aevalIdentity_3 (x = φ k ω))
    (ha : ∀ i ω x, (a i).T ω x = aevalIdentity_3 (x = ψ i ω)) (m : Matrix κ ι ℚ) :
    AevalIdentityCondition_2 (adjoinIdentity s b a m)
      (fun p : κ × ι × A =>
        Sum.rec (mvPolynomialMatrix.supIdentity b p.1 (φ p.1 p.2.2)) (mvPolynomialMatrix.supIdentity a p.2.1 (ψ p.2.1 p.2.2)))
      fun p => m p.1 p.2.1 := by
  classical
  intro x
  have hx : ∀ (E : ∀ l, (mvPolynomialMatrix.detEqFromCols b).X l) (F : ∀ l, (mvPolynomialMatrix.detEqFromCols a).X l),
      aevalIdentity_3 (x = Sum.rec E F) = aevalIdentity_3 ((fun l => x (Sum.inl l)) = E) *
        aevalIdentity_3 ((fun l => x (Sum.inr l)) = F) := fun E F => by
    rw [← aevalIdentityIdentity_4]
    exact congrArg aevalIdentity_3 (propext ⟨by rintro rfl; exact ⟨rfl, rfl⟩,
      fun ⟨h1, h2⟩ => funext fun t => t.rec (congrFun h1) (congrFun h2)⟩)
  simp_rw [hx]
  simp only [adjoinIdentity, kroneckerMapTraceEnd.up, integralIdentityIdentity_2, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_eq, mem_univ,
    ite_true]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun ω _ =>
    (congrArg₂ (fun u v => m k i * u * v) (aevalIdentityIdentity_59 hb (k, ω) fun l => x (Sum.inl l))
      (aevalIdentityIdentity_59 ha (i, ω) fun l => x (Sum.inr l))).trans (by ring)

end ArithmeticProofFramework.FlatRealization.ImageUnivEquivFactorsThroughTheory
