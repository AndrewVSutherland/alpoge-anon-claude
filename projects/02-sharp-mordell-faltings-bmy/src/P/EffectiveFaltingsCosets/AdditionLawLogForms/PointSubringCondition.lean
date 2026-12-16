module
public import P.EffectiveFaltingsCosets.ExplicitCosetBounds.CorollariesLogCotangentCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MvPolynomialLawCondition_2
open MvPolynomial NumberField Module

section cardinalInProof_3
variable {k : Type} [Field k] {r : ℕ}

def wittVector_3 (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) : MvPolynomial (Fin (r + 1)) k :=
  aeval (Sum.elim X X) p

def mvPolynomialInProof_319 (lam : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) (o i m : Fin (r + 1)) :
    MvPolynomial (Fin (r + 1)) k :=
  wittVector_3 (pderiv (Sum.inl m) (lam i)) * wittVector_3 (lam o) - wittVector_3 (lam i) * wittVector_3 (pderiv (Sum.inl m) (lam o))

def aevalMvPolynomial_3 (lam : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) (o i : Fin (r + 1)) {L : Type}
    [Field L] [Algebra k L] (x : Fin (r + 1) → L) (D : L → L) : L :=
  ∑ m, aeval x (mvPolynomialInProof_319 lam o i m) * D (x m)

def elimInProof_81 : Fin (r + 1) ⊕ Fin (r + 1) → ℕ := Sum.elim (fun _ => 1) fun _ => 0

def elimInProof_82 : Fin (r + 1) ⊕ Fin (r + 1) → ℕ := Sum.elim (fun _ => 0) fun _ => 1

def IsWeightedHomogeneousElimCondition (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) (d e : ℕ) : Prop :=
  p.IsWeightedHomogeneous elimInProof_81 d ∧ p.IsWeightedHomogeneous elimInProof_82 e

def mvPolynomialInProof_321 (d e : ℕ) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k :=
  weightedHomogeneousComponent elimInProof_82 e (weightedHomogeneousComponent elimInProof_81 d p)

variable {ι₁ : Type} {m : ℕ}

def mvPolynomialInProof_562 (g : ℕ) (o : Fin (r + 1)) (law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)
    (σ : Fin m → MvPolynomial (Fin (r + 1)) k) :
    (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k
  | .inl (j, b) => wittVector_3 (law j o) ^ 2 * X b ^ (2 * g - 2 * (wittVector_3 (law j o)).totalDegree)
  | .inr (i, l) => σ i * X l ^ (2 * g - (σ i).totalDegree)

def expBound (g : ℕ) (o : Fin (r + 1)) (law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)
    (a : (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k) (j : ι₁) :
    MvPolynomial (Fin (r + 1)) k :=
  ∑ b, a (.inl (j, b)) * X b ^ (2 * g - 2 * (wittVector_3 (law j o)).totalDegree)

def mvPolynomialInProof_660 [Fintype ι₁] (g : ℕ) (o : Fin (r + 1))
    (law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)
    (a : (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k) (i l : Fin (r + 1)) :
    MvPolynomial (Fin (r + 1)) k :=
  ∑ j, expBound g o law a j * mvPolynomialInProof_319 (law j) o i l


theorem aevalIdentity_128 {k : Type} [Field k] {r : ℕ} {L : Type} [CommRing L] [Algebra k L] (x : Fin (r + 1) → L)
    (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) : aeval x (wittVector_3 p) = aeval (Sum.elim x x) p := by
  unfold wittVector_3
  rw [← AlgHom.comp_apply, comp_aeval]
  have h : (fun i => aeval x (Sum.elim (X : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) X i)) = Sum.elim x x := by
    funext s
    cases s <;> simp
  rw [h]

theorem wittVectorLeTotalDegree {k : Type} [Field k] {r : ℕ} (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    (wittVector_3 p).totalDegree ≤ p.totalDegree := by
  have hh : (aeval (Sum.elim X X) : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k →ₐ[k] _) =
      rename (Sum.elim id id) := MvPolynomial.algHom_ext fun s => by cases s <;> simp
  unfold wittVector_3
  rw [hh]
  exact totalDegree_rename_le _ _

theorem IsWeightedHomogeneousElimCondition.ackBoundIsHomogeneous {k : Type} [Field k] {r : ℕ} {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}
    {d e : ℕ} (hp : IsWeightedHomogeneousElimCondition p d e) : p.IsHomogeneous (d + e) := by
  intro α hα
  rw [← hp.1 hα, ← hp.2 hα]
  simp only [Finsupp.weight_apply, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun i _ => ?_
  cases i <;> simp [elimInProof_81, elimInProof_82]

theorem IsWeightedHomogeneousElimCondition.wittVectorIsHomogeneous {k : Type} [Field k] {r : ℕ}
    {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {d e : ℕ} (hp : IsWeightedHomogeneousElimCondition p d e) :
    (wittVector_3 p).IsHomogeneous (d + e) := by
  have hh : (aeval (Sum.elim X X) : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k →ₐ[k] _) =
      rename (Sum.elim id id) := MvPolynomial.algHom_ext fun s => by cases s <;> simp
  have : wittVector_3 p = rename (Sum.elim id id) p := by
    unfold wittVector_3
    rw [hh]
  rw [this]
  exact hp.ackBoundIsHomogeneous.rename_isHomogeneous

end cardinalInProof_3

def TotalDegreeSupportCondition {F τ : Type} [Field F] [NumberField F] (C : ℕ) (s : ℝ) (p : MvPolynomial τ F) : Prop :=
  p.totalDegree ≤ C ∧ p.support.card ≤ C ∧ coeffHeight p ≤ C * s

section Laws
variable (S : UltrafilterTendstoTendstoCharZero) {m n : ℕ}

def AevalPointCondition (σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k) : Prop :=
  ∀ y : Fin (S.r + 1) → S.E, y ≠ 0 → (∀ i, aeval y (σ i) = 0) → ∃ P : S.G.Point S.E, P.SrcCompatAevalIffTgtData y

def PointSubringCondition {ι₁ : Type} (σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k)
    (law : ι₁ → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) : Prop :=
  ∀ (P Q : S.G.Point S.E) x y, P.subringInProof_3 σ → Q.subringInProof_3 σ → P.SrcCompatAevalIffTgtData x → Q.SrcCompatAevalIffTgtData y →
    (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).SrcCompatAevalIffTgtData fun l => aeval (Sum.elim x y) (law j l)

end Laws
end Corollaries.LogCotangent.MvPolynomialLawCondition_2
