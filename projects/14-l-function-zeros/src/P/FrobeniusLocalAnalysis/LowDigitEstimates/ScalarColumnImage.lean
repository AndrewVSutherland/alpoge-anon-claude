module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.NsmulSingletonConsAddTheory

def SignIdentityWittVectorCondition (r₁ r₂ N : ℕ) (M : Multiset (ℕ × ℕ)) : Prop := (∀ t ∈ M, t.1 ≤ r₁ ∧ t.2 ≤ r₂) ∧ Multiset.card M ≤ N

theorem artinLSeries_62 {r₁ r₂ N : ℕ} {S : Multiset (ℕ × ℕ)} (h1 : ∀ t ∈ S, t.1 ≤ r₁ ∧ t.2 ≤ r₂)
    (h2 : Multiset.card S ≤ N) : SignIdentityWittVectorCondition r₁ r₂ N S :=
  And.intro h1 h2

def scalarColumnImage (c k : ℕ) : Multiset (ℕ × ℕ) := (Multiset.range k).map fun j => (c, j + 1)

theorem scalarColumnImageEqBot (c : ℕ) : scalarColumnImage c 0 = 0 := by simp [scalarColumnImage]

theorem scalarColumnImageIdentity_15 (c k : ℕ) : scalarColumnImage c (k + 1) = (c, k + 1) ::ₘ scalarColumnImage c k := by
  simp [scalarColumnImage, Multiset.range_succ]

theorem multisetEqK_2 (c k : ℕ) : Multiset.card (scalarColumnImage c k) = k := by simp [scalarColumnImage]

theorem multisetMemConsMem {r₁ r₂ a b : ℕ} {S : Multiset (ℕ × ℕ)} (ha : a ≤ r₁) (hb : b ≤ r₂)
    (hS : ∀ u ∈ S, u.1 ≤ r₁ ∧ u.2 ≤ r₂) : ∀ u ∈ (a, b) ::ₘ S, u.1 ≤ r₁ ∧ u.2 ≤ r₂ := by
  intro u hu
  rcases Multiset.mem_cons.1 hu with rfl | hu
  · exact ⟨ha, hb⟩
  · exact hS u hu

theorem hahnSeriesCoeffAdd {r₁ r₂ : ℕ} {S T : Multiset (ℕ × ℕ)} (hS : ∀ u ∈ S, u.1 ≤ r₁ ∧ u.2 ≤ r₂)
    (hT : ∀ u ∈ T, u.1 ≤ r₁ ∧ u.2 ≤ r₂) : ∀ u ∈ S + T, u.1 ≤ r₁ ∧ u.2 ≤ r₂ := by
  intro u hu
  rcases Multiset.mem_add.1 hu with hu | hu
  · exact hS u hu
  · exact hT u hu

theorem scalarColumnImage_3 {r₁ r₂ c k : ℕ} (hc : c ≤ r₁) (hk : k ≤ r₂) :
    ∀ u ∈ scalarColumnImage c k, u.1 ≤ r₁ ∧ u.2 ≤ r₂ := by
  intro u hu
  simp only [scalarColumnImage, Multiset.mem_map, Multiset.mem_range] at hu
  obtain ⟨j, hj, rfl⟩ := hu
  exact ⟨hc, show j + 1 ≤ r₂ by omega⟩

theorem inlMemCone {r₁ r₂ N : ℕ} {δ : ℝ} {φ : Multiset (ℕ × ℕ) → ℝ}
    (haddImpl : ∀ M t, SignIdentityWittVectorCondition r₁ r₂ N (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (X : Multiset (ℕ × ℕ)) (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂) (c : ℕ) (hc : c ≤ r₁) (k : ℕ)
    (hk : k ≤ r₂) (hN : Multiset.card X + k ≤ N) : φ X ≤ φ (X + scalarColumnImage c k) + k * δ := by
  induction k with
  | zero => simp [scalarColumnImageEqBot]
  | succ k ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := haddImpl (X + scalarColumnImage c k) (c, k + 1)
      (artinLSeries_62 (multisetMemConsMem hc hk (hahnSeriesCoeffAdd hX (scalarColumnImage_3 hc (by omega))))
        (by simp only [Multiset.card_cons, Multiset.card_add, multisetEqK_2]; omega))
    rw [scalarColumnImageIdentity_15, Multiset.add_cons]
    push_cast
    linarith

theorem shift {r₁ r₂ N : ℕ} {δ : ℝ} {φ : Multiset (ℕ × ℕ) → ℝ}
    (haddImpl : ∀ M t, SignIdentityWittVectorCondition r₁ r₂ N (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (hrem : ∀ M t, SignIdentityWittVectorCondition r₁ r₂ N (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) → φ (t ::ₘ M) ≤ φ M + δ)
    (hswap : ∀ M i j, SignIdentityWittVectorCondition r₁ r₂ N ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + δ)
    (c : ℕ) (hc : c + 1 ≤ r₁) (k : ℕ) (hk : k + 1 ≤ r₂) (X : Multiset (ℕ × ℕ))
    (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂) (hN : Multiset.card X + k + 3 ≤ N) :
    φ ((c + 1, k + 1) ::ₘ (X + scalarColumnImage c k)) ≤ φ (X + scalarColumnImage c (k + 1)) + (k + 3) * δ := by
  induction k generalizing X with
  | zero =>
    have h1 := haddImpl ((c + 1, 1) ::ₘ X) (c, 0)
      (artinLSeries_62 (multisetMemConsMem (by omega) (by omega) (multisetMemConsMem hc (by omega) hX))
        (by simp only [Multiset.card_cons]; omega))
    have h2 := hswap X c 0
      (artinLSeries_62 (multisetMemConsMem hc hk (multisetMemConsMem (by omega) (by omega) hX))
        (by simp only [Multiset.card_cons]; omega))
    have h3 := hrem ((c, 1) ::ₘ X) (c + 1, 0)
      (artinLSeries_62 (multisetMemConsMem hc (by omega) (multisetMemConsMem (by omega) (by omega) hX))
        (by simp only [Multiset.card_cons]; omega)) (Or.inr rfl)
    rw [Multiset.cons_swap] at h1
    rw [scalarColumnImageIdentity_15]
    simp only [scalarColumnImageEqBot, add_zero, Multiset.add_cons, Nat.cast_zero, zero_add] at h1 h2 h3 ⊢
    linarith
  | succ k ih =>
    have hMulMemAdjoin := hswap (X + scalarColumnImage c k) c (k + 1)
      (artinLSeries_62 (multisetMemConsMem hc hk (multisetMemConsMem (by omega) (by omega)
        (hahnSeriesCoeffAdd hX (scalarColumnImage_3 (by omega) (by omega)))))
        (by simp only [Multiset.card_cons, Multiset.card_add, multisetEqK_2]; omega))
    have hi := ih (by omega) ((c, k + 1 + 1) ::ₘ X) (multisetMemConsMem (by omega) hk hX)
      (by simp only [Multiset.card_cons]; omega)
    have e1 : X + scalarColumnImage c (k + 1) = (c, k + 1) ::ₘ (X + scalarColumnImage c k) := by
      rw [scalarColumnImageIdentity_15, Multiset.add_cons]
    have e2 : ((c, k + 1 + 1) ::ₘ X) + scalarColumnImage c k = (c, k + 1 + 1) ::ₘ (X + scalarColumnImage c k) :=
      Multiset.cons_add _ _ _
    have e3Impl : ((c, k + 1 + 1) ::ₘ X) + scalarColumnImage c (k + 1) = X + scalarColumnImage c (k + 1 + 1) := by
      rw [Multiset.cons_add, scalarColumnImageIdentity_15 c (k + 1), Multiset.add_cons]
    rw [e2, e3Impl] at hi
    rw [e1]
    push_cast at hi ⊢
    linarith

theorem finitePlaceLeInfinitePlace {r₁ r₂ N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {φ : Multiset (ℕ × ℕ) → ℝ}
    (haddImpl : ∀ M t, SignIdentityWittVectorCondition r₁ r₂ N (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (hrem : ∀ M t, SignIdentityWittVectorCondition r₁ r₂ N (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) → φ (t ::ₘ M) ≤ φ M + δ)
    (hswap : ∀ M i j, SignIdentityWittVectorCondition r₁ r₂ N ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + δ)
    (c : ℕ) (hc : c + 1 ≤ r₁) (b : ℕ) (hb : b ≤ r₂) (X : Multiset (ℕ × ℕ))
    (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂) (hN : Multiset.card X + b + 2 ≤ N) :
    φ (X + scalarColumnImage (c + 1) b) ≤ φ (X + scalarColumnImage c b) + b * (b + 2) * δ := by
  induction b generalizing X with
  | zero => simp [scalarColumnImageEqBot]
  | succ b ih =>
    have hi := ih (by omega) ((c + 1, b + 1) ::ₘ X) (multisetMemConsMem hc hb hX)
      (by simp only [Multiset.card_cons]; omega)
    have hs := shift haddImpl hrem hswap c hc b hb X hX (by omega)
    have e : ((c + 1, b + 1) ::ₘ X) + scalarColumnImage c b = (c + 1, b + 1) ::ₘ (X + scalarColumnImage c b) :=
      Multiset.cons_add _ _ _
    rw [e] at hi
    rw [scalarColumnImageIdentity_15 (c + 1) b, Multiset.add_cons, ← Multiset.cons_add]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hδ]

theorem sizeBound {r₁ r₂ N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {φ : Multiset (ℕ × ℕ) → ℝ}
    (haddImpl : ∀ M t, SignIdentityWittVectorCondition r₁ r₂ N (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (hrem : ∀ M t, SignIdentityWittVectorCondition r₁ r₂ N (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) → φ (t ::ₘ M) ≤ φ M + δ)
    (hswap : ∀ M i j, SignIdentityWittVectorCondition r₁ r₂ N ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + δ)
    (b : ℕ) (hb : b ≤ r₂) (X : Multiset (ℕ × ℕ)) (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂)
    (hN : Multiset.card X + b + 2 ≤ N) (c : ℕ) (hc : c ≤ r₁) :
    φ (X + scalarColumnImage c b) ≤ φ (X + scalarColumnImage 0 b) + c * (b * (b + 2)) * δ := by
  induction c with
  | zero => simp
  | succ c ih =>
    have h1 := finitePlaceLeInfinitePlace hδ haddImpl hrem hswap c hc b hb X hX hN
    have h2 := ih (by omega)
    push_cast
    nlinarith

theorem clear {r₁ r₂ N : ℕ} {δ : ℝ} {φ : Multiset (ℕ × ℕ) → ℝ}
    (hrem : ∀ M t, SignIdentityWittVectorCondition r₁ r₂ N (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) → φ (t ::ₘ M) ≤ φ M + δ)
    (X : Multiset (ℕ × ℕ)) (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂) (b : ℕ) (hb : b ≤ r₂)
    (hN : Multiset.card X + b ≤ N) : φ (X + scalarColumnImage 0 b) ≤ φ X + b * δ := by
  induction b with
  | zero => simp [scalarColumnImageEqBot]
  | succ b ih =>
    have h1 := hrem (X + scalarColumnImage 0 b) (0, b + 1)
      (artinLSeries_62 (multisetMemConsMem (Nat.zero_le _) hb (hahnSeriesCoeffAdd hX (scalarColumnImage_3 (Nat.zero_le _)
        (by omega)))) (by simp only [Multiset.card_cons, Multiset.card_add, multisetEqK_2]; omega))
      (Or.inl rfl)
    have h2 := ih (by omega) (by omega)
    rw [scalarColumnImageIdentity_15, Multiset.add_cons]
    push_cast
    linarith

theorem powBoundInProof_1115 {r₁ r₂ n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {φ : Multiset (ℕ × ℕ) → ℝ}
    (haddImpl : ∀ M t, SignIdentityWittVectorCondition r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (hrem : ∀ M t, SignIdentityWittVectorCondition r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) →
      φ (t ::ₘ M) ≤ φ M + δ)
    (hswap : ∀ M i j, SignIdentityWittVectorCondition r₁ r₂ (n + r₂ + 1) ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + δ)
    (X : Multiset (ℕ × ℕ)) (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂) (hN : Multiset.card X + 1 ≤ n) :
    φ ((r₁, r₂) ::ₘ X) ≤ φ X + 4 * (r₁ + 1) * (r₂ + 1) ^ 2 * δ := by
  have hr1 : (0 : ℝ) ≤ r₁ := Nat.cast_nonneg _
  have hr2Impl : (0 : ℝ) ≤ r₂ := Nat.cast_nonneg _
  by_cases h0 : r₁ = 0 ∨ r₂ = 0
  · have h := hrem X (r₁, r₂) (artinLSeries_62 (multisetMemConsMem le_rfl le_rfl hX)
      (by simp only [Multiset.card_cons]; omega)) h0
    have hC : (1 : ℝ) ≤ 4 * (r₁ + 1) * (r₂ + 1) ^ 2 := by
      nlinarith [mul_nonneg hr1 hr2Impl, mul_nonneg hr2Impl hr2Impl, mul_nonneg hr1 (mul_nonneg hr2Impl hr2Impl)]
    nlinarith [mul_nonneg (sub_nonneg.2 hC) hδ]
  · push_neg at h0
    obtain ⟨c, rfl⟩ : ∃ c, r₁ = c + 1 := ⟨r₁ - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, r₂ = k + 1 := ⟨r₂ - 1, by omega⟩
    have hf := inlMemCone haddImpl ((c + 1, k + 1) ::ₘ X) (multisetMemConsMem le_rfl le_rfl hX) c (by omega) k
      (by omega) (by simp only [Multiset.card_cons]; omega)
    rw [Multiset.cons_add] at hf
    have hs := shift haddImpl hrem hswap c le_rfl k le_rfl X hX (by omega)
    have hd := sizeBound hδ haddImpl hrem hswap (k + 1) le_rfl X hX (by omega) c (by omega)
    have hc := clear hrem X hX (k + 1) le_rfl (by omega)
    push_cast at hd hc ⊢
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hcoefImpl : (0 : ℝ) ≤ 4 * ((c : ℝ) + 1 + 1) * ((k : ℝ) + 1 + 1) ^ 2 -
        ((k : ℝ) + ((k : ℝ) + 3) + (c : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 1 + 2)) + ((k : ℝ) + 1)) := by
      nlinarith [mul_nonneg hc0 (sq_nonneg ((k : ℝ) + 2)), sq_nonneg (k : ℝ)]
    nlinarith [mul_nonneg hcoefImpl hδ]

theorem powBoundInProof_634 (r₁ r₂ n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (φ : Multiset (ℕ × ℕ) → ℝ) (h0 : φ 0 = 0)
    (haddImpl : ∀ M t, SignIdentityWittVectorCondition r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (hrem : ∀ M t, SignIdentityWittVectorCondition r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) → φ (t ::ₘ M) ≤ φ M + δ)
    (hswap : ∀ M i j, SignIdentityWittVectorCondition r₁ r₂ (n + r₂ + 1) ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + δ) :
    φ (n • {(r₁, r₂)}) ≤ 4 * n * (r₁ + 1) * (r₂ + 1) ^ 2 * δ := by
  have key : ∀ m, m ≤ n →
      φ (Multiset.replicate m (r₁, r₂)) ≤ m * (4 * (r₁ + 1) * (r₂ + 1) ^ 2 * δ) := by
    intro m
    induction m with
    | zero => intro _; simp [h0]
    | succ m ih =>
      intro hm
      have h1 := powBoundInProof_1115 hδ haddImpl hrem hswap (Multiset.replicate m (r₁, r₂))
        (fun u hu => by rw [Multiset.eq_of_mem_replicate hu]; exact ⟨le_rfl, le_rfl⟩)
        (by rw [Multiset.card_replicate]; omega)
      have h2 := ih (by omega)
      rw [Multiset.replicate_succ]
      push_cast
      linarith
  rw [Multiset.nsmul_singleton]
  exact (key n le_rfl).trans_eq (by ring)

end ArtinLSeries.NsmulSingletonConsAddTheory

end
