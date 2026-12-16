import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.JacobianCriterion.MulBoundCanMap

set_option autoImplicit false

open MvPolynomial
open Filter hiding map

namespace ProjectiveVarieties.E

namespace SubsetIUnionCramerTheory
variable {K P J : Type} [Field K] {N : ℕ} {p q : ∀ (L : Type) [Field L], (K →+* L) → Set L → ℕ → Prop}

def ContainsSpecialLinearImpl (p : ∀ (L : Type) [Field L], (K →+* L) → Set L → ℕ → Prop) : Prop := ∃ T : Set K, T.Finite ∧
  ∀ᶠ e in atTop, ∀ (L : Type) [Field L] (φ : K →+* L) (Z : Set L), φ '' T ⊆ Z → p L φ Z e

theorem ContainsSpecialLinearImpl.mono (h : ContainsSpecialLinearImpl p) (i : ∀ (L : Type) [Field L] φ Z e, p L φ Z e → q L φ Z e) : ContainsSpecialLinearImpl q :=
  h.imp fun _ a => ⟨a.1, a.2.mono fun e b L _ φ Z s => i L φ Z e (b L φ Z s)⟩

theorem ContainsSpecialLinearImpl.depGt (h : ContainsSpecialLinearImpl p) (h' : ContainsSpecialLinearImpl q) : ContainsSpecialLinearImpl fun L _ φ Z e => p L φ Z e ∧ q L φ Z e := by
  obtain ⟨T, f, a⟩ := h
  obtain ⟨T', f', a'⟩ := h'
  exact ⟨_, f.union f', (a.and a').mono fun e b L _ φ Z s => ⟨b.1 L φ Z ((Set.image_mono Set.subset_union_left).trans s),
    b.2 L φ Z ((Set.image_mono Set.subset_union_right).trans s)⟩⟩

theorem ContainsSpecialLinearImpl.all [Finite P] {r : P → ∀ (L : Type) [Field L], (K →+* L) → Set L → ℕ → Prop} (h : ∀ i, ContainsSpecialLinearImpl (r i)) :
    ContainsSpecialLinearImpl fun L _ φ Z e => ∀ i, r i L φ Z e := by
  choose T f a using h
  exact ⟨_, Set.finite_iUnion f, (eventually_all.2 a).mono fun e b L _ φ Z s i =>
    b i L φ Z ((Set.image_mono (Set.subset_iUnion T i)).trans s)⟩

theorem withLpEqStar (f : AddSubmonoidSubmoduleCarrier N K) : ContainsSpecialLinearImpl fun _ _ φ Z e => subalgebraInProof Z e (map φ f) :=
  ⟨Set.range f.coeff, ((f.support.finite_toSet.image f.coeff).insert 0).subset (by
    rintro _ ⟨α, rfl⟩
    by_cases h : f.coeff α = 0
    exacts [.inl h, .inr ⟨α, mem_support_iff.2 h, rfl⟩]), (eventually_ge_atTop f.totalDegree).mono fun e h L _ φ Z s =>
      ⟨(Finset.sup_mono (support_map_subset φ f)).trans h, fun α => s ⟨_, ⟨α, rfl⟩, (coeff_map φ f α).symm⟩⟩⟩

theorem zModIff [Fintype J] {H : J → AddSubmonoidSubmoduleCarrier N K} {f : AddSubmonoidSubmoduleCarrier N K} (h : f ∈ gen H) (k : ℕ) :
    ContainsSpecialLinearImpl fun _ _ φ Z e => k ≤ e ∧ SubalgebraCondition Z e (toAffinePoint φ H) (map φ f) := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
  refine ContainsSpecialLinearImpl.depGt ⟨∅, Set.finite_empty, (eventually_ge_atTop k).mono fun e h _ _ _ _ _ => h⟩
    ((ContainsSpecialLinearImpl.all fun j => withLpEqStar (c j)).mono fun L _ φ Z e h => ⟨_, h, ?_⟩)
  simp [toAffinePoint]

theorem valuationIdentity_6 (mulBoundInProof : IdealInrBoundCondition) [Fintype J] {c : ℕ} {G : J → AddSubmonoidSubmoduleCarrier N K} (h : SubringGenCondition_2 c G) (l : Fin N) :
    ∃ (h : (Fin c → J) × (Fin c → Fin N) → AddSubmonoidSubmoduleCarrier N K) (k : ℕ), (∀ u j, h u * G j ∈ gen (G ∘ u.1)) ∧
      X l ^ k - ∑ u, h u * adjugateEqPerm G u.1 u.2 ∈ gen G := by
  classical
  let I : Ideal (AddSubmonoidSubmoduleCarrier N K) :=
    { carrier := {f | ∃ h : (Fin c → J) × (Fin c → Fin N) → AddSubmonoidSubmoduleCarrier N K, (∀ u j, h u * G j ∈ gen (G ∘ u.1)) ∧
        f - ∑ u, h u * adjugateEqPerm G u.1 u.2 ∈ gen G}
      add_mem' := fun ⟨h, a, b⟩ ⟨h', a', b'⟩ => ⟨h + h', fun u j => by simpa [add_mul] using add_mem (a u j) (a' u j), by
        simpa [add_mul, Finset.sum_add_distrib, add_sub_add_comm] using add_mem b b'⟩
      zero_mem' := ⟨0, by simp, by simp⟩
      smul_mem' := fun r f ⟨h, a, b⟩ => ⟨fun u => r * h u, fun u j => by
        rw [mul_assoc]; exact Ideal.mul_mem_left _ _ (a u j), by
        simpa [mul_assoc, mul_sub, Finset.mul_sum] using Ideal.mul_mem_left _ r b⟩ }
  obtain ⟨k, h', a, b⟩ := (mulBoundInProof N K I).2.2.2.2.1 1 (fun k _ φ x o => by
    obtain ⟨ι, κ, g, a, b⟩ := h k φ x ⟨o.1, fun f m => o.2 f ⟨0, by simp, by simpa using m⟩⟩
    refine (b (o.2 _ ⟨Pi.single (ι, κ) g, fun u j => ?_, ?_⟩)).elim
    · by_cases e : u = (ι, κ)
      · subst e
        simpa using a j
      · simp [Pi.single_eq_of_ne e]
    · rw [Finset.sum_eq_single (ι, κ) (fun u _ e => by simp [Pi.single_eq_of_ne e]) (by simp)]
      simp) l
  exact ⟨h', k, a, by rwa [mul_one] at b⟩

end SubsetIUnionCramerTheory
open SubsetIUnionCramerTheory

theorem canValuationIdentityMap : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → AtTopCondition_5 := fun o _ N n d a b K J _ _ G le ⟨_, contDiffAtInProof_2, e', γ, can⟩ => by
  have c := (o.globalInProof_5 N n a b e' K J G γ contDiffAtInProof_2 le can.1).1 can
  choose h k₁ h1 h2 using valuationIdentity_6 o.sat contDiffAtInProof_2
  choose k₂ h3 using (o.sat N K (gen (Sum.elim G fun u : Fin N × _ => γ u.1 u.2))).2.2.2.2.1 1 fun k _ φ x m => by
    obtain ⟨l, S, q⟩ := (c k φ x (((o.gen N K J G).1 k φ x).1.2
      ⟨m.1, fun j => m.2 _ (Ideal.subset_span ⟨.inl j, rfl⟩)⟩)).1
    exact (q (m.2 _ (Ideal.subset_span ⟨.inr (l, S), rfl⟩))).elim
  choose k₃ h4 using fun (ι : Fin (N - (n + 1)) → J) κ μ l₁ l₂ S S' => o.radical N _ K J G contDiffAtInProof_2
    (rel e' γ (G ∘ ι) κ μ l₁ l₂ S S') (AlgebraicClosure K) (algebraMap _ _) fun x m => (c _ _ x m).2 ι κ μ l₁ l₂ S S'
  obtain ⟨T, f, q⟩ := (ContainsSpecialLinearImpl.all fun l => ContainsSpecialLinearImpl.all fun S => withLpEqStar (γ l S)).depGt (ContainsSpecialLinearImpl.all fun l =>
    ((ContainsSpecialLinearImpl.all fun u => (withLpEqStar (h l u)).depGt (ContainsSpecialLinearImpl.all fun j => zModIff (h1 l u j) 0)).depGt (zModIff (h2 l) (k₁ l))).depGt
      ((zModIff (h3 l) (k₂ l)).depGt (ContainsSpecialLinearImpl.all fun ι => ContainsSpecialLinearImpl.all fun κ => ContainsSpecialLinearImpl.all fun μ => ContainsSpecialLinearImpl.all fun l₁ => ContainsSpecialLinearImpl.all fun l₂ =>
        ContainsSpecialLinearImpl.all fun S => ContainsSpecialLinearImpl.all fun S' => zModIff (h4 ι κ μ l₁ l₂ S S' l) (k₃ ι κ μ l₁ l₂ S S' l))))
  refine ⟨T, e', γ, f, q.mono fun e q L _ φ Z s => ?_⟩
  obtain ⟨q1Impl, q2Impl⟩ := q L φ Z s
  refine ⟨fun l S => ⟨(can.1 l S).map φ, q1Impl l S⟩, fun l => ?_⟩
  obtain ⟨⟨r1, r2⟩, addBound, zMod_4⟩ := q2Impl l
  refine ⟨⟨fun u => map φ (h l u), fun u => ⟨(r1 u).1, fun j => ?_⟩, _, r2.1, ?_⟩, ⟨_, addBound.1, ?_⟩,
    fun ι κ μ l₁ l₂ S S' => ⟨_, (zMod_4 ι κ μ l₁ l₂ S S').1, ?_⟩⟩
  · have := ((r1 u).2 j).2
    rwa [map_mul] at this
  · simpa only [map_sub, map_pow, map_X, map_sum, map_mul, ((o.gen N K J G).2.2.2 L φ).2.1] using r2.2
  · have := addBound.2
    rw [mul_one, map_pow, map_X] at this
    convert this using 1
    funext u
    rcases u with u | u <;> rfl
  · have := (zMod_4 ι κ μ l₁ l₂ S S').2
    rwa [map_mul, map_pow, map_X, hPowEqLtOfLtOfLe.isRelPrimeAlgebraMap o.cramer] at this

end ProjectiveVarieties.E
